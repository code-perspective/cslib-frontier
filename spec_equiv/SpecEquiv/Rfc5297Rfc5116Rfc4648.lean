import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Attacks
import CslibFrontier.Crypto.Protocols.AEAD.SIV
import SpecEquiv.Basic
import Standards.Rfc4648
import Standards.Rfc5116
import Standards.Rfc5116.Lemmas
import Standards.Rfc5297
import Standards.Rfc5297.Lemmas
import Standards.Sp80038d
import Standards.Sp80038d.Lemmas

/-!
# Specification Equivalence: RFC 5297 (AES-SIV), RFC 5116 / SP 800-38D (AEAD/GCM), and RFC 4648 (Base64)

Formal equivalence and structural-embedding proofs between `CslibFrontier` specifications and the
normative `Standards.*` reference specifications (`anthropics/crypto-notes`,
`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0):

1. **RFC 5297 (AES-SIV):**
   Instantiates `Cslib.Crypto.Protocols.AEAD.SIV.sivCipher` with RFC 5297 `S2V` and `CTR` over
   bit-level deterministic (`SIV_ENCRYPT` / `SIV_DECRYPT`), bit-level nonce-based
   (`nonceEncrypt` / `nonceDecrypt`), and byte-level IANA registry algorithms
   (`AEAD_AES_SIV_CMAC_256`, `AEAD_AES_SIV_CMAC_384`, `AEAD_AES_SIV_CMAC_512`), proving exact
   encryption/decryption equivalence, key-splitting bijectivity, correctness, and tidiness.
2. **RFC 5116 (AEAD/GCM) and NIST SP 800-38D (`gcmJ0`, `ghash128`, `gcmVarIvCipher`):**
   Proves exact bit-for-bit equivalence between `Cslib.BinaryField 128` multiplication and
   `Standards.Sp80038d.mul`, between `Cslib.Crypto.ghash128` (and `gcmHashInput`) and
   `Standards.Sp80038d.GHASH`, between `Cslib.Crypto.Protocols.AEAD.Committing.gcmJ0` and
   `Standards.Sp80038d.J₀` (both 96-bit and non-96-bit IV branches on `len(IV) < 2^64`), between
   1-block `gcmVarIvCipher` / `polyMacCipher (ghash128Params ...)` and
   `Standards.Sp80038d.{GCM_AE, GCM_AD}` as well as `Standards.Rfc5116.AEAD_AES_{128,256}_GCM`,
   and embeds any `Standards.Rfc5116.AEAD` into `Cslib.Crypto.NonceCipher` preserving `Correct`
   and `Exact`/`Tidy`.
3. **RFC 4648 (Base64 Table 1 alphabet):**
   Proves exact equivalence between `Cslib.Crypto.Protocols.AEAD.AgeStanza.isBase64Char` and
   membership in `Standards.Rfc4648.base64.alphabet` (RFC 4648 Section 4 Table 1, excluding pad
   `'='`), links `base64.encode` / `base64.decode` and `AgeStanza.valid`, and witnesses the
   documented RFC 4648 Section 3.5 non-canonical trailing-bit boundary.
-/

namespace SpecEquiv.Rfc5297Rfc5116Rfc4648

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD
open Cslib.Crypto.Protocols.AEAD.SIV
open Cslib.Crypto.Protocols.AEAD.Committing
open scoped Standards

/-! ## Part 1: RFC 5297 (AES-SIV) `sivCipher` vs `Standards.Rfc5297` -/

section Rfc5297

variable {Nk Nr n : Nat} [Standards.Fips197.Combination Nk Nr]

/-- Split an RFC 5297 SIV key `K : Key Nk` into its two AES half-keys `(K1, K2)`
(RFC 5297 Section 2.6). -/
def rfc5297SplitKey (K : Standards.Rfc5297.Key Nk) :
    Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk :=
  (Standards.Rfc5297.Figures.K1 K, Standards.Rfc5297.Figures.K2 K)

/-- Join two AES half-keys `(K1, K2)` into an RFC 5297 SIV key `K : Key Nk`. -/
def rfc5297JoinKey (k : Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk) :
    Standards.Rfc5297.Key Nk :=
  (k.1 ++ k.2).cast (by omega)

/-- Splitting then joining an RFC 5297 key recovers the original key. -/
theorem rfc5297JoinKey_splitKey (K : Standards.Rfc5297.Key Nk) :
    rfc5297JoinKey (rfc5297SplitKey K) = K := by
  ext i hi
  simp only [rfc5297JoinKey, rfc5297SplitKey, Standards.Rfc5297.Figures.K1,
    Standards.Rfc5297.Figures.K2, Standards.Rfc5297.leftmost, Standards.Rfc5297.rightmost,
    Standards.MSB, Standards.LSB, Vector.getElem_cast, Vector.getElem_append,
    Standards.getElem_first, List.getElem_drop, Vector.getElem_toList, Vector.length_toList]
  split_ifs with h
  · rfl
  · congr 1
    omega

/-- Joining then splitting a pair of RFC 5297 half-keys recovers the pair. -/
theorem rfc5297SplitKey_joinKey
    (k : Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk) :
    rfc5297SplitKey (rfc5297JoinKey k) = k := by
  rcases k with ⟨k₁, k₂⟩
  refine Prod.ext ?_ ?_
  · ext i hi
    simp only [rfc5297SplitKey, Standards.Rfc5297.Figures.K1, Standards.Rfc5297.leftmost,
      Standards.MSB, Vector.getElem_cast, Standards.getElem_first, Vector.getElem_toList]
    simp only [rfc5297JoinKey, Vector.getElem_cast, Vector.getElem_append, hi, ↓reduceDIte]
  · ext i hi
    simp only [rfc5297SplitKey, Standards.Rfc5297.Figures.K2, Standards.Rfc5297.rightmost,
      Standards.LSB, Vector.getElem_cast, Standards.getElem_first, List.getElem_drop,
      Vector.getElem_toList, Vector.length_toList]
    simp only [rfc5297JoinKey, Vector.getElem_cast, Vector.getElem_append]
    have hge : ¬ (8 * (8 * Nk) - 8 * (8 * Nk) / 2 + i < 8 * (4 * Nk)) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1
    omega

/-- Deterministic (nonce-less) bit-level RFC 5297 AES-SIV instantiated as a
`Cslib.Crypto.Protocols.AEAD.SIV.sivCipher` (RFC 5297 Sections 2.6, 2.7, and 4). -/
def rfc5297DetSIVCipher (Nk Nr n : Nat) [Standards.Fips197.Combination Nk Nr] (hn : n ≤ 126) :
    NonceCipher (Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk)
      Standards.Bits (Vector Standards.Bits n) (Standards.Sp80038a.Block 128 × Standards.Bits)
      Unit :=
  sivCipher
    (fun k₁ inp => Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) k₁ (inp.ad.push inp.msg) (by omega))
    (fun k₂ v p => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) p k₂ v).toList)
    (fun k₂ v c => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) c k₂ v).toList)

/-- `rfc5297DetSIVCipher.encrypt` produces `(V, C)` whose concatenation `V ++ C` is bit-for-bit
identical to `Standards.Rfc5297.SIV_ENCRYPT` (RFC 5297 Section 2.6). -/
theorem rfc5297DetSIVCipher_encrypt_equiv
    (K : Standards.Rfc5297.Key Nk) (P : Standards.Bits) (AD : Vector Standards.Bits n)
    (hn : n ≤ 126) :
    let out := (rfc5297DetSIVCipher Nk Nr n hn).encrypt (rfc5297SplitKey K) P AD ()
    out.1.toList ++ out.2 =
      (Standards.Rfc5297.SIV_ENCRYPT (Nk := Nk) (Nr := Nr) K P AD hn).toList := by
  rw [Standards.Rfc5297.SIV_ENCRYPT_eq]
  simp only [rfc5297DetSIVCipher, sivCipher, rfc5297SplitKey,
    Standards.Rfc5297.Figures.SIV_encrypt, Vector.toList_append]

/-- `rfc5297DetSIVCipher.decrypt` on `(leftmost Z 128, rightmost Z (len(Z) - 128))` agrees
identically with `Standards.Rfc5297.SIV_DECRYPT` (RFC 5297 Section 2.7). -/
theorem rfc5297DetSIVCipher_decrypt_equiv
    (K : Standards.Rfc5297.Key Nk) (Z : Standards.Bits) (AD : Vector Standards.Bits n)
    (h : 128 ≤ Z.length ∧ n ≤ 126) :
    (rfc5297DetSIVCipher Nk Nr n h.2).decrypt (rfc5297SplitKey K)
        (Standards.Rfc5297.leftmost Z 128 h.1,
          (Standards.Rfc5297.rightmost Z (Z.length - 128) (by omega)).toList) AD () =
      (Standards.Rfc5297.SIV_DECRYPT (Nk := Nk) (Nr := Nr) K Z AD h).map Vector.toList := by
  rw [Standards.Rfc5297.SIV_DECRYPT_eq]
  simp only [rfc5297DetSIVCipher, sivCipher, rfc5297SplitKey,
    Standards.Rfc5297.Figures.SIV_decrypt, ne_eq, ite_not]
  split_ifs
  · simp only [Option.map_some, Vector.toList_cast]
  · rfl

/-- `rfc5297DetSIVCipher` satisfies `NonceCipher.Correct` via `correct_sivCipher` and CTR
involutivity (`Standards.Rfc5297.CTR_CTR`). -/
theorem rfc5297DetSIVCipher_correct (Nk Nr n : Nat) [Standards.Fips197.Combination Nk Nr]
    (hn : n ≤ 126) : (rfc5297DetSIVCipher Nk Nr n hn).Correct :=
  correct_sivCipher _ _ _ (fun k₂ v p => Standards.Rfc5297.CTR_CTR (Nk := Nk) (Nr := Nr) p k₂ v)

/-- `rfc5297DetSIVCipher.decrypt` accepts `(V, C)` as `some P` iff `encrypt` maps `P` to `(V, C)`
(via `decrypt_sivCipher_eq_some_iff_encrypt`). -/
theorem rfc5297DetSIVCipher_decrypt_eq_some_iff_encrypt
    (hn : n ≤ 126) (k : Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk)
    (c : Standards.Sp80038a.Block 128 × Standards.Bits) (AD : Vector Standards.Bits n)
    (P : Standards.Bits) :
    (rfc5297DetSIVCipher Nk Nr n hn).decrypt k c AD () = some P ↔
      (rfc5297DetSIVCipher Nk Nr n hn).encrypt k P AD () = c :=
  decrypt_sivCipher_eq_some_iff_encrypt
    (fun k₁ (inp : SIVInput Unit (Vector Standards.Bits n) Standards.Bits) =>
      Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) k₁ (inp.ad.push inp.msg) (by omega))
    (fun k₂ v p => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) p k₂ v).toList)
    (fun k₂ v c' => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) c' k₂ v).toList)
    (fun k₂ v p => Standards.Rfc5297.CTR_CTR (Nk := Nk) (Nr := Nr) p k₂ v)
    (fun k₂ v c' => Standards.Rfc5297.CTR_CTR (Nk := Nk) (Nr := Nr) c' k₂ v)
    k c AD () P

/-- Nonce-based bit-level RFC 5297 AES-SIV instantiated as a `sivCipher` where the nonce `N` is
appended as the final associated-data component before plaintext `P` (RFC 5297 Section 3). -/
def rfc5297NonceSIVCipher (Nk Nr n : Nat) [Standards.Fips197.Combination Nk Nr]
    (hn : n + 1 ≤ 126) :
    NonceCipher (Standards.Rfc5297.HalfKey Nk × Standards.Rfc5297.HalfKey Nk)
      Standards.Bits (Vector Standards.Bits n) (Standards.Sp80038a.Block 128 × Standards.Bits)
      Standards.Bits :=
  sivCipher
    (fun k₁ inp =>
      Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) k₁ ((inp.ad.push inp.nonce).push inp.msg)
        (by omega))
    (fun k₂ v p => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) p k₂ v).toList)
    (fun k₂ v c => (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) c k₂ v).toList)

/-- `rfc5297NonceSIVCipher.encrypt` matches `Standards.Rfc5297.nonceEncrypt` bit-for-bit
(RFC 5297 Section 3). -/
theorem rfc5297NonceSIVCipher_encrypt_equiv
    (K : Standards.Rfc5297.Key Nk) (P : Standards.Bits) (AD : Vector Standards.Bits n)
    (N : Standards.Bits) (hn : n + 1 ≤ 126) :
    let out := (rfc5297NonceSIVCipher Nk Nr n hn).encrypt (rfc5297SplitKey K) P AD N
    out.1.toList ++ out.2 =
      (Standards.Rfc5297.nonceEncrypt (Nk := Nk) (Nr := Nr) K P AD N hn).toList := by
  rw [Standards.Rfc5297.nonceEncrypt, Standards.Rfc5297.SIV_ENCRYPT_eq]
  simp only [rfc5297NonceSIVCipher, sivCipher, rfc5297SplitKey,
    Standards.Rfc5297.Figures.SIV_encrypt, Vector.toList_append]

/-- `rfc5297NonceSIVCipher.decrypt` matches `Standards.Rfc5297.nonceDecrypt` bit-for-bit
(RFC 5297 Section 3). -/
theorem rfc5297NonceSIVCipher_decrypt_equiv
    (K : Standards.Rfc5297.Key Nk) (Z : Standards.Bits) (AD : Vector Standards.Bits n)
    (N : Standards.Bits) (h : 128 ≤ Z.length ∧ n + 1 ≤ 126) :
    (rfc5297NonceSIVCipher Nk Nr n h.2).decrypt (rfc5297SplitKey K)
        (Standards.Rfc5297.leftmost Z 128 h.1,
          (Standards.Rfc5297.rightmost Z (Z.length - 128) (by omega)).toList) AD N =
      (Standards.Rfc5297.nonceDecrypt (Nk := Nk) (Nr := Nr) K Z AD N h).map Vector.toList := by
  rw [Standards.Rfc5297.nonceDecrypt, Standards.Rfc5297.SIV_DECRYPT_eq]
  simp only [rfc5297NonceSIVCipher, sivCipher, rfc5297SplitKey,
    Standards.Rfc5297.Figures.SIV_decrypt, ne_eq, ite_not]
  split_ifs
  · simp only [Option.map_some, Vector.toList_cast]
  · rfl

/-- `rfc5297NonceSIVCipher` satisfies `NonceCipher.Correct`. -/
theorem rfc5297NonceSIVCipher_correct (Nk Nr n : Nat) [Standards.Fips197.Combination Nk Nr]
    (hn : n + 1 ≤ 126) : (rfc5297NonceSIVCipher Nk Nr n hn).Correct :=
  correct_sivCipher _ _ _ (fun k₂ v p => Standards.Rfc5297.CTR_CTR (Nk := Nk) (Nr := Nr) p k₂ v)

/-- Convert a `Cslib.Crypto.FixedBytes (4 * Nk)` half-key to `Standards.Rfc5297.HalfKey Nk`. -/
private def fixedHalfKeyToStdBits (k : FixedBytes (4 * Nk)) : Standards.Rfc5297.HalfKey Nk :=
  Standards.first (8 * (4 * Nk)) (Standards.bitsOfBytesMsb (fixedBytesToStdVec k).toList)
    (by simp)

/-- Convert a `Cslib.Crypto.FixedBytes 16` tag to `Standards.Sp80038a.Block 128`. -/
private def fixedTag16ToStdBlock (t : FixedBytes 16) : Standards.Sp80038a.Block 128 :=
  Standards.first 128 (Standards.bitsOfBytesMsb (fixedBytesToStdVec t).toList) (by simp)

/-- Convert a `Standards.Sp80038a.Block 128` to `Cslib.Crypto.FixedBytes 16`. -/
private def stdBlockToFixedTag16 (v : Standards.Sp80038a.Block 128) : FixedBytes 16 :=
  stdVecToFixedBytes (Standards.bytesOfBitsMsb (n := 16) v)

private theorem fixedTag16ToStdBlock_stdBlockToFixedTag16 (v : Standards.Sp80038a.Block 128) :
    fixedTag16ToStdBlock (stdBlockToFixedTag16 v) = v := by
  apply Vector.toList_inj.1
  simp only [fixedTag16ToStdBlock, stdBlockToFixedTag16, fixedBytesToStdVec_stdVecToFixedBytes,
    Standards.toList_first, Standards.bitsOfBytesMsb_bytesOfBitsMsb]
  exact List.take_of_length_le (by simp)

private theorem stdBlockToFixedTag16_fixedTag16ToStdBlock (t : FixedBytes 16) :
    stdBlockToFixedTag16 (fixedTag16ToStdBlock t) = t := by
  apply fixedBytesToStdVec_injective
  simp only [stdBlockToFixedTag16, fixedBytesToStdVec_stdVecToFixedBytes]
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  simp only [fixedTag16ToStdBlock, Standards.bitsOfBytesMsb_bytesOfBitsMsb, Standards.toList_first]
  exact List.take_of_length_le (by simp)

private theorem joinFixedHalfKeys_K1 (k₁ k₂ : FixedBytes (4 * Nk)) :
    let K : Vector Standards.Byte (8 * Nk) :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by omega)
    Standards.Rfc5297.Figures.K1 (Nk := Nk)
        (Standards.first (8 * (8 * Nk)) (Standards.bitsOfBytesMsb K.toList) (by simp)) =
      fixedHalfKeyToStdBits k₁ := by
  intro K
  ext i hi
  have hKlist : K.toList = (fixedBytesToStdVec k₁).toList ++ (fixedBytesToStdVec k₂).toList := by
    simp only [K, Vector.toList_cast, Vector.toList_append]
  simp only [Standards.Rfc5297.Figures.K1, Standards.Rfc5297.leftmost, Standards.MSB,
    fixedHalfKeyToStdBits, Vector.getElem_cast, Standards.getElem_first, Vector.getElem_toList,
    hKlist, Standards.bitsOfBytesMsb_append]
  rw [List.getElem_append_left (by simp [hi])]

private theorem joinFixedHalfKeys_K2 (k₁ k₂ : FixedBytes (4 * Nk)) :
    let K : Vector Standards.Byte (8 * Nk) :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by omega)
    Standards.Rfc5297.Figures.K2 (Nk := Nk)
        (Standards.first (8 * (8 * Nk)) (Standards.bitsOfBytesMsb K.toList) (by simp)) =
      fixedHalfKeyToStdBits k₂ := by
  intro K
  ext i hi
  have hKlist : K.toList = (fixedBytesToStdVec k₁).toList ++ (fixedBytesToStdVec k₂).toList := by
    simp only [K, Vector.toList_cast, Vector.toList_append]
  simp only [Standards.Rfc5297.Figures.K2, Standards.Rfc5297.rightmost, Standards.LSB,
    fixedHalfKeyToStdBits, Vector.getElem_cast, Standards.getElem_first, List.getElem_drop,
    Vector.getElem_toList, Vector.length_toList, hKlist, Standards.bitsOfBytesMsb_append]
  have hge : (Standards.bitsOfBytesMsb (fixedBytesToStdVec k₁).toList).length ≤
      8 * (8 * Nk) - 8 * (8 * Nk) / 2 + i := by
    simp only [Standards.length_bitsOfBytesMsb, Vector.length_toList]
    omega
  rw [List.getElem_append_right hge]
  congr 1
  simp only [Standards.length_bitsOfBytesMsb, Vector.length_toList]
  omega

private theorem toList_CTR_congr {P₁ P₂ : Standards.Bits} (h : P₁ = P₂)
    (K : Standards.Rfc5297.HalfKey Nk) (V : Standards.Sp80038a.Block 128) :
    (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) P₁ K V).toList =
      (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr) P₂ K V).toList := by
  subst h
  rfl

/-- Byte-level RFC 5297 AES-SIV instantiated as a `Cslib.Crypto.Protocols.AEAD.SIV.sivCipher`
over `Cslib.Crypto` byte types (`FixedBytes (4 * Nk) × FixedBytes (4 * Nk)`, `List Byte`,
`FixedBytes 16 × List Byte`), matching RFC 5297 Sections 3 and 6.1–6.3. -/
def rfc5297ByteSIVCipher (Nk Nr : Nat) [Standards.Fips197.Combination Nk Nr] :
    NonceCipher (FixedBytes (4 * Nk) × FixedBytes (4 * Nk))
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (FixedBytes 16 × List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) :=
  sivCipher
    (fun k₁ inp =>
      stdBlockToFixedTag16 <|
        Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) (fixedHalfKeyToStdBits k₁)
          #v[Standards.bitsOfBytesMsb (cslibBytesToStd inp.ad),
             Standards.bitsOfBytesMsb (cslibBytesToStd inp.nonce),
             Standards.bitsOfBytesMsb (cslibBytesToStd inp.msg)] (by decide))
    (fun k₂ t m =>
      stdBytesToCslib <|
        (Standards.bytesOfBitsMsb (n := m.length) <|
          (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
            (Standards.bitsOfBytesMsb (cslibBytesToStd m))
            (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock t)).cast (by simp)).toList)
    (fun k₂ t c =>
      stdBytesToCslib <|
        (Standards.bytesOfBitsMsb (n := c.length) <|
          (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
            (Standards.bitsOfBytesMsb (cslibBytesToStd c))
            (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock t)).cast (by simp)).toList)

/-- `rfc5297ByteSIVCipher` satisfies `NonceCipher.Correct`. -/
theorem rfc5297ByteSIVCipher_correct (Nk Nr : Nat) [Standards.Fips197.Combination Nk Nr] :
    (rfc5297ByteSIVCipher Nk Nr).Correct := by
  apply correct_sivCipher
  intro k₂ t m
  apply cslibBytesToStd_injective
  apply Standards.bitsOfBytesMsb_inj
  simp only [cslibBytesToStd_stdBytesToCslib, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast]
  have hinner :
      Standards.bitsOfBytesMsb (cslibBytesToStd
        (stdBytesToCslib (Standards.bytesOfBitsMsb (n := m.length)
          ((Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
            (Standards.bitsOfBytesMsb (cslibBytesToStd m))
            (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock t)).cast (by simp))).toList)) =
      (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
        (Standards.bitsOfBytesMsb (cslibBytesToStd m))
        (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock t)).toList := by
    simp only [cslibBytesToStd_stdBytesToCslib, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
      Vector.toList_cast]
  rw [toList_CTR_congr hinner]
  exact Standards.Rfc5297.CTR_CTR (Nk := Nk) (Nr := Nr) _ _ _

/-- `rfc5297ByteSIVCipher.encrypt` matches `Standards.Rfc5297.encrypt` byte-for-byte
(RFC 5297 Sections 3 and 6). -/
theorem rfc5297ByteSIVCipher_encrypt_equiv
    (k₁ k₂ : FixedBytes (4 * Nk)) (m d n : List Cslib.Crypto.Byte) :
    let K : Vector Standards.Byte (8 * Nk) :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by omega)
    let out := (rfc5297ByteSIVCipher Nk Nr).encrypt (k₁, k₂) m d n
    (fixedBytesToStdVec out.1).toList ++ cslibBytesToStd out.2 =
      (Standards.Rfc5297.encrypt Nk (Nr := Nr) K
        (cslibBytesToStd n) (cslibBytesToStd m) (cslibBytesToStd d)).toList := by
  intro K out
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_append]
  unfold Standards.Rfc5297.encrypt
  dsimp only
  rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast,
    Standards.Rfc5297.SIV_ENCRYPT_eq]
  unfold Standards.Rfc5297.Figures.SIV_encrypt
  dsimp only
  rw [Vector.toList_append]
  have hK1 := joinFixedHalfKeys_K1 k₁ k₂
  have hK2 := joinFixedHalfKeys_K2 k₁ k₂
  have hpush :
      (#v[Standards.bitsOfBytesMsb (cslibBytesToStd d),
          Standards.bitsOfBytesMsb (cslibBytesToStd n)] : Vector Standards.Bits 2).push
          (Standards.bitsOfBytesMsb (cslibBytesToStd m)) =
        #v[Standards.bitsOfBytesMsb (cslibBytesToStd d),
           Standards.bitsOfBytesMsb (cslibBytesToStd n),
           Standards.bitsOfBytesMsb (cslibBytesToStd m)] := rfl
  simp only [K] at hK1 hK2 ⊢
  rw [hK1, hK2, hpush]
  dsimp only [out, rfc5297ByteSIVCipher, sivCipher]
  rw [fixedTag16ToStdBlock_stdBlockToFixedTag16]
  simp only [stdBlockToFixedTag16, fixedBytesToStdVec_stdVecToFixedBytes,
    cslibBytesToStd_stdBytesToCslib, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast]

private theorem s2v_congr {m : Nat} (K : Standards.Rfc5297.HalfKey Nk)
    {S₁ S₂ : Vector Standards.Bits m} (hS : S₁ = S₂) (h₁ : m ≤ 127) (h₂ : m ≤ 127) :
    Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) K S₁ h₁ =
      Standards.Rfc5297.S2V (Nk := Nk) (Nr := Nr) K S₂ h₂ := by
  subst hS
  rfl

private theorem siv_decrypt_option_bridge {n m : Nat} (hnm : n = 8 * m)
    (tag : FixedBytes 16) (T₁ T₂ : Standards.Sp80038a.Block 128) (hT : T₁ = T₂)
    (P1 : List Cslib.Crypto.Byte) (P2 : Vector Bool n)
    (hP : Standards.bitsOfBytesMsb (cslibBytesToStd P1) = P2.toList) :
    (if stdBlockToFixedTag16 T₁ = tag then some P1 else none).map cslibBytesToStd =
      (if T₂ = fixedTag16ToStdBlock tag then some P2 else none).bind
        (fun P => some (Standards.bytesOfBitsMsb (n := m) (P.cast hnm)).toList) := by
  subst hT
  split_ifs with h1 h2 h2
  · simp only [Option.map_some, Option.bind_some, Option.some.injEq]
    apply Standards.bitsOfBytesMsb_inj
    simpa only [Standards.bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast] using hP
  · exact absurd
      (by simpa only [fixedTag16ToStdBlock_stdBlockToFixedTag16] using
        congrArg fixedTag16ToStdBlock h1)
      h2
  · exact absurd
      (by simpa only [stdBlockToFixedTag16_fixedTag16ToStdBlock] using
        congrArg stdBlockToFixedTag16 h2)
      h1
  · rfl

/-- `rfc5297ByteSIVCipher.decrypt` matches `Standards.Rfc5297.decrypt` byte-for-byte on every
wire ciphertext `C` of length `≥ 16` bytes (RFC 5297 Sections 3 and 6). -/
theorem rfc5297ByteSIVCipher_decrypt_equiv
    (k₁ k₂ : FixedBytes (4 * Nk)) (d n : List Cslib.Crypto.Byte) (C : Standards.Bytes)
    (hC : 16 ≤ C.length) :
    let K : Vector Standards.Byte (8 * Nk) :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by omega)
    let tag : FixedBytes 16 := stdVecToFixedBytes (Standards.first 16 C hC)
    let body : List Cslib.Crypto.Byte := stdBytesToCslib (C.drop 16)
    ((rfc5297ByteSIVCipher Nk Nr).decrypt (k₁, k₂) (tag, body) d n).map cslibBytesToStd =
      Standards.Rfc5297.decrypt Nk (Nr := Nr) K (cslibBytesToStd n) (cslibBytesToStd d) C := by
  intro K tag body
  have hnotlt : ¬ C.length < 16 := by omega
  unfold Standards.Rfc5297.decrypt
  rw [dite_eq_right hnotlt]
  rw [Standards.Rfc5297.SIV_DECRYPT_eq]
  unfold Standards.Rfc5297.Figures.SIV_decrypt
  dsimp only
  simp only [ne_eq, ite_not]
  have hK1 := joinFixedHalfKeys_K1 k₁ k₂
  have hK2 := joinFixedHalfKeys_K2 k₁ k₂
  simp only [K] at hK1 hK2 ⊢
  have hV : Standards.Rfc5297.leftmost (Standards.bitsOfBytesMsb C) 128
      (by rw [Standards.length_bitsOfBytesMsb]; omega) =
      fixedTag16ToStdBlock tag := by
    apply Vector.toList_inj.1
    simp only [Standards.Rfc5297.leftmost, Standards.MSB, fixedTag16ToStdBlock, tag,
      fixedBytesToStdVec_stdVecToFixedBytes, Standards.toList_first,
      Standards.bitsOfBytesMsb_take C 16]
    rw [List.take_take, Nat.min_self]
  conv_rhs => rw [hK1, hK2, hV]
  have hBodyBits :
      (Standards.Rfc5297.rightmost (Standards.bitsOfBytesMsb C)
          ((Standards.bitsOfBytesMsb C).length - 128) (Nat.sub_le _ _)).toList =
        Standards.bitsOfBytesMsb (cslibBytesToStd body) := by
    simp only [Standards.Rfc5297.rightmost, Standards.LSB, body, cslibBytesToStd_stdBytesToCslib,
      Standards.toList_first, Standards.length_bitsOfBytesMsb,
      show 8 * C.length - (8 * C.length - 128) = 128 by omega]
    rw [← Standards.bitsOfBytesMsb_drop C 16,
      List.take_of_length_le (by rw [Standards.length_bitsOfBytesMsb, List.length_drop]; omega)]
  have hCTR_eq :
      (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
        (Standards.bitsOfBytesMsb (cslibBytesToStd body))
        (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).toList =
      (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
        (Standards.Rfc5297.rightmost (Standards.bitsOfBytesMsb C)
          ((Standards.bitsOfBytesMsb C).length - 128) (Nat.sub_le _ _)).toList
        (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).toList :=
    toList_CTR_congr hBodyBits.symm (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)
  have hPbits :
      Standards.bitsOfBytesMsb (cslibBytesToStd
        (stdBytesToCslib (Standards.bytesOfBitsMsb (n := body.length)
          ((Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
            (Standards.bitsOfBytesMsb (cslibBytesToStd body))
            (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).cast
              (by simp only [Standards.length_bitsOfBytesMsb, cslibBytesToStd, List.length_map]))).toList)) =
      (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
        (Standards.Rfc5297.rightmost (Standards.bitsOfBytesMsb C)
          ((Standards.bitsOfBytesMsb C).length - 128) (Nat.sub_le _ _)).toList
        (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).toList := by
    simp only [cslibBytesToStd_stdBytesToCslib, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
      Vector.toList_cast, hCTR_eq]
  have hvec :
      (#v[Standards.bitsOfBytesMsb (cslibBytesToStd d),
          Standards.bitsOfBytesMsb (cslibBytesToStd n),
          Standards.bitsOfBytesMsb (cslibBytesToStd
            (stdBytesToCslib (Standards.bytesOfBitsMsb (n := body.length)
              ((Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
                (Standards.bitsOfBytesMsb (cslibBytesToStd body))
                (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).cast
                  (by simp only [Standards.length_bitsOfBytesMsb, cslibBytesToStd, List.length_map]))).toList))]
        : Vector Standards.Bits 3) =
      (#v[Standards.bitsOfBytesMsb (cslibBytesToStd d),
          Standards.bitsOfBytesMsb (cslibBytesToStd n)] : Vector Standards.Bits 2).push
        (Standards.Rfc5297.CTR (Nk := Nk) (Nr := Nr)
          (Standards.Rfc5297.rightmost (Standards.bitsOfBytesMsb C)
            ((Standards.bitsOfBytesMsb C).length - 128) (Nat.sub_le _ _)).toList
          (fixedHalfKeyToStdBits k₂) (fixedTag16ToStdBlock tag)).toList := by
    rw [hPbits]
    rfl
  have hS2V := s2v_congr (Nk := Nk) (Nr := Nr) (fixedHalfKeyToStdBits k₁) hvec (by decide) (by decide)
  dsimp only [rfc5297ByteSIVCipher, sivCipher]
  exact siv_decrypt_option_bridge (by rw [Standards.length_bitsOfBytesMsb]; omega) tag _ _ hS2V _ _
    (by simpa only [Vector.toList_cast] using hPbits)

/-- Wire ciphertexts shorter than 16 bytes are unconditionally rejected by `Standards.Rfc5297.decrypt`
(whereas typed `sivCipher` excludes them statically via `FixedBytes 16 × List Byte`). -/
theorem rfc5297_decrypt_short_none (K : Vector Standards.Byte (8 * Nk))
    (N A C : Standards.Bytes) (hshort : C.length < 16) :
    Standards.Rfc5297.decrypt Nk (Nr := Nr) K N A C = none := by
  simp [Standards.Rfc5297.decrypt, hshort]

/-- Specialization to IANA registry entry 15 (`AEAD_AES_SIV_CMAC_256`, RFC 5297 Section 6.1). -/
theorem rfc5297ByteSIVCipher_equiv_AEAD_AES_SIV_CMAC_256
    (A_MAX N_MAX : Nat) [NeZero A_MAX] [NeZero N_MAX]
    (k₁ k₂ : FixedBytes 16) (m d n : List Cslib.Crypto.Byte)
    (hlen : 1 ≤ n.length ∧ n.length ≤ N_MAX ∧ m.length ≤ 2 ^ 132 ∧ d.length ≤ A_MAX) :
    let K : Vector Standards.Byte 32 :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by decide)
    let out := (rfc5297ByteSIVCipher 4 10).encrypt (k₁, k₂) m d n
    (fixedBytesToStdVec out.1).toList ++ cslibBytesToStd out.2 =
      ((Standards.Rfc5297.AEAD_AES_SIV_CMAC_256 A_MAX N_MAX).encrypt K
        (cslibBytesToStd n) (cslibBytesToStd m) (cslibBytesToStd d) (by simpa using hlen)).toList :=
  rfc5297ByteSIVCipher_encrypt_equiv (Nk := 4) (Nr := 10) k₁ k₂ m d n

/-- Specialization to IANA registry entry 16 (`AEAD_AES_SIV_CMAC_384`, RFC 5297 Section 6.2). -/
theorem rfc5297ByteSIVCipher_equiv_AEAD_AES_SIV_CMAC_384
    (A_MAX N_MAX : Nat) [NeZero A_MAX] [NeZero N_MAX]
    (k₁ k₂ : FixedBytes 24) (m d n : List Cslib.Crypto.Byte)
    (hlen : 1 ≤ n.length ∧ n.length ≤ N_MAX ∧ m.length ≤ 2 ^ 132 ∧ d.length ≤ A_MAX) :
    let K : Vector Standards.Byte 48 :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by decide)
    let out := (rfc5297ByteSIVCipher 6 12).encrypt (k₁, k₂) m d n
    (fixedBytesToStdVec out.1).toList ++ cslibBytesToStd out.2 =
      ((Standards.Rfc5297.AEAD_AES_SIV_CMAC_384 A_MAX N_MAX).encrypt K
        (cslibBytesToStd n) (cslibBytesToStd m) (cslibBytesToStd d) (by simpa using hlen)).toList :=
  rfc5297ByteSIVCipher_encrypt_equiv (Nk := 6) (Nr := 12) k₁ k₂ m d n

/-- Specialization to IANA registry entry 17 (`AEAD_AES_SIV_CMAC_512`, RFC 5297 Section 6.3). -/
theorem rfc5297ByteSIVCipher_equiv_AEAD_AES_SIV_CMAC_512
    (A_MAX N_MAX : Nat) [NeZero A_MAX] [NeZero N_MAX]
    (k₁ k₂ : FixedBytes 32) (m d n : List Cslib.Crypto.Byte)
    (hlen : 1 ≤ n.length ∧ n.length ≤ N_MAX ∧ m.length ≤ 2 ^ 132 ∧ d.length ≤ A_MAX) :
    let K : Vector Standards.Byte 64 :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by decide)
    let out := (rfc5297ByteSIVCipher 8 14).encrypt (k₁, k₂) m d n
    (fixedBytesToStdVec out.1).toList ++ cslibBytesToStd out.2 =
      ((Standards.Rfc5297.AEAD_AES_SIV_CMAC_512 A_MAX N_MAX).encrypt K
        (cslibBytesToStd n) (cslibBytesToStd m) (cslibBytesToStd d) (by simpa using hlen)).toList :=
  rfc5297ByteSIVCipher_encrypt_equiv (Nk := 8) (Nr := 14) k₁ k₂ m d n

end Rfc5297

/-! ## Part 2: RFC 5116 & NIST SP 800-38D (`gcmJ0`, `ghash128`, `gcmVarIvCipher`, `NonceCipher`) -/

section Rfc5116Sp80038d

/-- Convert a `Cslib.BitString 128` (`Fin 128 → Bool`) to a `Standards.Sp80038d.Block`
(`Vector Bool 128`). -/
def bitStringToStdBlock (x : BitString 128) : Standards.Sp80038d.Block :=
  Vector.ofFn x

/-- Convert a `Standards.Sp80038d.Block` (`Vector Bool 128`) to a `Cslib.BitString 128`. -/
def stdBlockToBitString (x : Standards.Sp80038d.Block) : BitString 128 :=
  fun i => x[i.val]

@[simp] theorem stdBlockToBitString_bitStringToStdBlock (x : BitString 128) :
    stdBlockToBitString (bitStringToStdBlock x) = x := by
  funext i
  simp only [stdBlockToBitString, bitStringToStdBlock, Vector.getElem_ofFn]

@[simp] theorem bitStringToStdBlock_stdBlockToBitString (x : Standards.Sp80038d.Block) :
    bitStringToStdBlock (stdBlockToBitString x) = x := by
  ext i hi
  simp only [stdBlockToBitString, bitStringToStdBlock, Vector.getElem_ofFn]

theorem bitStringToStdBlock_injective : Function.Injective bitStringToStdBlock :=
  Function.LeftInverse.injective stdBlockToBitString_bitStringToStdBlock

theorem toList_bitStringToStdBlock (x : BitString 128) :
    (bitStringToStdBlock x).toList = List.ofFn x :=
  Vector.toList_ofFn

@[simp] theorem bitStringToStdBlock_zero :
    bitStringToStdBlock (0 : BitString 128) = Standards.zeros 128 := by
  ext i hi
  simp only [bitStringToStdBlock, Vector.getElem_ofFn, Standards.zeros, Vector.getElem_replicate]
  rfl

@[simp] theorem bitStringToStdBlock_add (x y : BitString 128) :
    bitStringToStdBlock (x + y) = bitStringToStdBlock x ^^^ bitStringToStdBlock y := by
  ext i hi
  simp only [bitStringToStdBlock, Standards.getElem_xor, Vector.getElem_ofFn]
  rfl

/-- `Standards.Sp80038d.value` on `bitStringToStdBlock x` agrees numerically with
`Cslib.BitString.equivFin 128 x`. -/
theorem toNat_value_bitStringToStdBlock (x : BitString 128) :
    (Standards.Sp80038d.value (bitStringToStdBlock x)).toNat =
      (BitString.equivFin 128 x).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · rw [BitString.testBit_equivFin x ⟨i, hi⟩, BitVec.testBit_toNat,
      BitVec.getLsbD_eq_getElem hi, Standards.Sp80038d.getElem_value (bitStringToStdBlock x) i hi]
    simp only [bitStringToStdBlock, Vector.getElem_ofFn]
  · have h1 : (Standards.Sp80038d.value (bitStringToStdBlock x)).toNat < 2 ^ i :=
      lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (BitString.equivFin 128 x).val < 2 ^ i :=
      lt_of_lt_of_le (BitString.equivFin 128 x).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem polyOfCode_xor (a b : ℕ) :
    polyOfCode (a ^^^ b) = polyOfCode a + polyOfCode b := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfCode, coeff_polyOfCode, coeff_polyOfCode, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private theorem mk_gf128_X_pow_128 :
    AdjoinRoot.mk (leastIrreducible 128) (Polynomial.X ^ 128) =
      AdjoinRoot.mk (leastIrreducible 128) (polyOfCode 0x87) := by
  have hpoly : leastIrreducible 128 = Polynomial.X ^ 128 + polyOfCode 0x87 := by
    rw [GF2Pow128.leastIrreducible_128, GF2Pow128.gf128Poly, GF2Pow128.gf128ModCode,
      polyOfCode_two_pow_add (by omega : 0x87 < 2 ^ 128)]
  have h0 : AdjoinRoot.mk (leastIrreducible 128) (Polynomial.X ^ 128 + polyOfCode 0x87) = 0 := by
    rw [← hpoly]
    exact AdjoinRoot.mk_self
  rw [map_add] at h0
  have hchar : ∀ a b : BinaryField 128, a + b = 0 → a = b := by
    intro a b hab
    have hcast : ((2 : ℕ) : BinaryField 128) = 0 := CharP.cast_eq_zero (BinaryField 128) 2
    have h2 : a + a = 0 := by
      calc a + a = ((2 : ℕ) : BinaryField 128) * a := by rw [Nat.cast_ofNat, two_mul]
        _ = 0 * a := by rw [hcast]
        _ = 0 := zero_mul a
    calc a = a + (a + b) := by rw [hab, add_zero]
      _ = (a + a) + b := (add_assoc a a b).symm
      _ = b := by rw [h2, zero_add]
  exact hchar _ _ h0

private theorem mk_polyOfCode_double (b : BitVec 128) :
    AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (Standards.double 0x87#128 b).toNat) =
      AdjoinRoot.mk (leastIrreducible 128) Polynomial.X *
        AdjoinRoot.mk (leastIrreducible 128) (polyOfCode b.toNat) := by
  rw [← map_mul, ← polyOfCode_two_mul, Standards.double]
  have hshift : (b <<< 1).toNat = (2 * b.toNat) % 2 ^ 128 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have hmsb : b.msb = decide (2 ^ 127 ≤ b.toNat) := by
    rw [BitVec.msb_eq_decide]
  have h87 : (0x87#128).toNat = 0x87 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases hb : b.msb
  · have hlt : b.toNat < 2 ^ 127 := by
      rw [hmsb, decide_eq_false_iff_not] at hb
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, hshift,
      Nat.mod_eq_of_lt (by omega : 2 * b.toNat < 2 ^ 128)]
  · have hge : 2 ^ 127 ≤ b.toNat := by
      rw [hmsb, decide_eq_true_eq] at hb
      exact hb
    have hblt : b.toNat < 2 ^ 128 := b.isLt
    have hmod : (b <<< 1).toNat = 2 * b.toNat - 2 ^ 128 := by
      rw [hshift]
      omega
    have hsplit : 2 * b.toNat = 2 ^ 128 + (b <<< 1).toNat := by omega
    simp only [↓reduceIte, BitVec.toNat_xor, h87, polyOfCode_xor, map_add]
    rw [hsplit, polyOfCode_two_pow_add (b <<< 1).isLt, map_add, mk_gf128_X_pow_128, add_comm]

private theorem mod_two_pow_succ (c k : Nat) :
    c % 2 ^ (k + 1) = 2 * (c / 2 % 2 ^ k) + c % 2 := by
  have hdiv : c = 2 ^ (k + 1) * (c / 2 / 2 ^ k) + (2 * (c / 2 % 2 ^ k) + c % 2) := by
    have h1 := Nat.div_add_mod c 2
    have h2 := Nat.div_add_mod (c / 2) (2 ^ k)
    rw [pow_succ', Nat.mul_assoc]
    omega
  have hlt : 2 * (c / 2 % 2 ^ k) + c % 2 < 2 ^ (k + 1) := by
    have h1 : c / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h2 : c % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [pow_succ']
    omega
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem bitvec128_toNat_zero : (0 : BitVec 128).toNat = 0 := rfl

private theorem mk_polyOfCode_multiple (b : BitVec 128) (c k : Nat) :
    AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (Standards.multiple 0x87#128 b c k).toNat) =
      AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (c % 2 ^ k)) *
        AdjoinRoot.mk (leastIrreducible 128) (polyOfCode b.toNat) := by
  induction k generalizing b c with
  | zero =>
    simp only [Standards.multiple, bitvec128_toNat_zero, pow_zero, Nat.mod_one,
      polyOfCode_zero, map_zero, zero_mul]
  | succ k ih =>
    simp only [Standards.multiple, BitVec.toNat_xor, polyOfCode_xor, map_add, ih,
      mk_polyOfCode_double]
    have hdecomp := mod_two_pow_succ c k
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · rw [ite_eq_right (by omega : ¬ c % 2 = 1), hdecomp, h0, Nat.add_zero, polyOfCode_two_mul,
        map_mul, bitvec128_toNat_zero, polyOfCode_zero, map_zero, zero_add]
      ring
    · rw [ite_eq_left h1, hdecomp, h1, polyOfCode_two_mul_add_one, map_add, map_one, map_mul]
      ring

/-- **GF(2^128) field multiplication equivalence (NIST SP 800-38D Section 6.3 Algorithm 1):**
multiplication in `Cslib.BinaryField 128` (`bf128`) is bit-for-bit identical to
`Standards.Sp80038d.mul`. -/
theorem bitStringToStdBlock_bf128_mul (x y : BitString 128) :
    bitStringToStdBlock (bf128 (bf128.symm x * bf128.symm y)) =
      Standards.Sp80038d.mul (bitStringToStdBlock x) (bitStringToStdBlock y) := by
  have hval_inj : Function.Injective (Standards.Sp80038d.value (n := 128)) := by
    intro a b hab
    have := congrArg Standards.bitsLsb hab
    simpa only [Standards.Sp80038d.bitsLsb_value] using this
  apply hval_inj
  apply BitVec.eq_of_toNat_eq
  rw [toNat_value_bitStringToStdBlock, Standards.Sp80038d.value_mul]
  have hlt : (Standards.multiple 0x87#128 (Standards.Sp80038d.value (bitStringToStdBlock y))
      (Standards.Sp80038d.value (bitStringToStdBlock x)).toNat 128).toNat < 2 ^ 128 :=
    BitVec.isLt _
  have hmul_mk :
      AdjoinRoot.mk (leastIrreducible 128)
        (polyOfCode (Standards.multiple 0x87#128 (Standards.Sp80038d.value (bitStringToStdBlock y))
          (Standards.Sp80038d.value (bitStringToStdBlock x)).toNat 128).toNat) =
      bf128.symm x * bf128.symm y := by
    rw [mk_polyOfCode_multiple, Nat.mod_eq_of_lt (BitVec.isLt _),
      toNat_value_bitStringToStdBlock, toNat_value_bitStringToStdBlock]
    have hx : AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (BitString.equivFin 128 x).val) =
        bf128.symm x := by
      have h := BinaryField.mk_polyOfCode_val_equivFin (w := 128) (by decide) (bf128.symm x)
      have hval : (BinaryField.equivFin (w := 128) (by decide) (bf128.symm x)).val =
          (BitString.equivFin 128 x).val := by
        change (BitString.equivFin 128 (bf128 (bf128.symm x))).val = _
        rw [AddEquiv.apply_symm_apply]
      rwa [hval] at h
    have hy : AdjoinRoot.mk (leastIrreducible 128) (polyOfCode (BitString.equivFin 128 y).val) =
        bf128.symm y := by
      have h := BinaryField.mk_polyOfCode_val_equivFin (w := 128) (by decide) (bf128.symm y)
      have hval : (BinaryField.equivFin (w := 128) (by decide) (bf128.symm y)).val =
          (BitString.equivFin 128 y).val := by
        change (BitString.equivFin 128 (bf128 (bf128.symm y))).val = _
        rw [AddEquiv.apply_symm_apply]
      rwa [hval] at h
    rw [hx, hy]
  have hcoord := BinaryField.val_equivFin_mk_polyOfCode (w := 128) (by decide) hlt
  rw [hmul_mk] at hcoord
  change (BitString.equivFin 128 (bf128 (bf128.symm x * bf128.symm y))).val = _ at hcoord
  exact hcoord

private theorem length_flatMap_ofFn_128 (zs : List (BitString 128)) :
    (zs.flatMap List.ofFn).length = 128 * zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons]
    omega

private theorem block_flatMap_ofFn (zs : List (BitString 128))
    (i : Fin ((zs.flatMap List.ofFn).length / 128)) :
    Standards.block 128 (zs.flatMap List.ofFn) i =
      bitStringToStdBlock (zs[i.val]'(by
        have hdiv : (zs.flatMap List.ofFn).length / 128 = zs.length := by
          rw [length_flatMap_ofFn_128, Nat.mul_div_cancel_left _ (by decide)]
        exact hdiv ▸ i.isLt)) := by
  rcases i with ⟨idx, hidx⟩
  have hlen := length_flatMap_ofFn_128 zs
  have hdiv : (zs.flatMap List.ofFn).length / 128 = zs.length := by
    rw [hlen, Nat.mul_div_cancel_left _ (by decide)]
  have hi_lt : idx < zs.length := hdiv ▸ hidx
  ext j hj
  simp only [Standards.block, Standards.getElem_first, List.getElem_drop,
    bitStringToStdBlock, Vector.getElem_ofFn]
  have htb := BitString.toBlocks_flatMap_ofFn (n := 128) (by decide) zs
  have hi' : idx < (BitString.toBlocks 128 (zs.flatMap List.ofFn)).length := by
    rw [BitString.length_toBlocks, hdiv]
    exact hi_lt
  have hget : (BitString.toBlocks 128 (zs.flatMap List.ofFn))[idx]'hi' = zs[idx]'hi_lt := by
    have hq := congrArg (fun l : List (BitString 128) => l[idx]?) htb
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi_lt] at hq
    exact Option.some.inj hq
  have hblk := BitString.padBlocks_getElem_apply 128 (zs.flatMap List.ofFn).length
    (zs.flatMap List.ofFn) idx hidx ⟨j, hj⟩
  have hblk' : ((BitString.toBlocks 128 (zs.flatMap List.ofFn))[idx]'hi') ⟨j, hj⟩ =
      (zs.flatMap List.ofFn).getD (idx * 128 + j) false := hblk
  rw [hget] at hblk'
  rw [hblk', List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

/-- **GHASH equivalence (NIST SP 800-38D Section 6.4 Algorithm 2):**
for any non-empty sequence of 128-bit blocks `zs`, `Cslib.Crypto.ghash128 H zs` agrees bit-for-bit
with `Standards.Sp80038d.GHASH` on `zs.flatMap List.ofFn`. -/
theorem ghash128_equiv_sp80038d (H : BitString 128) (zs : List (BitString 128)) (hz : zs ≠ []) :
    bitStringToStdBlock (ghash128 H zs) =
      Standards.Sp80038d.GHASH (bitStringToStdBlock H) (zs.flatMap List.ofFn)
        (by
          have hlen := length_flatMap_ofFn_128 zs
          have hpos : 0 < zs.length := List.length_pos_iff.mpr hz
          exact ⟨by omega, by rw [hlen]; exact Nat.dvd_mul_right 128 zs.length⟩) := by
  have hfold : ∀ ws : List (BitString 128),
      bitStringToStdBlock (ghash128 H ws) =
        (ws.map bitStringToStdBlock).foldl
          (fun Y blk => Standards.Sp80038d.mul (Y ^^^ blk) (bitStringToStdBlock H))
          (Standards.zeros 128) := by
    intro ws
    induction ws using List.reverseRecOn with
    | nil =>
      simp only [ghash128_nil, bitStringToStdBlock_zero, List.map_nil, List.foldl_nil]
    | append_singleton ws a ih =>
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← ih, ← bitStringToStdBlock_add, ← bitStringToStdBlock_bf128_mul]
      congr 1
      simp only [ghash128, ghashBits_def, List.map_append, List.map_singleton, ghash_concat,
        map_add, AddEquiv.symm_apply_apply]
  rw [Standards.Sp80038d.GHASH_eq, hfold]
  have hlen : (zs.flatMap List.ofFn).length / 128 = zs.length := by
    rw [length_flatMap_ofFn_128, Nat.mul_div_cancel_left _ (by decide)]
  have hlist :
      (List.finRange ((zs.flatMap List.ofFn).length / 128)).map
          (fun i => Standards.block 128 (zs.flatMap List.ofFn) i) =
        zs.map bitStringToStdBlock := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, hlen])
    intro i hi1 hi2
    rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
    exact block_flatMap_ofFn zs ⟨i, by simpa only [List.length_map, List.length_finRange] using hi1⟩
  rw [← hlist, List.foldl_map]

private theorem ghash_congr (H : Standards.Sp80038d.Block) {X Y : Standards.Bits} (hXY : X = Y)
    (hX : 0 < X.length ∧ 128 ∣ X.length) (hY : 0 < Y.length ∧ 128 ∣ Y.length) :
    Standards.Sp80038d.GHASH H X hX = Standards.Sp80038d.GHASH H Y hY := by
  subst hXY
  rfl

private theorem gcmBlocks_flatMap_eq (s : List Bool) :
    (gcmBlocks s).flatMap List.ofFn =
      s ++ (Standards.zeros (128 * Standards.ceilDiv s.length 128 - s.length)).toList := by
  have hlen1 : ((gcmBlocks s).flatMap List.ofFn).length =
      128 * ((s.length + 127) / 128) := by
    rw [length_flatMap_ofFn_128, length_gcmBlocks]
  have hlen2 : (s ++ (Standards.zeros (128 * Standards.ceilDiv s.length 128 - s.length)).toList).length =
      128 * ((s.length + 127) / 128) := by
    simp only [List.length_append, Vector.length_toList, Standards.ceilDiv]
    omega
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro k hk1 hk2
  have hk : k < 128 * ((s.length + 127) / 128) := hlen1 ▸ hk1
  have hi : k / 128 < (gcmBlocks s).length := by rw [length_gcmBlocks]; omega
  have hblk := BitString.padBlocks_getElem_apply 128 ((s.length + 127) / 128 * 128) s (k / 128)
    (by rw [Nat.mul_div_cancel _ (by decide : 0 < 128)]; omega)
    ⟨k % 128, Nat.mod_lt _ (by decide)⟩
  have htb := BitString.toBlocks_flatMap_ofFn (n := 128) (by decide) (gcmBlocks s)
  have hi' : k / 128 < (BitString.toBlocks 128 ((gcmBlocks s).flatMap List.ofFn)).length := by
    rw [BitString.length_toBlocks, hlen1, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hget : (BitString.toBlocks 128 ((gcmBlocks s).flatMap List.ofFn))[k / 128]'hi' =
      (gcmBlocks s)[k / 128]'hi := by
    have hq := congrArg (fun l : List (BitString 128) => l[k / 128]?) htb
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at hq
    exact Option.some.inj hq
  have hleft :
      ((BitString.toBlocks 128 ((gcmBlocks s).flatMap List.ofFn))[k / 128]'hi')
        ⟨k % 128, Nat.mod_lt _ (by decide)⟩ =
      ((gcmBlocks s).flatMap List.ofFn).getD (k / 128 * 128 + k % 128) false :=
    BitString.padBlocks_getElem_apply 128 ((gcmBlocks s).flatMap List.ofFn).length
      ((gcmBlocks s).flatMap List.ofFn) (k / 128)
      (by rw [hlen1, Nat.mul_div_cancel_left _ (by decide)]; omega)
      ⟨k % 128, Nat.mod_lt _ (by decide)⟩
  rw [show k / 128 * 128 + k % 128 = k by omega] at hleft hblk
  rw [List.getD_eq_getElem _ _ hk1] at hleft
  have heq : ((gcmBlocks s).flatMap List.ofFn)[k]'hk1 = s.getD k false := by
    calc ((gcmBlocks s).flatMap List.ofFn)[k]'hk1
        = ((BitString.toBlocks 128 ((gcmBlocks s).flatMap List.ofFn))[k / 128]'hi')
            ⟨k % 128, Nat.mod_lt _ (by decide)⟩ := hleft.symm
      _ = ((gcmBlocks s)[k / 128]'hi) ⟨k % 128, Nat.mod_lt _ (by decide)⟩ := by rw [hget]
      _ = s.getD k false := hblk
  rw [heq, List.getElem_append]
  split_ifs with hks
  · exact List.getD_eq_getElem s false hks
  · rw [List.getD_eq_default s false (by omega)]
    simp only [Standards.zeros, Vector.getElem_toList, Vector.getElem_replicate]
    rfl

private theorem gcmLengthBlock_ofFn_eq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    List.ofFn (gcmLengthBlock a b) =
      (Standards.binary a 64 ha).toList ++ (Standards.binary b 64 hb).toList := by
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append, Vector.length_toList])
  intro j hj1 hj2
  rw [List.getElem_ofFn, List.getElem_append]
  simp only [gcmLengthBlock, Vector.length_toList, Vector.getElem_toList, Standards.binary,
    Standards.getElem_bitsMsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNatLT]
  split_ifs with hj
  · rfl
  · congr 1
    omega

/-- Flattening `Cslib.Crypto.gcmHashInput d c` yields the exact NIST SP 800-38D padded bit string
`A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64`. -/
theorem gcmHashInput_flatMap_eq (d c : List Bool) (hd : d.length < 2 ^ 64) (hc : c.length < 2 ^ 64) :
    (gcmHashInput d c).flatMap List.ofFn =
      d ++ (Standards.zeros (128 * Standards.ceilDiv d.length 128 - d.length)).toList ++
      c ++ (Standards.zeros (128 * Standards.ceilDiv c.length 128 - c.length)).toList ++
      (Standards.binary d.length 64 hd).toList ++ (Standards.binary c.length 64 hc).toList := by
  simp only [gcmHashInput, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, gcmBlocks_flatMap_eq, gcmLengthBlock_ofFn_eq hd hc, List.append_assoc]

/-- **`ghash128` on `gcmHashInput` matches `Standards.Sp80038d.GHASH` on the SP 800-38D framing**
for all `d, c : List Bool` of length `< 2 ^ 64`. -/
theorem ghash128_gcmHashInput_equiv (H : BitString 128) (d c : List Bool)
    (hd : d.length < 2 ^ 64) (hc : c.length < 2 ^ 64) :
    bitStringToStdBlock (ghash128 H (gcmHashInput d c)) =
      Standards.Sp80038d.GHASH (bitStringToStdBlock H)
        (d ++ (Standards.zeros (128 * Standards.ceilDiv d.length 128 - d.length)).toList ++
         c ++ (Standards.zeros (128 * Standards.ceilDiv c.length 128 - c.length)).toList ++
         (Standards.binary d.length 64 hd).toList ++ (Standards.binary c.length 64 hc).toList)
        (by simp only [List.length_append, Vector.length_toList, Standards.ceilDiv]; omega) := by
  have hne : gcmHashInput d c ≠ [] := by simp [gcmHashInput]
  exact (ghash128_equiv_sp80038d H (gcmHashInput d c) hne).trans
    (ghash_congr (bitStringToStdBlock H) (gcmHashInput_flatMap_eq d c hd hc) _ _)

/-- **96-bit IV initial counter block equivalence (NIST SP 800-38D Section 7.1 Step 2):**
`gcmIv96Block iv` agrees bit-for-bit with `IV || 0^31 || 1`. -/
theorem gcmIv96Block_equiv (iv : List Bool) (h96 : iv.length = 96) :
    bitStringToStdBlock (gcmIv96Block iv) =
      Standards.first 128 (iv ++ (Standards.zeros 31).toList ++ ([true] : Standards.Bits))
        (by simp [h96]) := by
  ext i hi
  simp only [bitStringToStdBlock, Vector.getElem_ofFn, gcmIv96Block, Standards.getElem_first]
  by_cases h1 : i < 96
  · rw [ite_eq_left h1, List.getD_eq_getElem _ _ (by omega),
      List.getElem_append_left (by simp [h96]; omega),
      List.getElem_append_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : i = 127
    · subst h2
      rw [decide_eq_true rfl, List.getElem_append_right (by simp [h96])]
      simp [h96]
    · rw [decide_eq_false h2, List.getElem_append_left (by simp [h96]; omega),
        List.getElem_append_right (by omega)]
      simp only [Standards.zeros, Vector.getElem_toList, Vector.getElem_replicate]
      rfl

/-- **Full `gcmJ0` equivalence (NIST SP 800-38D Section 7.1 Step 2):**
for every GHASH key `H : BitString 128` and every IV `iv : List Bool` with `iv.length < 2 ^ 64`
(covering both the 96-bit fast path and the non-96-bit GHASH path), `gcmJ0 H iv` agrees bit-for-bit
with `Standards.Sp80038d.J₀ (bitStringToStdBlock H) iv`. -/
theorem gcmJ0_equiv_sp80038d (H : BitString 128) (iv : List Bool) (hiv : iv.length < 2 ^ 64) :
    bitStringToStdBlock (gcmJ0 H iv) =
      Standards.Sp80038d.J₀ (bitStringToStdBlock H) iv hiv := by
  unfold gcmJ0 Standards.Sp80038d.J₀
  split_ifs with h96
  · exact gcmIv96Block_equiv iv h96
  · rw [ghash128_gcmHashInput_equiv H [] iv (by decide) hiv]
    have hbin0 : (Standards.binary 0 64 (by decide)).toList = (Standards.zeros 64).toList := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp only [Vector.getElem_toList, Standards.binary, Standards.getElem_bitsMsb,
        Standards.zeros, Vector.getElem_replicate, ← BitVec.getLsbD_eq_getElem,
        BitVec.getLsbD_ofNatLT, Nat.zero_testBit]
      rfl
    have hzeros :
        (Standards.zeros (128 * Standards.ceilDiv iv.length 128 - iv.length)).toList ++
          (Standards.zeros 64).toList =
        (Standards.zeros (128 * Standards.ceilDiv iv.length 128 - iv.length + 64)).toList := by
      simp only [Standards.zeros, Vector.toList_replicate, List.replicate_add]
    have h0z : (Standards.zeros (128 * Standards.ceilDiv ([] : List Bool).length 128 -
        ([] : List Bool).length)).toList = [] := by
      rfl
    have hstr :
        ([] : List Bool) ++
          (Standards.zeros (128 * Standards.ceilDiv ([] : List Bool).length 128 -
            ([] : List Bool).length)).toList ++ iv ++
          (Standards.zeros (128 * Standards.ceilDiv iv.length 128 - iv.length)).toList ++
          (Standards.binary ([] : List Bool).length 64 (by decide)).toList ++
          (Standards.binary iv.length 64 hiv).toList =
        iv ++ (Standards.zeros (128 * Standards.ceilDiv iv.length 128 - iv.length + 64)).toList ++
          (Standards.binary iv.length 64 hiv).toList := by
      rw [h0z]
      simp only [List.nil_append, List.length_nil, hbin0, List.append_assoc]
      rw [← List.append_assoc
        (Standards.zeros (128 * Standards.ceilDiv iv.length 128 - iv.length)).toList, hzeros]
    exact ghash_congr (bitStringToStdBlock H) hstr _ _

/-- Boundary witness: `gcmLengthBlock` wraps lengths modulo `2 ^ 64` outside SP 800-38D's
`len(IV) < 2 ^ 64` domain (`gcmLengthBlock 0 (2 ^ 64) = gcmLengthBlock 0 0`). -/
theorem gcmLengthBlock_wrap_two_pow_64 :
    gcmLengthBlock 0 (2 ^ 64) = gcmLengthBlock 0 0 := by
  funext j
  simp only [gcmLengthBlock]
  split_ifs with hj
  · rfl
  · rw [Nat.testBit_two_pow, decide_eq_false (by omega : 64 ≠ 127 - j.val), Nat.zero_testBit]

/-- Instantiate `GCMVarIvParams` from any 128-bit block cipher `CIPH : K → Block → Block`
(SP 800-38D Section 7.1). -/
def gcmVarIvParamsOfBlockCipher {K : Type}
    (CIPH : K → Standards.Sp80038d.Block → Standards.Sp80038d.Block) : GCMVarIvParams K where
  hashKey k := stdBlockToBitString (CIPH k (Standards.zeros 128))
  tagMaskOfJ0 k j0 := stdBlockToBitString (CIPH k (bitStringToStdBlock j0))
  streamMaskOfJ0 k j0 :=
    stdBlockToBitString (CIPH k (Standards.Sp80038d.inc 32 (bitStringToStdBlock j0)))

private theorem gctr_one_block (CIPH_K : Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (ICB : Standards.Sp80038d.Block) (x : BitString 128) :
    (Standards.Sp80038d.GCTR CIPH_K ICB (List.ofFn x)).toList =
      List.ofFn (x + stdBlockToBitString (CIPH_K ICB)) := by
  apply List.ext_getElem (by simp only [Vector.length_toList, List.length_ofFn])
  intro i hi1 hi2
  have hi : i < 128 := by simpa only [List.length_ofFn] using hi2
  rw [Vector.getElem_toList,
    Standards.Sp80038d.getElem_GCTR CIPH_K ICB (List.ofFn x) i (by rw [List.length_ofFn]; exact hi)]
  simp only [List.getElem_ofFn, show i / 128 = 0 by omega, show i % 128 = i by omega,
    Standards.Sp80038d.counter, Nat.repeat, Nat.iterate]
  rfl

private theorem msb_gctr_block (CIPH_K : Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (J0 S : Standards.Sp80038d.Block) :
    Standards.MSB 128 (Standards.Sp80038d.GCTR CIPH_K J0 S.toList) (by simp) =
      S ^^^ CIPH_K J0 := by
  apply Vector.toList_inj.1
  have hS : S.toList = List.ofFn (stdBlockToBitString S) := by
    rw [← toList_bitStringToStdBlock, bitStringToStdBlock_stdBlockToBitString]
  have htake :
      (Standards.MSB 128 (Standards.Sp80038d.GCTR CIPH_K J0 S.toList) (by simp)).toList =
      (Standards.Sp80038d.GCTR CIPH_K J0 S.toList).toList := by
    simp only [Standards.MSB, Standards.toList_first]
    exact List.take_of_length_le (by simp)
  rw [htake]
  conv_lhs => rw [hS]
  rw [gctr_one_block, ← toList_bitStringToStdBlock, bitStringToStdBlock_add,
    bitStringToStdBlock_stdBlockToBitString, bitStringToStdBlock_stdBlockToBitString]

private theorem gcmHashInput_blocks_eq (ad : List (BitString 128)) (c₀ : BitString 128) :
    gcmHashInput (ad.flatMap List.ofFn) (List.ofFn c₀) =
      ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128] := by
  have hadLen := length_flatMap_ofFn_128 ad
  have h1 : gcmBlocks (ad.flatMap List.ofFn) = ad := by
    have hdiv : ((ad.flatMap List.ofFn).length + 127) / 128 * 128 = (ad.flatMap List.ofFn).length := by
      rw [hadLen]; omega
    simp only [gcmBlocks, hdiv]
    exact BitString.toBlocks_flatMap_ofFn (by decide) ad
  have h2 : gcmBlocks (List.ofFn c₀) = [c₀] := by
    simp only [gcmBlocks, List.length_ofFn, show (128 + 127) / 128 * 128 = 128 by decide]
    exact BitString.toBlocks_ofFn (by decide) c₀
  simp only [gcmHashInput, h1, h2, hadLen, List.length_ofFn, List.append_assoc,
    List.singleton_append]

private theorem ghash_input_congr_c {A C₁ C₂ : Standards.Bits} (hC : C₁ = C₂)
    (hA : A.length < 2 ^ 64) (hC₁ : C₁.length < 2 ^ 64) (hC₂ : C₂.length < 2 ^ 64) :
    A ++ (Standards.zeros (128 * Standards.ceilDiv A.length 128 - A.length)).toList ++
      C₁ ++ (Standards.zeros (128 * Standards.ceilDiv C₁.length 128 - C₁.length)).toList ++
      (Standards.binary A.length 64 hA).toList ++ (Standards.binary C₁.length 64 hC₁).toList =
    A ++ (Standards.zeros (128 * Standards.ceilDiv A.length 128 - A.length)).toList ++
      C₂ ++ (Standards.zeros (128 * Standards.ceilDiv C₂.length 128 - C₂.length)).toList ++
      (Standards.binary A.length 64 hA).toList ++ (Standards.binary C₂.length 64 hC₂).toList := by
  subst hC
  rfl

/-- **1-block variable-IV GCM encryption equivalence (NIST SP 800-38D Algorithm 4):**
instantiating `gcmVarIvCipher` with any block cipher `CIPH` agrees bit-for-bit with
`Standards.Sp80038d.GCM_AE` on every 1-block plaintext, whole-block AAD, and supported IV. -/
theorem gcmVarIvCipher_encrypt_equiv_sp80038d {K : Type}
    (CIPH : K → Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (L : Standards.Sp80038d.Supported) (k : K) (m : BitString 128)
    (ad : List (BitString 128)) (iv : List Bool)
    (h : L.IV iv.length ∧ L.P 128 ∧ L.A (128 * ad.length)) :
    let out := (gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).encrypt k m ad iv
    let std := Standards.Sp80038d.GCM_AE (CIPH k) L 128 iv (List.ofFn m) (ad.flatMap List.ofFn)
      (by rw [List.length_ofFn, length_flatMap_ofFn_128]; exact h)
    List.ofFn out.1 = std.1.toList ∧ bitStringToStdBlock out.2 = std.2 := by
  have hadLen := length_flatMap_ofFn_128 ad
  have hstd : L.IV iv.length ∧ L.P (List.ofFn m).length ∧ L.A (ad.flatMap List.ofFn).length := by
    rw [List.length_ofFn, hadLen]; exact h
  have hlt := L.lt hstd
  rw [Standards.Sp80038d.GCM_AE_eq]
  dsimp only [gcmVarIvCipher, gcmVarIvParamsOfBlockCipher]
  have hj0 :
      bitStringToStdBlock (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv) =
        Standards.Sp80038d.J₀ (CIPH k (Standards.zeros 128)) iv hlt.1 := by
    simpa only [bitStringToStdBlock_stdBlockToBitString] using
      gcmJ0_equiv_sp80038d (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv hlt.1
  have hc :
      List.ofFn (m + stdBlockToBitString (CIPH k (Standards.Sp80038d.inc 32
          (bitStringToStdBlock (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv))))) =
      (Standards.Sp80038d.GCTR (CIPH k)
        (Standards.Sp80038d.inc 32 (Standards.Sp80038d.J₀ (CIPH k (Standards.zeros 128)) iv hlt.1))
        (List.ofFn m)).toList := by
    rw [hj0, gctr_one_block]
  refine ⟨hc, ?_⟩
  set c₀ : BitString 128 :=
    m + stdBlockToBitString (CIPH k (Standards.Sp80038d.inc 32
      (bitStringToStdBlock (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv))))
  rw [Standards.Sp80038d.tag, msb_gctr_block, bitStringToStdBlock_add,
    ← gcmHashInput_blocks_eq ad c₀, bitStringToStdBlock_stdBlockToBitString, hj0]
  have hgh0 := ghash128_gcmHashInput_equiv (stdBlockToBitString (CIPH k (Standards.zeros 128)))
    (ad.flatMap List.ofFn) (List.ofFn c₀) hlt.2.2 (by rw [List.length_ofFn]; decide)
  rw [bitStringToStdBlock_stdBlockToBitString] at hgh0
  exact congrArg
    (· ^^^ CIPH k (Standards.Sp80038d.J₀ (CIPH k (Standards.zeros 128)) iv hlt.1))
    (hgh0.trans (ghash_congr (CIPH k (Standards.zeros 128))
      (ghash_input_congr_c hc hlt.2.2 _ _) _ _))

/-- **1-block variable-IV GCM decryption equivalence (NIST SP 800-38D Algorithm 5):**
instantiating `gcmVarIvCipher` with any block cipher `CIPH` agrees bit-for-bit with
`Standards.Sp80038d.GCM_AD` on every 1-block ciphertext, 128-bit tag, whole-block AAD, and
supported IV. -/
theorem gcmVarIvCipher_decrypt_equiv_sp80038d {K : Type}
    (CIPH : K → Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (L : Standards.Sp80038d.Supported) (k : K) (c₀ tagBlk : BitString 128)
    (ad : List (BitString 128)) (iv : List Bool)
    (h : L.IV iv.length ∧ L.P 128 ∧ L.A (128 * ad.length)) :
    ((gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).decrypt k (c₀, tagBlk) ad iv).map
        List.ofFn =
      (Standards.Sp80038d.GCM_AD (CIPH k) L 128 iv (List.ofFn c₀) (ad.flatMap List.ofFn)
        (List.ofFn tagBlk)).map Vector.toList := by
  have hstd : L.IV iv.length ∧ L.P (List.ofFn c₀).length ∧ L.A (ad.flatMap List.ofFn).length := by
    rw [List.length_ofFn, length_flatMap_ofFn_128]; exact h
  have hlt := L.lt hstd
  rw [Standards.Sp80038d.GCM_AD_eq, dite_eq_left hstd]
  dsimp only [gcmVarIvCipher, gcmVarIvParamsOfBlockCipher]
  have hj0 :
      bitStringToStdBlock (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv) =
        Standards.Sp80038d.J₀ (CIPH k (Standards.zeros 128)) iv hlt.1 := by
    simpa only [bitStringToStdBlock_stdBlockToBitString] using
      gcmJ0_equiv_sp80038d (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv hlt.1
  have htagEq :
      bitStringToStdBlock
        (ghash128 (stdBlockToBitString (CIPH k (Standards.zeros 128)))
          (ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128]) +
         stdBlockToBitString (CIPH k (bitStringToStdBlock
           (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv)))) =
      Standards.Sp80038d.tag (CIPH k) 128 iv (List.ofFn c₀) (ad.flatMap List.ofFn) hlt := by
    rw [Standards.Sp80038d.tag, msb_gctr_block, bitStringToStdBlock_add,
      ← gcmHashInput_blocks_eq ad c₀, bitStringToStdBlock_stdBlockToBitString, hj0]
    have hgh := ghash128_gcmHashInput_equiv (stdBlockToBitString (CIPH k (Standards.zeros 128)))
      (ad.flatMap List.ofFn) (List.ofFn c₀) hlt.2.2 hlt.2.1
    rw [bitStringToStdBlock_stdBlockToBitString] at hgh
    exact congrArg
      (· ^^^ CIPH k (Standards.Sp80038d.J₀ (CIPH k (Standards.zeros 128)) iv hlt.1)) hgh
  have hcond :
      (ghash128 (stdBlockToBitString (CIPH k (Standards.zeros 128)))
          (ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128]) +
        stdBlockToBitString (CIPH k (bitStringToStdBlock
          (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv))) = tagBlk) ↔
      (List.ofFn tagBlk =
        (Standards.Sp80038d.tag (CIPH k) 128 iv (List.ofFn c₀) (ad.flatMap List.ofFn) hlt).toList) := by
    rw [← htagEq, toList_bitStringToStdBlock, eq_comm]
    exact ⟨fun heq => congrArg List.ofFn heq, fun heq => List.ofFn_injective heq⟩
  by_cases h1 :
      ghash128 (stdBlockToBitString (CIPH k (Standards.zeros 128)))
        (ad ++ [c₀, gcmLengthBlock (128 * ad.length) 128]) +
      stdBlockToBitString (CIPH k (bitStringToStdBlock
        (gcmJ0 (stdBlockToBitString (CIPH k (Standards.zeros 128))) iv))) = tagBlk
  · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
    simp only [Option.map_some, Option.some.injEq]
    rw [hj0, gctr_one_block]
  · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]
    rfl

/-- `polyMacCipher (ghash128Params ...)` matches `gcmVarIvCipher` through `bf128` whenever
`tagMask` and `streamMask` factor through `gcmJ0`. -/
theorem polyMacCipher_ghash128Params_equiv_gcmVarIvCipher {K : Type} (P : GCMVarIvParams K)
    (k : K) (m : BitString 128) (ad : List (BitString 128)) (iv : List Bool) :
    let Q := ghash128Params P.hashKey
      (fun k iv => P.tagMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
      (fun k iv => P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
    let outP := (polyMacCipher Q).encrypt k (bf128.symm m) (ad.map bf128.symm) iv
    let outG := (gcmVarIvCipher P).encrypt k m ad iv
    (bf128 outP.1, bf128 outP.2) = outG := by
  dsimp only [polyMacCipher, gcmVarIvCipher]
  have h1 : bf128 (bf128.symm m +
      (ghash128Params P.hashKey
        (fun k iv => P.tagMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
        (fun k iv => P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))).streamMask k iv) =
      m + P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv) := by
    simp only [ghash128Params, map_add, AddEquiv.apply_symm_apply]
  refine Prod.ext h1 ?_
  have hc0 : bf128.symm m +
      (ghash128Params P.hashKey
        (fun k iv => P.tagMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
        (fun k iv => P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))).streamMask k iv =
      bf128.symm (m + P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv)) := by
    simp only [ghash128Params, map_add]
  rw [hc0]
  exact polyMacTag_ghash128Params_eq P.hashKey
    (fun k iv => P.tagMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
    (fun k iv => P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv))
    k ad (m + P.streamMaskOfJ0 k (gcmJ0 (P.hashKey k) iv)) iv

/-- Helper converting a 16-byte `Standards.Bytes` block to `Cslib.BitString 128`. -/
private def stdBytes16ToBitString (B : Standards.Bytes) (hB : B.length = 16) : BitString 128 :=
  fun i => (Standards.bitsOfBytesMsb B)[i.val]'(by simp [hB, i.isLt])

private theorem ofFn_stdBytes16ToBitString (B : Standards.Bytes) (hB : B.length = 16) :
    List.ofFn (stdBytes16ToBitString B hB) = Standards.bitsOfBytesMsb B := by
  apply List.ext_getElem (by rw [List.length_ofFn, Standards.length_bitsOfBytesMsb, hB])
  intro i hi1 hi2
  rw [List.getElem_ofFn]
  rfl

private theorem lengthsGCM_of_12_16_blocks (N A : Standards.Bytes)
    (hN : N.length = 12) (hA16 : 16 ∣ A.length) (hAmax : A.length ≤ 2 ^ 61 - 1) :
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    Standards.Rfc5116.lengthsGCM.IV (Standards.bitsOfBytesMsb N).length ∧
    Standards.Rfc5116.lengthsGCM.P 128 ∧
    Standards.Rfc5116.lengthsGCM.A (128 * ad.length) := by
  intro ad
  have had_dvd : 128 ∣ (Standards.bitsOfBytesMsb A).length := by
    obtain ⟨q, hq⟩ := hA16
    rw [Standards.length_bitsOfBytesMsb, hq]
    exact ⟨q, by omega⟩
  have had_len : 128 * ad.length = 8 * A.length := by
    have hf := congrArg List.length (BitString.flatMap_ofFn_toBlocks had_dvd)
    rw [length_flatMap_ofFn_128, Standards.length_bitsOfBytesMsb] at hf
    exact hf
  simp only [Standards.Rfc5116.lengthsGCM, Standards.length_bitsOfBytesMsb, hN, had_len,
    decide_eq_true_eq]
  refine ⟨trivial, ⟨by decide, by decide⟩, by omega, Nat.dvd_mul_right 8 A.length⟩

private theorem gcmAE_toList_congr
    (CIPH_K : Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (L : Standards.Sp80038d.Supported) (t : Nat) [Standards.Sp80038d.TagLength t]
    (IV : Standards.Bits) {P₁ P₂ A₁ A₂ : Standards.Bits} (hP : P₁ = P₂) (hA : A₁ = A₂)
    (hs₁ : L.IV IV.length ∧ L.P P₁.length ∧ L.A A₁.length)
    (hs₂ : L.IV IV.length ∧ L.P P₂.length ∧ L.A A₂.length) :
    (Standards.Sp80038d.GCM_AE CIPH_K L t IV P₁ A₁ hs₁).1.toList ++
      (Standards.Sp80038d.GCM_AE CIPH_K L t IV P₁ A₁ hs₁).2.toList =
    (Standards.Sp80038d.GCM_AE CIPH_K L t IV P₂ A₂ hs₂).1.toList ++
      (Standards.Sp80038d.GCM_AE CIPH_K L t IV P₂ A₂ hs₂).2.toList := by
  subst hP
  subst hA
  rfl

private theorem gcmAD_map_congr
    (CIPH_K : Standards.Sp80038d.Block → Standards.Sp80038d.Block)
    (L : Standards.Sp80038d.Supported) (t : Nat) [Standards.Sp80038d.TagLength t]
    (IV : Standards.Bits) {C₁ C₂ A₁ A₂ T₁ T₂ : Standards.Bits}
    (hC : C₁ = C₂) (hA : A₁ = A₂) (hT : T₁ = T₂) :
    (Standards.Sp80038d.GCM_AD CIPH_K L t IV C₁ A₁ T₁).map Vector.toList =
      (Standards.Sp80038d.GCM_AD CIPH_K L t IV C₂ A₂ T₂).map Vector.toList := by
  subst hC
  subst hA
  subst hT
  rfl

/-- **RFC 5116 Section 5.1 (`AEAD_AES_128_GCM`) 1-block equivalence:**
on 12-byte nonces, 16-byte plaintexts, and 16-byte-aligned AAD, `gcmVarIvCipher` instantiated with
`AES_128` agrees bit-for-bit (and hence byte-for-byte) with
`Standards.Rfc5116.AEAD_AES_128_GCM.encrypt`. -/
theorem gcmVarIvCipher_encrypt_equiv_rfc5116_aes128
    (K : Vector Standards.Byte 16) (N P A : Standards.Bytes)
    (hN : N.length = 12) (hP : P.length = 16) (hA16 : 16 ∣ A.length) (hAmax : A.length ≤ 2 ^ 61 - 1) :
    let CIPH : Vector Standards.Byte 16 → Standards.Sp80038d.Block → Standards.Sp80038d.Block :=
      fun key => Standards.onBits (Standards.Fips197.AES_128 · key)
    let m : BitString 128 := stdBytes16ToBitString P hP
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    let out := (gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).encrypt K m ad
      (Standards.bitsOfBytesMsb N)
    List.ofFn out.1 ++ List.ofFn out.2 =
      Standards.bitsOfBytesMsb
        ((Standards.Rfc5116.AEAD_AES_128_GCM.encrypt K N P A
          (by simp only [hN, hP]; omega)).toList) := by
  intro CIPH m ad out
  have had_dvd : 128 ∣ (Standards.bitsOfBytesMsb A).length := by
    obtain ⟨q, hq⟩ := hA16
    rw [Standards.length_bitsOfBytesMsb, hq]
    exact ⟨q, by omega⟩
  have had_flat : ad.flatMap List.ofFn = Standards.bitsOfBytesMsb A :=
    BitString.flatMap_ofFn_toBlocks had_dvd
  have hsupp := lengthsGCM_of_12_16_blocks N A hN hA16 hAmax
  have heq := gcmVarIvCipher_encrypt_equiv_sp80038d CIPH Standards.Rfc5116.lengthsGCM K m ad
    (Standards.bitsOfBytesMsb N) hsupp
  have h1 := heq.1
  have h2 := congrArg Vector.toList heq.2
  rw [toList_bitStringToStdBlock] at h2
  have hm : List.ofFn m = Standards.bitsOfBytesMsb P := ofFn_stdBytes16ToBitString P hP
  simp only [Standards.Rfc5116.encryptGCM, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast, Vector.toList_append]
  change List.ofFn out.1 ++ List.ofFn out.2 = _
  rw [h1, h2]
  exact gcmAE_toList_congr (CIPH K) Standards.Rfc5116.lengthsGCM 128
    (Standards.bitsOfBytesMsb N) hm had_flat _ _

/-- **RFC 5116 Section 5.2 (`AEAD_AES_256_GCM`) 1-block equivalence:**
on 12-byte nonces, 16-byte plaintexts, and 16-byte-aligned AAD, `gcmVarIvCipher` instantiated with
`AES_256` agrees bit-for-bit (and hence byte-for-byte) with
`Standards.Rfc5116.AEAD_AES_256_GCM.encrypt`. -/
theorem gcmVarIvCipher_encrypt_equiv_rfc5116_aes256
    (K : Vector Standards.Byte 32) (N P A : Standards.Bytes)
    (hN : N.length = 12) (hP : P.length = 16) (hA16 : 16 ∣ A.length) (hAmax : A.length ≤ 2 ^ 61 - 1) :
    let CIPH : Vector Standards.Byte 32 → Standards.Sp80038d.Block → Standards.Sp80038d.Block :=
      fun key => Standards.onBits (Standards.Fips197.AES_256 · key)
    let m : BitString 128 := stdBytes16ToBitString P hP
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    let out := (gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).encrypt K m ad
      (Standards.bitsOfBytesMsb N)
    List.ofFn out.1 ++ List.ofFn out.2 =
      Standards.bitsOfBytesMsb
        ((Standards.Rfc5116.AEAD_AES_256_GCM.encrypt K N P A
          (by simp only [hN, hP]; omega)).toList) := by
  intro CIPH m ad out
  have had_dvd : 128 ∣ (Standards.bitsOfBytesMsb A).length := by
    obtain ⟨q, hq⟩ := hA16
    rw [Standards.length_bitsOfBytesMsb, hq]
    exact ⟨q, by omega⟩
  have had_flat : ad.flatMap List.ofFn = Standards.bitsOfBytesMsb A :=
    BitString.flatMap_ofFn_toBlocks had_dvd
  have hsupp := lengthsGCM_of_12_16_blocks N A hN hA16 hAmax
  have heq := gcmVarIvCipher_encrypt_equiv_sp80038d CIPH Standards.Rfc5116.lengthsGCM K m ad
    (Standards.bitsOfBytesMsb N) hsupp
  have h1 := heq.1
  have h2 := congrArg Vector.toList heq.2
  rw [toList_bitStringToStdBlock] at h2
  have hm : List.ofFn m = Standards.bitsOfBytesMsb P := ofFn_stdBytes16ToBitString P hP
  simp only [Standards.Rfc5116.encryptGCM, Standards.bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast, Vector.toList_append]
  change List.ofFn out.1 ++ List.ofFn out.2 = _
  rw [h1, h2]
  exact gcmAE_toList_congr (CIPH K) Standards.Rfc5116.lengthsGCM 128
    (Standards.bitsOfBytesMsb N) hm had_flat _ _

/-- **RFC 5116 Section 5.1 (`AEAD_AES_128_GCM`) 1-block decryption equivalence:**
on 12-byte nonces, 32-byte ciphertexts (`16B body || 16B tag`), and 16-byte-aligned AAD,
`gcmVarIvCipher.decrypt` agrees with `Standards.Rfc5116.AEAD_AES_128_GCM.decrypt`. -/
theorem gcmVarIvCipher_decrypt_equiv_rfc5116_aes128
    (K : Vector Standards.Byte 16) (N A C : Standards.Bytes)
    (hN : N.length = 12) (hC : C.length = 32) (hA16 : 16 ∣ A.length) (hAmax : A.length ≤ 2 ^ 61 - 1) :
    let CIPH : Vector Standards.Byte 16 → Standards.Sp80038d.Block → Standards.Sp80038d.Block :=
      fun key => Standards.onBits (Standards.Fips197.AES_128 · key)
    let c₀ : BitString 128 := stdBytes16ToBitString (C.take 16) (by simp [hC])
    let tagBlk : BitString 128 := stdBytes16ToBitString (C.drop 16) (by simp [hC])
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    ((gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).decrypt K (c₀, tagBlk) ad
        (Standards.bitsOfBytesMsb N)).map List.ofFn =
      (Standards.Rfc5116.AEAD_AES_128_GCM.decrypt K N A C
        (by simp only [hN, hC]; omega)).map Standards.bitsOfBytesMsb := by
  intro CIPH c₀ tagBlk ad
  have had_dvd : 128 ∣ (Standards.bitsOfBytesMsb A).length := by
    obtain ⟨q, hq⟩ := hA16
    rw [Standards.length_bitsOfBytesMsb, hq]
    exact ⟨q, by omega⟩
  have had_flat : ad.flatMap List.ofFn = Standards.bitsOfBytesMsb A :=
    BitString.flatMap_ofFn_toBlocks had_dvd
  have hsupp := lengthsGCM_of_12_16_blocks N A hN hA16 hAmax
  have hdec := gcmVarIvCipher_decrypt_equiv_sp80038d CIPH Standards.Rfc5116.lengthsGCM K c₀ tagBlk
    ad (Standards.bitsOfBytesMsb N) hsupp
  rw [hdec]
  have hc0 : List.ofFn c₀ =
      Standards.bitsOfBytesMsb (Standards.first (C.length - 16) C (by omega)).toList := by
    rw [ofFn_stdBytes16ToBitString (C.take 16) (by simp [hC]), Standards.toList_first, hC]
  have ht0 : List.ofFn tagBlk = Standards.bitsOfBytesMsb (C.drop 16) :=
    ofFn_stdBytes16ToBitString (C.drop 16) (by simp [hC])
  have hdrop : C.drop (C.length - 16) = C.drop 16 := by simp only [hC]
  rw [gcmAD_map_congr (CIPH K) Standards.Rfc5116.lengthsGCM 128 (Standards.bitsOfBytesMsb N)
    hc0 had_flat ht0]
  change _ = (Standards.Rfc5116.decryptGCM (Standards.Fips197.AES_128 · K) N A C).map
    Standards.bitsOfBytesMsb
  unfold Standards.Rfc5116.decryptGCM
  rw [dite_eq_right (by omega : ¬ C.length < 16)]
  simp only [hdrop, CIPH]
  cases Standards.Sp80038d.GCM_AD
      (Standards.onBits (Standards.Fips197.AES_128 · K)) Standards.Rfc5116.lengthsGCM 128
      (Standards.bitsOfBytesMsb N)
      (Standards.bitsOfBytesMsb (Standards.first (C.length - 16) C (by omega)).toList)
      (Standards.bitsOfBytesMsb A) (Standards.bitsOfBytesMsb (C.drop 16)) with
  | none => rfl
  | some v =>
    simp only [Option.map_some, bind, Option.bind_some, pure,
      Standards.bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]

/-- **RFC 5116 Section 5.2 (`AEAD_AES_256_GCM`) 1-block decryption equivalence:**
on 12-byte nonces, 32-byte ciphertexts (`16B body || 16B tag`), and 16-byte-aligned AAD,
`gcmVarIvCipher.decrypt` agrees with `Standards.Rfc5116.AEAD_AES_256_GCM.decrypt`. -/
theorem gcmVarIvCipher_decrypt_equiv_rfc5116_aes256
    (K : Vector Standards.Byte 32) (N A C : Standards.Bytes)
    (hN : N.length = 12) (hC : C.length = 32) (hA16 : 16 ∣ A.length) (hAmax : A.length ≤ 2 ^ 61 - 1) :
    let CIPH : Vector Standards.Byte 32 → Standards.Sp80038d.Block → Standards.Sp80038d.Block :=
      fun key => Standards.onBits (Standards.Fips197.AES_256 · key)
    let c₀ : BitString 128 := stdBytes16ToBitString (C.take 16) (by simp [hC])
    let tagBlk : BitString 128 := stdBytes16ToBitString (C.drop 16) (by simp [hC])
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    ((gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).decrypt K (c₀, tagBlk) ad
        (Standards.bitsOfBytesMsb N)).map List.ofFn =
      (Standards.Rfc5116.AEAD_AES_256_GCM.decrypt K N A C
        (by simp only [hN, hC]; omega)).map Standards.bitsOfBytesMsb := by
  intro CIPH c₀ tagBlk ad
  have had_dvd : 128 ∣ (Standards.bitsOfBytesMsb A).length := by
    obtain ⟨q, hq⟩ := hA16
    rw [Standards.length_bitsOfBytesMsb, hq]
    exact ⟨q, by omega⟩
  have had_flat : ad.flatMap List.ofFn = Standards.bitsOfBytesMsb A :=
    BitString.flatMap_ofFn_toBlocks had_dvd
  have hsupp := lengthsGCM_of_12_16_blocks N A hN hA16 hAmax
  have hdec := gcmVarIvCipher_decrypt_equiv_sp80038d CIPH Standards.Rfc5116.lengthsGCM K c₀ tagBlk
    ad (Standards.bitsOfBytesMsb N) hsupp
  rw [hdec]
  have hc0 : List.ofFn c₀ =
      Standards.bitsOfBytesMsb (Standards.first (C.length - 16) C (by omega)).toList := by
    rw [ofFn_stdBytes16ToBitString (C.take 16) (by simp [hC]), Standards.toList_first, hC]
  have ht0 : List.ofFn tagBlk = Standards.bitsOfBytesMsb (C.drop 16) :=
    ofFn_stdBytes16ToBitString (C.drop 16) (by simp [hC])
  have hdrop : C.drop (C.length - 16) = C.drop 16 := by simp only [hC]
  rw [gcmAD_map_congr (CIPH K) Standards.Rfc5116.lengthsGCM 128 (Standards.bitsOfBytesMsb N)
    hc0 had_flat ht0]
  change _ = (Standards.Rfc5116.decryptGCM (Standards.Fips197.AES_256 · K) N A C).map
    Standards.bitsOfBytesMsb
  unfold Standards.Rfc5116.decryptGCM
  rw [dite_eq_right (by omega : ¬ C.length < 16)]
  simp only [hdrop, CIPH]
  cases Standards.Sp80038d.GCM_AD
      (Standards.onBits (Standards.Fips197.AES_256 · K)) Standards.Rfc5116.lengthsGCM 128
      (Standards.bitsOfBytesMsb N)
      (Standards.bitsOfBytesMsb (Standards.first (C.length - 16) C (by omega)).toList)
      (Standards.bitsOfBytesMsb A) (Standards.bitsOfBytesMsb (C.drop 16)) with
  | none => rfl
  | some v =>
    simp only [Option.map_some, bind, Option.bind_some, pure,
      Standards.bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]

/-- Embed any `Standards.Rfc5116.AEAD` into `Cslib.Crypto.NonceCipher` on its RFC 5116
length-admissible input subtypes (RFC 5116 Sections 2 and 4). -/
def nonceCipherOfRfc5116 (X : Standards.Rfc5116.AEAD) :
    NonceCipher
      (Vector Standards.Byte X.K_LEN)
      {P : Standards.Bytes // P.length ≤ X.P_MAX}
      {A : Standards.Bytes // A.length ≤ X.A_MAX}
      {C : Standards.Bytes // C.length ≤ X.C_MAX}
      {N : Standards.Bytes // X.N_MIN ≤ N.length ∧ N.length ≤ X.N_MAX} where
  encrypt K P A N :=
    ⟨(X.encrypt K N.1 P.1 A.1 ⟨N.2.1, N.2.2, P.2, A.2⟩).toList, by
      simpa using X.le_C_MAX P.1.length P.2⟩
  decrypt K C A N :=
    match X.decrypt K N.1 A.1 C.1 ⟨N.2.1, N.2.2, A.2, C.2⟩ with
    | none => none
    | some P => if hP : P.length ≤ X.P_MAX then some ⟨P, hP⟩ else none

/-- **RFC 5116 Section 2.2 correctness bridge:**
`nonceCipherOfRfc5116 X` satisfies `NonceCipher.Correct` iff `X` satisfies
`Standards.Rfc5116.AEAD.Correct`. -/
theorem nonceCipherOfRfc5116_correct_iff (X : Standards.Rfc5116.AEAD) :
    (nonceCipherOfRfc5116 X).Correct ↔ X.Correct := by
  constructor
  · intro hcorr
    refine ⟨fun K N P A h h' => ?_⟩
    have hsub := hcorr K ⟨P, h.2.2.1⟩ ⟨A, h.2.2.2⟩ ⟨N, h.1, h.2.1⟩
    simp only [nonceCipherOfRfc5116] at hsub
    cases hdec : X.decrypt K N A (X.encrypt K N P A h).toList ⟨h.1, h.2.1, h.2.2.2, by
        simpa using X.le_C_MAX P.length h.2.2.1⟩ with
    | none => simp [hdec] at hsub
    | some P' =>
      rw [hdec] at hsub
      dsimp only at hsub
      split_ifs at hsub with hP'
      · cases hsub
        rfl
  · intro hcorr K P A N
    have hdec := hcorr.decrypt_encrypt K N.1 P.1 A.1 ⟨N.2.1, N.2.2, P.2, A.2⟩
      ⟨N.2.1, N.2.2, A.2, by simpa using X.le_C_MAX P.1.length P.2⟩
    simp [nonceCipherOfRfc5116, hdec, P.2]

/-- **RFC 5116 exactness -> `NonceCipher.Tidy` bridge:**
every exact RFC 5116 AEAD (`Standards.Rfc5116.AEAD.Exact`, including all four RFC 5116 registry
algorithms and all three RFC 5297 registry algorithms) embeds as a tidy `NonceCipher`. -/
theorem nonceCipherOfRfc5116_tidy_of_exact (X : Standards.Rfc5116.AEAD) (hex : X.Exact) :
    (nonceCipherOfRfc5116 X).Tidy := by
  intro K C A N P hdec
  simp only [nonceCipherOfRfc5116] at hdec ⊢
  cases h : X.decrypt K N.1 A.1 C.1 ⟨N.2.1, N.2.2, A.2, C.2⟩ with
  | none => simp [h] at hdec
  | some P' =>
    rw [h] at hdec
    dsimp only at hdec
    split_ifs at hdec with hP'
    · cases hdec
      obtain ⟨_, hC⟩ := hex K N.1 A.1 C.1 P' _ h
      exact Subtype.ext hC.symm

/-- For every correct and exact RFC 5116 AEAD, `nonceCipherOfRfc5116 X` rejects a ciphertext iff
it is not `Standards.Rfc5116.AEAD.Authentic`. -/
theorem nonceCipherOfRfc5116_decrypt_eq_none_iff_not_authentic
    (X : Standards.Rfc5116.AEAD) [X.Correct] (hex : X.Exact)
    (K : Vector Standards.Byte X.K_LEN)
    (C : {C : Standards.Bytes // C.length ≤ X.C_MAX})
    (A : {A : Standards.Bytes // A.length ≤ X.A_MAX})
    (N : {N : Standards.Bytes // X.N_MIN ≤ N.length ∧ N.length ≤ X.N_MAX}) :
    (nonceCipherOfRfc5116 X).decrypt K C A N = none ↔ ¬ X.Authentic K N.1 A.1 C.1 := by
  have hiff := X.eq_none_iff K N.1 A.1 hex C.1
  have htry : X.tryDecrypt K N.1 A.1 C.1 = X.decrypt K N.1 A.1 C.1 ⟨N.2.1, N.2.2, A.2, C.2⟩ := by
    simp [Standards.Rfc5116.AEAD.tryDecrypt, N.2.1, N.2.2, A.2, C.2]
  rw [← hiff, htry]
  simp only [nonceCipherOfRfc5116]
  cases h : X.decrypt K N.1 A.1 C.1 ⟨N.2.1, N.2.2, A.2, C.2⟩ with
  | none => simp
  | some P' =>
    obtain ⟨h', _⟩ := hex K N.1 A.1 C.1 P' _ h
    simp [h'.2.2.1]

end Rfc5116Sp80038d

/-! ## Part 3: RFC 4648 (Base64 Table 1) `AgeStanza.isBase64Char` vs `Standards.Rfc4648.base64` -/

section Rfc4648

/-- **RFC 4648 Section 4 Table 1 alphabet equivalence (byte-level):**
for every byte `b : Cslib.Crypto.Byte` (`Fin 256`), `AgeStanza.isBase64Char b = true` iff
`Char.ofNat b.val` belongs to `Standards.Rfc4648.base64.alphabet`. -/
theorem isBase64Char_iff_mem_base64_alphabet (b : Cslib.Crypto.Byte) :
    AgeStanza.isBase64Char b = true ↔
      Char.ofNat b.val ∈ Standards.Rfc4648.base64.alphabet.toList := by
  revert b
  decide +kernel

/-- **RFC 4648 Section 4 Table 1 lookup equivalence:**
`AgeStanza.isBase64Char b` agrees identically as a `Bool` with
`(Standards.Rfc4648.base64.alphabet.finIdxOf? (Char.ofNat b.val)).isSome`. -/
theorem isBase64Char_eq_isSome_finIdxOf (b : Cslib.Crypto.Byte) :
    AgeStanza.isBase64Char b =
      (Standards.Rfc4648.base64.alphabet.finIdxOf? (Char.ofNat b.val)).isSome := by
  revert b
  decide +kernel

/-- **RFC 4648 Section 4 Table 1 alphabet equivalence (character-level):**
a Unicode character `c : Char` belongs to `Standards.Rfc4648.base64.alphabet` iff it is an ASCII
byte (`c.toNat < 256`) satisfying `AgeStanza.isBase64Char`. -/
theorem mem_base64_alphabet_iff_isBase64Char (c : Char) :
    c ∈ Standards.Rfc4648.base64.alphabet.toList ↔
      ∃ h : c.toNat < 256, AgeStanza.isBase64Char ⟨c.toNat, h⟩ = true := by
  constructor
  · intro hc
    have hall : Standards.Rfc4648.base64.alphabet.toList.all
        (fun ch => decide (ch.toNat < 256)) = true := by decide +kernel
    have hc256 : c.toNat < 256 := decide_eq_true_eq.mp (List.all_eq_true.mp hall c hc)
    refine ⟨hc256, (isBase64Char_iff_mem_base64_alphabet ⟨c.toNat, hc256⟩).mpr ?_⟩
    simpa only [Char.ofNat_toNat] using hc
  · rintro ⟨hc256, hok⟩
    have hm := (isBase64Char_iff_mem_base64_alphabet ⟨c.toNat, hc256⟩).mp hok
    simpa only [Char.ofNat_toNat] using hm

/-- **Pad character exclusion (RFC 4648 Section 4 Table 1 and Section 3.2):**
`'='` (`0x3D`) is excluded from both `AgeStanza.isBase64Char` (since `c2sp.org/age` uses unpadded
base64) and `Standards.Rfc4648.base64.alphabet` (the 64-character value table). -/
theorem isBase64Char_pad_false :
    AgeStanza.isBase64Char (0x3D : Cslib.Crypto.Byte) = false ∧
      '=' ∉ Standards.Rfc4648.base64.alphabet.toList := by
  decide +kernel

/-- Every non-padding character emitted by `Standards.Rfc4648.base64.encode X` is an ASCII byte
accepted by `AgeStanza.isBase64Char`. -/
theorem base64_encode_nonpad_isBase64Char (X : Standards.Bytes) {c : Char}
    (hc : c ∈ (Standards.Rfc4648.base64.encode X).toList) (hne : c ≠ '=') :
    ∃ h : c.toNat < 256, AgeStanza.isBase64Char ⟨c.toNat, h⟩ = true := by
  apply (mem_base64_alphabet_iff_isBase64Char c).mp
  simp only [Standards.Rfc4648.Encoding.encode, String.toList_ofList, List.mem_append,
    Standards.Rfc4648.Encoding.padding, List.mem_replicate, List.mem_map] at hc
  rcases hc with ⟨i, _, rfl⟩ | ⟨_, rfl⟩
  · exact Vector.mem_toList_iff.mpr (Vector.getElem_mem _)
  · exact absurd rfl hne

private theorem mem_base64_alphabet_of_finIdxOf?_eq_some
    {c : Char} {i : Fin (2 ^ Standards.Rfc4648.base64.w)}
    (h : Standards.Rfc4648.base64.alphabet.finIdxOf? c = some i) :
    c ∈ Standards.Rfc4648.base64.alphabet.toList := by
  obtain ⟨a, ha, _⟩ := Option.map_eq_some_iff.mp (by simpa only [Vector.finIdxOf?] using h)
  have h2 := (Array.finIdxOf?_eq_some_iff.mp ha).1
  rw [← h2]
  exact Vector.mem_toList_iff.mpr
    (Vector.getElem_mem (by simpa only [Vector.size_toArray] using a.isLt))

/-- Every non-padding character of a string accepted by `Standards.Rfc4648.base64.decode` is an
ASCII byte accepted by `AgeStanza.isBase64Char`. -/
theorem base64_decode_body_isBase64Char (canonical : Bool) (s : String) (X : Standards.Bytes)
    (hdec : Standards.Rfc4648.base64.decode canonical s = some X)
    {c : Char} (hc : c ∈ s.toList.takeWhile (· ≠ '=')) :
    ∃ h : c.toNat < 256, AgeStanza.isBase64Char ⟨c.toNat, h⟩ = true := by
  apply (mem_base64_alphabet_iff_isBase64Char c).mp
  simp only [Standards.Rfc4648.Encoding.decode, bind, Option.bind_eq_some_iff] at hdec
  rcases hdec with ⟨groups, hmap, _⟩
  have hmem : ∀ (l : List Char) (gs : List (Fin (2 ^ Standards.Rfc4648.base64.w))),
      l.mapM Standards.Rfc4648.base64.alphabet.finIdxOf? = some gs →
      ∀ ch ∈ l, ∃ idx, Standards.Rfc4648.base64.alphabet.finIdxOf? ch = some idx := by
    intro l
    induction l with
    | nil => intro _ _ ch hch; cases hch
    | cons a l ih =>
      intro gs hml ch hch
      rw [List.mapM_cons] at hml
      cases ha : Standards.Rfc4648.base64.alphabet.finIdxOf? a with
      | none => simp [ha] at hml
      | some g =>
        rw [ha] at hml
        cases htail_map : l.mapM Standards.Rfc4648.base64.alphabet.finIdxOf? with
        | none => simp [htail_map] at hml
        | some gs' =>
          rcases List.mem_cons.mp hch with rfl | htail
          · exact ⟨g, ha⟩
          · exact ih gs' htail_map ch htail
  obtain ⟨idx, hidx⟩ := hmem _ groups hmap c hc
  exact mem_base64_alphabet_of_finIdxOf?_eq_some hidx

/-- Every body byte in a valid `AgeStanza` (`s.valid = true`) maps to a character in
`Standards.Rfc4648.base64.alphabet` (RFC 4648 Section 4 Table 1). -/
theorem ageStanza_valid_body_mem_base64_alphabet (s : AgeStanza) (hs : s.valid = true) :
    (∀ l ∈ s.fullLines, ∀ b ∈ l, Char.ofNat b.val ∈ Standards.Rfc4648.base64.alphabet.toList) ∧
    (∀ b ∈ s.finalLine, Char.ofNat b.val ∈ Standards.Rfc4648.base64.alphabet.toList) := by
  obtain ⟨_, _, hfull, _, hfin⟩ := (AgeStanza.valid_eq_true s).mp hs
  exact ⟨fun l hl b hb => (isBase64Char_iff_mem_base64_alphabet b).mp ((hfull l hl).2 b hb),
    fun b hb => (isBase64Char_iff_mem_base64_alphabet b).mp (hfin b hb)⟩

/-- **RFC 4648 Section 3.5 canonical trailing-bit boundary witness:**
the unpadded 2-character base64 body `"AB"` (`[0x41, 0x42]`, 6-bit values `0` and `1`, trailing pad
bits `0001 ≠ 0000`) is accepted by `AgeStanza.valid` (which checks the ABNF character class only)
and by non-canonical `Standards.Rfc4648.base64.decode false "AB=="`, but rejected by canonical
`Standards.Rfc4648.base64.decode true "AB=="`. -/
theorem rfc4648_noncanonical_trailing_bits_boundary :
    let st : AgeStanza := ⟨[[0x58]], [], [0x41, 0x42]⟩
    st.valid = true ∧
    Standards.Rfc4648.base64.decode false "AB==" = some [0x00#8] ∧
    Standards.Rfc4648.base64.decode true "AB==" = none := by
  decide +kernel

end Rfc4648

/-! ## Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for RFC 5297 key-splitting bijection and `sivCipher` equivalence on
`AEAD_AES_SIV_CMAC_256`. -/
example :
    let k₁ : FixedBytes 16 := fun _ => 0
    let k₂ : FixedBytes 16 := fun _ => 0
    let K : Vector Standards.Byte 32 :=
      ((fixedBytesToStdVec k₁) ++ (fixedBytesToStdVec k₂)).cast (by decide)
    let out := (rfc5297ByteSIVCipher 4 10).encrypt (k₁, k₂) [] [] [0]
    (fixedBytesToStdVec out.1).toList ++ cslibBytesToStd out.2 =
      ((Standards.Rfc5297.AEAD_AES_SIV_CMAC_256 16 16).encrypt K
        (cslibBytesToStd [0]) (cslibBytesToStd []) (cslibBytesToStd []) (by decide)).toList :=
  rfc5297ByteSIVCipher_equiv_AEAD_AES_SIV_CMAC_256 16 16 (fun _ => 0) (fun _ => 0) [] [] [0]
    (by decide)

/-- Non-vacuity witness for NIST SP 800-38D `gcmJ0` (both 96-bit and non-96-bit IVs). -/
example :
    let iv96 : List Bool := List.replicate 96 false
    let iv128 : List Bool := List.replicate 128 true
    bitStringToStdBlock (gcmJ0 (0 : BitString 128) iv96) =
      Standards.Sp80038d.J₀ (bitStringToStdBlock 0) iv96
        (by simp only [iv96, List.length_replicate]; omega) ∧
    bitStringToStdBlock (gcmJ0 (0 : BitString 128) iv128) =
      Standards.Sp80038d.J₀ (bitStringToStdBlock 0) iv128
        (by simp only [iv128, List.length_replicate]; omega) :=
  ⟨gcmJ0_equiv_sp80038d 0 (List.replicate 96 false) (by simp only [List.length_replicate]; omega),
   gcmJ0_equiv_sp80038d 0 (List.replicate 128 true) (by simp only [List.length_replicate]; omega)⟩

/-- Non-vacuity witness for RFC 5116 `AEAD_AES_128_GCM` 1-block `gcmVarIvCipher` equivalence. -/
example :
    let K : Vector Standards.Byte 16 := Vector.replicate 16 0#8
    let N : Standards.Bytes := List.replicate 12 0#8
    let P : Standards.Bytes := List.replicate 16 0#8
    let A : Standards.Bytes := []
    let CIPH : Vector Standards.Byte 16 → Standards.Sp80038d.Block → Standards.Sp80038d.Block :=
      fun key => Standards.onBits (Standards.Fips197.AES_128 · key)
    let m : BitString 128 := stdBytes16ToBitString P (by simp [P])
    let ad : List (BitString 128) := BitString.toBlocks 128 (Standards.bitsOfBytesMsb A)
    let out := (gcmVarIvCipher (gcmVarIvParamsOfBlockCipher CIPH)).encrypt K m ad
      (Standards.bitsOfBytesMsb N)
    List.ofFn out.1 ++ List.ofFn out.2 =
      Standards.bitsOfBytesMsb
        ((Standards.Rfc5116.AEAD_AES_128_GCM.encrypt K N P A
          (by simp only [N, P, A, List.length_replicate, List.length_nil]; omega)).toList) :=
  gcmVarIvCipher_encrypt_equiv_rfc5116_aes128 (Vector.replicate 16 0#8)
    (List.replicate 12 0#8) (List.replicate 16 0#8) []
    (by simp) (by simp) (by simp) (by simp)

/-- Non-vacuity witness for `nonceCipherOfRfc5116` correctness and tidiness across all four
RFC 5116 registry algorithms. -/
example :
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_128_GCM).Correct ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_128_GCM).Tidy ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_256_GCM).Correct ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_256_GCM).Tidy ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_128_CCM).Correct ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_128_CCM).Tidy ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_256_CCM).Correct ∧
    (nonceCipherOfRfc5116 Standards.Rfc5116.AEAD_AES_256_CCM).Tidy := by
  have h1 := Standards.Rfc5116.registry_correct (id := 1)
    (X := Standards.Rfc5116.AEAD_AES_128_GCM) rfl
  have h2 := Standards.Rfc5116.registry_correct (id := 2)
    (X := Standards.Rfc5116.AEAD_AES_256_GCM) rfl
  have h3 := Standards.Rfc5116.registry_correct (id := 3)
    (X := Standards.Rfc5116.AEAD_AES_128_CCM) rfl
  have h4 := Standards.Rfc5116.registry_correct (id := 4)
    (X := Standards.Rfc5116.AEAD_AES_256_CCM) rfl
  exact ⟨(nonceCipherOfRfc5116_correct_iff _).mpr h1.1,
    nonceCipherOfRfc5116_tidy_of_exact _ h1.2,
    (nonceCipherOfRfc5116_correct_iff _).mpr h2.1,
    nonceCipherOfRfc5116_tidy_of_exact _ h2.2,
    (nonceCipherOfRfc5116_correct_iff _).mpr h3.1,
    nonceCipherOfRfc5116_tidy_of_exact _ h3.2,
    (nonceCipherOfRfc5116_correct_iff _).mpr h4.1,
    nonceCipherOfRfc5116_tidy_of_exact _ h4.2⟩

/-- Non-vacuity witness for RFC 4648 Table 1 alphabet equivalence (`'A'`, `'/'`, `'='`, and
`"abc"` -> `"YWJj"`). -/
example :
    AgeStanza.isBase64Char (0x41 : Cslib.Crypto.Byte) = true ∧
    AgeStanza.isBase64Char (0x2F : Cslib.Crypto.Byte) = true ∧
    AgeStanza.isBase64Char (0x3D : Cslib.Crypto.Byte) = false ∧
    Standards.Rfc4648.base64.encode [0x61#8, 0x62#8, 0x63#8] = "YWJj" ∧
    Standards.Rfc4648.base64.decode true "YWJj" = some [0x61#8, 0x62#8, 0x63#8] := by
  decide +kernel

end NonVacuity

end SpecEquiv.Rfc5297Rfc5116Rfc4648
