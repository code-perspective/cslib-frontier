/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Basic
import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SplitHop
import CslibFrontier.Crypto.Primitives.Hash.MGF1
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Computational.RSATrapdoor
import CslibFrontier.Crypto.Computational.RSACRT
import SpecEquiv.Fips180SHA2
import Standards.Basic.Lemmas
import Standards.Sp80090a
import Standards.Rfc8017

/-!
# Specification Equivalence: NIST SP 800-90A (CTR_DRBG) and RFC 8017 (PKCS #1 v2.2)

Formal machine-checked equivalence proofs comparing `CslibFrontier`'s cryptographic specifications
against the normative reference Lean specifications `Standards.Sp80090a` and `Standards.Rfc8017`
from `anthropics/crypto-notes` (`notes/000014-standards`, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, dual-licensed
`MIT OR CC0-1.0`).

## Scope Covered

### Part 1: RFC 8017 (PKCS #1 v2.2)
* **Sections 4.1–4.2 (`I2OSP`, `OS2IP`):** Unconditional equivalence between
  `Cslib.Crypto.i2osp` / `Cslib.Crypto.os2ip` (`BigEndian.lean`) and
  `Standards.Rfc8017.I2OSP` / `Standards.Rfc8017.OS2IP`, plus agreement with
  `Cslib.Crypto.natToFixedBytesBE` on `x < 256 ^ xLen`.
* **Appendix B.2.1 (`MGF1`):** Both generic equivalence parameterized over any hash agreement
  witness (`HashAgrees`) and concrete end-to-end equivalence for `Cslib.Crypto.MGF1.mgf1SHA256`
  and `Cslib.Crypto.MGF1.mgf1SHA512` against `Standards.Rfc8017.MGF1` instantiated with
  `Standards.Fips180.SHA256.bytes` and `Standards.Fips180.SHA512.bytes` (via
  `SpecEquiv.Fips180SHA2`), plus explicit boundary witnesses for `maskLen > 2^32 * hLen` and
  overlong seeds.
* **Sections 5.1–5.2 (`RSAEP`, `RSADP`, `RSASP1`, `RSAVP1`, and 2-prime CRT):** Equivalence
  between `Cslib.Crypto.rsaEval` / `RSAPublicKey.eval` / `rsaInvert` (`RSATrapdoor.lean`) and
  `Cslib.Crypto.RSACRTKey.invert` / `RSADesc.crtKey` (`RSACRT.lean`) against
  `Standards.Rfc8017.RSAEP`, `RSADP` (first and 2-prime second/CRT forms), `RSASP1`, and
  `RSAVP1`, plus valid `KeyPair` construction from odd-prime `RSADesc`.

### Part 2: NIST SP 800-90A Rev. 1 (CTR_DRBG)
* **Sections 10.2.1.1, 10.2.1.2, 10.2.1.3.1, 10.2.1.5.1–10.2.1.5.2:** Instantiating the
  ideal-cipher CTR_DRBG model `Cslib.CtrDrbg.{State, Counter, step, run}` (`CtrDrbg/Basic.lean`,
  `SplitHop.lean`) with any 128-bit-block, 256-bit-key block cipher `enc` (and specifically
  `Standards.Sp80090a.AES_256`) and any counter width `4 ≤ ctr_len ≤ 128` (specifically
  `ctr_len = 128`):
  * Exact equivalence of `CTR_DRBG_Update` (zero provided data and explicit general formula).
  * Exact equivalence of single-request `Cslib.CtrDrbg.step` with both
    `Standards.Sp80090a.CTR_DRBG_Generate_algorithm` and `CTR_DRBG_Generate_algorithm_df` for
    one-block (`128`-bit) requests with empty `additional_input` within `reseed_interval`.
  * Exact multi-request equivalence of `Cslib.CtrDrbg.run` over `T` requests within seedlife.
  * Bijectivity of no-DF, no-personalization `CTR_DRBG_Instantiate_algorithm` on 384-bit seeds
    (justifying the uniform initial state in `Cslib.CtrDrbg.nextOutput`) and boundary witness
    for `reseed_counter > reseed_interval`.
-/

namespace SpecEquiv.Sp80090aCtrDrbgRfc8017Mgf1

open SpecEquiv.Fips180SHA2

/-! ## Section 1: Common arithmetic and representation helpers -/

/-- `Nat.ceilDiv` (`⌈/⌉`) agrees with `Standards.ceilDiv` for every positive divisor. -/
theorem ceilDiv_eq_standards_ceilDiv (m n : ℕ) [NeZero n] :
    m ⌈/⌉ n = Standards.ceilDiv m n := by
  have hn : 0 < n := Nat.pos_of_neZero n
  rw [Nat.ceilDiv_eq_add_pred_div, Standards.ceilDiv]
  congr 1
  omega

private theorem natOfBytesLE_append (xs ys : Standards.Bytes) :
    Standards.natOfBytesLE (xs ++ ys) =
      Standards.natOfBytesLE xs + 256 ^ xs.length * Standards.natOfBytesLE ys := by
  induction xs with
  | nil => simp [Standards.natOfBytesLE]
  | cons b xs ih =>
    simp only [Standards.natOfBytesLE, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_add, Nat.mul_comm _ 256, Nat.mul_assoc]
    omega

private theorem natOfBytesBE_nil : Standards.natOfBytesBE [] = 0 := rfl

private theorem natOfBytesBE_cons (b : Standards.Byte) (bs : Standards.Bytes) :
    Standards.natOfBytesBE (b :: bs) = b.toNat * 256 ^ bs.length + Standards.natOfBytesBE bs := by
  unfold Standards.natOfBytesBE
  rw [List.reverse_cons, natOfBytesLE_append]
  simp [Standards.natOfBytesLE, Nat.mul_comm, Nat.add_comm]

private theorem natOfBytesBE_bytesBE {n : ℕ} (x : BitVec (8 * n)) :
    Standards.natOfBytesBE (Standards.bytesBE x).toList = x.toNat := by
  rw [← Standards.natOfBitsMsb_bitsOfBytesMsb, Standards.bitsOfBytesMsb_bytesBE]
  unfold Standards.natOfBitsMsb Standards.bitsMsb
  rw [Vector.toList_reverse, List.reverse_reverse, Standards.natOfBitsLsb_bitsLsb]

private theorem getElem_toStdFixedBytes {n : ℕ} (bs : Cslib.Crypto.FixedBytes n) (i : ℕ)
    (hi : i < n) : (toStdFixedBytes bs)[i] = toStdByte (bs ⟨i, hi⟩) := by
  simp [toStdFixedBytes]

private theorem getElem_toStdBytes (bs : List Cslib.Crypto.Byte) (i : ℕ)
    (hi : i < bs.length) :
    (toStdBytes bs)[i]'(by simpa using hi) = toStdByte bs[i] := by
  simp [toStdBytes]

private theorem toStdBytes_flatMap {α : Type} (l : List α)
    (f : α → List Cslib.Crypto.Byte) :
    toStdBytes (l.flatMap f) = l.flatMap (fun a => toStdBytes (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [toStdBytes_append, ih]

/-! ## Section 2: RFC 8017 Sections 4.1–4.2 (`I2OSP` and `OS2IP`) -/

/-- Unconditional equivalence of `Cslib.Crypto.os2ip` and `Standards.Rfc8017.OS2IP`
(RFC 8017 Section 4.2). -/
theorem os2ip_equiv (bs : List Cslib.Crypto.Byte) :
    Standards.Rfc8017.OS2IP (toStdBytes bs) = Cslib.Crypto.os2ip bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Standards.Rfc8017.OS2IP] at ih ⊢
    rw [toStdBytes_cons, natOfBytesBE_cons, length_toStdBytes, toNat_toStdByte, ih,
      Cslib.Crypto.os2ip_cons]

/-- Reverse-direction equivalence of `Cslib.Crypto.os2ip` and `Standards.Rfc8017.OS2IP`
over `Standards.Bytes`. -/
theorem os2ip_ofStdBytes_equiv (X : Standards.Bytes) :
    Cslib.Crypto.os2ip (ofStdBytes X) = Standards.Rfc8017.OS2IP X := by
  simpa using (os2ip_equiv (ofStdBytes X)).symm

/-- On the valid range `x < 256 ^ xLen`, `Standards.Rfc8017.I2OSP` equals
`Cslib.Crypto.natToFixedBytesBE` (RFC 8017 Section 4.1). -/
theorem i2osp_eq_some_natToFixedBytesBE {x xLen : ℕ} (hx : x < 256 ^ xLen) :
    Standards.Rfc8017.I2OSP x xLen =
      some (toStdFixedBytes (Cslib.Crypto.natToFixedBytesBE xLen x)) := by
  have hge : ¬ x ≥ 256 ^ xLen := Nat.not_le.mpr hx
  unfold Standards.Rfc8017.I2OSP
  rw [dite_eq_right (fun h => absurd h hge)]
  congr 1
  apply Vector.toList_inj.mp
  set v : Vector Standards.Byte xLen :=
    Standards.bytesBE (BitVec.ofNatLT x (by rw [Nat.pow_mul]; exact hx))
  have hv_len : (ofStdBytes v.toList).length = xLen := by simp
  have hv_os : Cslib.Crypto.os2ip (ofStdBytes v.toList) = x := by
    rw [os2ip_ofStdBytes_equiv, Standards.Rfc8017.OS2IP, natOfBytesBE_bytesBE]
    rfl
  have hnat_len : (Cslib.Crypto.natToFixedBytesBE xLen x).toList.length = xLen :=
    Cslib.Crypto.FixedBytes.length_toList _
  have hnat_os : Cslib.Crypto.os2ip (Cslib.Crypto.natToFixedBytesBE xLen x).toList = x := by
    rw [Cslib.Crypto.os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hx]
  have heq : ofStdBytes v.toList = (Cslib.Crypto.natToFixedBytesBE xLen x).toList :=
    Cslib.Crypto.os2ip_injective_of_length_eq (hv_len.trans hnat_len.symm)
      (hv_os.trans hnat_os.symm)
  rw [toList_toStdFixedBytes, ← heq, toStdBytes_ofStdBytes]

/-- Unconditional equivalence of `Cslib.Crypto.i2osp` and `Standards.Rfc8017.I2OSP`
across all `(x, xLen : ℕ)`, covering both valid encodings and out-of-range failures
(RFC 8017 Section 4.1). -/
theorem i2osp_equiv (x xLen : ℕ) :
    (Cslib.Crypto.i2osp xLen x).map toStdBytes =
      (Standards.Rfc8017.I2OSP x xLen).map Vector.toList := by
  by_cases hx : x < 256 ^ xLen
  · rw [Cslib.Crypto.i2osp_eq_natToFixedBytesBE hx, i2osp_eq_some_natToFixedBytesBE hx]
    simp
  · have hge : 256 ^ xLen ≤ x := Nat.le_of_not_lt hx
    rw [Cslib.Crypto.i2osp_eq_none_iff.mpr hge]
    unfold Standards.Rfc8017.I2OSP
    simp [hge]

/-- Reverse-direction equivalence of `Cslib.Crypto.i2osp` and `Standards.Rfc8017.I2OSP`
mapping `Standards` vectors back to `List Cslib.Crypto.Byte`. -/
theorem i2osp_ofStdBytes_equiv (x xLen : ℕ) :
    Cslib.Crypto.i2osp xLen x =
      (Standards.Rfc8017.I2OSP x xLen).map (fun v => ofStdBytes v.toList) := by
  have h := congrArg (Option.map ofStdBytes) (i2osp_equiv x xLen)
  simpa [Option.map_map, Function.comp_def] using h

/-- Specialization of `i2osp_eq_some_natToFixedBytesBE` to 4-byte MGF1 counters. -/
theorem i2osp_four_eq_natToFixedBytesBE {counter : ℕ} (h : counter < 2 ^ 32) :
    Standards.Rfc8017.I2OSP counter 4 =
      some (toStdFixedBytes (Cslib.Crypto.natToFixedBytesBE 4 counter)) :=
  i2osp_eq_some_natToFixedBytesBE (by omega)

/-! ## Section 3: RFC 8017 Appendix B.2.1 (`MGF1`) -/

/-- Agreement between a total byte-list hash `hFun` in `Cslib.Crypto` and a normative
`Standards.Hash` `H` on `H`'s length domain. -/
def HashAgrees (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte) (H : Standards.Hash) :
    Prop :=
  ∀ (m : List Cslib.Crypto.Byte) (hm : m.length < H.max),
    toStdBytes (hFun m) = (H.hash (toStdBytes m) (by rw [length_toStdBytes]; exact hm)).toList

/-- `Cslib.Crypto.SHA2.sha256Bytes` agrees with `Standards.Fips180.SHA256.bytes` via
`SpecEquiv.Fips180SHA2.sha256Bytes_equiv`. -/
theorem sha256Bytes_hashAgrees :
    HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes :=
  fun m hm => SpecEquiv.Fips180SHA2.sha256Bytes_equiv m hm

/-- `Cslib.Crypto.SHA2.sha512Bytes` agrees with `Standards.Fips180.SHA512.bytes` via
`SpecEquiv.Fips180SHA2.sha512Bytes_equiv`. -/
theorem sha512Bytes_hashAgrees :
    HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes :=
  fun m hm => SpecEquiv.Fips180SHA2.sha512Bytes_equiv m hm

/-- Agreement of the MGF1 counter accumulation loop `Standards.Rfc8017.MGF1.T` with
`List.range`-based counter flat-mapping for any `HashAgrees hFun H` and `n ≤ 2 ^ 32`. -/
theorem mgf1_T_equiv {hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte}
    {H : Standards.Hash} (hH : HashAgrees hFun H)
    (seed : List Cslib.Crypto.Byte) (hseed : seed.length + 4 < H.max)
    {n : ℕ} (hn : n ≤ 2 ^ 32) :
    ∃ T : Vector Standards.Byte (H.L * n),
      Standards.Rfc8017.MGF1.T H (toStdBytes seed)
        (by rw [length_toStdBytes]; exact hseed) n = some T ∧
      T.toList = toStdBytes ((List.range n).flatMap fun counter =>
        hFun (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 counter).toList)) := by
  induction n with
  | zero =>
    exact ⟨#v[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨T, hT, hTlist⟩ := ih (by omega)
    have hk : k < 2 ^ 32 := by omega
    have hC : Standards.Rfc8017.I2OSP k 4 =
        some (toStdFixedBytes (Cslib.Crypto.natToFixedBytesBE 4 k)) :=
      i2osp_four_eq_natToFixedBytesBE hk
    have hlen : (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 k).toList).length < H.max := by
      rw [List.length_append, Cslib.Crypto.FixedBytes.length_toList]
      exact hseed
    have hhash : toStdBytes (hFun (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 k).toList)) =
        (H.hash (toStdBytes seed ++ (toStdFixedBytes (Cslib.Crypto.natToFixedBytesBE 4 k)).toList)
          (by simpa using hseed)).toList := by
      have h1 := hH (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 k).toList) hlen
      simpa only [toStdBytes_append, toList_toStdFixedBytes] using h1
    refine ⟨T ++ H.hash (toStdBytes seed ++
        (toStdFixedBytes (Cslib.Crypto.natToFixedBytesBE 4 k)).toList) (by simpa using hseed), ?_, ?_⟩
    · simp only [Standards.Rfc8017.MGF1.T, hT, hC, Bind.bind, Option.bind, Pure.pure]
    · rw [Vector.toList_append, hTlist, ← hhash, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, toStdBytes_append]

/-- Generic parametric equivalence for MGF1 (RFC 8017 Appendix B.2.1): for any byte-list hash
`hFun` agreeing with `H : Standards.Hash`, `Standards.Rfc8017.MGF1 H` agrees with the
`Cslib.Crypto.MGF1` construction on the full RFC 8017 domain `maskLen ≤ 2 ^ 32 * H.L` and
`seed.length + 4 < H.max`. -/
theorem mgf1_generic_equiv {hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte}
    {H : Standards.Hash} (hH : HashAgrees hFun H)
    (seed : List Cslib.Crypto.Byte) (maskLen : ℕ)
    (hmask : maskLen ≤ 2 ^ 32 * H.L) (hseed : seed.length + 4 < H.max) :
    Standards.Rfc8017.MGF1 H (toStdBytes seed) maskLen =
      some (toStdFixedBytes (fun i : Fin maskLen =>
        ((List.range (maskLen ⌈/⌉ H.L)).flatMap fun counter =>
          hFun (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 counter).toList)).getD i.val 0)) := by
  have : NeZero H.L := ⟨Nat.ne_of_gt H.sizes.1⟩
  have hceil_eq : maskLen ⌈/⌉ H.L = Standards.ceilDiv maskLen H.L :=
    ceilDiv_eq_standards_ceilDiv maskLen H.L
  have hblocks : Standards.ceilDiv maskLen H.L ≤ 2 ^ 32 := Standards.ceilDiv_le hmask
  obtain ⟨T, hT, hTlist⟩ := mgf1_T_equiv hH seed hseed hblocks
  have hmask_not_gt : ¬ maskLen > 2 ^ 32 * H.L := Nat.not_lt.mpr hmask
  have hseed_std : (toStdBytes seed).length + 4 < H.max := by
    rw [length_toStdBytes]; exact hseed
  unfold Standards.Rfc8017.MGF1
  simp only [hmask_not_gt, ↓reduceIte, hseed_std, not_true_eq_false, ↓reduceDIte, hT,
    Bind.bind, Option.bind, Pure.pure]
  congr 1
  apply Vector.ext
  intro i hi
  rw [Standards.getElem_first, getElem_toStdFixedBytes]
  set stream : List Cslib.Crypto.Byte :=
    (List.range (maskLen ⌈/⌉ H.L)).flatMap fun counter =>
      hFun (seed ++ (Cslib.Crypto.natToFixedBytesBE 4 counter).toList)
  have hTlist' : T.toList = toStdBytes stream := by
    simpa only [stream, hceil_eq] using hTlist
  have hlen_stream : stream.length = H.L * Standards.ceilDiv maskLen H.L := by
    have := congrArg List.length hTlist'
    simpa only [Vector.length_toList, length_toStdBytes] using this.symm
  have hi_stream : i < stream.length := by
    rw [hlen_stream, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le hi (Standards.le_ceilDiv_mul maskLen H.L)
  rw [List.getD_eq_getElem _ _ hi_stream]
  have hiT : i < T.toList.length := by
    rw [Vector.length_toList, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le hi (Standards.le_ceilDiv_mul maskLen H.L)
  have hget : T.toList[i]'hiT = (toStdBytes stream)[i]'(by simpa using hi_stream) := by
    grind
  exact hget.trans (getElem_toStdBytes stream i hi_stream)

/-- Parametric equivalence for `Cslib.Crypto.MGF1.mgf1SHA256` against
`Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes`, given any SHA-256 hash agreement
witness. -/
theorem mgf1SHA256_equiv_of_hash
    (hSHA256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (seed : List Cslib.Crypto.Byte) (maskLen : ℕ)
    (hmask : maskLen ≤ 2 ^ 32 * 32) (hseed : seed.length + 4 < 2 ^ 61) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes seed) maskLen =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA256 seed maskLen)) :=
  mgf1_generic_equiv hSHA256 seed maskLen hmask hseed

/-- Parametric equivalence for `Cslib.Crypto.MGF1.mgf1SHA512` against
`Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes`, given any SHA-512 hash agreement
witness. -/
theorem mgf1SHA512_equiv_of_hash
    (hSHA512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (seed : List Cslib.Crypto.Byte) (maskLen : ℕ)
    (hmask : maskLen ≤ 2 ^ 32 * 64) (hseed : seed.length + 4 < 2 ^ 125) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes (toStdBytes seed) maskLen =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA512 seed maskLen)) :=
  mgf1_generic_equiv hSHA512 seed maskLen hmask hseed

/-- Concrete end-to-end equivalence of `Cslib.Crypto.MGF1.mgf1SHA256` and
`Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes` on the full RFC 8017 Appendix B.2.1
SHA-256 domain (`maskLen ≤ 2^32 * 32` and `seed.length + 4 < 2^61`), instantiated via
`SpecEquiv.Fips180SHA2.sha256Bytes_equiv`. -/
theorem mgf1SHA256_equiv (seed : List Cslib.Crypto.Byte) (maskLen : ℕ)
    (hmask : maskLen ≤ 2 ^ 32 * 32) (hseed : seed.length + 4 < 2 ^ 61) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes seed) maskLen =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA256 seed maskLen)) :=
  mgf1SHA256_equiv_of_hash sha256Bytes_hashAgrees seed maskLen hmask hseed

/-- Concrete end-to-end equivalence of `Cslib.Crypto.MGF1.mgf1SHA512` and
`Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes` on the full RFC 8017 Appendix B.2.1
SHA-512 domain (`maskLen ≤ 2^32 * 64` and `seed.length + 4 < 2^125`), instantiated via
`SpecEquiv.Fips180SHA2.sha512Bytes_equiv`. -/
theorem mgf1SHA512_equiv (seed : List Cslib.Crypto.Byte) (maskLen : ℕ)
    (hmask : maskLen ≤ 2 ^ 32 * 64) (hseed : seed.length + 4 < 2 ^ 125) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes (toStdBytes seed) maskLen =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA512 seed maskLen)) :=
  mgf1SHA512_equiv_of_hash sha512Bytes_hashAgrees seed maskLen hmask hseed

/-- Boundary witness (RFC 8017 Appendix B.2.1 Step 1): for `maskLen = 2^32 * 32 + 1`,
`Standards.Rfc8017.MGF1` refuses with `none` (`"mask too long"`), whereas
`Cslib.Crypto.MGF1.mgf1SHA256` is a total function whose documented extension wraps counters
modulo `2^32`. -/
theorem mgf1SHA256_boundary_maskLen_gt (seed : List Cslib.Crypto.Byte) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes seed) (2 ^ 32 * 32 + 1) =
      none := by
  unfold Standards.Rfc8017.MGF1
  simp

/-- Boundary witness (RFC 8017 Appendix B.2.1 Step 1): for `maskLen = 2^32 * 64 + 1`,
`Standards.Rfc8017.MGF1` with SHA-512 refuses with `none`. -/
theorem mgf1SHA512_boundary_maskLen_gt (seed : List Cslib.Crypto.Byte) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes (toStdBytes seed) (2 ^ 32 * 64 + 1) =
      none := by
  unfold Standards.Rfc8017.MGF1
  simp

/-- Boundary witness (seed exceeding hash input limit): when `seed.length + 4 ≥ 2^61`,
`Standards.Rfc8017.MGF1` refuses with `none` even at `maskLen = 0`, whereas
`Cslib.Crypto.MGF1.mgf1SHA256` returns the empty `FixedBytes 0`. -/
theorem mgf1SHA256_boundary_seed_too_long (seed : List Cslib.Crypto.Byte)
    (hseed : 2 ^ 61 ≤ seed.length + 4) :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes seed) 0 = none := by
  unfold Standards.Rfc8017.MGF1
  simp only [Standards.Fips180.SHA256.bytes, length_toStdBytes]
  split
  · rfl
  · split
    · rfl
    · omega

/-! ## Section 4: RFC 8017 Sections 5.1–5.2 (`RSAEP`, `RSADP`, `RSASP1`, `RSAVP1`, CRT) -/

/-- `Standards.powMod x k n` agrees with `x ^ k % n` for all `x, k : ℕ` and `n > 0`. -/
theorem powMod_eq_mod_pow (x k n : ℕ) [NeZero n] :
    Standards.powMod x k n = x ^ k % n := by
  unfold Standards.powMod
  change (Standards.iterate (· * ·) (1 : Standards.GF n) (Standards.GF.ofNat n x) k).val =
    x ^ k % n
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold Standards.iterate
    split
    · next hk0 =>
      subst hk0
      change (Fin.ofNat n 1).val = 1 % n
      simp [Fin.ofNat]
    · next hk0 =>
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      have ihy := ih (k / 2) hlt
      set y := Standards.iterate (· * ·) (1 : Standards.GF n) (Standards.GF.ofNat n x) (k / 2)
      split
      · next heven =>
        have hk : k = k / 2 + k / 2 := by omega
        change (y.val * y.val) % n = x ^ k % n
        rw [ihy, ← Nat.mul_mod, ← Nat.pow_add, ← hk]
      · next hodd =>
        have hk : k = k / 2 + k / 2 + 1 := by omega
        change (((y.val * y.val) % n) * (x % n)) % n = x ^ k % n
        calc (((y.val * y.val) % n) * (x % n)) % n
            = ((x ^ (k / 2) % n * (x ^ (k / 2) % n)) % n * (x % n)) % n := by rw [ihy]
          _ = ((x ^ (k / 2) * x ^ (k / 2)) % n * (x % n)) % n := by
                rw [← Nat.mul_mod (x ^ (k / 2)) (x ^ (k / 2)) n]
          _ = (x ^ (k / 2) * x ^ (k / 2) * x) % n := by
                rw [← Nat.mul_mod (x ^ (k / 2) * x ^ (k / 2)) x n]
          _ = x ^ k % n := by rw [← Nat.pow_add, ← Nat.pow_succ, Nat.succ_eq_add_one, ← hk]

/-- RFC 8017 Section 5.1.1 (`RSAEP`) agrees with `Cslib.Crypto.rsaEval` and
`Cslib.Crypto.RSAPublicKey.eval` on the valid representative range `m < P.n`. -/
theorem rsaep_equiv (P : Standards.Rfc8017.PublicKey) (m : ℕ) (hm : m < P.n.val) :
    Standards.Rfc8017.RSAEP P m = some (Cslib.Crypto.rsaEval P.n.val P.e.val m) ∧
    Standards.Rfc8017.RSAEP P m =
      some (({ N := P.n.val, e := P.e.val } : Cslib.Crypto.RSAPublicKey).eval ⟨m, hm⟩).val := by
  unfold Standards.Rfc8017.RSAEP
  simp only [hm, not_true_eq_false, ↓reduceIte, powMod_eq_mod_pow]
  exact ⟨rfl, rfl⟩

/-- RFC 8017 Section 5.2.2 (`RSAVP1`) agrees with `Cslib.Crypto.rsaEval` on `s < P.n`. -/
theorem rsavp1_equiv (P : Standards.Rfc8017.PublicKey) (s : ℕ) (hs : s < P.n.val) :
    Standards.Rfc8017.RSAVP1 P s = some (Cslib.Crypto.rsaEval P.n.val P.e.val s) := by
  unfold Standards.Rfc8017.RSAVP1
  simp only [hs, not_true_eq_false, ↓reduceIte, powMod_eq_mod_pow]
  rfl

/-- RFC 8017 Section 5.1.2 (`RSADP`, first form `(n, d)`) agrees with `Cslib.Crypto.rsaInvert`
on `c < n`. -/
theorem rsadp_first_equiv (n d : Standards.Rfc8017.Positive) (c : ℕ) (hc : c < n.val) :
    Standards.Rfc8017.RSADP (.first n d) c = some (Cslib.Crypto.rsaInvert n.val d.val c) := by
  unfold Standards.Rfc8017.RSADP
  have hn : (Standards.Rfc8017.PrivateKey.first n d).n = n.val := rfl
  simp only [hn, hc, not_true_eq_false, ↓reduceIte, powMod_eq_mod_pow]
  rfl

/-- RFC 8017 Section 5.2.1 (`RSASP1`, first form `(n, d)`) agrees with `Cslib.Crypto.rsaInvert`
on `m < n`. -/
theorem rsasp1_first_equiv (n d : Standards.Rfc8017.Positive) (m : ℕ) (hm : m < n.val) :
    Standards.Rfc8017.RSASP1 (.first n d) m = some (Cslib.Crypto.rsaInvert n.val d.val m) := by
  unfold Standards.Rfc8017.RSASP1
  have hn : (Standards.Rfc8017.PrivateKey.first n d).n = n.val := rfl
  simp only [hn, hm, not_true_eq_false, ↓reduceIte, powMod_eq_mod_pow]
  rfl

/-- Convert a 2-prime `Standards.Rfc8017.SecondForm` CRT key to `Cslib.Crypto.RSACRTKey`. -/
def toRSACRTKey (K : Standards.Rfc8017.SecondForm) : Cslib.Crypto.RSACRTKey where
  p := K.p.val
  q := K.q.val
  dp := K.dP.val
  dq := K.dQ.val
  qInv := K.qInv.val

private theorem crt_h_val_eq (p m₁ m₂ qInv : ℕ) [NeZero p] :
    (Standards.mod (((m₁ : Int) - (m₂ : Int)) * (qInv : Int)) p).val =
      (m₁ + (p - m₂ % p)) * qInv % p := by
  have hp : 0 < p := Nat.pos_of_neZero p
  have hmod_lt : m₂ % p < p := Nat.mod_lt m₂ hp
  have hdiff :
      (((m₁ + (p - m₂ % p)) * qInv : ℕ) : Int) - ((m₁ : Int) - (m₂ : Int)) * (qInv : Int) =
        (p : Int) * ((1 + (m₂ / p : ℕ)) * (qInv : Int)) := by
    have hdiv : (m₂ : Int) = (p : Int) * (m₂ / p : ℕ) + (m₂ % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod m₂ p).symm
    have hsub : ((p - m₂ % p : ℕ) : Int) = (p : Int) - (m₂ % p : ℕ) :=
      Int.ofNat_sub (Nat.le_of_lt hmod_lt)
    simp only [Nat.cast_mul, Nat.cast_add, hsub]
    linear_combination (qInv : Int) * hdiv
  have heq :
      (((m₁ : Int) - (m₂ : Int)) * (qInv : Int)) % (p : Int) =
        (((m₁ + (p - m₂ % p)) * qInv : ℕ) : Int) % (p : Int) := by
    symm
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff, Int.mul_emod_right]
  rw [Standards.val_mod, heq]
  exact_mod_cast Int.toNat_natCast ((m₁ + (p - m₂ % p)) * qInv % p)

private theorem between_eq_nil {a b : ℕ} (h : b < a) : Standards.between a b = [] := by
  unfold Standards.between
  have : b + 1 - a = 0 := by omega
  simp [this]

/-- RFC 8017 Section 5.1.2 (`RSADP`, second/CRT form with 2 primes, `K.triplets = []`) agrees
unconditionally with `Cslib.Crypto.RSACRTKey.invert` on `c < K.p * K.q`. -/
theorem rsadp_second_twoPrime_equiv (K : Standards.Rfc8017.SecondForm) (ht : K.triplets = [])
    (c : ℕ) (hc : c < K.p.val * K.q.val) :
    Standards.Rfc8017.RSADP (.second K) c = some ((toRSACRTKey K).invert c) := by
  have hn : (Standards.Rfc8017.PrivateKey.second K).n = K.p.val * K.q.val := by
    simp [Standards.Rfc8017.PrivateKey.n, Standards.Rfc8017.SecondForm.factors, ht]
  have hnil : Standards.between 3 K.u = [] :=
    between_eq_nil (by simp [Standards.Rfc8017.SecondForm.u, ht])
  unfold Standards.Rfc8017.RSADP
  simp only [hn, hc, not_true_eq_false, ↓reduceIte, hnil, Id.run, List.forIn_nil, Pure.pure,
    Bind.bind, powMod_eq_mod_pow, crt_h_val_eq]
  rfl

/-- RFC 8017 Section 5.2.1 (`RSASP1`, second/CRT form with 2 primes, `K.triplets = []`) agrees
unconditionally with `Cslib.Crypto.RSACRTKey.invert` on `m < K.p * K.q`. -/
theorem rsasp1_second_twoPrime_equiv (K : Standards.Rfc8017.SecondForm) (ht : K.triplets = [])
    (m : ℕ) (hm : m < K.p.val * K.q.val) :
    Standards.Rfc8017.RSASP1 (.second K) m = some ((toRSACRTKey K).invert m) := by
  have hn : (Standards.Rfc8017.PrivateKey.second K).n = K.p.val * K.q.val := by
    simp [Standards.Rfc8017.PrivateKey.n, Standards.Rfc8017.SecondForm.factors, ht]
  have hnil : Standards.between 3 K.u = [] :=
    between_eq_nil (by simp [Standards.Rfc8017.SecondForm.u, ht])
  unfold Standards.Rfc8017.RSASP1
  simp only [hn, hm, not_true_eq_false, ↓reduceIte, hnil, Id.run, List.forIn_nil, Pure.pure,
    Bind.bind, powMod_eq_mod_pow, crt_h_val_eq]
  rfl

/-- Build a `Standards.Rfc8017.PublicKey` from an `RSADesc`. -/
def stdPublicKeyOfDesc (desc : Cslib.Crypto.RSADesc) : Standards.Rfc8017.PublicKey where
  n := ⟨desc.modulus, desc.modulus_pos⟩
  e := ⟨desc.e, desc.e_pos⟩

/-- Build a first-form `Standards.Rfc8017.PrivateKey` from an `RSADesc` with `0 < desc.d`. -/
def stdPrivateKeyFirstOfDesc (desc : Cslib.Crypto.RSADesc) (hd : 0 < desc.d) :
    Standards.Rfc8017.PrivateKey :=
  .first ⟨desc.modulus, desc.modulus_pos⟩ ⟨desc.d, hd⟩

private theorem dp_pos_of_desc (desc : Cslib.Crypto.RSADesc) (hp2 : desc.p ≠ 2) :
    0 < desc.d % (desc.p - 1) := by
  have hp := desc.hp.two_le
  have hne1 : desc.p - 1 ≠ 1 := by omega
  have hmod : desc.e * desc.d ≡ 1 [MOD desc.p - 1] := desc.hed.of_dvd (dvd_mul_right _ _)
  exact Nat.pos_of_ne_zero fun h0 => hne1 <|
    (Nat.coprime_of_mul_modEq_one desc.e (by rwa [mul_comm])).symm.eq_one_of_dvd
      (Nat.dvd_of_mod_eq_zero h0)

private theorem dq_pos_of_desc (desc : Cslib.Crypto.RSADesc) (hq2 : desc.q ≠ 2) :
    0 < desc.d % (desc.q - 1) := by
  have hq := desc.hq.two_le
  have hne1 : desc.q - 1 ≠ 1 := by omega
  have hmod : desc.e * desc.d ≡ 1 [MOD desc.q - 1] := desc.hed.of_dvd (dvd_mul_left _ _)
  exact Nat.pos_of_ne_zero fun h0 => hne1 <|
    (Nat.coprime_of_mul_modEq_one desc.e (by rwa [mul_comm])).symm.eq_one_of_dvd
      (Nat.dvd_of_mod_eq_zero h0)

private theorem crtQInv_pos_of_desc (desc : Cslib.Crypto.RSADesc) : 0 < desc.crtQInv := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 := desc.crtQInv_mul_modEq_one
  rw [h0, zero_mul] at h1
  have hp2 := desc.hp.two_le
  simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < desc.p by omega)] at h1

private theorem crtQInv_lt_p_of_desc (desc : Cslib.Crypto.RSADesc) : desc.crtQInv < desc.p := by
  have : NeZero desc.p := ⟨desc.hp.ne_zero⟩
  rw [desc.crtQInv_eq_zmod_inv_val]
  exact ZMod.val_lt _

/-- Build a 2-prime `Standards.Rfc8017.SecondForm` CRT private key directly from `desc.crtKey`
for odd primes `p, q`. -/
def stdSecondFormOfDesc (desc : Cslib.Crypto.RSADesc) (hp2 : desc.p ≠ 2) (hq2 : desc.q ≠ 2) :
    Standards.Rfc8017.SecondForm where
  p := ⟨desc.p, desc.hp.pos⟩
  q := ⟨desc.q, desc.hq.pos⟩
  dP := ⟨desc.d % (desc.p - 1), dp_pos_of_desc desc hp2⟩
  dQ := ⟨desc.d % (desc.q - 1), dq_pos_of_desc desc hq2⟩
  qInv := ⟨desc.crtQInv, crtQInv_pos_of_desc desc⟩
  triplets := []

private theorem isPrime_of_natPrime {p : ℕ} (hp : p.Prime) : Standards.IsPrime p :=
  ⟨hp.two_le, fun m hlt hdvd => (hp.eq_one_or_self_of_dvd m hdvd).resolve_right (Nat.ne_of_lt hlt)⟩

private theorem congruent_of_natModEq {a b n : ℕ} (h : a ≡ b [MOD n]) :
    Standards.Rfc8017.Congruent a b n := by
  unfold Standards.Rfc8017.Congruent
  rw [Int.dvd_iff_emod_eq_zero]
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact_mod_cast h

private theorem congruent_mul_of_natModEq {a b c n : ℕ} (h : a * b ≡ c [MOD n]) :
    Standards.Rfc8017.Congruent ((a : Int) * (b : Int)) c n := by
  simpa only [Nat.cast_mul] using congruent_of_natModEq h

/-- Every odd-prime `Cslib.Crypto.RSADesc` with `3 ≤ e ≤ N - 1` and `0 < d < N` induces valid
RFC 8017 Section 3 `KeyPair`s in both first form and second (CRT) form, and `RSADP` on its
second form agrees with both `desc.crtKey.invert` and `Cslib.Crypto.rsaInvert`. -/
theorem rsadp_desc_crtKey_equiv (desc : Cslib.Crypto.RSADesc)
    (hp2 : desc.p ≠ 2) (hq2 : desc.q ≠ 2)
    (he3 : 3 ≤ desc.e) (he_lt : desc.e ≤ desc.modulus - 1)
    (hd_pos : 0 < desc.d) (hd_lt : desc.d < desc.modulus) :
    Standards.Rfc8017.KeyPair (stdPublicKeyOfDesc desc) (stdPrivateKeyFirstOfDesc desc hd_pos) ∧
    Standards.Rfc8017.KeyPair (stdPublicKeyOfDesc desc)
      (.second (stdSecondFormOfDesc desc hp2 hq2)) ∧
    ∀ c < desc.modulus,
      Standards.Rfc8017.RSADP (.second (stdSecondFormOfDesc desc hp2 hq2)) c =
        some (desc.crtKey.invert c) ∧
      Standards.Rfc8017.RSADP (.second (stdSecondFormOfDesc desc hp2 hq2)) c =
        some (Cslib.Crypto.rsaInvert desc.modulus desc.d c) := by
  have hp_odd : desc.p % 2 = 1 := (desc.hp.eq_two_or_odd).resolve_left hp2
  have hq_odd : desc.q % 2 = 1 := (desc.hq.eq_two_or_odd).resolve_left hq2
  have hlam_dvd : Standards.Rfc8017.lambda [desc.p, desc.q] ∣ desc.totient := by
    simp only [Standards.Rfc8017.lambda, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Nat.lcm_one_right]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hpub : (stdPublicKeyOfDesc desc).Valid [desc.p, desc.q] := by
    refine ⟨?_, he3, he_lt, ?_⟩
    · refine ⟨by simp, by simp [desc.hpq], ?_, by simp [stdPublicKeyOfDesc, Cslib.Crypto.RSADesc.modulus]⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨isPrime_of_natPrime desc.hp, hp_odd⟩
      · exact ⟨isPrime_of_natPrime desc.hq, hq_odd⟩
    · exact Nat.Coprime.coprime_dvd_right hlam_dvd desc.he
  have hpriv1 : (stdPrivateKeyFirstOfDesc desc hd_pos).Valid (stdPublicKeyOfDesc desc)
      [desc.p, desc.q] := by
    refine ⟨rfl, hd_lt, congruent_mul_of_natModEq (desc.hed.of_dvd hlam_dvd)⟩
  have hpriv2 : (Standards.Rfc8017.PrivateKey.second (stdSecondFormOfDesc desc hp2 hq2)).Valid
      (stdPublicKeyOfDesc desc) [desc.p, desc.q] := by
    have hp1 : 0 < desc.p - 1 := by have := desc.hp.two_le; omega
    have hq1 : 0 < desc.q - 1 := by have := desc.hq.two_le; omega
    have hdp_lt : desc.d % (desc.p - 1) < desc.p :=
      Nat.lt_trans (Nat.mod_lt _ hp1) (by have := desc.hp.two_le; omega)
    have hdq_lt : desc.d % (desc.q - 1) < desc.q :=
      Nat.lt_trans (Nat.mod_lt _ hq1) (by have := desc.hq.two_le; omega)
    have hedP : desc.e * (desc.d % (desc.p - 1)) ≡ 1 [MOD desc.p - 1] :=
      ((Nat.ModEq.refl desc.e).mul (Nat.mod_modEq desc.d (desc.p - 1))).trans
        (desc.hed.of_dvd (dvd_mul_right _ _))
    have hedQ : desc.e * (desc.d % (desc.q - 1)) ≡ 1 [MOD desc.q - 1] :=
      ((Nat.ModEq.refl desc.e).mul (Nat.mod_modEq desc.d (desc.q - 1))).trans
        (desc.hed.of_dvd (dvd_mul_left _ _))
    have hqinv : desc.q * desc.crtQInv ≡ 1 [MOD desc.p] := by
      rw [mul_comm]; exact desc.crtQInv_mul_modEq_one
    refine ⟨rfl, hdp_lt, hdq_lt, congruent_mul_of_natModEq hedP, congruent_mul_of_natModEq hedQ,
      crtQInv_lt_p_of_desc desc, congruent_mul_of_natModEq hqinv, ?_⟩
    intro i hi
    have hnil : Standards.between 3 (stdSecondFormOfDesc desc hp2 hq2).u = [] :=
      between_eq_nil (by simp [stdSecondFormOfDesc, Standards.Rfc8017.SecondForm.u])
    simp [hnil] at hi
  refine ⟨⟨[desc.p, desc.q], hpub, hpriv1⟩, ⟨[desc.p, desc.q], hpub, hpriv2⟩, fun c hc => ?_⟩
  have h1 := rsadp_second_twoPrime_equiv (stdSecondFormOfDesc desc hp2 hq2) rfl c hc
  have hkey : toRSACRTKey (stdSecondFormOfDesc desc hp2 hq2) = desc.crtKey := by
    rw [desc.crtKey_eq_crtKeyWith]
    rfl
  rw [hkey] at h1
  exact ⟨h1, h1.trans (congrArg some (desc.invert_crtKey hp2 hq2 c))⟩

/-! ## Section 5: NIST SP 800-90A Rev. 1 (CTR_DRBG) -/

/-- A 128-bit cipher block in `Standards.Sp80090a`. -/
abbrev Block128 := Vector Bool 128

/-- Package any 128-bit-block, 256-bit-key encryption function into a
`Standards.Sp80090a.BlockCipher`. Note that `mkBlockCipher256 (AES Fips197.AES_256)` is
definitionally equal to `Standards.Sp80090a.AES_256`. -/
abbrev mkBlockCipher256 (enc : Vector Bool 256 → Block128 → Block128) :
    Standards.Sp80090a.BlockCipher where
  blocklen := 128
  keylen := 256
  Block_Encrypt := enc
  column := by decide

/-- Key representation bijection: pack two 128-bit halves into a 256-bit key. -/
def toStdKey (k : Block128 × Block128) : Vector Bool 256 :=
  k.1 ++ k.2

/-- Key representation bijection: split a 256-bit key into its two 128-bit halves. -/
def ofStdKey (K : Vector Bool 256) : Block128 × Block128 :=
  (Standards.Sp80090a.leftmost K.toList 128 (by simp),
    Standards.Sp80090a.rightmost K.toList 128 (by simp))

private theorem toList_append_256 (a b : Block128) :
    ((a ++ b : Vector Bool 256)).toList = a.toList ++ b.toList :=
  Vector.toList_append

private theorem toList_append_256_128 (K : Vector Bool 256) (V : Block128) :
    ((K ++ V : Vector Bool 384)).toList = K.toList ++ V.toList :=
  Vector.toList_append

private theorem toList_append_384 (a b c : Block128) :
    ((a ++ b ++ c : Vector Bool 384)).toList = a.toList ++ b.toList ++ c.toList :=
  (Vector.toList_append (xs := a ++ b) (ys := c)).trans (by rw [Vector.toList_append])

@[simp] theorem ofStdKey_toStdKey (k : Block128 × Block128) : ofStdKey (toStdKey k) = k := by
  rcases k with ⟨k1, k2⟩
  apply Prod.ext <;> apply Vector.toList_inj.mp
  · simp [ofStdKey, toStdKey, Standards.Sp80090a.leftmost, Standards.MSB, toList_append_256]
  · simp [ofStdKey, toStdKey, Standards.Sp80090a.rightmost, Standards.LSB, toList_append_256]

@[simp] theorem toStdKey_ofStdKey (K : Vector Bool 256) : toStdKey (ofStdKey K) = K := by
  apply Vector.toList_inj.mp
  simp only [toStdKey, ofStdKey, toList_append_256, Standards.Sp80090a.leftmost,
    Standards.Sp80090a.rightmost, Standards.MSB, Standards.LSB, Standards.toList_first,
    Vector.length_toList]
  rw [show 256 - 128 = 128 by decide,
    List.take_of_length_le (l := K.toList.drop 128) (by simp), List.take_append_drop]

/-- View `enc` as a `Cslib.CtrDrbg` cipher on `(Block128 × Block128) → Block128 → Block128`. -/
def toCslibCipher (enc : Vector Bool 256 → Block128 → Block128) :
    Block128 × Block128 → Block128 → Block128 :=
  fun k x => enc (toStdKey k) x

/-- Map a `Cslib.CtrDrbg.State Block128` together with a `reseed_counter` to
`Standards.Sp80090a.CTR_DRBG.State`. -/
def toStdState (enc : Vector Bool 256 → Block128 → Block128) (rc : ℕ)
    (s : Cslib.CtrDrbg.State Block128) :
    Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc) where
  V := s.v
  Key := toStdKey s.key
  reseed_counter := rc

/-- Project a `Standards.Sp80090a.CTR_DRBG.State` onto `Cslib.CtrDrbg.State Block128`
(forgetting `reseed_counter`). -/
def ofStdState {enc : Vector Bool 256 → Block128 → Block128}
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc)) :
    Cslib.CtrDrbg.State Block128 where
  key := ofStdKey W.Key
  v := W.V

@[simp] theorem ofStdState_toStdState (enc : Vector Bool 256 → Block128 → Block128) (rc : ℕ)
    (s : Cslib.CtrDrbg.State Block128) : ofStdState (toStdState enc rc s) = s := by
  rcases s with ⟨k, v⟩
  simp [ofStdState, toStdState]

@[simp] theorem toStdState_ofStdState {enc : Vector Bool 256 → Block128 → Block128}
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc)) :
    toStdState enc W.reseed_counter (ofStdState W) = W := by
  rcases W with ⟨V, Key, rc⟩
  exact congrArg (fun K => Standards.Sp80090a.CTR_DRBG.State.mk V K rc) (toStdKey_ofStdKey Key)

/-- Full-block counter length `ctr_len = blocklen = 128` (matching `CtrDrbg/Basic.lean`). -/
def fullBlockCtr (enc : Vector Bool 256 → Block128 → Block128) :
    Standards.Sp80090a.CounterLength (mkBlockCipher256 enc) :=
  ⟨128, ⟨by decide, le_refl 128⟩⟩

private theorem int_bitsMod (x n : ℕ) :
    Standards.int (Standards.Sp80090a.bitsMod x n).toList = x % 2 ^ n := by
  have h1 : (Standards.mod x (2 ^ n)).val = x % 2 ^ n := by
    rw [Standards.val_mod]
    exact_mod_cast Int.toNat_natCast (x % 2 ^ n)
  unfold Standards.Sp80090a.bitsMod Standards.Sp80090a.Integer_to_bitstring Standards.binary
    Standards.int Standards.natOfBitsMsb Standards.bitsMsb
  rw [Vector.toList_reverse, List.reverse_reverse, Standards.natOfBitsLsb_bitsLsb,
    BitVec.toNat_ofNatLT, h1]

private theorem ctr_le_len {enc : Vector Bool 256 → Block128 → Block128}
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc)) (V : Block128) :
    c.val ≤ V.toList.length := by
  rw [Vector.length_toList]
  exact c.property.2

private theorem int_rightmost_increment (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc)) (V : Block128) :
    Standards.int (Standards.Sp80090a.rightmost
        (Standards.Sp80090a.increment (mkBlockCipher256 enc) c V).toList c.val
        (ctr_le_len c _)).toList =
      (Standards.int (Standards.Sp80090a.rightmost V.toList c.val
          (ctr_le_len c V)).toList + 1) % 2 ^ c.val := by
  have hc_le : c.val ≤ 128 := c.property.2
  unfold Standards.Sp80090a.increment
  dsimp only [mkBlockCipher256]
  split
  · next hlt =>
    have hdrop :
        ((Standards.Sp80090a.leftmost V.toList (128 - c.val) (by simp) ++
            Standards.Sp80090a.bitsMod
              (Standards.int (Standards.Sp80090a.rightmost V.toList c.val (ctr_le_len c V)).toList +
                1) c.val).cast (by show 128 - c.val + c.val = 128; omega)).toList.drop (128 - c.val) =
          (Standards.Sp80090a.bitsMod
            (Standards.int (Standards.Sp80090a.rightmost V.toList c.val (ctr_le_len c V)).toList +
              1) c.val).toList := by
      rw [Vector.toList_cast, Vector.toList_append]
      simp [Standards.Sp80090a.leftmost, Standards.MSB]
    simp only [Standards.Sp80090a.rightmost, Standards.LSB, Standards.toList_first,
      Vector.length_toList] at hdrop ⊢
    rw [hdrop, List.take_of_length_le (by simp)]
    exact int_bitsMod _ c.val
  · next hge =>
    have hceq : c.val = 128 := by omega
    rcases c with ⟨cv, hcv⟩
    dsimp only at hceq
    subst hceq
    have hrm_V : (Standards.Sp80090a.rightmost V.toList 128 (ctr_le_len ⟨128, hcv⟩ V)).toList =
        V.toList := by
      simp [Standards.Sp80090a.rightmost, Standards.LSB, List.take_of_length_le]
    have hrm_inc : (Standards.Sp80090a.rightmost
        (Standards.Sp80090a.bitsMod (Standards.int V.toList + 1) 128).toList 128
        (ctr_le_len ⟨128, hcv⟩ _)).toList =
        (Standards.Sp80090a.bitsMod (Standards.int V.toList + 1) 128).toList := by
      simp [Standards.Sp80090a.rightmost, Standards.LSB, List.take_of_length_le]
    rw [hrm_inc, hrm_V]
    exact int_bitsMod _ 128

private theorem int_rightmost_iterate_increment (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc)) (V : Block128) (k : ℕ) :
    Standards.int (Standards.Sp80090a.rightmost
        (Nat.iterate (Standards.Sp80090a.increment (mkBlockCipher256 enc) c) k V).toList c.val
        (ctr_le_len c _)).toList =
      (Standards.int (Standards.Sp80090a.rightmost V.toList c.val
          (ctr_le_len c V)).toList + k) % 2 ^ c.val := by
  induction k with
  | zero =>
    have hlt : Standards.int (Standards.Sp80090a.rightmost V.toList c.val
        (ctr_le_len c V)).toList < 2 ^ c.val := by
      have hnat_lt : ∀ (l : List Bool), Standards.natOfBitsLsb l < 2 ^ l.length := by
        intro l
        induction l with
        | nil => decide
        | cons b l ihl =>
          simp only [Standards.natOfBitsLsb, List.foldr_cons, List.length_cons, Nat.pow_succ] at ihl ⊢
          cases b <;> simp <;> omega
      unfold Standards.int Standards.natOfBitsMsb
      have := hnat_lt (Standards.Sp80090a.rightmost V.toList c.val
        (ctr_le_len c V)).toList.reverse
      simpa using this
    exact (Nat.mod_eq_of_lt hlt).symm
  | succ k ih =>
    have hstep :
        Nat.iterate (Standards.Sp80090a.increment (mkBlockCipher256 enc) c) (k + 1) V =
          Standards.Sp80090a.increment (mkBlockCipher256 enc) c
            (Nat.iterate (Standards.Sp80090a.increment (mkBlockCipher256 enc) c) k V) :=
      Function.iterate_succ_apply' _ k V
    rw [hstep, int_rightmost_increment, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Concrete `Cslib.CtrDrbg.Counter Block128` instantiated from `Standards.Sp80090a.increment`
for any valid counter length `4 ≤ c.val ≤ 128`. -/
def stdCounter (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc)) :
    Cslib.CtrDrbg.Counter Block128 where
  next v i := Nat.iterate (Standards.Sp80090a.increment (mkBlockCipher256 enc) c) (i.val + 1) v
  injective v i j hij := by
    have h1 := int_rightmost_iterate_increment enc c v (i.val + 1)
    have h2 := int_rightmost_iterate_increment enc c v (j.val + 1)
    dsimp only at hij
    have hmod :
        (Standards.int (Standards.Sp80090a.rightmost v.toList c.val
            (ctr_le_len c v)).toList + (i.val + 1)) % 2 ^ c.val =
          (Standards.int (Standards.Sp80090a.rightmost v.toList c.val
            (ctr_le_len c v)).toList + (j.val + 1)) % 2 ^ c.val := by
      have hcongr := congrArg (fun x : Block128 =>
        Standards.int (Standards.Sp80090a.rightmost x.toList c.val (ctr_le_len c x)).toList) hij
      rw [h1, h2] at hcongr
      exact hcongr
    have hpow : 16 ≤ 2 ^ c.val := by
      have : 2 ^ 4 ≤ 2 ^ c.val := Nat.pow_le_pow_right (by decide) c.property.1
      omega
    have hi := i.isLt
    have hj := j.isLt
    set a := Standards.int (Standards.Sp80090a.rightmost v.toList c.val
      (ctr_le_len c v)).toList
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (j.val - i.val) % 2 ^ c.val = 0 := by
        have hEq : a + (i.val + 1) ≡ a + (j.val + 1) [MOD 2 ^ c.val] := hmod
        have hEq' : (a + (i.val + 1)) + 0 ≡ (a + (i.val + 1)) + (j.val - i.val) [MOD 2 ^ c.val] := by
          have : (a + (i.val + 1)) + (j.val - i.val) = a + (j.val + 1) := by omega
          simpa [this] using hEq
        have := (Nat.ModEq.add_left_cancel' (a + (i.val + 1)) hEq').symm
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    · have hsub : (i.val - j.val) % 2 ^ c.val = 0 := by
        have hEq : a + (j.val + 1) ≡ a + (i.val + 1) [MOD 2 ^ c.val] := hmod.symm
        have hEq' : (a + (j.val + 1)) + 0 ≡ (a + (j.val + 1)) + (i.val - j.val) [MOD 2 ^ c.val] := by
          have : (a + (j.val + 1)) + (i.val - j.val) = a + (i.val + 1) := by omega
          simpa [this] using hEq
        have := (Nat.ModEq.add_left_cancel' (a + (j.val + 1)) hEq').symm
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega)] at hsub
      omega

private theorem whileShorter_one_block {τ : Type} (s : τ) (body : τ → τ × Block128) :
    Standards.Sp80090a.whileShorter 128 s [] body =
      ((body s).1, ⟨(body s).2.toList, by simp⟩) := by
  rw [Standards.Sp80090a.whileShorter]
  simp only [List.length_nil, show (0 : ℕ) < 128 by decide, ↓reduceDIte, List.nil_append]
  rw [Standards.Sp80090a.whileShorter]
  simp

private theorem whileShorter_three_blocks {τ : Type} (s : τ) (body : τ → τ × Block128) :
    let r1 := body s
    let r2 := body r1.1
    let r3 := body r2.1
    Standards.Sp80090a.whileShorter 384 s [] body =
      (r3.1, ⟨r1.2.toList ++ r2.2.toList ++ r3.2.toList, by simp⟩) := by
  intro r1 r2 r3
  rw [Standards.Sp80090a.whileShorter]
  simp only [List.length_nil, show (0 : ℕ) < 384 by decide, ↓reduceDIte, List.nil_append]
  rw [Standards.Sp80090a.whileShorter]
  simp only [Vector.length_toList, show (128 : ℕ) < 384 by decide, ↓reduceDIte]
  rw [Standards.Sp80090a.whileShorter]
  simp only [List.length_append, Vector.length_toList, show 128 + 128 < 384 by decide, ↓reduceDIte]
  rw [Standards.Sp80090a.whileShorter]
  simp [r1, r2, r3]

private theorem xor_zeros_384 (X : Vector Bool 384) :
    Vector.zipWith (· ^^ ·) X (Standards.zeros 384) = X := by
  ext i hi
  simp [Standards.zeros, Standards.bit_zero]

private theorem leftmost_384_concat3 (b1 b2 b3 : Block128) :
    Standards.Sp80090a.leftmost (b1.toList ++ b2.toList ++ b3.toList) 384 (by simp) =
      b1 ++ b2 ++ b3 := by
  apply Vector.toList_inj.mp
  simp [Standards.Sp80090a.leftmost, Standards.MSB, toList_append_384, List.take_of_length_le]

private theorem leftmost_256_concat3 (b1 b2 b3 : Block128) :
    Standards.Sp80090a.leftmost (b1 ++ b2 ++ b3 : Vector Bool 384).toList 256 (by simp) =
      b1 ++ b2 := by
  apply Vector.toList_inj.mp
  simp only [Standards.Sp80090a.leftmost, Standards.MSB, Standards.toList_first,
    toList_append_384, toList_append_256]
  exact List.take_left' (by simp)

private theorem rightmost_128_concat3 (b1 b2 b3 : Block128) :
    Standards.Sp80090a.rightmost (b1 ++ b2 ++ b3 : Vector Bool 384).toList 128 (by simp) = b3 := by
  apply Vector.toList_inj.mp
  simp only [Standards.Sp80090a.rightmost, Standards.LSB, Standards.toList_first, toList_append_384]
  have hlen : (b1.toList ++ b2.toList ++ b3.toList).length = 384 := by simp
  rw [hlen, show 384 - 128 = 256 by decide, List.drop_left' (by simp),
    List.take_of_length_le (by simp)]

/-- Explicit closed form of `Standards.Sp80090a.CTR_DRBG_Update` (SP 800-90A §10.2.1.2) for any
128-bit-block, 256-bit-key block cipher `enc` and any 384-bit `provided_data`. -/
theorem ctrDrbgUpdate_explicit (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (provided_data : Vector Bool 384) (K : Vector Bool 256) (V : Block128) :
    let inc := Standards.Sp80090a.increment (mkBlockCipher256 enc) c
    let v1 := inc V
    let v2 := inc v1
    let v3 := inc v2
    let temp : Vector Bool 384 :=
      Vector.zipWith (· ^^ ·) (enc K v1 ++ enc K v2 ++ enc K v3) provided_data
    Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c provided_data K V =
      (Standards.Sp80090a.leftmost temp.toList 256 (by simp),
        Standards.Sp80090a.rightmost temp.toList 128 (by simp)) := by
  intro inc v1 v2 v3 temp
  unfold Standards.Sp80090a.CTR_DRBG_Update
  dsimp only [mkBlockCipher256, Standards.Sp80090a.BlockCipher.seedlen]
  rw [whileShorter_three_blocks]
  have h1 : Standards.first 384
      ((enc K v1).toList ++ (enc K v2).toList ++ (enc K v3).toList) (by simp) =
      (enc K v1 ++ enc K v2 ++ enc K v3 : Vector Bool 384) :=
    leftmost_384_concat3 (enc K v1) (enc K v2) (enc K v3)
  have hxor :
      (Vector.zipWith (· ^^ ·)
        (Standards.first 384
          ((enc K v1).toList ++ (enc K v2).toList ++ (enc K v3).toList) (by simp))
        provided_data).toList = temp.toList :=
    congrArg (fun v => (Vector.zipWith (· ^^ ·) v provided_data).toList) h1
  apply Prod.ext <;> apply Vector.toList_inj.mp
  · change (Standards.Sp80090a.leftmost
        (Vector.zipWith (· ^^ ·)
          (Standards.first 384
            ((enc K v1).toList ++ (enc K v2).toList ++ (enc K v3).toList) (by simp))
          provided_data).toList 256 (by simp)).toList =
      (Standards.Sp80090a.leftmost temp.toList 256 (by simp)).toList
    simp only [Standards.Sp80090a.leftmost, Standards.MSB, Standards.toList_first, hxor]
  · change (Standards.Sp80090a.rightmost
        (Vector.zipWith (· ^^ ·)
          (Standards.first 384
            ((enc K v1).toList ++ (enc K v2).toList ++ (enc K v3).toList) (by simp))
          provided_data).toList 128 (by simp)).toList =
      (Standards.Sp80090a.rightmost temp.toList 128 (by simp)).toList
    simp only [Standards.Sp80090a.rightmost, Standards.LSB, Standards.toList_first, hxor]

/-- Equivalence of `Standards.Sp80090a.CTR_DRBG_Update` with `provided_data = 0^384`
(SP 800-90A §10.2.1.2) and the state-update step of `Cslib.CtrDrbg.step`. -/
theorem ctrDrbgUpdate_zeros_equiv (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (s : Cslib.CtrDrbg.State Block128) :
    let inc := Standards.Sp80090a.increment (mkBlockCipher256 enc) c
    let s' := (Cslib.CtrDrbg.step (stdCounter enc c) (toCslibCipher enc) s).2
    Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c (Standards.zeros 384)
        (toStdKey s.key) (inc s.v) =
      (toStdKey s'.key, s'.v) := by
  intro inc s'
  rw [ctrDrbgUpdate_explicit]
  simp only [xor_zeros_384, leftmost_256_concat3, rightmost_128_concat3, s', inc,
    Cslib.CtrDrbg.step, toCslibCipher, stdCounter, toStdKey]
  rfl

/-- Exact single-request equivalence (SP 800-90A §10.2.1.5.1, no DF, 1 block = 128 bits,
no additional input): for any 128-bit-block, 256-bit-key block cipher `enc`, any valid
counter width `c`, and any state `W` within `reseed_interval`,
`Standards.Sp80090a.CTR_DRBG_Generate_algorithm` matches `Cslib.CtrDrbg.step`. -/
theorem ctrDrbg_step_equiv_generate (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (reseed_interval : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc))
    (hr : W.reseed_counter ≤ reseed_interval) :
    Standards.Sp80090a.CTR_DRBG_Generate_algorithm (mkBlockCipher256 enc) c reseed_interval
        W 128 [] (Nat.zero_le _) =
      let r := Cslib.CtrDrbg.step (stdCounter enc c) (toCslibCipher enc) (ofStdState W)
      some (r.1, toStdState enc (W.reseed_counter + 1) r.2) := by
  rcases W with ⟨V, Key, rc⟩
  have hnot : ¬ rc > reseed_interval := Nat.not_lt.mpr hr
  unfold Standards.Sp80090a.CTR_DRBG_Generate_algorithm
  simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false]
  have hupd := ctrDrbgUpdate_zeros_equiv enc c (ofStdState (enc := enc) ⟨V, Key, rc⟩)
  simp only [ofStdState, toStdKey_ofStdKey] at hupd
  apply congrArg some
  apply Prod.ext
  · apply Vector.toList_inj.mp
    simp only [Standards.Sp80090a.leftmost, Standards.MSB, Standards.toList_first]
    rw [whileShorter_one_block]
    simp only [List.take_of_length_le (by simp : (enc Key _).toList.length ≤ 128),
      Cslib.CtrDrbg.step, toCslibCipher, stdCounter, ofStdState, toStdKey_ofStdKey]
    rfl
  · dsimp only [mkBlockCipher256, Standards.Sp80090a.BlockCipher.seedlen] at hupd ⊢
    rw [whileShorter_one_block, hupd]
    rfl

/-- Exact single-request equivalence against `Standards.Sp80090a.CTR_DRBG_Generate_algorithm_df`
(SP 800-90A §10.2.1.5.2) when `additional_input = []` (empty additional input bypasses `df`). -/
theorem ctrDrbg_step_equiv_generate_df (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (reseed_interval : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc))
    (hr : W.reseed_counter ≤ reseed_interval) :
    Standards.Sp80090a.CTR_DRBG_Generate_algorithm_df (mkBlockCipher256 enc) c reseed_interval
        W 128 [] (by decide) =
      let r := Cslib.CtrDrbg.step (stdCounter enc c) (toCslibCipher enc) (ofStdState W)
      some (r.1, toStdState enc (W.reseed_counter + 1) r.2) := by
  have heq :
      Standards.Sp80090a.CTR_DRBG_Generate_algorithm_df (mkBlockCipher256 enc) c reseed_interval
          W 128 [] (by decide) =
        Standards.Sp80090a.CTR_DRBG_Generate_algorithm (mkBlockCipher256 enc) c reseed_interval
          W 128 [] (Nat.zero_le _) := by
    rcases W with ⟨V, Key, rc⟩
    simp [Standards.Sp80090a.CTR_DRBG_Generate_algorithm_df,
      Standards.Sp80090a.CTR_DRBG_Generate_algorithm]
  rw [heq]
  exact ctrDrbg_step_equiv_generate enc c reseed_interval W hr

/-- Concrete instantiation of `ctrDrbg_step_equiv_generate` for `Standards.Sp80090a.AES_256`
with `ctr_len = blocklen = 128`. -/
theorem ctrDrbg_step_equiv_generate_AES256 (reseed_interval : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State Standards.Sp80090a.AES_256)
    (hr : W.reseed_counter ≤ reseed_interval) :
    Standards.Sp80090a.CTR_DRBG_Generate_algorithm Standards.Sp80090a.AES_256
        ⟨128, by decide⟩ reseed_interval W 128 [] (by decide) =
      let enc := Standards.Sp80090a.AES Standards.Fips197.AES_256
      let r := Cslib.CtrDrbg.step (stdCounter enc (fullBlockCtr enc))
        (toCslibCipher enc) (ofStdState (enc := enc) W)
      some (r.1, toStdState enc (W.reseed_counter + 1) r.2) :=
  ctrDrbg_step_equiv_generate (Standards.Sp80090a.AES Standards.Fips197.AES_256)
    (fullBlockCtr _) reseed_interval W hr

/-- Iterating `Standards.Sp80090a.CTR_DRBG_Generate_algorithm` for `T` one-block requests with
empty additional input, recording all `T + 1` working states and `T` outputs. -/
def stdGenerateRun (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (reseed_interval : ℕ) :
    (T : ℕ) → Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc) →
      Option (List (Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc)) × List Block128)
  | 0, W => some ([W], [])
  | T + 1, W => do
    let (out, W') ← Standards.Sp80090a.CTR_DRBG_Generate_algorithm (mkBlockCipher256 enc) c
      reseed_interval W 128 [] (Nat.zero_le _)
    let (states, outs) ← stdGenerateRun enc c reseed_interval T W'
    return (W :: states, out :: outs)

/-- Multi-request equivalence over `T` requests (SP 800-90A §10.2.1.5.1 iterated vs
`Cslib.CtrDrbg.run`): whenever `W.reseed_counter + T ≤ reseed_interval + 1`, all `T`
requests succeed and produce the exact sequence of working states and outputs of
`Cslib.CtrDrbg.run`. -/
theorem ctrDrbg_run_equiv_generate (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (reseed_interval T : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc))
    (hr : W.reseed_counter + T ≤ reseed_interval + 1) :
    let r := Cslib.CtrDrbg.run (stdCounter enc c) (toCslibCipher enc) T (ofStdState W)
    stdGenerateRun enc c reseed_interval T W =
      some (List.ofFn (fun j : Fin (T + 1) => toStdState enc (W.reseed_counter + j.val) (r.state j)),
        List.ofFn r.out) := by
  induction T generalizing W with
  | zero =>
    simp [stdGenerateRun, Cslib.CtrDrbg.run]
  | succ T ih =>
    have hr0 : W.reseed_counter ≤ reseed_interval := by omega
    have hstep := ctrDrbg_step_equiv_generate enc c reseed_interval W hr0
    set p := Cslib.CtrDrbg.step (stdCounter enc c) (toCslibCipher enc) (ofStdState W)
    set W' := toStdState enc (W.reseed_counter + 1) p.2
    have hr' : W'.reseed_counter + T ≤ reseed_interval + 1 := by
      simp only [W', toStdState]; omega
    have hih := ih W' hr'
    simp only [W', ofStdState_toStdState] at hih
    unfold stdGenerateRun
    rw [hstep]
    simp only [Bind.bind, Option.bind, Pure.pure]
    dsimp only [p, W'] at hih ⊢
    rw [hih]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · conv_rhs => rw [List.ofFn_succ]
      simp only [Fin.val_zero, Nat.add_zero, Cslib.CtrDrbg.run, Fin.cons_zero,
        toStdState_ofStdState, List.cons.injEq, true_and]
      congr 1
      funext j
      simp only [Fin.val_succ, Fin.cons_succ, toStdState]
      congr 1
      omega
    · conv_rhs => rw [List.ofFn_succ]
      simp [Cslib.CtrDrbg.run]

/-- Concrete multi-request equivalence for `Standards.Sp80090a.AES_256` with `ctr_len = 128`. -/
theorem ctrDrbg_run_equiv_generate_AES256 (reseed_interval T : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State Standards.Sp80090a.AES_256)
    (hr : W.reseed_counter + T ≤ reseed_interval + 1) :
    let enc := Standards.Sp80090a.AES Standards.Fips197.AES_256
    let r := Cslib.CtrDrbg.run (stdCounter enc (fullBlockCtr enc)) (toCslibCipher enc) T
      (ofStdState (enc := enc) W)
    stdGenerateRun enc (fullBlockCtr enc) reseed_interval T W =
      some (List.ofFn (fun j : Fin (T + 1) => toStdState enc (W.reseed_counter + j.val) (r.state j)),
        List.ofFn r.out) :=
  ctrDrbg_run_equiv_generate (Standards.Sp80090a.AES Standards.Fips197.AES_256)
    (fullBlockCtr _) reseed_interval T W hr

/-- No-DF, empty-personalization instantiation (SP 800-90A §10.2.1.3.1) maps 384-bit entropy
inputs bijectively onto `Cslib.CtrDrbg.State Block128` (justifying the uniform initial state
assumption in `Cslib.CtrDrbg.nextOutput` for a uniform full-entropy seed). -/
theorem ctrDrbg_instantiate_noPersonalization_bijective
    (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc)) :
    Function.Bijective (fun entropy : Vector Bool 384 =>
      ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG_Instantiate_algorithm (mkBlockCipher256 enc) c
          entropy [] (Nat.zero_le _))) := by
  set inc := Standards.Sp80090a.increment (mkBlockCipher256 enc) c
  set K0 : Vector Bool 256 := Standards.zeros 256
  set V0 : Block128 := Standards.zeros 128
  set mask : Vector Bool 384 :=
    enc K0 (inc V0) ++ enc K0 (inc (inc V0)) ++ enc K0 (inc (inc (inc V0)))
  have hpad : Standards.Sp80090a.padded (mkBlockCipher256 enc) [] (Nat.zero_le _) =
      Standards.zeros 384 := by
    apply Vector.toList_inj.mp
    unfold Standards.Sp80090a.padded
    simp only [Standards.Sp80090a.BlockCipher.seedlen, List.length_nil,
      show (0 : ℕ) < 128 + 256 by decide, ↓reduceDIte, Vector.toList_cast, Vector.toList_append,
      Standards.toList_first, List.take_nil, List.nil_append, Nat.sub_zero]
  have hxor_inv : ∀ (a b : Vector Bool 384),
      Vector.zipWith (· ^^ ·) a (Vector.zipWith (· ^^ ·) a b) = b := by
    intro a b; ext i hi; simp
  have heval : ∀ (entropy : Vector Bool 384),
      let W := Standards.Sp80090a.CTR_DRBG_Instantiate_algorithm (mkBlockCipher256 enc) c
        entropy [] (Nat.zero_le _)
      (toStdKey (ofStdState (enc := enc) W).key ++ (ofStdState (enc := enc) W).v : Vector Bool 384) =
        Vector.zipWith (· ^^ ·) mask entropy := by
    intro entropy
    unfold Standards.Sp80090a.CTR_DRBG_Instantiate_algorithm
    rw [hpad]
    have hx0 : Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384) = entropy :=
      xor_zeros_384 entropy
    have hupd := ctrDrbgUpdate_explicit enc c entropy K0 V0
    dsimp only [inc, K0, V0, mask] at hupd ⊢
    set upd := Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c
      (Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384)) K0 V0
    have hupd' : upd =
        (Standards.Sp80090a.leftmost (Vector.zipWith (· ^^ ·) mask entropy).toList 256 (by simp),
          Standards.Sp80090a.rightmost (Vector.zipWith (· ^^ ·) mask entropy).toList 128 (by simp)) := by
      change Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c
        (Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384)) K0 V0 = _
      rw [hx0]
      exact hupd
    change (toStdKey (ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG.State.mk upd.2 upd.1 1)).key ++
      (ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG.State.mk upd.2 upd.1 1)).v : Vector Bool 384) =
      Vector.zipWith (· ^^ ·) mask entropy
    rw [hupd']
    simp only [ofStdState, toStdKey_ofStdKey]
    apply Vector.toList_inj.mp
    simp only [toList_append_256_128, Standards.Sp80090a.leftmost, Standards.Sp80090a.rightmost,
      Standards.MSB, Standards.LSB, Standards.toList_first, Vector.length_toList]
    rw [show 384 - 128 = 256 by decide,
      List.take_of_length_le (l := (Vector.zipWith (· ^^ ·) mask entropy).toList.drop 256) (by simp),
      List.take_append_drop]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s => Vector.zipWith (· ^^ ·) mask (toStdKey s.key ++ s.v), ?_, ?_⟩
  · intro entropy
    dsimp only
    rw [heval entropy, hxor_inv]
  · intro s
    have h1 := heval (Vector.zipWith (· ^^ ·) mask (toStdKey s.key ++ s.v))
    rw [hxor_inv] at h1
    rcases s with ⟨⟨k1, k2⟩, v⟩
    have hlist := congrArg Vector.toList h1
    simp only [toList_append_256_128, toStdKey, toList_append_256] at hlist
    set outSt := ofStdState (enc := enc)
      (Standards.Sp80090a.CTR_DRBG_Instantiate_algorithm (mkBlockCipher256 enc) c
        (Vector.zipWith (· ^^ ·) mask (toStdKey (k1, k2) ++ v)) [] (Nat.zero_le _))
    change outSt = ⟨(k1, k2), v⟩
    have hlist' : outSt.key.1.toList ++ outSt.key.2.toList ++ outSt.v.toList =
        k1.toList ++ k2.toList ++ v.toList := hlist
    have ⟨h12, hv⟩ := List.append_inj hlist' (by simp)
    have ⟨hk1, hk2⟩ := List.append_inj h12 (by simp)
    rcases outSt with ⟨⟨k1', k2'⟩, v'⟩
    simp only at hk1 hk2 hv
    rw [Vector.toList_inj.mp hk1, Vector.toList_inj.mp hk2, Vector.toList_inj.mp hv]

/-- Boundary witness (RFC 8017 Section 5.1.1 Step 1): `RSAEP` rejects `m ≥ P.n` with `none`,
whereas `Cslib.Crypto.rsaEval` is a total modular exponentiation (`m ^ e % N`). -/
theorem rsaep_out_of_range_witness (P : Standards.Rfc8017.PublicKey) {m : ℕ} (hm : P.n.val ≤ m) :
    Standards.Rfc8017.RSAEP P m = none := by
  unfold Standards.Rfc8017.RSAEP
  simp [Nat.not_lt.mpr hm]

/-- Boundary witness (RFC 8017 Section 5.1.2 Step 1): `RSADP` rejects `c ≥ K.n` with `none`,
whereas `Cslib.Crypto.rsaInvert` and `Cslib.Crypto.RSACRTKey.invert` are total functions. -/
theorem rsadp_out_of_range_witness (K : Standards.Rfc8017.PrivateKey) {c : ℕ} (hc : K.n ≤ c) :
    Standards.Rfc8017.RSADP K c = none := by
  unfold Standards.Rfc8017.RSADP
  simp [Nat.not_lt.mpr hc]

/-- No-DF, empty-additional-input reseeding (SP 800-90A §10.2.1.4.1) maps 384-bit entropy
inputs bijectively onto `Cslib.CtrDrbg.State Block128` for any prior working state `W`,
resetting `reseed_counter` to `1`. -/
theorem ctrDrbg_reseed_noAdditional_bijective
    (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc)) :
    (∀ entropy : Vector Bool 384,
      (Standards.Sp80090a.CTR_DRBG_Reseed_algorithm (mkBlockCipher256 enc) c W
        entropy [] (Nat.zero_le _)).reseed_counter = 1) ∧
    Function.Bijective (fun entropy : Vector Bool 384 =>
      ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG_Reseed_algorithm (mkBlockCipher256 enc) c W
          entropy [] (Nat.zero_le _))) := by
  refine ⟨fun _ => rfl, ?_⟩
  set inc := Standards.Sp80090a.increment (mkBlockCipher256 enc) c
  set mask : Vector Bool 384 :=
    enc W.Key (inc W.V) ++ enc W.Key (inc (inc W.V)) ++ enc W.Key (inc (inc (inc W.V)))
  have hpad : Standards.Sp80090a.padded (mkBlockCipher256 enc) [] (Nat.zero_le _) =
      Standards.zeros 384 := by
    apply Vector.toList_inj.mp
    unfold Standards.Sp80090a.padded
    simp only [Standards.Sp80090a.BlockCipher.seedlen, List.length_nil,
      show (0 : ℕ) < 128 + 256 by decide, ↓reduceDIte, Vector.toList_cast, Vector.toList_append,
      Standards.toList_first, List.take_nil, List.nil_append, Nat.sub_zero]
  have hxor_inv : ∀ (a b : Vector Bool 384),
      Vector.zipWith (· ^^ ·) a (Vector.zipWith (· ^^ ·) a b) = b := by
    intro a b; ext i hi; simp
  have heval : ∀ (entropy : Vector Bool 384),
      let W' := Standards.Sp80090a.CTR_DRBG_Reseed_algorithm (mkBlockCipher256 enc) c W
        entropy [] (Nat.zero_le _)
      (toStdKey (ofStdState (enc := enc) W').key ++ (ofStdState (enc := enc) W').v :
          Vector Bool 384) = Vector.zipWith (· ^^ ·) mask entropy := by
    intro entropy
    unfold Standards.Sp80090a.CTR_DRBG_Reseed_algorithm
    rw [hpad]
    have hx0 : Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384) = entropy :=
      xor_zeros_384 entropy
    have hupd := ctrDrbgUpdate_explicit enc c entropy W.Key W.V
    dsimp only [inc, mask] at hupd ⊢
    set upd := Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c
      (Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384)) W.Key W.V
    have hupd' : upd =
        (Standards.Sp80090a.leftmost (Vector.zipWith (· ^^ ·) mask entropy).toList 256 (by simp),
          Standards.Sp80090a.rightmost (Vector.zipWith (· ^^ ·) mask entropy).toList 128 (by simp)) := by
      change Standards.Sp80090a.CTR_DRBG_Update (mkBlockCipher256 enc) c
        (Vector.zipWith (· ^^ ·) entropy (Standards.zeros 384)) W.Key W.V = _
      rw [hx0]
      exact hupd
    change (toStdKey (ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG.State.mk upd.2 upd.1 1)).key ++
      (ofStdState (enc := enc)
        (Standards.Sp80090a.CTR_DRBG.State.mk upd.2 upd.1 1)).v : Vector Bool 384) =
      Vector.zipWith (· ^^ ·) mask entropy
    rw [hupd']
    simp only [ofStdState, toStdKey_ofStdKey]
    apply Vector.toList_inj.mp
    simp only [toList_append_256_128, Standards.Sp80090a.leftmost, Standards.Sp80090a.rightmost,
      Standards.MSB, Standards.LSB, Standards.toList_first, Vector.length_toList]
    rw [show 384 - 128 = 256 by decide,
      List.take_of_length_le (l := (Vector.zipWith (· ^^ ·) mask entropy).toList.drop 256) (by simp),
      List.take_append_drop]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s => Vector.zipWith (· ^^ ·) mask (toStdKey s.key ++ s.v), ?_, ?_⟩
  · intro entropy
    dsimp only
    rw [heval entropy, hxor_inv]
  · intro s
    have h1 := heval (Vector.zipWith (· ^^ ·) mask (toStdKey s.key ++ s.v))
    rw [hxor_inv] at h1
    rcases s with ⟨⟨k1, k2⟩, v⟩
    have hlist := congrArg Vector.toList h1
    simp only [toList_append_256_128, toStdKey, toList_append_256] at hlist
    set outSt := ofStdState (enc := enc)
      (Standards.Sp80090a.CTR_DRBG_Reseed_algorithm (mkBlockCipher256 enc) c W
        (Vector.zipWith (· ^^ ·) mask (toStdKey (k1, k2) ++ v)) [] (Nat.zero_le _))
    change outSt = ⟨(k1, k2), v⟩
    have hlist' : outSt.key.1.toList ++ outSt.key.2.toList ++ outSt.v.toList =
        k1.toList ++ k2.toList ++ v.toList := hlist
    have ⟨h12, hv⟩ := List.append_inj hlist' (by simp)
    have ⟨hk1, hk2⟩ := List.append_inj h12 (by simp)
    rcases outSt with ⟨⟨k1', k2'⟩, v'⟩
    simp only at hk1 hk2 hv
    rw [Vector.toList_inj.mp hk1, Vector.toList_inj.mp hk2, Vector.toList_inj.mp hv]

/-- Boundary witness (SP 800-90A §10.2.1.5.1 Step 1): once `reseed_counter > reseed_interval`,
`Standards.Sp80090a.CTR_DRBG_Generate_algorithm` returns `none` (reseed required), whereas
`Cslib.CtrDrbg.step` does not track `reseed_counter`. -/
theorem ctrDrbg_generate_reseed_required_witness (enc : Vector Bool 256 → Block128 → Block128)
    (c : Standards.Sp80090a.CounterLength (mkBlockCipher256 enc))
    (reseed_interval : ℕ)
    (W : Standards.Sp80090a.CTR_DRBG.State (mkBlockCipher256 enc))
    (hgt : reseed_interval < W.reseed_counter) :
    Standards.Sp80090a.CTR_DRBG_Generate_algorithm (mkBlockCipher256 enc) c reseed_interval
      W 128 [] (Nat.zero_le _) = none := by
  unfold Standards.Sp80090a.CTR_DRBG_Generate_algorithm
  simp [hgt]

/-! ## Section 6: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `os2ip_equiv` and `i2osp_equiv` (in-range and overflow boundary). -/
example :
    Standards.Rfc8017.OS2IP (toStdBytes [0x01, 0x00]) = 256 ∧
    (Cslib.Crypto.i2osp 2 256).map toStdBytes = (Standards.Rfc8017.I2OSP 256 2).map Vector.toList ∧
    (Cslib.Crypto.i2osp 2 65536).map toStdBytes = none := by
  exact ⟨by rw [os2ip_equiv]; decide, i2osp_equiv 256 2, by simp⟩

/-- Non-vacuity witness for `mgf1SHA256_equiv` and `mgf1SHA512_equiv` on `"abc"` at lengths
`0` and `40`. -/
example :
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes [0x61, 0x62, 0x63]) 40 =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA256 [0x61, 0x62, 0x63] 40)) ∧
    Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes (toStdBytes [0x61, 0x62, 0x63]) 0 =
      some (toStdFixedBytes (Cslib.Crypto.MGF1.mgf1SHA512 [0x61, 0x62, 0x63] 0)) :=
  ⟨mgf1SHA256_equiv [0x61, 0x62, 0x63] 40 (by decide) (by decide),
   mgf1SHA512_equiv [0x61, 0x62, 0x63] 0 (by decide) (by decide)⟩

/-- Direct non-vacuity instantiation of `rsadp_desc_crtKey_equiv` with concrete odd primes
`p = 11, q = 13, e = 7, d = 103` (`N = 143`, `φ(N) = 120`, `7 * 103 = 721 ≡ 1 [MOD 120]`). -/
example :
    let desc : Cslib.Crypto.RSADesc :=
      ⟨11, 13, 7, 103, by decide, by decide, by decide, by decide, by decide⟩
    Standards.Rfc8017.KeyPair (stdPublicKeyOfDesc desc) (stdPrivateKeyFirstOfDesc desc (by decide)) ∧
    Standards.Rfc8017.KeyPair (stdPublicKeyOfDesc desc)
      (.second (stdSecondFormOfDesc desc (by decide) (by decide))) ∧
    Standards.Rfc8017.RSADP (.second (stdSecondFormOfDesc desc (by decide) (by decide))) 42 =
      some (desc.crtKey.invert 42) := by
  let desc : Cslib.Crypto.RSADesc :=
    ⟨11, 13, 7, 103, by decide, by decide, by decide, by decide, by decide⟩
  have h := rsadp_desc_crtKey_equiv desc (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, (h.2.2 42 (by decide)).1⟩

/-- Direct non-vacuity instantiation of `ctrDrbg_step_equiv_generate_AES256` and
`ctrDrbg_run_equiv_generate_AES256` with `reseed_interval = 2^48`, `reseed_counter = 1`, `T = 4`,
and `SplitHop.lean`'s `chainProg` parameterized by `stdCounter`. -/
example :
    let enc := Standards.Sp80090a.AES Standards.Fips197.AES_256
    let W : Standards.Sp80090a.CTR_DRBG.State Standards.Sp80090a.AES_256 :=
      ⟨Standards.zeros 128, Standards.zeros 256, 1⟩
    let r1 := Cslib.CtrDrbg.step (stdCounter enc (fullBlockCtr enc))
      (toCslibCipher enc) (ofStdState (enc := enc) W)
    let r4 := Cslib.CtrDrbg.run (stdCounter enc (fullBlockCtr enc))
      (toCslibCipher enc) 4 (ofStdState (enc := enc) W)
    Standards.Sp80090a.CTR_DRBG_Generate_algorithm Standards.Sp80090a.AES_256
        ⟨128, by decide⟩ (2 ^ 48) W 128 [] (by decide) =
      some (r1.1, toStdState enc 2 r1.2) ∧
    stdGenerateRun enc (fullBlockCtr enc) (2 ^ 48) 4 W =
      some (List.ofFn (fun j : Fin 5 => toStdState enc (1 + j.val) (r4.state j)),
        List.ofFn r4.out) :=
  ⟨ctrDrbg_step_equiv_generate_AES256 (2 ^ 48) ⟨Standards.zeros 128, Standards.zeros 256, 1⟩
      (by decide),
   ctrDrbg_run_equiv_generate_AES256 (2 ^ 48) 4 ⟨Standards.zeros 128, Standards.zeros 256, 1⟩
      (by decide)⟩

/-- Direct non-vacuity witness showing `stdCounter` plugs into `Cslib.CtrDrbg.chainProg`
(`SplitHop.lean`). -/
example :
    let enc := Standards.Sp80090a.AES Standards.Fips197.AES_256
    let s₀ : Cslib.CtrDrbg.State Block128 :=
      ⟨(Standards.zeros 128, Standards.zeros 128), Standards.zeros 128⟩
    ∃ p, p = Cslib.CtrDrbg.chainProg (spec := fun _ : PEmpty => PEmpty)
      (stdCounter enc (fullBlockCtr enc)) 4 s₀ :=
  ⟨_, rfl⟩

end SpecEquiv.Sp80090aCtrDrbgRfc8017Mgf1
