/-
Specification equivalence between `CslibFrontier/Crypto/Protocols/HashSig/`
(`Common.lean`, `WOTSPlus.lean`, `XMSS.lean`, `LMOTS.lean`, `LMS.lean`) and the
normative reference specifications `Standards.Rfc8391` (RFC 8391: XMSS / WOTS+ /
XMSS^MT) and `Standards.Rfc8554` (RFC 8554: LM-OTS / LMS / HSS).

Upstream reference attribution:
`Standards.Basic`, `Standards.Fips180`, `Standards.Fips202`, `Standards.Rfc8391`,
and `Standards.Rfc8554` are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed `MIT OR CC0-1.0`).
-/

import CslibFrontier.Crypto.Protocols.HashSig.XMSS
import CslibFrontier.Crypto.Protocols.HashSig.LMS
import Standards.Basic.Lemmas
import Standards.Rfc8391
import Standards.Rfc8391.Lemmas
import Standards.Rfc8554
import Standards.Rfc8554.Lemmas

namespace SpecEquiv.Rfc8391XmssRfc8554Lms

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.HashSig
open scoped Standards

/-! ## Section 1: Shared Byte, Integer, XOR, and Bit-Slicing Bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `List Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to `List Cslib.Crypto.Byte`. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

/-- Convert an `n`-byte `List Cslib.Crypto.Byte` to `Vector Standards.Byte n`. -/
def toStdVec (n : ℕ) (bs : List Cslib.Crypto.Byte) (h : bs.length = n) :
    Vector Standards.Byte n :=
  ⟨(toStdBytes bs).toArray, by simp [toStdBytes, h]⟩

/-- Convert a `Vector Standards.Byte n` to `List Cslib.Crypto.Byte`. -/
def ofStdVec {n : ℕ} (v : Vector Standards.Byte n) : List Cslib.Crypto.Byte :=
  ofStdBytes v.toList

/-- Convert a `FixedBytes n` to `Vector Standards.Byte n`. -/
def toStdFixedBytes {n : ℕ} (x : FixedBytes n) : Vector Standards.Byte n :=
  Vector.ofFn fun i => toStdByte (x i)

/-- Convert a `Vector Standards.Byte n` to `FixedBytes n`. -/
def ofStdFixedBytes {n : ℕ} (v : Vector Standards.Byte n) : FixedBytes n :=
  fun i => ofStdByte v[i]

@[simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    ofStdByte (toStdByte b) = b := by
  ext; simp [ofStdByte, toStdByte]

@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) :
    toStdByte (ofStdByte b) = b := by
  apply BitVec.eq_of_toNat_eq; simp [ofStdByte, toStdByte]

@[simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [ofStdBytes, toStdBytes, List.map_cons, ofStdByte_toStdByte]
    exact congrArg (b :: ·) ih

@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [toStdBytes, ofStdBytes, List.map_cons, toStdByte_ofStdByte]
    exact congrArg (b :: ·) ih

theorem toStdBytes_injective : Function.Injective toStdBytes :=
  Function.LeftInverse.injective ofStdBytes_toStdBytes

theorem ofStdBytes_injective : Function.Injective ofStdBytes :=
  Function.LeftInverse.injective toStdBytes_ofStdBytes

@[simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem length_ofStdBytes (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length := by
  simp [ofStdBytes]

@[simp] theorem length_ofStdVec {n : ℕ} (v : Vector Standards.Byte n) :
    (ofStdVec v).length = n := by
  simp [ofStdVec]

@[simp] theorem toStdBytes_append (a b : List Cslib.Crypto.Byte) :
    toStdBytes (a ++ b) = toStdBytes a ++ toStdBytes b := by
  simp [toStdBytes]

@[simp] theorem ofStdBytes_append (a b : Standards.Bytes) :
    ofStdBytes (a ++ b) = ofStdBytes a ++ ofStdBytes b := by
  simp [ofStdBytes]

@[simp] theorem toList_toStdVec (n : ℕ) (bs : List Cslib.Crypto.Byte) (h : bs.length = n) :
    (toStdVec n bs h).toList = toStdBytes bs := by
  simp [toStdVec]

@[simp] theorem toStdBytes_ofStdVec {n : ℕ} (v : Vector Standards.Byte n) :
    toStdBytes (ofStdVec v) = v.toList := by
  simp [ofStdVec]

@[simp] theorem toStdVec_ofStdVec {n : ℕ} (v : Vector Standards.Byte n)
    (h : (ofStdVec v).length = n := length_ofStdVec v) :
    toStdVec n (ofStdVec v) h = v := by
  apply Vector.toList_inj.mp; simp

@[simp] theorem ofStdVec_toStdVec {n : ℕ} (bs : List Cslib.Crypto.Byte) (h : bs.length = n) :
    ofStdVec (toStdVec n bs h) = bs := by
  simp [ofStdVec]

@[simp] theorem toList_ofStdFixedBytes {n : ℕ} (v : Vector Standards.Byte n) :
    (ofStdFixedBytes v).toList = ofStdVec v := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [FixedBytes.toList, ofStdFixedBytes, ofStdVec, ofStdBytes]

@[simp] theorem toStdFixedBytes_ofStdFixedBytes {n : ℕ} (v : Vector Standards.Byte n) :
    toStdFixedBytes (ofStdFixedBytes v) = v := by
  ext i hi; simp [toStdFixedBytes, ofStdFixedBytes]

@[simp] theorem ofStdFixedBytes_toStdFixedBytes {n : ℕ} (x : FixedBytes n) :
    ofStdFixedBytes (toStdFixedBytes x) = x := by
  funext i; simp [toStdFixedBytes, ofStdFixedBytes]

@[simp] theorem toList_toStdFixedBytes {n : ℕ} (x : FixedBytes n) :
    (toStdFixedBytes x).toList = toStdBytes x.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [toStdFixedBytes, toStdBytes, FixedBytes.toList]

theorem toStdBytes_flatten (xss : List (List Cslib.Crypto.Byte)) :
    toStdBytes xss.flatten = (xss.map toStdBytes).flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [ih]

private theorem flatten_ofFn_length {α : Type*} {m n : ℕ}
    (f : Fin m → List α) (hf : ∀ i, (f i).length = n) :
    (List.ofFn f).flatten.length = m * n := by
  rw [List.length_flatten]
  have hmap : (List.ofFn f).map List.length = List.replicate m n :=
    List.ext_getElem (by simp) fun i hi _ => by simp [hf]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem flatten_ofFn_getElem {α : Type*} {m n : ℕ}
    (f : Fin m → List α) (hf : ∀ i, (f i).length = n)
    (j : ℕ) (hj : j < m * n) :
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj
    (List.ofFn f).flatten[j]'(by rw [flatten_ofFn_length f hf]; exact hj) =
      (f ⟨j / n, (Nat.div_lt_iff_lt_mul hn).mpr hj⟩)[j % n]'(by rw [hf]; exact Nat.mod_lt j hn) := by
  intro hn
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.getElem_append]
    by_cases hlt : j < n
    · have hd : j / n = 0 := Nat.div_eq_of_lt hlt
      have hm : j % n = j := Nat.mod_eq_of_lt hlt
      simp only [hf, hlt, ↓reduceDIte]
      have hfin : (⟨j / n, (Nat.div_lt_iff_lt_mul hn).mpr hj⟩ : Fin (m + 1)) = 0 := Fin.ext hd
      rw [hfin]; congr 1; exact hm.symm
    · have hge : n ≤ j := by omega
      simp only [hf, hlt, ↓reduceDIte]
      have hj' : j - n < m * n := by rw [Nat.succ_mul] at hj; omega
      have hrec := ih (fun i => f i.succ) (fun i => hf i.succ) (j - n) hj'
      have hd : j / n = (j - n) / n + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_div_right _ hn]
      have hm : j % n = (j - n) % n := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      have hfin : (⟨j / n, (Nat.div_lt_iff_lt_mul hn).mpr hj⟩ : Fin (m + 1)) =
          (⟨(j - n) / n, (Nat.div_lt_iff_lt_mul hn).mpr hj'⟩ : Fin m).succ := Fin.ext hd
      rw [hfin]
      simpa only [hm] using hrec

theorem ofStdVec_flatten {k n : ℕ} (v : Vector (Vector Standards.Byte n) k) :
    (List.ofFn (fun i : Fin k => ofStdVec v[i])).flatten = ofStdVec v.flatten := by
  apply toStdBytes_injective
  rw [toStdBytes_flatten, toStdBytes_ofStdVec]
  have hsub : (List.ofFn (fun i : Fin k => ofStdVec v[i])).map toStdBytes =
      List.ofFn (fun i : Fin k => v[i].toList) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hsub]
  refine List.ext_getElem (by rw [flatten_ofFn_length (n := n) _ (fun _ => by simp), Vector.length_toList])
    fun idx hidx₁ hidx₂ => ?_
  rw [Vector.length_toList] at hidx₂
  rw [flatten_ofFn_getElem (fun i : Fin k => v[i].toList) (fun _ => by simp) idx hidx₂]
  simp [Vector.getElem_flatten]

/-- `os2ip` on `List Byte` equals `Standards.natOfBytesBE` on `toStdBytes`. -/
theorem os2ip_eq_natOfBytesBE (bs : List Cslib.Crypto.Byte) :
    os2ip bs = Standards.natOfBytesBE (toStdBytes bs) := by
  have hrev : ∀ xs : List Cslib.Crypto.Byte,
      os2ip xs.reverse = Standards.natOfBytesLE (toStdBytes xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.reverse_cons, os2ip_append, ih]
      simp only [toStdBytes, List.map_cons, Standards.natOfBytesLE, List.foldr_cons,
        List.length_singleton, Nat.pow_one, os2ip_cons, os2ip_nil, List.length_nil,
        Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      have hb : (toStdByte b).toNat = b.val := by simp [toStdByte]
      omega
  have := hrev bs.reverse
  simpa [Standards.natOfBytesBE, toStdBytes, List.map_reverse] using this

/-- `natToFixedBytesBE` agrees byte-for-byte with `Standards.bytesBE` on `[0, 2 ^ (8 * k))`. -/
theorem toStdBytes_natToFixedBytesBE {k x : ℕ} (hx : x < 2 ^ (8 * k)) :
    toStdBytes (natToFixedBytesBE k x).toList =
      (Standards.bytesBE (BitVec.ofNatLT x hx)).toList := by
  have hlt256 : x < 256 ^ k := by simpa only [Nat.pow_mul] using hx
  have h1 : Standards.natOfBytesBE (toStdBytes (natToFixedBytesBE k x).toList) = x := by
    rw [← os2ip_eq_natOfBytesBE, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hlt256]
  have hv := Standards.Rfc8554.bytesBE_natOfBytesBE
    (toStdVec k (natToFixedBytesBE k x).toList (FixedBytes.length_toList _))
  have hv2 : Standards.bytesBE (BitVec.ofNat (8 * k) x) =
      toStdVec k (natToFixedBytesBE k x).toList (FixedBytes.length_toList _) := by
    simpa only [toList_toStdVec, h1] using hv
  have hbv : BitVec.ofNat (8 * k) x = BitVec.ofNatLT x hx :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hx])
  rw [hbv] at hv2
  simpa only [toList_toStdVec] using (congrArg Vector.toList hv2).symm

/-- `u16Bytes` agrees with `Standards.Rfc8554.u16str`. -/
theorem u16Bytes_equiv (x : Fin (2 ^ 16)) :
    toStdBytes (u16Bytes x) = (Standards.Rfc8554.u16str x.val x.isLt).toList :=
  toStdBytes_natToFixedBytesBE x.isLt

/-- `u32Bytes` agrees with `Standards.Rfc8554.u32str`. -/
theorem u32Bytes_equiv (x : Fin (2 ^ 32)) :
    toStdBytes (u32Bytes x) = (Standards.Rfc8554.u32str x.val x.isLt).toList :=
  toStdBytes_natToFixedBytesBE x.isLt

/-- `natToFixedBytesBE` agrees with `Standards.Rfc8391.toByte`. -/
theorem toByte_equiv {k x : ℕ} (hx : x < 2 ^ (8 * k)) :
    toStdBytes (natToFixedBytesBE k x).toList = (Standards.Rfc8391.toByte x k hx).toList :=
  toStdBytes_natToFixedBytesBE hx

/-- Byte-wise XOR matches `Standards` vector XOR. -/
theorem toStdBytes_xorBytes {n : ℕ} {a b : List Cslib.Crypto.Byte}
    (ha : a.length = n) (hb : b.length = n) :
    toStdBytes (xorBytes a b) = (toStdVec n a ha ^^^ toStdVec n b hb).toList := by
  have hlen : (toStdBytes (xorBytes a b)).length = (toStdVec n a ha ^^^ toStdVec n b hb).toList.length := by
    rw [length_toStdBytes, xorBytes_length, ha, hb, min_self, Vector.length_toList]
  refine List.ext_getElem hlen fun i hi _ => ?_
  have hi_n : i < n := by rw [length_toStdBytes, xorBytes_length, ha, hb, min_self] at hi; exact hi
  simp only [toStdBytes, xorBytes, List.getElem_map, List.getElem_zipWith]
  change toStdByte (xorByte (a[i]'(by omega)) (b[i]'(by omega))) =
    (Vector.zipWith (· ^^^ ·) (toStdVec n a ha) (toStdVec n b hb))[i]'hi_n
  rw [Vector.getElem_zipWith]
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte, xorByte, toStdVec, toStdBytes, BitVec.toNat_xor]

/-- `binaryValue` equals `Standards.natOfBitsMsb`. -/
theorem binaryValue_eq_natOfBitsMsb (bits : List Bool) :
    binaryValue bits = Standards.natOfBitsMsb bits := by
  have hrev : ∀ xs : List Bool, binaryValue xs.reverse = Standards.natOfBitsLsb xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.reverse_cons, binaryValue_append, ih]
      simp only [Standards.natOfBitsLsb, List.foldr_cons, List.length_singleton, Nat.pow_one]
      cases b <;> simp [binaryValue] <;> omega
  simpa [Standards.natOfBitsMsb] using hrev bits.reverse

/-- `byteBitsBE` matches `Standards.bitsMsb`. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    byteBitsBE b = (Standards.bitsMsb (toStdByte b)).toList := by
  refine binaryValue_injective_of_length_eq ?_ ?_
  · simp [byteBitsBE, length_binaryWord b.isLt]
  · rw [byteBitsBE, binaryValue_binaryWord, binaryValue_eq_natOfBitsMsb]
    simp [Standards.natOfBitsMsb, Standards.bitsMsb, Standards.natOfBitsLsb_bitsLsb, toStdByte]

/-- `bytesToBitsBE` matches `Standards.bitsOfBytesMsb`. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (bs : List Cslib.Crypto.Byte) :
    bytesToBitsBE bs = Standards.bitsOfBytesMsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToBitsBE, toStdBytes, List.map_cons, Standards.bitsOfBytesMsb_cons,
      byteBitsBE_eq_bitsMsb, ih]

/-- Closed-form arithmetic formula for `SLHDSA.base2b`: each `b`-bit digit equals the
corresponding leading base-`2^b` digit of `Standards.natOfBytesBE (toStdBytes xs)`. -/
theorem base2b_val_eq_div_mod {b outLen : ℕ} {xs : List Cslib.Crypto.Byte}
    (hin : SLHDSA.Base2bInput xs b outLen) (i : Fin outLen) :
    (SLHDSA.base2b xs b outLen hin i).val =
      Standards.natOfBytesBE (toStdBytes xs) / 2 ^ (8 * xs.length - b * (i.val + 1)) % 2 ^ b := by
  have hbits_le : outLen * b ≤ 8 * xs.length :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mp hin
  have hi_le : (i.val + 1) * b ≤ 8 * xs.length :=
    (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)).trans hbits_le
  have hi_le' : b * (i.val + 1) ≤ 8 * xs.length := by rwa [Nat.mul_comm] at hi_le
  have hlen : (bytesToBitsBE xs).length = 8 * xs.length := length_bytesToBitsBE xs
  have hval : binaryValue (bytesToBitsBE xs) = Standards.natOfBytesBE (toStdBytes xs) := by
    rw [binaryValue_eq_natOfBitsMsb, bytesToBitsBE_eq_bitsOfBytesMsb,
      Standards.natOfBitsMsb_bitsOfBytesMsb]
  have hchunk_len : (((bytesToBitsBE xs).drop (i.val * b)).take b).length = b :=
    SLHDSA.length_base2b_chunk xs b outLen hin i
  have hprefix_split : bytesToBitsBE xs = (bytesToBitsBE xs).take (i.val * b) ++
      (((bytesToBitsBE xs).drop (i.val * b)).take b ++
        ((bytesToBitsBE xs).drop (i.val * b)).drop b) := by
    rw [List.take_append_drop, List.take_append_drop]
  have htail_len : (((bytesToBitsBE xs).drop (i.val * b)).drop b).length =
      8 * xs.length - b * (i.val + 1) := by
    rw [List.length_drop, List.length_drop, hlen]
    have : i.val * b + b = b * (i.val + 1) := by rw [Nat.mul_succ, Nat.mul_comm]
    omega
  have hchunk_lt : binaryValue (((bytesToBitsBE xs).drop (i.val * b)).take b) < 2 ^ b := by
    simpa only [hchunk_len] using binaryValue_lt_two_pow (((bytesToBitsBE xs).drop (i.val * b)).take b)
  have htail_lt : binaryValue (((bytesToBitsBE xs).drop (i.val * b)).drop b) <
      2 ^ (8 * xs.length - b * (i.val + 1)) := by
    simpa only [htail_len] using binaryValue_lt_two_pow (((bytesToBitsBE xs).drop (i.val * b)).drop b)
  have hdecomp : Standards.natOfBytesBE (toStdBytes xs) =
      2 ^ (8 * xs.length - b * (i.val + 1)) *
        (2 ^ b * binaryValue ((bytesToBitsBE xs).take (i.val * b)) +
          binaryValue (((bytesToBitsBE xs).drop (i.val * b)).take b)) +
        binaryValue (((bytesToBitsBE xs).drop (i.val * b)).drop b) := by
    rw [← hval]
    conv_lhs => rw [hprefix_split]
    rw [binaryValue_append, binaryValue_append, List.length_append, hchunk_len, htail_len,
      Nat.pow_add]
    ring
  rw [SLHDSA.base2b_val, hdecomp, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt htail_lt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hchunk_lt]

/-! ## Section 2: RFC 8391 (ADRS, WOTS+, XMSS, XMSS^MT) -/

section Rfc8391

set_option linter.concreteInstances false

open Standards.Rfc8391

/-- Map a `Cslib` RFC 8391 `ADRS` to `Standards.Rfc8391.Address`. -/
def toStdADRS (a : ADRS) : Standards.Rfc8391.Address :=
  let treeBV : BitVec 64 := BitVec.ofFin a.treeAddress
  ⟨#v[BitVec.ofFin a.layerAddress,
      treeBV.extractLsb' 32 32,
      treeBV.extractLsb' 0 32,
      BitVec.ofFin a.addrType.toWord,
      BitVec.ofFin a.word4,
      BitVec.ofFin a.word5,
      BitVec.ofFin a.word6,
      BitVec.ofFin a.keyAndMask]⟩

private theorem toStdBytes_u64Bytes_split (t : Fin (2 ^ 64)) :
    let treeBV : BitVec 64 := BitVec.ofFin t
    toStdBytes (u64Bytes t) =
      (Standards.bytesBE (n := 4) (treeBV.extractLsb' 32 32)).toList ++
        (Standards.bytesBE (n := 4) (treeBV.extractLsb' 0 32)).toList := by
  intro treeBV
  have h1 : toStdBytes (u64Bytes t) = (Standards.bytesBE (n := 8) treeBV).toList := by
    simpa [u64Bytes, treeBV, BitVec.ofNatLT_eq_ofNat] using
      toStdBytes_natToFixedBytesBE (k := 8) t.isLt
  rw [h1]
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesBE, Standards.bitsOfBytesMsb_append,
    Standards.bitsOfBytesMsb_bytesBE, Standards.bitsOfBytesMsb_bytesBE]
  have hcat : treeBV = (treeBV.extractLsb' 32 32) ++ (treeBV.extractLsb' 0 32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h1 : i < 32
    · simp [h1]
    · have h2 : i - 32 < 32 := by omega
      have h3 : 32 + (i - 32) = i := by omega
      simp [h1, h2, h3]
  conv_lhs => rw [hcat]
  rw [Standards.bitsMsb_append, Vector.toList_append]

private theorem address_bytes_toList (A : Address) :
    A.bytes.toList =
      (Standards.bytesBE (n := 4) A.word[0]).toList ++
      (Standards.bytesBE (n := 4) A.word[1]).toList ++
      (Standards.bytesBE (n := 4) A.word[2]).toList ++
      (Standards.bytesBE (n := 4) A.word[3]).toList ++
      (Standards.bytesBE (n := 4) A.word[4]).toList ++
      (Standards.bytesBE (n := 4) A.word[5]).toList ++
      (Standards.bytesBE (n := 4) A.word[6]).toList ++
      (Standards.bytesBE (n := 4) A.word[7]).toList := by
  have hv : A.bytes = (Vector.ofFn fun i : Fin 8 => Standards.bytesBE (n := 4) A.word[i]).flatten := by
    rw [Address.bytes, Vector.flatMap_def]
    congr 1
    ext1 i hi
    simp
  have hflat : A.bytes.toList =
      (List.ofFn fun i : Fin 8 => (Standards.bytesBE (n := 4) A.word[i]).toList).flatten := by
    rw [hv]
    have h2 := congrArg toStdBytes
      (ofStdVec_flatten (Vector.ofFn fun i : Fin 8 => Standards.bytesBE (n := 4) A.word[i]))
    rw [toStdBytes_ofStdVec, toStdBytes_flatten] at h2
    rw [← h2]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hflat]
  simp [List.ofFn_succ, List.append_assoc]

/-- **RFC 8391 Section 2.5 (`ADRS`) equivalence**: `encodeADRS` produces the exact 32 bytes of
`Standards.Rfc8391.Address.bytes`. -/
theorem encodeADRS_equiv (a : ADRS) :
    toStdBytes (encodeADRS a) = (toStdADRS a).bytes.toList := by
  rw [address_bytes_toList]
  have hu32 : ∀ x : Fin (2 ^ 32),
      toStdBytes (u32Bytes x) = (Standards.bytesBE (n := 4) (BitVec.ofFin x)).toList := fun x => by
    simpa [u32Bytes, BitVec.ofNatLT_eq_ofNat] using toStdBytes_natToFixedBytesBE (k := 4) x.isLt
  simp only [toStdADRS, encodeADRS, toStdBytes_append, toStdBytes_u64Bytes_split, hu32,
    List.append_assoc]
  rfl

theorem toStdADRS_setChainAddress (a : ADRS) (c : Fin (2 ^ 32)) :
    toStdADRS (a.setChainAddress c) = (toStdADRS a).setChainAddress (BitVec.ofFin c) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.setChainAddress, Address.setChainAddress, Address.set]
  interval_cases i <;> rfl

theorem toStdADRS_setHashAddress (a : ADRS) (h : Fin (2 ^ 32)) :
    toStdADRS (a.setHashAddress h) = (toStdADRS a).setHashAddress (BitVec.ofFin h) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.setHashAddress, Address.setHashAddress, Address.set]
  interval_cases i <;> rfl

theorem toStdADRS_setTreeHeight (a : ADRS) (h : Fin (2 ^ 32)) :
    toStdADRS (a.setTreeHeight h) = (toStdADRS a).setTreeHeight (BitVec.ofFin h) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.setTreeHeight, Address.setTreeHeight, Address.set]
  interval_cases i <;> rfl

theorem toStdADRS_setTreeIndex (a : ADRS) (idx : Fin (2 ^ 32)) :
    toStdADRS (a.setTreeIndex idx) = (toStdADRS a).setTreeIndex (BitVec.ofFin idx) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.setTreeIndex, Address.setTreeIndex, Address.set]
  interval_cases i <;> rfl

theorem toStdADRS_setKeyAndMask (a : ADRS) (km : Fin (2 ^ 32)) :
    toStdADRS (a.setKeyAndMask km) = (toStdADRS a).setKeyAndMask (BitVec.ofFin km) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.setKeyAndMask, Address.setKeyAndMask, Address.set]
  interval_cases i <;> rfl

/-- Base address `(layer, tree)` with words 3..7 zeroed, matching `Address.zero` after
`setLayerAddress` and `setTreeAddress`. -/
def baseStdADRS (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) : Standards.Rfc8391.Address :=
  (Address.zero.setLayerAddress (BitVec.ofFin layer)).setTreeAddress (BitVec.ofFin tree)

theorem baseStdADRS_zero : baseStdADRS 0 0 = Address.zero := by
  apply Address.ext; intro i hi
  simp only [baseStdADRS, Address.setLayerAddress, Address.setTreeAddress, Address.set,
    Address.zero]
  interval_cases i <;> rfl

theorem toStdADRS_ots (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (ots : Fin (2 ^ 32)) :
    toStdADRS (ADRS.ots layer tree ots 0 0 0) =
      ((baseStdADRS layer tree).setType 0).setOTSAddress (BitVec.ofFin ots) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.ots, baseStdADRS, Address.setLayerAddress, Address.setTreeAddress,
    Address.setType, Address.setOTSAddress, Address.set, Address.zero]
  interval_cases i <;> rfl

theorem toStdADRS_ltree (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (lt : Fin (2 ^ 32)) :
    toStdADRS (ADRS.ltree layer tree lt 0 0 0) =
      ((baseStdADRS layer tree).setType 1).setLTreeAddress (BitVec.ofFin lt) := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, ADRS.ltree, baseStdADRS, Address.setLayerAddress, Address.setTreeAddress,
    Address.setType, Address.setLTreeAddress, Address.set, Address.zero]
  interval_cases i <;> rfl

theorem toStdADRS_xmssTreeADRS (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (height idx : ℕ) :
    toStdADRS (xmssTreeADRS layer tree height idx) =
      Standards.Rfc8391.at' ((baseStdADRS layer tree).setType 2) height idx := by
  apply Address.ext; intro i hi
  simp only [toStdADRS, xmssTreeADRS, ADRS.hashTree, Standards.Rfc8391.at', baseStdADRS,
    Address.setLayerAddress, Address.setTreeAddress, Address.setType, Address.setTreeHeight,
    Address.setTreeIndex, Address.set, Address.zero]
  interval_cases i <;> rfl

/-! ### 2.1 WOTS+ Parameter, Base-w, Checksum, and Chain Equivalence -/

/-- Agreement between `Cslib`'s `WOTSParams` and a normative `Standards.Rfc8391.WOTS`
instance. -/
structure WOTSParamsMatch (params : WOTSParams) (P : Standards.Rfc8391.WOTS) : Prop where
  n_eq : params.n = P.n
  w_eq : params.w = P.w

theorem WOTSParamsMatch.logW_eq {params : WOTSParams} {P : Standards.Rfc8391.WOTS}
    (hm : WOTSParamsMatch params P) : params.logW = lg P.w := by
  have hw := lg_w P.w
  have heq : 2 ^ params.logW = P.w := hm.w_eq
  rcases hw with ⟨hw4, hlg⟩ | ⟨hw16, hlg⟩
  · rw [hw4] at heq
    have : params.logW = 2 := by
      have h1 : params.logW ≤ 8 := Nat.le_of_dvd (by decide) params.logW_dvd_eight
      interval_cases params.logW <;> simp_all
    omega
  · rw [hw16] at heq
    have : params.logW = 4 := by
      have h1 : params.logW ≤ 8 := Nat.le_of_dvd (by decide) params.logW_dvd_eight
      interval_cases params.logW <;> simp_all
    omega

theorem WOTSParamsMatch.len1_eq {params : WOTSParams} {P : Standards.Rfc8391.WOTS}
    (hm : WOTSParamsMatch params P) : params.len₁ = len_1 P.n P.w := by
  have hlg := hm.logW_eq
  have hw := lg_w P.w
  unfold WOTSParams.len₁ len_1 Standards.ceilDiv
  rw [hm.n_eq, hlg]
  rcases hw with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega

private theorem nat_log_two_pow_eq_log2_div {k x : ℕ} (hk : 0 < k) (hx : 0 < x) :
    Nat.log (2 ^ k) x = x.log2 / k := by
  have hbase : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  refine Nat.le_antisymm ?_ ?_
  · rw [Nat.le_div_iff_mul_le hk]
    have h1 : (2 ^ k) ^ Nat.log (2 ^ k) x ≤ x := Nat.pow_log_le_self _ (by omega)
    rw [← Nat.pow_mul, Nat.mul_comm] at h1
    exact (Nat.le_log2 (by omega)).mpr h1
  · refine Nat.le_log_of_pow_le hbase ?_
    rw [← Nat.pow_mul]
    have hmul : k * (x.log2 / k) ≤ x.log2 := Nat.mul_div_le x.log2 k
    exact (Nat.pow_le_pow_right (by decide) hmul).trans (Nat.log2_self_le (by omega))

theorem WOTSParamsMatch.len2_eq {params : WOTSParams} {P : Standards.Rfc8391.WOTS}
    (hm : WOTSParamsMatch params P) : params.len₂ = len_2 P.n P.w := by
  have h1 := hm.len1_eq
  have hlg : params.logW = params.w.log2 := by rw [hm.w_eq]; exact hm.logW_eq
  have hw := hm.w_eq
  have hpos : 0 < params.len₁ * (params.w - 1) :=
    Nat.mul_pos params.len₁_pos params.w_sub_one_pos
  unfold WOTSParams.len₂ len_2 lg
  rw [← h1, ← hw, ← hlg]
  congr 1
  exact nat_log_two_pow_eq_log2_div params.logW_pos hpos

theorem WOTSParamsMatch.len_eq {params : WOTSParams} {P : Standards.Rfc8391.WOTS}
    (hm : WOTSParamsMatch params P) : params.len = @Standards.Rfc8391.len P := by
  change params.len₁ + params.len₂ = len_1 P.n P.w + len_2 P.n P.w
  rw [hm.len1_eq, hm.len2_eq]

theorem WOTSParamsMatch.csumShift_eq {params : WOTSParams} {P : Standards.Rfc8391.WOTS}
    (hm : WOTSParamsMatch params P) :
    params.csumShift = 8 - len_2 P.n P.w * lg P.w % 8 := by
  have hmod := P.range.2.2
  have h2 := hm.len2_eq
  have hlg := hm.logW_eq
  unfold WOTSParams.csumShift WOTSParams.csumBytes
  rw [h2, hlg]
  set m := len_2 P.n P.w * lg P.w
  have hceil : m ⌈/⌉ 8 = m / 8 + 1 := by
    have hle : m ⌈/⌉ 8 ≤ m / 8 + 1 := (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mpr (by omega)
    have hgt : ¬ (m ⌈/⌉ 8 ≤ m / 8) := fun h => by
      have := (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mp h
      omega
    omega
  rw [hceil]
  omega

/-- **RFC 8391 Algorithm 1 (`base_w`) equivalence** on WOTS+ message digits. -/
theorem wotsMsgDigits_equiv {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hm : WOTSParamsMatch params P) (M : 𝔹 P.n)
    (hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq])
    (i : Fin params.len₁) :
    (wotsMsgDigits params (ofStdVec M) hmsg i).val =
      ((base_w M.toList P.w (len_1 P.n P.w) (by simp [len_1_mul]))[i.val]'(hm.len1_eq ▸ i.isLt)).val := by
  have hi : i.val < len_1 P.n P.w := hm.len1_eq ▸ i.isLt
  have hbw := base_w_eq M.toList P.w (out_len := len_1 P.n P.w) (by simp [len_1_mul]) i.val hi
  rw [hbw]
  unfold wotsMsgDigits
  rw [base2b_val_eq_div_mod]
  simp only [toStdBytes_ofStdVec, length_ofStdVec, Vector.length_toList, hm.logW_eq]
  rw [show 2 ^ lg P.w = P.w from two_pow_lg P.w]

/-- **RFC 8391 Algorithm 5/6 (`checksum`) equivalence**. -/
theorem wotsChecksum_equiv {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hm : WOTSParamsMatch params P) (M : 𝔹 P.n)
    (hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq]) :
    wotsChecksum params (wotsMsgDigits params (ofStdVec M) hmsg) =
      checksum (base_w M.toList P.w (len_1 P.n P.w) (by simp [len_1_mul])) := by
  rw [checksum_eq]
  unfold wotsChecksum
  rw [Fin.sum_univ_def]
  have hlen : params.len₁ = len_1 P.n P.w := hm.len1_eq
  have heq : (List.finRange params.len₁).map
        (fun i => params.w - 1 - (wotsMsgDigits params (ofStdVec M) hmsg i).val) =
      (List.finRange (len_1 P.n P.w)).map
        (fun i => P.w - 1 - (base_w M.toList P.w (len_1 P.n P.w) (by simp [len_1_mul]))[i].val) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hdig := wotsMsgDigits_equiv hm M hmsg ⟨k, by simpa using hk₁⟩
    simp only [Fin.getElem_fin] at hdig ⊢
    rw [hdig]
    exact congrArg (fun x => x - 1 - _) hm.w_eq
  rw [heq]

/-- **RFC 8391 Algorithms 5/6 (`baseWithChecksum`) equivalence**. -/
theorem msgBytesWithChecksum_equiv {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hm : WOTSParamsMatch params P) (M : 𝔹 P.n)
    (hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq])
    (i : Fin params.len) :
    (msgBytesWithChecksum params (ofStdVec M) hmsg i).val =
      ((baseWithChecksum M)[i.val]'(hm.len_eq ▸ i.isLt)).val := by
  obtain ⟨msgStd, hleft, hright⟩ := baseWithChecksum_eq (M := M)
  have hmsgStd : msgStd = base_w M.toList P.w (len_1 P.n P.w) (by simp [len_1_mul]) := by
    ext k hk
    have h1 := (hleft k hk).2
    have h2 := base_w_eq M.toList P.w (out_len := len_1 P.n P.w) (by simp [len_1_mul]) k hk
    rw [h1, h2]
    congr 2
    have hmul : lg P.w * len_1 P.n P.w = 8 * P.n := len_1_mul
    have hsub : len_1 P.n P.w - 1 - k = len_1 P.n P.w - (k + 1) := by omega
    rw [Vector.length_toList, hsub, Nat.mul_sub, hmul]
  by_cases hi : i.val < params.len₁
  · have hi' : i.val < len_1 P.n P.w := hm.len1_eq ▸ hi
    have hfi : i = Fin.castAdd params.len₂ ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [hfi, msgBytesWithChecksum, msgWithChecksum, Fin.append_left]
    have hstd := (hleft i.val hi').1
    rw [hstd, hmsgStd]
    exact wotsMsgDigits_equiv hm M hmsg ⟨i.val, hi⟩
  · have hj : i.val - params.len₁ < params.len₂ := by
      have hlt := i.isLt
      unfold WOTSParams.len at hlt
      omega
    have hj' : i.val - params.len₁ < len_2 P.n P.w := hm.len2_eq ▸ hj
    have hfi : i = Fin.natAdd params.len₁ ⟨i.val - params.len₁, hj⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hfi, msgBytesWithChecksum, msgWithChecksum, Fin.append_right]
    have hidx : len_1 P.n P.w + (i.val - params.len₁) = i.val := by rw [← hm.len1_eq]; omega
    have hr := hright (i.val - params.len₁) hj'
    have hget : (baseWithChecksum M)[i.val]'(hm.len_eq ▸ i.isLt) =
        (baseWithChecksum M)[len_1 P.n P.w + (i.val - params.len₁)]'(Nat.add_lt_add_left hj' _) := by
      congr 1; exact hidx.symm
    rw [hget, hr, hmsgStd, ← wotsChecksum_equiv hm M hmsg]
    unfold wotsChecksumDigits
    rw [base2b_val_eq_div_mod]
    unfold wotsChecksumBytes
    have hlt : wotsChecksum params (wotsMsgDigits params (ofStdVec M) hmsg) *
        2 ^ params.csumShift < 2 ^ (8 * params.csumBytes) := by
      have hcs := wotsChecksum_lt params (wotsMsgDigits params (ofStdVec M) hmsg)
      have hbits : params.len₂ * params.logW + params.csumShift = 8 * params.csumBytes := by
        have hle : params.len₂ * params.logW ≤ 8 * params.csumBytes := by
          have := (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mp (le_refl params.csumBytes)
          linarith
        unfold WOTSParams.csumShift; omega
      rw [← hbits, Nat.pow_add]
      refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos _)
      rw [Nat.mul_comm, Nat.pow_mul]; exact hcs
    have hnat : Standards.natOfBytesBE
        (toStdBytes (natToFixedBytesBE params.csumBytes
          (wotsChecksum params (wotsMsgDigits params (ofStdVec M) hmsg) *
            2 ^ params.csumShift)).toList) =
        wotsChecksum params (wotsMsgDigits params (ofStdVec M) hmsg) * 2 ^ params.csumShift := by
      rw [← os2ip_eq_natOfBytesBE, os2ip_natToFixedBytesBE,
        Nat.mod_eq_of_lt (by simpa only [Nat.pow_mul] using hlt)]
    rw [hnat, FixedBytes.length_toList]
    have hexp : 8 * params.csumBytes - params.logW * (i.val - params.len₁ + 1) =
        params.csumShift + lg P.w * (len_2 P.n P.w - 1 - (i.val - params.len₁)) := by
      have hle : params.len₂ * params.logW ≤ 8 * params.csumBytes := by
        have := (ceilDiv_le_iff_le_mul (by decide : 0 < 8)).mp (le_refl params.csumBytes)
        linarith
      have hcs : params.len₂ * params.logW + params.csumShift = 8 * params.csumBytes := by
        unfold WOTSParams.csumShift; omega
      rw [← hm.len2_eq, ← hm.logW_eq]
      have hsub : params.len₂ - 1 - (i.val - params.len₁) + (i.val - params.len₁ + 1) =
          params.len₂ := by omega
      have hmul : params.logW * (params.len₂ - 1 - (i.val - params.len₁)) +
          params.logW * (i.val - params.len₁ + 1) = params.len₂ * params.logW := by
        rw [← Nat.mul_add, hsub, Nat.mul_comm]
      omega
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), hm.logW_eq, two_pow_lg P.w]

/-- Pointwise agreement between `Cslib`'s `WOTSHashSpec` and `Standards.Rfc8391.WOTS`'s
`F` and `PRF`. -/
structure WOTSHashAgrees (spec : WOTSHashSpec) (P : Standards.Rfc8391.WOTS) : Prop where
  n_eq : spec.n = P.n
  f_eq : ∀ (key msg : 𝔹 P.n),
    toStdBytes (spec.f (ofStdVec key) (ofStdVec msg)) = (P.F key msg).toList
  prf_eq : ∀ (key : 𝔹 P.n) (adrs : 𝔹 32),
    toStdBytes (spec.prf (ofStdVec key) (ofStdVec adrs)) = (P.PRF key adrs).toList

/-- Single-step WOTS+ chaining equivalence (`chainStep` vs `Standards.Rfc8391.step`). -/
theorem chainStep_equiv {spec : WOTSHashSpec} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (seed x : 𝔹 P.n) (adrs : ADRS) (pos : Fin (2 ^ 32)) :
    toStdBytes (chainStep spec (ofStdVec seed) adrs pos (ofStdVec x)) =
      (Standards.Rfc8391.step seed (toStdADRS adrs) x pos.val).toList := by
  unfold chainStep Standards.Rfc8391.step
  dsimp only
  have hpos : BitVec.ofFin pos = BitVec.ofNat 32 pos.val :=
    BitVec.eq_of_toNat_eq (by simp)
  have ha0 : encodeADRS ((adrs.setHashAddress pos).setKeyAndMask 0) =
      ofStdVec (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 0).bytes := by
    apply toStdBytes_injective
    rw [encodeADRS_equiv, toStdADRS_setKeyAndMask, toStdADRS_setHashAddress, toStdBytes_ofStdVec,
      hpos]
    rfl
  have ha1 : encodeADRS ((adrs.setHashAddress pos).setKeyAndMask 1) =
      ofStdVec (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 1).bytes := by
    apply toStdBytes_injective
    rw [encodeADRS_equiv, toStdADRS_setKeyAndMask, toStdADRS_setHashAddress, toStdBytes_ofStdVec,
      hpos]
    rfl
  have hkey : spec.prf (ofStdVec seed) (encodeADRS ((adrs.setHashAddress pos).setKeyAndMask 0)) =
      ofStdVec (P.PRF seed (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 0)) := by
    apply toStdBytes_injective
    rw [ha0, hh.prf_eq, toStdBytes_ofStdVec]
  have hbm : spec.prf (ofStdVec seed) (encodeADRS ((adrs.setHashAddress pos).setKeyAndMask 1)) =
      ofStdVec (P.PRF seed (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 1)) := by
    apply toStdBytes_injective
    rw [ha1, hh.prf_eq, toStdBytes_ofStdVec]
  have hxor : xorBytes (ofStdVec x)
        (ofStdVec (P.PRF seed (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 1))) =
      ofStdVec (x ^^^ P.PRF seed (((toStdADRS adrs).setHashAddress (BitVec.ofNat 32 pos.val)).setKeyAndMask 1)) := by
    apply toStdBytes_injective
    rw [toStdBytes_xorBytes (length_ofStdVec x) (length_ofStdVec _), toStdVec_ofStdVec,
      toStdVec_ofStdVec, toStdBytes_ofStdVec]
  rw [hkey, hbm, hxor, hh.f_eq]

/-- **RFC 8391 Algorithm 2 (`chain`) equivalence** on the valid chain domain `start + steps ≤ w - 1`. -/
theorem chain_equiv {spec : WOTSHashSpec} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (x seed : 𝔹 P.n) (start steps : ℕ) (adrs : ADRS)
    (hbound : start + steps ≤ P.w - 1)
    (hlt : start + steps < 2 ^ 32 := by have := lg_w P.w; omega) :
    some (toStdBytes (Cslib.Crypto.Protocols.HashSig.chain spec (ofStdVec x) start steps
        (ofStdVec seed) adrs hlt)) =
      (Standards.Rfc8391.chain x start steps seed (toStdADRS adrs)).map Vector.toList := by
  rw [Standards.Rfc8391.chain_eq hbound, Option.map_some]
  congr 1
  induction steps with
  | zero => simp [Cslib.Crypto.Protocols.HashSig.chain]
  | succ s ih =>
    rw [Cslib.Crypto.Protocols.HashSig.chain, List.range'_concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have hprev := ih (by omega) (by omega)
    have hprev' : Cslib.Crypto.Protocols.HashSig.chain spec (ofStdVec x) start s
          (ofStdVec seed) adrs (by omega) =
        ofStdVec ((List.range' start s).foldl (Standards.Rfc8391.step seed (toStdADRS adrs)) x) := by
      apply toStdBytes_injective; rw [hprev, toStdBytes_ofStdVec]
    rw [hprev']
    exact chainStep_equiv hh seed _ adrs ⟨start + s, by omega⟩

private theorem option_get_congr {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome) (h₂ : o₂.isSome) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

private theorem chain_equiv_get {spec : WOTSHashSpec} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (x seed : 𝔹 P.n) (start steps : ℕ) (adrs : ADRS)
    (hbound : start + steps ≤ P.w - 1) (hlt : start + steps < 2 ^ 32)
    (hsome : (Standards.Rfc8391.chain x start steps seed (toStdADRS adrs)).isSome) :
    toStdBytes (Cslib.Crypto.Protocols.HashSig.chain spec (ofStdVec x) start steps
        (ofStdVec seed) adrs hlt) =
      ((Standards.Rfc8391.chain x start steps seed (toStdADRS adrs)).get hsome).toList := by
  have hc := chain_equiv hh x seed start steps adrs hbound hlt
  revert hsome
  cases hch : Standards.Rfc8391.chain x start steps seed (toStdADRS adrs) with
  | none => intro h; simp at h
  | some v =>
    intro _
    rw [hch, Option.map_some] at hc
    exact Option.some.inj hc

/-- **RFC 8391 Algorithm 4 (`WOTS_genPK`) equivalence**. -/
theorem wotsGenPK_equiv {spec : WOTSHashSpec} {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (hm : WOTSParamsMatch params P)
    (sk : WOTS.Array) (seed : 𝔹 P.n) (adrs : ADRS) (i : Fin params.len) :
    toStdBytes (wotsGenPK spec params
        (fun j => ofStdVec (sk[j.val]'(hm.len_eq ▸ j.isLt))) (ofStdVec seed) adrs i) =
      ((WOTS_genPK sk seed (toStdADRS adrs))[i.val]'(hm.len_eq ▸ i.isLt)).toList := by
  simp only [wotsGenPK, WOTS_genPK, Vector.getElem_ofFn, wotsChainADRS]
  have hw := hm.w_eq
  have hsteps : params.w - 1 = P.w - 1 := by omega
  have hlt : 0 + (params.w - 1) ≤ P.w - 1 := by omega
  have hc := chain_equiv_get hh (sk[i.val]'(hm.len_eq ▸ i.isLt)) seed 0 (params.w - 1)
    (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) hlt
    (params.chain_bound (by omega)) (chain_isSome hlt)
  rw [hc]
  have ha : toStdADRS (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) =
      (toStdADRS adrs).setChainAddress (word i.val (by have := @len_range P; have := hm.len_eq; omega)) := by
    rw [toStdADRS_setChainAddress]
    rfl
  congr 1
  exact option_get_congr (by rw [ha, hsteps]; simp only [Fin.getElem_fin]) _ _

/-- **RFC 8391 Algorithm 5 (`WOTS_sign`) equivalence**. -/
theorem wotsSign_equiv {spec : WOTSHashSpec} {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (hm : WOTSParamsMatch params P)
    (sk : WOTS.Array) (M seed : 𝔹 P.n) (adrs : ADRS)
    (hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq])
    (i : Fin params.len) :
    toStdBytes (wotsSign spec params
        (fun j => ofStdVec (sk[j.val]'(hm.len_eq ▸ j.isLt))) (ofStdVec M) hmsg
        (ofStdVec seed) adrs i) =
      ((WOTS_sign sk M seed (toStdADRS adrs))[i.val]'(hm.len_eq ▸ i.isLt)).toList := by
  simp only [wotsSign, WOTS_sign, Vector.getElem_ofFn, wotsChainADRS]
  have hd := msgBytesWithChecksum_equiv hm M hmsg i
  have hd_lt : (msgBytesWithChecksum params (ofStdVec M) hmsg i).val < P.w := by
    have h := (msgBytesWithChecksum params (ofStdVec M) hmsg i).isLt
    have hw := hm.w_eq; omega
  have hlt : 0 + (msgBytesWithChecksum params (ofStdVec M) hmsg i).val ≤ P.w - 1 := by omega
  have hc := chain_equiv_get hh (sk[i.val]'(hm.len_eq ▸ i.isLt)) seed 0
    (msgBytesWithChecksum params (ofStdVec M) hmsg i).val
    (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) hlt
    (params.chain_bound (by have := (msgBytesWithChecksum params (ofStdVec M) hmsg i).isLt; omega))
    (chain_isSome hlt)
  rw [hc]
  have ha : toStdADRS (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) =
      (toStdADRS adrs).setChainAddress (word i.val (by have := @len_range P; have := hm.len_eq; omega)) := by
    rw [toStdADRS_setChainAddress]
    rfl
  congr 1
  exact option_get_congr (by rw [ha, hd]; simp only [Fin.getElem_fin]) _ _

/-- **RFC 8391 Algorithm 6 (`WOTS_pkFromSig`) equivalence**. -/
theorem wotsPKFromSig_equiv {spec : WOTSHashSpec} {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (hm : WOTSParamsMatch params P)
    (sig : WOTS.Array) (M seed : 𝔹 P.n) (adrs : ADRS)
    (hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq])
    (i : Fin params.len) :
    toStdBytes (wotsPKFromSig spec params
        (fun j => ofStdVec (sig[j.val]'(hm.len_eq ▸ j.isLt))) (ofStdVec M) hmsg
        (ofStdVec seed) adrs i) =
      ((WOTS_pkFromSig M sig (toStdADRS adrs) seed)[i.val]'(hm.len_eq ▸ i.isLt)).toList := by
  simp only [wotsPKFromSig, WOTS_pkFromSig, Vector.getElem_ofFn, wotsChainADRS]
  have hd := msgBytesWithChecksum_equiv hm M hmsg i
  have hd_lt : (msgBytesWithChecksum params (ofStdVec M) hmsg i).val < P.w := by
    have h := (msgBytesWithChecksum params (ofStdVec M) hmsg i).isLt
    have hw := hm.w_eq; omega
  have hw := hm.w_eq
  have hlt : (msgBytesWithChecksum params (ofStdVec M) hmsg i).val +
      (params.w - 1 - (msgBytesWithChecksum params (ofStdVec M) hmsg i).val) ≤ P.w - 1 := by omega
  have hrem : params.w - 1 - (msgBytesWithChecksum params (ofStdVec M) hmsg i).val =
      P.w - 1 - ((baseWithChecksum M)[i.val]'(hm.len_eq ▸ i.isLt)).val := by omega
  have hc := chain_equiv_get hh (sig[i.val]'(hm.len_eq ▸ i.isLt)) seed
    (msgBytesWithChecksum params (ofStdVec M) hmsg i).val
    (params.w - 1 - (msgBytesWithChecksum params (ofStdVec M) hmsg i).val)
    (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) hlt
    (params.chain_bound (by have := (msgBytesWithChecksum params (ofStdVec M) hmsg i).isLt; omega))
    (chain_isSome hlt)
  rw [hc]
  have ha : toStdADRS (adrs.setChainAddress ⟨i.val, lt_trans i.isLt params.len_lt⟩) =
      (toStdADRS adrs).setChainAddress (word i.val (by have := @len_range P; have := hm.len_eq; omega)) := by
    rw [toStdADRS_setChainAddress]
    rfl
  congr 1
  exact option_get_congr (by rw [ha, hrem, hd]; simp only [Fin.getElem_fin]) _ _

/-- **RFC 8391 Section 3.1.6 (`WOTS.verify`) equivalence**. -/
theorem wotsVerify_equiv {spec : WOTSHashSpec} {params : WOTSParams} [P : Standards.Rfc8391.WOTS]
    (hh : WOTSHashAgrees spec P) (hm : WOTSParamsMatch params P)
    (pk sig : WOTS.Array) (M seed : 𝔹 P.n) (adrs : ADRS) :
    wotsVerify spec params
        (fun j => ofStdVec (pk[j.val]'(hm.len_eq ▸ j.isLt)))
        (ofStdVec M)
        (fun j => ofStdVec (sig[j.val]'(hm.len_eq ▸ j.isLt)))
        (ofStdVec seed) adrs =
      WOTS.verify M sig pk (toStdADRS adrs) seed := by
  have hmsg : (ofStdVec M).length = params.n := by simp [hm.n_eq]
  simp only [wotsVerify, hmsg, ↓reduceDIte, WOTS.verify]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, hpk⟩
    ext1 i hi
    have hi' : i < params.len := hm.len_eq.symm ▸ hi
    have h1 := wotsPKFromSig_equiv hh hm sig M seed adrs hmsg ⟨i, hi'⟩
    have h2 := congrFun hpk ⟨i, hi'⟩
    rw [h2, toStdBytes_ofStdVec] at h1
    exact Vector.toList_inj.mp h1.symm
  · intro hpk
    refine ⟨fun i => by simp [hm.n_eq], funext fun i => ?_⟩
    apply toStdBytes_injective
    rw [wotsPKFromSig_equiv hh hm sig M seed adrs hmsg i, hpk, toStdBytes_ofStdVec]

/-! ### 2.2 XMSS Single-Tree Equivalence (RFC 8391 Section 4.1, Algorithms 7–14) -/

/-- Pointwise agreement between `Cslib`'s `XMSSHashSpec` and `Standards.Rfc8391.Functions`. -/
structure XMSSHashAgrees (spec : XMSSHashSpec) (P : Standards.Rfc8391.Functions) : Prop where
  toWOTS : WOTSHashAgrees spec.toWOTSHashSpec P.toWOTS
  h_eq : ∀ (key : 𝔹 P.n) (m : 𝔹 (2 * P.n)),
    toStdBytes (spec.h (ofStdVec key) (ofStdVec m)) = (P.H key m).toList
  hMsg_eq : ∀ (key : 𝔹 (3 * P.n)) (m : Standards.Bytes) (hm : P.fits m.length),
    toStdBytes (spec.hMsg (ofStdVec key) (ofStdBytes m)) = (P.H_msg key m hm).toList

/-- **RFC 8391 Algorithm 7 (`RAND_HASH`) equivalence**. -/
theorem randHash_equiv {spec : XMSSHashSpec} [P : Standards.Rfc8391.Functions]
    (hh : XMSSHashAgrees spec P) (L R seed : 𝔹 P.n) (adrs : ADRS) :
    toStdBytes (randHash spec (ofStdVec L) (ofStdVec R) (ofStdVec seed) adrs) =
      (RAND_HASH L R seed (toStdADRS adrs)).toList := by
  unfold randHash RAND_HASH
  dsimp only
  have hkm : ∀ (k : Fin (2 ^ 32)),
      encodeADRS (adrs.setKeyAndMask k) =
        ofStdVec ((toStdADRS adrs).setKeyAndMask (BitVec.ofFin k)).bytes := fun k => by
    apply toStdBytes_injective
    rw [encodeADRS_equiv, toStdADRS_setKeyAndMask, toStdBytes_ofStdVec]
  have h01 : ((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1 = (toStdADRS adrs).setKeyAndMask 1 := by
    apply Address.ext; intro i hi
    simp only [Address.setKeyAndMask, Address.set]; interval_cases i <;> rfl
  have h012 : (((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).setKeyAndMask 2 =
      (toStdADRS adrs).setKeyAndMask 2 := by
    apply Address.ext; intro i hi
    simp only [Address.setKeyAndMask, Address.set]; interval_cases i <;> rfl
  have hkey : spec.prf (ofStdVec seed) (encodeADRS (adrs.setKeyAndMask 0)) =
      ofStdVec (P.PRF seed ((toStdADRS adrs).setKeyAndMask 0).bytes) := by
    apply toStdBytes_injective; rw [hkm 0, hh.toWOTS.prf_eq, toStdBytes_ofStdVec]; rfl
  have hbm0 : spec.prf (ofStdVec seed) (encodeADRS (adrs.setKeyAndMask 1)) =
      ofStdVec (P.PRF seed (((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).bytes) := by
    apply toStdBytes_injective; rw [hkm 1, hh.toWOTS.prf_eq, toStdBytes_ofStdVec, h01]; rfl
  have hbm1 : spec.prf (ofStdVec seed) (encodeADRS (adrs.setKeyAndMask 2)) =
      ofStdVec (P.PRF seed ((((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).setKeyAndMask 2).bytes) := by
    apply toStdBytes_injective; rw [hkm 2, hh.toWOTS.prf_eq, toStdBytes_ofStdVec, h012]; rfl
  have hcat : xorBytes (ofStdVec L) (ofStdVec (P.PRF seed (((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).bytes)) ++
        xorBytes (ofStdVec R) (ofStdVec (P.PRF seed ((((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).setKeyAndMask 2).bytes)) =
      ofStdVec (((L ^^^ P.PRF seed (((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).bytes) ++
        (R ^^^ P.PRF seed ((((toStdADRS adrs).setKeyAndMask 0).setKeyAndMask 1).setKeyAndMask 2).bytes)).cast (by show P.n + P.n = 2 * P.n; omega)) := by
    apply toStdBytes_injective
    rw [toStdBytes_append, toStdBytes_xorBytes (length_ofStdVec L) (length_ofStdVec _),
      toStdBytes_xorBytes (length_ofStdVec R) (length_ofStdVec _), toStdVec_ofStdVec,
      toStdVec_ofStdVec, toStdVec_ofStdVec, toStdVec_ofStdVec, toStdBytes_ofStdVec,
      Vector.toList_cast, Vector.toList_append]
  rw [hkey, hbm0, hbm1, hcat, hh.h_eq]

private theorem ltreePairRow_equiv {spec : XMSSHashSpec} [P : Standards.Rfc8391.Functions]
    (hh : XMSSHashAgrees spec P) (seed : 𝔹 P.n) (adrs : ADRS) (height idx : ℕ)
    (xs : List (𝔹 P.n)) :
    (ltreePairRow spec (ofStdVec seed) adrs height idx (xs.map ofStdVec)).map toStdBytes =
      (Standards.Rfc8391.level seed (toStdADRS adrs) height idx xs).map Vector.toList := by
  match xs with
  | [] => rfl
  | [x] => simp [ltreePairRow, Standards.Rfc8391.level]
  | x :: y :: rest =>
    simp only [List.map_cons, ltreePairRow, Standards.Rfc8391.level]
    congr 1
    · rw [randHash_equiv hh x y seed, toStdADRS_setTreeIndex, toStdADRS_setTreeHeight]
      have hf : ∀ k : ℕ, BitVec.ofFin (Fin.ofNat (2 ^ 32) k) = BitVec.ofNat 32 k := fun k =>
        BitVec.eq_of_toNat_eq (by simp [Fin.ofNat])
      rw [hf height, hf idx]
      rfl
    · exact ltreePairRow_equiv hh seed adrs height (idx + 1) rest

private theorem map_ofStdBytes_toStdBytes (xss : List (List Cslib.Crypto.Byte)) :
    (xss.map toStdBytes).map ofStdBytes = xss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [ih]

private theorem ltreeLoop_equiv {spec : XMSSHashSpec} [P : Standards.Rfc8391.Functions]
    (hh : XMSSHashAgrees spec P) (seed : 𝔹 P.n) (adrs : ADRS) (height fuel : ℕ)
    (xs : List (𝔹 P.n)) (hpos : 0 < xs.length) (hfuel : xs.length ≤ fuel + 1) :
    [toStdBytes (ltreeLoop spec (ofStdVec seed) adrs height fuel (xs.map ofStdVec))] =
      (Standards.Rfc8391.levels seed (toStdADRS adrs) height xs).map Vector.toList := by
  induction fuel generalizing height xs with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    rw [ltreeLoop, Standards.Rfc8391.levels.eq_def]
    simp
  | succ f ih =>
    rw [ltreeLoop, Standards.Rfc8391.levels.eq_def]
    by_cases hle : xs.length ≤ 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
      simp
    · have hgt : 1 < xs.length := by omega
      simp only [List.length_map, hle, ↓reduceIte, hgt]
      have hpair : ltreePairRow spec (ofStdVec seed) adrs height 0 (xs.map ofStdVec) =
          (Standards.Rfc8391.level seed (toStdADRS adrs) height 0 xs).map ofStdVec := by
        have h1 := ltreePairRow_equiv hh seed adrs height 0 xs
        have h2 := congrArg (List.map ofStdBytes) h1
        rw [map_ofStdBytes_toStdBytes, List.map_map] at h2
        exact h2
      rw [hpair]
      refine ih (height + 1) _ ?_ ?_
      · rw [Standards.Rfc8391.length_level]; omega
      · rw [Standards.Rfc8391.length_level]; omega

/-- **RFC 8391 Algorithm 8 (`ltree`) equivalence**. -/
theorem ltree_equiv {spec : XMSSHashSpec} {params : WOTSParams} [P : Standards.Rfc8391.Functions]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params P.toWOTS)
    (pk : WOTS.Array) (seed : 𝔹 P.n)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (ltIdx : Fin (2 ^ 32)) :
    toStdBytes (Cslib.Crypto.Protocols.HashSig.ltree spec params
        (fun i => ofStdVec (pk[i.val]'(hm.len_eq ▸ i.isLt)))
        (ofStdVec seed) (ADRS.ltree layer tree ltIdx 0 0 0)) =
      (Standards.Rfc8391.ltree pk seed
        (((baseStdADRS layer tree).setType 1).setLTreeAddress (BitVec.ofFin ltIdx))).toList := by
  have hlist : List.ofFn (fun i : Fin params.len => ofStdVec (pk[i.val]'(hm.len_eq ▸ i.isLt))) =
      pk.toList.map ofStdVec := by
    refine List.ext_getElem (by simp [hm.len_eq]) fun i hi _ => by simp
  have hloop := ltreeLoop_equiv hh seed (ADRS.ltree layer tree ltIdx 0 0 0) 0 params.len
    pk.toList (by simp [@len_range P.toWOTS]) (by simp [hm.len_eq])
  rw [← hlist] at hloop
  have hlt_eq := Standards.Rfc8391.ltree_eq seed
    (A := ((baseStdADRS layer tree).setType 1).setLTreeAddress (BitVec.ofFin ltIdx)) pk 0
  have hset0 : ((((baseStdADRS layer tree).setType 1).setLTreeAddress (BitVec.ofFin ltIdx)).setTreeIndex
        (BitVec.ofNat 32 0)) =
      (((baseStdADRS layer tree).setType 1).setLTreeAddress (BitVec.ofFin ltIdx)) := by
    apply Address.ext; intro i hi
    simp only [baseStdADRS, Address.setLayerAddress, Address.setTreeAddress, Address.setType,
      Address.setLTreeAddress, Address.setTreeIndex, Address.set, Address.zero]
    interval_cases i <;> rfl
  rw [hset0] at hlt_eq
  rw [toStdADRS_ltree, ← hlt_eq] at hloop
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hloop
  exact hloop

/-- `merkleSibling p = p ^^^ 1`. -/
theorem merkleSibling_eq_xor_one (p : ℕ) : merkleSibling p = p ^^^ 1 := by
  have hdiv : (p ^^^ 1) / 2 = p / 2 := by simp [Nat.xor_div_two]
  have hmod : (p ^^^ 1) % 2 ≠ p % 2 := by
    have := Nat.xor_mod_two_eq_one (a := p) (b := 1)
    omega
  unfold merkleSibling
  split_ifs <;> omega

/-- **RFC 8391 Section 4.1 (`xmssNode` vs `Standards.Rfc8391.Node`) equivalence**. -/
theorem xmssNode_equiv_Node {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS) (hh_eq : params.h = h)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (SK : PrivateKey h)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (leafSKs u i).toList = ofStdVec ((SK.wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt)))
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level))
    (hy : (pos + 1) * 2 ^ level ≤ 2 ^ h := by
      have : 2 ^ (h - level) * 2 ^ level = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hh_eq ▸ hpos))).trans_eq this) :
    toStdBytes (xmssNode spec params (ofStdVec SK.SEED) layer tree
        (xmssHonestLeaves spec params (ofStdVec SK.SEED) layer tree
          (xmssHonestWotsPKs spec params (ofStdVec SK.SEED) layer tree leafSKs))
        level pos hle hpos) =
      (Standards.Rfc8391.Node SK (baseStdADRS layer tree) level pos hy).toList := by
  induction level generalizing pos with
  | zero =>
    simp only [xmssNode, merkleNode, xmssHonestLeaves, xmssHonestWotsPKs, Standards.Rfc8391.Node]
    have hpos32 : pos < 2 ^ 32 := lt_trans (by simpa using hpos) params.h_lt
    have hbv : BitVec.ofFin (⟨pos, hpos32⟩ : Fin (2 ^ 32)) = BitVec.ofNat 32 pos :=
      BitVec.eq_of_toNat_eq (by simp; omega)
    have hots : ∀ i : Fin params.wots.len,
        wotsGenPK spec.toWOTSHashSpec params.wots
          (toByteListVec (leafSKs ⟨pos, by simpa using hpos⟩))
          (ofStdVec SK.SEED)
          (ADRS.ots layer tree ⟨pos, hpos32⟩ 0 0 0) i =
        ofStdVec ((WOTS_genPK (SK.wots_sk ⟨pos, by omega⟩) SK.SEED
          (((baseStdADRS layer tree).setType 0).setOTSAddress (BitVec.ofNat 32 pos)))[i.val]'(hm.len_eq ▸ i.isLt)) := by
      intro i
      apply toStdBytes_injective
      have hvec : toByteListVec (leafSKs ⟨pos, by simpa using hpos⟩) =
          fun j : Fin params.wots.len =>
            ofStdVec ((SK.wots_sk ⟨pos, by omega⟩)[j.val]'(hm.len_eq ▸ j.isLt)) :=
        funext fun j => hsk ⟨pos, by simpa using hpos⟩ j
      rw [hvec, wotsGenPK_equiv hh.toWOTS hm, toStdADRS_ots, toStdBytes_ofStdVec, hbv]
    have hfn : (wotsGenPK spec.toWOTSHashSpec params.wots
          (toByteListVec (leafSKs ⟨pos, by simpa using hpos⟩))
          (ofStdVec SK.SEED)
          (ADRS.ots layer tree ⟨pos, hpos32⟩ 0 0 0)) =
        fun i : Fin params.wots.len =>
          ofStdVec ((WOTS_genPK (SK.wots_sk ⟨pos, by omega⟩) SK.SEED
            (((baseStdADRS layer tree).setType 0).setOTSAddress (BitVec.ofNat 32 pos)))[i.val]'(hm.len_eq ▸ i.isLt)) :=
      funext hots
    rw [hfn, ltree_equiv hh hm, hbv]
  | succ l ih =>
    simp only [xmssNode, merkleNode, Standards.Rfc8391.Node]
    have hl := ih (2 * pos) (by omega)
      (by have := two_mul_lt_pow_sub hle hpos; omega) (Standards.Rfc8391.children hy).1
    have hr := ih (2 * pos + 1) (by omega)
      (two_mul_lt_pow_sub hle hpos) (Standards.Rfc8391.children hy).2
    have hl' : xmssNode spec params (ofStdVec SK.SEED) layer tree
          (xmssHonestLeaves spec params (ofStdVec SK.SEED) layer tree
            (xmssHonestWotsPKs spec params (ofStdVec SK.SEED) layer tree leafSKs))
          l (2 * pos) (by omega) (by have := two_mul_lt_pow_sub hle hpos; omega) =
        ofStdVec (Standards.Rfc8391.Node SK (baseStdADRS layer tree) l (2 * pos)
          (Standards.Rfc8391.children hy).1) := by
      apply toStdBytes_injective; rw [hl, toStdBytes_ofStdVec]
    have hr' : xmssNode spec params (ofStdVec SK.SEED) layer tree
          (xmssHonestLeaves spec params (ofStdVec SK.SEED) layer tree
            (xmssHonestWotsPKs spec params (ofStdVec SK.SEED) layer tree leafSKs))
          l (2 * pos + 1) (by omega) (two_mul_lt_pow_sub hle hpos) =
        ofStdVec (Standards.Rfc8391.Node SK (baseStdADRS layer tree) l (2 * pos + 1)
          (Standards.Rfc8391.children hy).2) := by
      apply toStdBytes_injective; rw [hr, toStdBytes_ofStdVec]
    change toStdBytes (randHash spec
        (xmssNode spec params (ofStdVec SK.SEED) layer tree _ l (2 * pos) _ _)
        (xmssNode spec params (ofStdVec SK.SEED) layer tree _ l (2 * pos + 1) _ _)
        (ofStdVec SK.SEED) (xmssTreeADRS layer tree l pos)) = _
    rw [hl', hr', randHash_equiv hh, toStdADRS_xmssTreeADRS]

/-- **RFC 8391 Algorithm 9 (`treeHash`) equivalence**: every subtree root computed by `xmssNode`
equals `Standards.Rfc8391.treeHash`. -/
theorem xmssNode_equiv_treeHash {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS) (hh_eq : params.h = h)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (SK : PrivateKey h)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (leafSKs u i).toList = ofStdVec ((SK.wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt)))
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level))
    (hs : pos * 2 ^ level + 2 ^ level ≤ 2 ^ h := by
      have : 2 ^ (h - level) * 2 ^ level = 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h1 : (pos + 1) * 2 ^ level ≤ 2 ^ h :=
        (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (hh_eq ▸ hpos))).trans_eq this
      simpa [Nat.succ_mul] using h1) :
    some (toStdBytes (xmssNode spec params (ofStdVec SK.SEED) layer tree
        (xmssHonestLeaves spec params (ofStdVec SK.SEED) layer tree
          (xmssHonestWotsPKs spec params (ofStdVec SK.SEED) layer tree leafSKs))
        level pos hle hpos)) =
      (treeHash SK (pos * 2 ^ level) level (baseStdADRS layer tree) hs).map Vector.toList := by
  have hy : (pos + 1) * 2 ^ level ≤ 2 ^ h := by simpa [Nat.succ_mul] using hs
  rw [treeHash_eq SK level pos hy, Option.map_some]
  congr 1
  exact xmssNode_equiv_Node hh hm hh_eq layer tree SK leafSKs hsk level pos hle hpos hy

private theorem node_congr_level [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (SK : PrivateKey h) (A : Address) {l₁ l₂ : ℕ} (hl : l₁ = l₂) (pos : ℕ)
    (hy₁ : (pos + 1) * 2 ^ l₁ ≤ 2 ^ h) (hy₂ : (pos + 1) * 2 ^ l₂ ≤ 2 ^ h) :
    Node SK A l₁ pos hy₁ = Node SK A l₂ pos hy₂ := by
  subst hl; rfl

/-- **RFC 8391 Algorithm 10 (`XMSS_keyGen`) equivalence**: `xmssGenPK` at `(0, 0)` reproduces the
exact Merkle root and `SEED` of `XMSS_keyGen.delayed`. -/
theorem xmssGenPK_equiv {spec : XMSSHashSpec} {params : XMSSParams} [P : Standards.Rfc8391.XMSS]
    (hh : XMSSHashAgrees spec P.toFunctions) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (hh_eq : params.h = P.h)
    (wots_sk : Fin (2 ^ P.h) → WOTS.Array) (skPRF seed : 𝔹 P.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (leafSKs u i).toList = ofStdVec ((wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt))) :
    let pk := xmssGenPK spec params 0 0 (ofStdVec seed) leafSKs
    let pkStd := (XMSS_keyGen.delayed wots_sk skPRF seed).2
    toStdBytes pk.root = (getRoot pkStd).toList ∧
      toStdBytes pk.seed = (getSEED pkStd).toList := by
  dsimp only
  have hpair := XMSS.pair_delayed wots_sk skPRF seed
  refine ⟨?_, ?_⟩
  · rw [hpair.2.1, hpair.1]
    have hnd := xmssNode_equiv_Node (h := P.h) hh hm hh_eq 0 0
      (XMSS_keyGen.delayed wots_sk skPRF seed).1 leafSKs
      (fun u i => hsk u i) params.h 0 (le_refl _) (by simp) (by simp [hh_eq])
    rw [baseStdADRS_zero, node_congr_level _ _ hh_eq 0 _ (by simp)] at hnd
    simpa [xmssGenPK, xmssTreeRoot, xmssNode, merkleTreeRoot, XMSS_keyGen.delayed] using hnd
  · rw [hpair.2.2]
    simp [xmssGenPK, XMSS_keyGen.delayed]

/-- **RFC 8391 Section 4.1.9 (`buildAuth`) equivalence**: `xmssAuthPath` matches `buildAuth` at
every tree level `l : Fin params.h`. -/
theorem xmssAuthPath_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS) (hh_eq : params.h = h)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (SK : PrivateKey h)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (leafSKs u i).toList = ofStdVec ((SK.wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt)))
    (idx : Fin (2 ^ params.h)) (l : Fin params.h) :
    toStdBytes (xmssAuthPath spec params (ofStdVec SK.SEED) layer tree
        (xmssHonestLeaves spec params (ofStdVec SK.SEED) layer tree
          (xmssHonestWotsPKs spec params (ofStdVec SK.SEED) layer tree leafSKs)) idx l) =
      ((buildAuth SK ⟨idx.val, hh_eq ▸ idx.isLt⟩ (baseStdADRS layer tree))[l.val]'(hh_eq ▸ l.isLt)).toList := by
  rw [getElem_buildAuth SK ⟨idx.val, hh_eq ▸ idx.isLt⟩ l.val (hh_eq ▸ l.isLt)]
  have hnd := xmssNode_equiv_Node hh hm hh_eq layer tree SK leafSKs hsk l.val
    (merkleSibling (idx.val / 2 ^ l.val)) (Nat.le_of_lt l.isLt)
    (merkleSibling_lt l.isLt (div_two_pow_lt idx.isLt))
    (by
      rw [merkleSibling_eq_xor_one]
      exact Nat.succ_mul .. ▸ sibling_le (hh_eq ▸ idx.isLt) (hh_eq ▸ l.isLt))
  have hpos_eq : merkleSibling (idx.val / 2 ^ l.val) = idx.val / 2 ^ l.val ^^^ 1 :=
    merkleSibling_eq_xor_one _
  simpa only [xmssAuthPath, merkleAuthPath, xmssNode, hpos_eq] using hnd

/-- **RFC 8391 Algorithm 11 (`treeSig`) equivalence**: `xmssTreeSig` agrees componentwise with
`getSig_ots` and `getAuth` of `Standards.Rfc8391.treeSig`. -/
theorem xmssTreeSig_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS) (hh_eq : params.h = h)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (SK : PrivateKey h)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (leafSKs u i).toList = ofStdVec ((SK.wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt)))
    (idx : Fin (2 ^ params.h)) (M' : 𝔹 P.n)
    (hd : (ofStdVec M').length = params.wots.n := by simp [hm.n_eq]) :
    let tsig := xmssTreeSig spec params layer tree (ofStdVec SK.SEED) leafSKs idx (ofStdVec M') hd
    let tsigStd := treeSig M' SK ⟨idx.val, hh_eq ▸ idx.isLt⟩ (baseStdADRS layer tree)
    (∀ i : Fin params.wots.len,
      toStdBytes (tsig.wotsSig i) = ((getSig_ots tsigStd)[i.val]'(hm.len_eq ▸ i.isLt)).toList) ∧
    (∀ l : Fin params.h,
      toStdBytes (tsig.authPath l) = ((getAuth tsigStd)[l.val]'(hh_eq ▸ l.isLt)).toList) := by
  dsimp only
  simp only [xmssTreeSig, treeSig, parts_flatten]
  refine ⟨fun i => ?_, fun l => xmssAuthPath_equiv hh hm hh_eq layer tree SK leafSKs hsk idx l⟩
  have hvec : toByteListVec (leafSKs idx) =
      fun j : Fin params.wots.len =>
        ofStdVec ((SK.wots_sk ⟨idx.val, hh_eq ▸ idx.isLt⟩)[j.val]'(hm.len_eq ▸ j.isLt)) :=
    funext fun j => hsk idx j
  rw [hvec, wotsSign_equiv hh.toWOTS hm, toStdADRS_ots]
  have hlt32 : idx.val < 2 ^ 32 := lt_trans idx.isLt params.h_lt
  have hword : BitVec.ofFin (⟨idx.val, hlt32⟩ : Fin (2 ^ 32)) =
      word idx.val (by have := two_pow_height h; have := idx.isLt; omega) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hword]

/-- **RFC 8391 Algorithm 12/14 (`H_msg`) digest equivalence**. -/
theorem xmssMessageDigest_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (r root : 𝔹 P.n) (idx : ℕ) (hidx : idx < 2 ^ (8 * P.n))
    (msg : Standards.Bytes) (hM : P.fits msg.length) :
    toStdBytes (xmssMessageDigest spec params (ofStdVec r) (ofStdVec root) idx (ofStdBytes msg)) =
      (P.H_msg ((r ++ root ++ toByte idx P.n hidx).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) msg hM).toList := by
  unfold xmssMessageDigest
  have hkey : ofStdVec r ++ ofStdVec root ++ (natToFixedBytesBE params.wots.n idx).toList =
      ofStdVec ((r ++ root ++ toByte idx P.n hidx).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) := by
    apply toStdBytes_injective
    rw [toStdBytes_append, toStdBytes_append, toStdBytes_ofStdVec, toStdBytes_ofStdVec,
      hm.n_eq, toByte_equiv hidx, toStdBytes_ofStdVec, Vector.toList_cast, Vector.toList_append,
      Vector.toList_append]
  rw [hkey, hh.hMsg_eq]

/-- **RFC 8391 Algorithm 13 (`XMSS_rootFromSig`) equivalence**: for any `(layer, tree)`, valid
leaf `idx < 2 ^ h`, digest `M'`, reduced signature `(sig_ots, auth)`, and `SEED`,
`xmssRootFromSig` produces the exact `n`-byte root of `Standards.Rfc8391.XMSS_rootFromSig`. -/
theorem xmssRootFromSig_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.Functions] {h : ℕ} [Height h]
    (hh : XMSSHashAgrees spec P) (hm : WOTSParamsMatch params.wots P.toWOTS) (hh_eq : params.h = h)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) (M' seed : 𝔹 P.n)
    (sig_ots : WOTS.Array) (auth : Vector (𝔹 P.n) h)
    (hd : (ofStdVec M').length = params.wots.n := by simp [hm.n_eq]) :
    toStdBytes (xmssRootFromSig spec params layer tree idx (ofStdVec M') hd
        ⟨fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt)),
         fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))⟩
        (ofStdVec seed)) =
      (XMSS_rootFromSig (word idx.val (lt_trans idx.isLt params.h_lt))
        sig_ots auth M' seed (baseStdADRS layer tree)).toList := by
  have hlt32 : idx.val < 2 ^ 32 := lt_trans idx.isLt params.h_lt
  have hword : BitVec.ofFin (⟨idx.val, hlt32⟩ : Fin (2 ^ 32)) = word idx.val hlt32 :=
    BitVec.eq_of_toNat_eq (by simp)
  have hpk : wotsPKFromSig spec.toWOTSHashSpec params.wots
        (fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt))) (ofStdVec M') hd
        (ofStdVec seed) (ADRS.ots layer tree ⟨idx.val, hlt32⟩ 0 0 0) =
      fun i => ofStdVec ((WOTS_pkFromSig M' sig_ots
        (((baseStdADRS layer tree).setType 0).setOTSAddress (word idx.val hlt32)) seed)[i.val]'(hm.len_eq ▸ i.isLt)) := by
    funext i
    apply toStdBytes_injective
    rw [wotsPKFromSig_equiv hh.toWOTS hm, toStdADRS_ots, hword, toStdBytes_ofStdVec]
  set pkOTSStd := WOTS_pkFromSig M' sig_ots
    (((baseStdADRS layer tree).setType 0).setOTSAddress (word idx.val hlt32)) seed
  have hleaf : toStdBytes (Cslib.Crypto.Protocols.HashSig.ltree spec params.wots
        (wotsPKFromSig spec.toWOTSHashSpec params.wots
          (fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt))) (ofStdVec M') hd
          (ofStdVec seed) (ADRS.ots layer tree ⟨idx.val, hlt32⟩ 0 0 0))
        (ofStdVec seed) (ADRS.ltree layer tree ⟨idx.val, hlt32⟩ 0 0 0)) =
      (Standards.Rfc8391.ltree pkOTSStd seed
        (((baseStdADRS layer tree).setType 1).setLTreeAddress (word idx.val hlt32))).toList := by
    rw [hpk, ltree_equiv hh hm, hword]
  set leafCslib := Cslib.Crypto.Protocols.HashSig.ltree spec params.wots
    (wotsPKFromSig spec.toWOTSHashSpec params.wots
      (fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt))) (ofStdVec M') hd
      (ofStdVec seed) (ADRS.ots layer tree ⟨idx.val, hlt32⟩ 0 0 0))
    (ofStdVec seed) (ADRS.ltree layer tree ⟨idx.val, hlt32⟩ 0 0 0)
  unfold xmssRootFromSig xmssRootFromLeaf
  simp only [XMSS_rootFromSig, Standards.ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  have hset1 : (((baseStdADRS layer tree).setType 0).setOTSAddress (word idx.val hlt32)).setType 1 =
      (baseStdADRS layer tree).setType 1 :=
    (Standards.Rfc8391.Address.setType_again _ _ _ _).1
  have hset2 : ((((baseStdADRS layer tree).setType 1).setLTreeAddress (word idx.val hlt32)).setType 2) =
      (baseStdADRS layer tree).setType 2 :=
    (Standards.Rfc8391.Address.setType_again _ _ _ _).2
  have hfold := Standards.Rfc8391.foldl_finRange (k := h)
    (fun k (r : Address × 𝔹 P.n) =>
      (∃ x, r.1 = Standards.Rfc8391.at' ((baseStdADRS layer tree).setType 2) x (idx.val / 2 ^ k)) ∧
      ∀ (hk : k ≤ params.h),
        toStdBytes (xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
          (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) k hk) = r.2.toList)
    (fun (r : Address × 𝔹 P.n) (k : Fin h) =>
      let A := r.1.setTreeHeight (word k.val (by have := Height.le (h := h); omega))
      if (word idx.val hlt32).toNat / 2 ^ k.val % 2 = 0 then
        let A' := A.setTreeIndex (A.getTreeIndex / 2)
        (A', RAND_HASH r.2 auth[k] seed A')
      else
        let A' := A.setTreeIndex ((A.getTreeIndex - 1) / 2)
        (A', RAND_HASH auth[k] r.2 seed A'))
    (s := (((((baseStdADRS layer tree).setType 0).setOTSAddress (word idx.val hlt32)).setType 1 |>.setLTreeAddress (word idx.val hlt32)).setType 2 |>.setTreeIndex (word idx.val hlt32),
      Standards.Rfc8391.ltree pkOTSStd seed
        ((((baseStdADRS layer tree).setType 0).setOTSAddress (word idx.val hlt32)).setType 1 |>.setLTreeAddress (word idx.val hlt32))))
    ⟨⟨0, by
        rw [hset1, hset2]
        apply Address.ext; intro i hi
        simp only [Standards.Rfc8391.at', baseStdADRS, Address.setLayerAddress,
          Address.setTreeAddress, Address.setType, Address.setTreeHeight, Address.setTreeIndex,
          Address.set, Address.zero, Nat.pow_zero, Nat.div_one]
        interval_cases i
        all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp [word]; omega)⟩,
     fun _ => by rw [hset1]; exact hleaf⟩
    (by
      rintro k ⟨A, cur⟩ ⟨⟨x, rfl⟩, hcur⟩
      have hk_p : k.val < params.h := hh_eq.symm ▸ k.isLt
      have hcur' : xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
            (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) k.val (Nat.le_of_lt hk_p) =
          ofStdVec cur := by
        apply toStdBytes_injective; rw [hcur (Nat.le_of_lt hk_p), toStdBytes_ofStdVec]
      have hlt_k : idx.val / 2 ^ k.val < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hlt32
      have hhalf : idx.val / 2 ^ (k.val + 1) = idx.val / 2 ^ k.val / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hword_k : word k.val (by have := Height.le (h := h); omega) = BitVec.ofNat 32 k.val :=
        BitVec.ofNatLT_eq_ofNat ..
      have htoNat : (word idx.val hlt32).toNat = idx.val := by simp [word]
      dsimp only
      rw [hword_k, htoNat, Standards.Rfc8391.at'_setHeight, Standards.Rfc8391.at'_index]
      by_cases heven : idx.val / 2 ^ k.val % 2 = 0
      · simp only [heven, ↓reduceIte, Standards.Rfc8391.half_even hlt_k,
          Standards.Rfc8391.at'_setIndex, hhalf]
        refine ⟨⟨k.val, rfl⟩, fun hk1 => ?_⟩
        simp only [xmssClimb, merkleClimb, heven, ↓reduceIte]
        change toStdBytes (randHash spec
            (xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
              (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) k.val (Nat.le_of_lt hk_p))
            (ofStdVec (auth[k.val]'(hh_eq ▸ hk_p))) (ofStdVec seed)
            (xmssTreeADRS layer tree k.val (idx.val / 2 ^ (k.val + 1)))) = _
        rw [hcur', randHash_equiv hh, toStdADRS_xmssTreeADRS, hhalf]
        rfl
      · simp only [heven, ↓reduceIte, Standards.Rfc8391.half_odd hlt_k heven,
          Standards.Rfc8391.at'_setIndex, hhalf]
        refine ⟨⟨k.val, rfl⟩, fun hk1 => ?_⟩
        simp only [xmssClimb, merkleClimb, heven, ↓reduceIte]
        change toStdBytes (randHash spec
            (ofStdVec (auth[k.val]'(hh_eq ▸ hk_p)))
            (xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
              (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) k.val (Nat.le_of_lt hk_p))
            (ofStdVec seed)
            (xmssTreeADRS layer tree k.val (idx.val / 2 ^ (k.val + 1)))) = _
        rw [hcur', randHash_equiv hh, toStdADRS_xmssTreeADRS, hhalf]
        rfl)
  have hfinal := hfold.2 (by omega)
  have hclimb_eq : xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
        (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) params.h (le_refl _) =
      xmssClimb spec params (ofStdVec seed) layer tree idx leafCslib
        (fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))) h (by omega) := by
    cases hh_eq; rfl
  rw [hclimb_eq]
  exact hfinal

/-- **RFC 8391 Algorithm 12 (`XMSS_sign`) equivalence**: for every unexhausted `XMSS` key pair
(`sk.idx < 2 ^ h`) and valid message length (`P.fits msg.length`), `xmssSign` succeeds and
produces the exact same updated index, randomizer `r`, WOTS+ signature, and authentication path
as `Standards.Rfc8391.XMSS_sign`. -/
theorem xmssSign_equiv {spec : XMSSHashSpec} {params : XMSSParams} [P : Standards.Rfc8391.XMSS]
    (hh : XMSSHashAgrees spec P.toFunctions) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (hh_eq : params.h = P.h)
    (SK : PrivateKey P.h) (PK : PublicKey) (hpair : XMSS.Pair SK PK)
    (sk : XMSSSecretKey params)
    (hidx : sk.idx = SK.idx)
    (hprf : sk.skPRF.toList = ofStdVec SK.SK_PRF)
    (hseed : sk.seed.toList = ofStdVec SK.SEED)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      (sk.leafSKs u i).toList = ofStdVec ((SK.wots_sk ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt)))
    (msg : Standards.Bytes) (hM : P.fits msg.length) (hi : SK.idx < 2 ^ P.h) :
    let hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
    let (SK', sigStd) := XMSS_sign msg SK hM hi
    ∃ sig sk', xmssSign spec params hspec 0 0 sk (ofStdBytes msg) = some (sig, sk') ∧
      sk'.idx = SK'.idx ∧
      sig.idx = (toInt (part sigStd 0 4)).toNat ∧
      toStdBytes sig.r = (part sigStd 4 P.n).toList ∧
      (∀ i : Fin params.wots.len,
        toStdBytes (sig.treeSig.wotsSig i) =
          ((getSig_ots (h := P.h) (part sigStd (4 + P.n) ((len + P.h) * P.n)))[i.val]'(hm.len_eq ▸ i.isLt)).toList) ∧
      (∀ l : Fin params.h,
        toStdBytes (sig.treeSig.authPath l) =
          ((getAuth (h := P.h) (part sigStd (4 + P.n) ((len + P.h) * P.n)))[l.val]'(hh_eq ▸ l.isLt)).toList) := by
  have hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
  have hq : sk.idx < 2 ^ params.h := by rw [hidx, hh_eq]; exact hi
  have hlt32 : SK.idx < 2 ^ 32 := Nat.lt_of_lt_of_le hi (two_pow_height P.h)
  have hlt256 : SK.idx < 2 ^ (8 * 32) := lt_trans hlt32 (by decide)
  have hltn : SK.idx < 2 ^ (8 * P.n) := lt_trans hlt32 (lt_of_lt_of_le (by decide) (@two_pow_n P.toFunctions))
  have hroot_eq : (xmssGenPK spec params 0 0 sk.seed.toList sk.leafSKs).root = ofStdVec SK.root := by
    apply toStdBytes_injective
    rw [hseed, hpair.1, toStdBytes_ofStdVec]
    have hnd := xmssNode_equiv_Node (h := P.h) hh hm hh_eq 0 0 SK sk.leafSKs hsk
      params.h 0 (le_refl _) (by simp) (by simp [hh_eq])
    rw [baseStdADRS_zero, node_congr_level _ _ hh_eq 0 _ (by simp)] at hnd
    simpa [xmssGenPK, xmssTreeRoot, xmssNode, merkleTreeRoot] using hnd
  have hr_eq : spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList =
      ofStdVec (P.PRF SK.SK_PRF (toByte SK.idx 32 hlt256)) := by
    apply toStdBytes_injective
    have htb : (natToFixedBytesBE 32 sk.idx).toList = ofStdVec (toByte SK.idx 32 hlt256) := by
      apply toStdBytes_injective; rw [hidx, toByte_equiv hlt256, toStdBytes_ofStdVec]
    rw [hprf, htb, hh.toWOTS.prf_eq, toStdBytes_ofStdVec]
  set rStd := P.PRF SK.SK_PRF (toByte SK.idx 32 hlt256)
  set M'Std := P.H_msg ((rStd ++ SK.root ++ toByte SK.idx P.n hltn).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) msg hM
  have hdig_eq : xmssMessageDigest spec params
        (spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList)
        (xmssGenPK spec params 0 0 sk.seed.toList sk.leafSKs).root sk.idx (ofStdBytes msg) =
      ofStdVec M'Std := by
    apply toStdBytes_injective
    rw [hr_eq, hroot_eq, hidx, xmssMessageDigest_equiv hh hm rStd SK.root SK.idx hltn msg hM,
      toStdBytes_ofStdVec]
  simp only [xmssSign, hq, ↓reduceDIte, XMSS_sign, part_three, toInt_toByte, BitVec.toNat_ofNatLT]
  refine ⟨_, _, rfl, by simp [hidx], hidx, ?_, ?_⟩
  · change toStdBytes (spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList) = rStd.toList
    rw [hr_eq, toStdBytes_ofStdVec]
  · have hts := xmssTreeSig_equiv (h := P.h) hh hm hh_eq 0 0 { SK with idx := SK.idx + 1 }
      sk.leafSKs hsk ⟨sk.idx, hq⟩ M'Std (by simp [hm.n_eq])
    rw [baseStdADRS_zero] at hts
    have hidx_fin : (⟨sk.idx, hh_eq ▸ hq⟩ : Fin (2 ^ P.h)) = ⟨SK.idx, hi⟩ := Fin.ext hidx
    rw [hidx_fin] at hts
    have htsig_congr :
        xmssTreeSig spec params 0 0 sk.seed.toList sk.leafSKs ⟨sk.idx, hq⟩
          (xmssMessageDigest spec params
            (spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList)
            (xmssGenPK spec params 0 0 sk.seed.toList sk.leafSKs).root sk.idx (ofStdBytes msg))
          (by rw [hdig_eq]; simp [hm.n_eq]) =
        xmssTreeSig spec params 0 0 (ofStdVec SK.SEED) sk.leafSKs ⟨sk.idx, hq⟩ (ofStdVec M'Std)
          (by simp [hm.n_eq]) := by
      simp only [xmssTreeSig, hseed]
      congr 1
      exact wotsSign_congr_msg _ _ _ _ _ hdig_eq _ _
    change (∀ i : Fin params.wots.len,
        toStdBytes ((xmssTreeSig spec params 0 0 sk.seed.toList sk.leafSKs ⟨sk.idx, hq⟩ _ _).wotsSig i) = _) ∧
      (∀ l : Fin params.h,
        toStdBytes ((xmssTreeSig spec params 0 0 sk.seed.toList sk.leafSKs ⟨sk.idx, hq⟩ _ _).authPath l) = _)
    rw [htsig_congr]
    exact hts

/-- **RFC 8391 Algorithm 14 (`XMSS_verify`) equivalence**: on all valid leaf indices `idx < 2 ^ h`,
valid-length keys and signatures, and `P.fits msg.length`, `xmssVerify` at `(0, 0)` agrees
identically with `Standards.Rfc8391.XMSS_verify`. -/
theorem xmssVerify_equiv {spec : XMSSHashSpec} {params : XMSSParams} [P : Standards.Rfc8391.XMSS]
    (hh : XMSSHashAgrees spec P.toFunctions) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (hh_eq : params.h = P.h)
    (root seed r : 𝔹 P.n) (idx : Fin (2 ^ params.h))
    (sig_ots : WOTS.Array) (auth : Vector (𝔹 P.n) P.h)
    (msg : Standards.Bytes) (hM : P.fits msg.length) :
    let hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
    let pk : XMSSPublicKey := ⟨ofStdVec root, ofStdVec seed⟩
    let sig : XMSSSignature params :=
      ⟨idx.val, ofStdVec r,
        ⟨fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt)),
         fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))⟩⟩
    let pkWire : PublicKey := Standards.bytesBE (n := 4) P.OID ++ root ++ seed
    let sigWire : XMSS.Signature :=
      toByte idx.val 4 (lt_trans idx.isLt params.h_lt) ++ r ++ (sig_ots ++ auth).flatten
    xmssVerify spec params hspec 0 0 pk (ofStdBytes msg) sig =
      XMSS_verify sigWire msg pkWire hM := by
  have hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
  have hlt32 : idx.val < 2 ^ 32 := lt_trans idx.isLt params.h_lt
  have hltn : idx.val < 2 ^ (8 * P.n) :=
    lt_trans hlt32 (lt_of_lt_of_le (by decide) (@two_pow_n P.toFunctions))
  have hlen3 : (ofStdVec r).length = params.wots.n ∧ (ofStdVec root).length = params.wots.n ∧
      (ofStdVec seed).length = params.wots.n := by simp [hm.n_eq]
  simp only [xmssVerify, idx.isLt, hlen3, and_self, ↓reduceDIte, XMSS_verify, part_three,
    toInt_toByte, BitVec.toNat_ofNatLT, parts_key, parts_flatten]
  set M'Std := P.H_msg ((r ++ root ++ toByte idx.val P.n hltn).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) msg hM
  have hdig : xmssMessageDigest spec params (ofStdVec r) (ofStdVec root) idx.val (ofStdBytes msg) =
      ofStdVec M'Std := by
    apply toStdBytes_injective
    rw [xmssMessageDigest_equiv hh hm r root idx.val hltn msg hM, toStdBytes_ofStdVec]
  have hroot := xmssRootFromSig_equiv (h := P.h) hh hm hh_eq 0 0 idx M'Std seed sig_ots auth
    (by simp [hm.n_eq])
  rw [baseStdADRS_zero] at hroot
  have hcongr := xmssRootFromSig_congr_digest spec 0 0 idx
    ((xmssMessageDigest_length spec params hspec hlen3.1 hlen3.2.1 idx.val (ofStdBytes msg)).trans hspec)
    (by simp [hm.n_eq]) hdig
    ⟨fun i => ofStdVec (sig_ots[i.val]'(hm.len_eq ▸ i.isLt)),
     fun l => ofStdVec (auth[l.val]'(hh_eq ▸ l.isLt))⟩
    (ofStdVec seed)
  rw [hcongr]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, heq⟩
    have h2 := congrArg toStdBytes heq
    rw [hroot, toStdBytes_ofStdVec] at h2
    exact Vector.toList_inj.mp h2
  · intro heq
    refine ⟨fun i => by simp [hm.n_eq], fun l => by simp [hm.n_eq], ?_⟩
    apply toStdBytes_injective
    rw [hroot, heq, toStdBytes_ofStdVec]

/-! ### 2.3 XMSS^MT Equivalence (RFC 8391 Section 4.2, Algorithms 16–17) -/

/-- **RFC 8391 Section 4.2 (`idx_leaf`) equivalence** across all hypertree layers. -/
theorem xmssmtLeafIdx_equiv {params : XMSSParams} [P : Standards.Rfc8391.XMSSMT]
    {extraLayers : ℕ} (hh_eq : params.h = P.h / P.d)
    (globalIdx : ℕ) (hidx : globalIdx < 2 ^ 64) (l : Fin (extraLayers + 1)) :
    (xmssmtLeafIdx params globalIdx l).val =
      (XMSSMT.leaf (BitVec.ofNatLT globalIdx hidx) l.val).val := by
  simp only [xmssmtLeafIdx, XMSSMT.leaf, leastSignificant, Standards.val_mod, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow, hh_eq]
  have hcast : ((globalIdx / 2 ^ (l.val * (P.h / P.d)) : ℕ) : Int) % ((2 ^ (P.h / P.d) : ℕ) : Int) =
      (((globalIdx / 2 ^ (l.val * (P.h / P.d))) % 2 ^ (P.h / P.d) : ℕ) : Int) :=
    (Int.natCast_emod ..).symm
  rw [hcast, Int.toNat_natCast]

/-- **RFC 8391 Section 4.2 (`idx_tree`) equivalence** across all hypertree layers. -/
theorem xmssmtTreeAddr_equiv {params : XMSSParams} [P : Standards.Rfc8391.XMSSMT]
    {extraLayers : ℕ} (hh_eq : params.h = P.h / P.d)
    (globalIdx : ℕ) (hidx : globalIdx < 2 ^ 64) (l : Fin (extraLayers + 1)) :
    (xmssmtTreeAddr params globalIdx l).val =
      (XMSSMT.tree (BitVec.ofNatLT globalIdx hidx) l.val).toNat := by
  have hdiv : globalIdx / 2 ^ ((l.val + 1) * (P.h / P.d)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) hidx
  simp only [xmssmtTreeAddr, XMSSMT.tree, Fin.ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow, hh_eq, Nat.mod_eq_of_lt hdiv]

/-- **RFC 8391 Algorithm 17 (`XMSSMT_verify`) equivalence**: on every valid hypertree index
`globalIdx < 2 ^ P.h`, valid-length keys/signatures, and `P.fits msg.length`, `xmssmtVerify`
agrees identically with `Standards.Rfc8391.XMSSMT_verify`. -/
theorem xmssmtVerify_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.XMSSMT] {extraLayers : ℕ}
    (hh : XMSSHashAgrees spec P.toFunctions) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (hh_eq : params.h = P.h / P.d) (hd_eq : extraLayers + 1 = P.d)
    (root seed r : 𝔹 P.n) (globalIdx : ℕ) (hidx : globalIdx < 2 ^ P.h)
    (layerSigs : Vector (ReducedSignature (P.h / P.d)) P.d)
    (msg : Standards.Bytes) (hM : P.fits msg.length) :
    let hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
    let pk : XMSSPublicKey := ⟨ofStdVec root, ofStdVec seed⟩
    let sig : XMSSMTSignature params extraLayers :=
      ⟨ofStdVec r, fun l =>
        let s := layerSigs[l.val]'(hd_eq ▸ l.isLt)
        ⟨fun i => ofStdVec ((getSig_ots s)[i.val]'(hm.len_eq ▸ i.isLt)),
         fun j => ofStdVec ((getAuth s)[j.val]'(hh_eq ▸ j.isLt))⟩⟩
    let hceil : globalIdx < 2 ^ (8 * Standards.ceilDiv P.h 8) :=
      Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by unfold Standards.ceilDiv; omega))
    let pkWire : PublicKey := Standards.bytesBE (n := 4) P.OID ++ root ++ seed
    let sigWire : XMSSMT.Signature :=
      toByte globalIdx (Standards.ceilDiv P.h 8) hceil ++ r ++
        layerSigs.flatten.cast XMSSMT.length_reduced
    xmssmtVerify spec params hspec extraLayers pk globalIdx (ofStdBytes msg) sig =
      XMSSMT_verify sigWire msg pkWire hM := by
  have hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
  have hd_range := @XMSSMT.d_range P
  have htot : (extraLayers + 1) * params.h = P.h := by rw [hd_eq, hh_eq, hd_range.2.2]
  have hidx_cslib : globalIdx < 2 ^ ((extraLayers + 1) * params.h) := by rwa [htot]
  have hlt64 : globalIdx < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) P.layers.2.1)
  have hltn : globalIdx < 2 ^ (8 * P.n) :=
    Nat.lt_of_lt_of_le hlt64 (@two_pow_n P.toFunctions)
  have hceil : globalIdx < 2 ^ (8 * Standards.ceilDiv P.h 8) :=
    Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by unfold Standards.ceilDiv; omega))
  have hlen3 : (ofStdVec r).length = params.wots.n ∧ (ofStdVec root).length = params.wots.n ∧
      (ofStdVec seed).length = params.wots.n := by simp [hm.n_eq]
  set sig : XMSSMTSignature params extraLayers :=
    ⟨ofStdVec r, fun l =>
      let s := layerSigs[l.val]'(hd_eq ▸ l.isLt)
      ⟨fun i => ofStdVec ((getSig_ots s)[i.val]'(hm.len_eq ▸ i.isLt)),
       fun j => ofStdVec ((getAuth s)[j.val]'(hh_eq ▸ j.isLt))⟩⟩
  set idxBV : BitVec 64 := BitVec.ofNatLT globalIdx hlt64
  set M'Std := P.H_msg ((r ++ root ++ toByte globalIdx P.n hltn).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) msg hM
  have hdig : xmssMessageDigest spec params (ofStdVec r) (ofStdVec root) globalIdx (ofStdBytes msg) =
      ofStdVec M'Std := by
    apply toStdBytes_injective
    rw [xmssMessageDigest_equiv hh hm r root globalIdx hltn msg hM, toStdBytes_ofStdVec]
  have hplace : ∀ (l : Fin (extraLayers + 1)),
      baseStdADRS (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params globalIdx l) =
        XMSSMT.place idxBV l.val := fun l => by
    have h1 : BitVec.ofFin (Fin.ofNat (2 ^ 32) l.val) = BitVec.ofNat 32 l.val :=
      BitVec.eq_of_toNat_eq (by simp [Fin.ofNat])
    have h2 : BitVec.ofFin (xmssmtTreeAddr params globalIdx l) = XMSSMT.tree idxBV l.val :=
      BitVec.eq_of_toNat_eq (by simpa using xmssmtTreeAddr_equiv hh_eq globalIdx hlt64 l)
    simp only [baseStdADRS, XMSSMT.place, h1, h2]
  have hlayer_step : ∀ (l : Fin (extraLayers + 1)) (nodeIn : 𝔹 P.n)
      (hnodeIn : (ofStdVec nodeIn).length = params.wots.n),
      toStdBytes (xmssRootFromSig spec params (Fin.ofNat (2 ^ 32) l.val)
          (xmssmtTreeAddr params globalIdx l) (xmssmtLeafIdx params globalIdx l)
          (ofStdVec nodeIn) hnodeIn (sig.layerSig l) (ofStdVec seed)) =
        (XMSS_rootFromSig
          (word (XMSSMT.leaf idxBV l.val).val (by have := two_pow_height (P.h / P.d); omega))
          (getSig_ots (layerSigs[l.val]'(hd_eq ▸ l.isLt)))
          (getAuth (layerSigs[l.val]'(hd_eq ▸ l.isLt)))
          nodeIn seed (XMSSMT.place idxBV l.val)).toList := by
    intro l nodeIn hnodeIn
    have hr := xmssRootFromSig_equiv (h := P.h / P.d) hh hm hh_eq
      (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params globalIdx l)
      (xmssmtLeafIdx params globalIdx l) nodeIn seed
      (getSig_ots (layerSigs[l.val]'(hd_eq ▸ l.isLt)))
      (getAuth (layerSigs[l.val]'(hd_eq ▸ l.isLt))) hnodeIn
    rw [hplace l] at hr
    have hleaf_eq : (xmssmtLeafIdx params globalIdx l).val = (XMSSMT.leaf idxBV l.val).val :=
      xmssmtLeafIdx_equiv hh_eq globalIdx hlt64 l
    have hword_eq : word (xmssmtLeafIdx params globalIdx l).val
          (lt_trans (xmssmtLeafIdx params globalIdx l).isLt params.h_lt) =
        word (XMSSMT.leaf idxBV l.val).val (by have := two_pow_height (P.h / P.d); omega) :=
      BitVec.eq_of_toNat_eq (by simp [hleaf_eq])
    simpa only [sig, hword_eq] using hr
  simp only [xmssmtVerify, hidx_cslib, hlen3, and_self, ↓reduceDIte, XMSSMT_verify,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, parts_key,
    XMSSMT.parts_signature hlt64, BitVec.toNat_ofNatLT]
  have hfold := Standards.foldl_between (a := 1) (b := P.d - 1)
    (fun j (s : Address × Fin (2 ^ (P.h / P.d)) × BitVec 64 × ReducedSignature (P.h / P.d) × 𝔹 P.n) =>
      ∃ (k : ℕ) (hk : k ≤ extraLayers), j = k + 1 ∧
        s.1 = XMSSMT.place idxBV k ∧
        s.2.2.1 = XMSSMT.tree idxBV k ∧
        xmssmtClimbRoot spec params extraLayers (ofStdVec seed) globalIdx sig
          (xmssMessageDigest spec params (ofStdVec r) (ofStdVec root) globalIdx (ofStdBytes msg))
          ((xmssMessageDigest_length spec params hspec hlen3.1 hlen3.2.1 globalIdx (ofStdBytes msg)).trans hspec)
          k hk = some (ofStdVec s.2.2.2.2))
    (fun s ⟨j, hj⟩ =>
      let idx_leaf := leastSignificant (P.h / P.d) s.2.2.1
      let idx_tree := mostSignificant (P.h - (j + 1) * (P.h / P.d)) (P.h - j * (P.h / P.d)) s.2.2.1
      let Sig' := layerSigs[j]'(by omega)
      let A := (s.1.setLayerAddress (word j (by omega))).setTreeAddress idx_tree
      let node := XMSS_rootFromSig
        (word idx_leaf (by have := two_pow_height (P.h / P.d); omega))
        (getSig_ots Sig') (getAuth Sig') s.2.2.2.2 seed A
      (A, idx_leaf, idx_tree, Sig', node))
    (s := ((Address.zero.setLayerAddress 0).setTreeAddress (mostSignificant (P.h - P.h / P.d) P.h idxBV),
      leastSignificant (P.h / P.d) idxBV,
      mostSignificant (P.h - P.h / P.d) P.h idxBV,
      layerSigs[0]'(by omega),
      XMSS_rootFromSig (word (leastSignificant (P.h / P.d) idxBV) (by have := two_pow_height (P.h / P.d); omega))
        (getSig_ots (layerSigs[0]'(by omega))) (getAuth (layerSigs[0]'(by omega))) M'Std seed
        ((Address.zero.setLayerAddress 0).setTreeAddress (mostSignificant (P.h - P.h / P.d) P.h idxBV))))
    (by omega)
    (by
      refine ⟨0, Nat.zero_le _, rfl, ?_, XMSSMT.tree_zero idxBV, ?_⟩
      · rw [XMSSMT.tree_zero]; rfl
      · simp only [xmssmtClimbRoot]
        congr 1
        apply toStdBytes_injective
        rw [xmssRootFromSig_congr_digest spec _ _ _ _ (by simp [hm.n_eq]) hdig,
          hlayer_step ⟨0, Nat.zero_lt_succ _⟩ M'Std (by simp [hm.n_eq]), toStdBytes_ofStdVec]
        simp only [XMSSMT.tree_zero, XMSSMT.place_zero, XMSSMT.leaf_zero idxBV])
    (by
      rintro j hj ⟨A, lf, tr, sg, nd⟩ ⟨k, hk, hjk, rfl, rfl, hclimb⟩
      have hk1 : k + 1 ≤ extraLayers := by omega
      have hkd : k + 1 < P.d := by omega
      dsimp only
      have hj_eq : j = k + 1 := hjk
      subst hj_eq
      simp only [XMSSMT.tree_succ idxBV hkd, XMSSMT.leaf_succ, BitVec.ofNatLT_eq_ofNat,
        XMSSMT.place_succ]
      refine ⟨k + 1, hk1, rfl, rfl, rfl, ?_⟩
      simp only [xmssmtClimbRoot, hclimb, length_ofStdVec, hm.n_eq, ↓reduceDIte]
      congr 1
      apply toStdBytes_injective
      rw [hlayer_step ⟨k + 1, by omega⟩ nd (by simp [hm.n_eq]), toStdBytes_ofStdVec]
      simp only [BitVec.ofNatLT_eq_ofNat])
  obtain ⟨k, hk, hkeq, _, _, hclimb⟩ := hfold
  have hk_top : k = extraLayers := by omega
  subst hk_top
  have hsig_r : sig.r = ofStdVec r := rfl
  simp only [hsig_r, hlen3, and_self, ↓reduceDIte]
  dsimp only [M'Std, idxBV] at hclimb
  rw [hclimb]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, heq⟩
    exact Vector.toList_inj.mp (by simpa using congrArg toStdBytes heq)
  · intro heq
    refine ⟨fun l i => by simp [sig, hm.n_eq], fun l j => by simp [sig, hm.n_eq], ?_⟩
    rw [heq]

/-- **RFC 8391 Algorithm 16 (`XMSSMT_sign`) equivalence on valid single-path inputs**:
when `SK_MT` is an honest unexhausted `XMSS^MT` key pair (`XMSSMT.Pair`, `SK_MT.idx < 2 ^ P.h`),
`r` is derived as `PRF(SK_PRF, toByte(idx, 32))`, and `layerSKs l` supplies the active subtree
keys `SK_MT.xmss_sk (tree idx l) l` on every layer `l`, `xmssmtSign` produces the exact same
`r` and all `d` reduced layer signatures as `Standards.Rfc8391.XMSSMT_sign`. -/
theorem xmssmtSign_equiv {spec : XMSSHashSpec} {params : XMSSParams}
    [P : Standards.Rfc8391.XMSSMT] {extraLayers : ℕ}
    (hh : XMSSHashAgrees spec P.toFunctions) (hm : WOTSParamsMatch params.wots P.toWOTS)
    (hh_eq : params.h = P.h / P.d) (hd_eq : extraLayers + 1 = P.d)
    (SK_MT : XMSSMT.PrivateKey) (PK_MT : PublicKey) (hpair : XMSSMT.Pair SK_MT PK_MT)
    (msg : Standards.Bytes) (hM : P.fits msg.length) (hi : SK_MT.idx < 2 ^ P.h)
    (layerSKs : Fin (extraLayers + 1) → Fin (2 ^ params.h) → Fin params.wots.len →
      FixedBytes params.wots.n)
    (hsk : ∀ (l : Fin (extraLayers + 1)) (u : Fin (2 ^ params.h)) (i : Fin params.wots.len),
      let hlt64 : SK_MT.idx < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) P.layers.2.1)
      (layerSKs l u i).toList =
        ofStdVec ((SK_MT.xmss_sk (XMSSMT.tree (BitVec.ofNatLT SK_MT.idx hlt64) l.val)
          ⟨l.val, hd_eq ▸ l.isLt⟩ ⟨u.val, hh_eq ▸ u.isLt⟩)[i.val]'(hm.len_eq ▸ i.isLt))) :
    let hspec : spec.n = params.wots.n := hh.toWOTS.n_eq.trans hm.n_eq.symm
    let hlt64 : SK_MT.idx < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) P.layers.2.1)
    let hlt256 : SK_MT.idx < 2 ^ (8 * 32) := lt_trans hlt64 (by decide)
    let rStd : 𝔹 P.n := P.PRF SK_MT.SK_PRF (toByte SK_MT.idx 32 hlt256)
    let seedF : FixedBytes params.wots.n :=
      FixedBytes.ofListExact (ofStdVec SK_MT.SEED) (by simp [hm.n_eq])
    let rF : FixedBytes params.wots.n :=
      FixedBytes.ofListExact (ofStdVec rStd) (by simp [hm.n_eq])
    let sigCslib := xmssmtSign spec params hspec extraLayers seedF rF SK_MT.idx layerSKs
      (ofStdBytes msg)
    let sigStd := (XMSSMT_sign msg SK_MT hM hi).2
    toStdBytes sigCslib.r = (getR sigStd).toList ∧
      ∀ (l : Fin (extraLayers + 1)),
        let sStd := getXMSSSignature sigStd l.val (hd_eq ▸ l.isLt)
        (∀ i : Fin params.wots.len,
          toStdBytes ((sigCslib.layerSig l).wotsSig i) =
            ((getSig_ots sStd)[i.val]'(hm.len_eq ▸ i.isLt)).toList) ∧
        (∀ j : Fin params.h,
          toStdBytes ((sigCslib.layerSig l).authPath j) =
            ((getAuth sStd)[j.val]'(hh_eq ▸ j.isLt)).toList) := by
  have hd_range := @XMSSMT.d_range P
  have hlt64 : SK_MT.idx < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) P.layers.2.1)
  have hlt256 : SK_MT.idx < 2 ^ (8 * 32) := lt_trans hlt64 (by decide)
  have hltn : SK_MT.idx < 2 ^ (8 * P.n) :=
    Nat.lt_of_lt_of_le hlt64 (@two_pow_n P.toFunctions)
  have hceil : SK_MT.idx < 2 ^ (8 * Standards.ceilDiv P.h 8) :=
    Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by unfold Standards.ceilDiv; omega))
  obtain ⟨idxBV, SigVec, hidxBV, hall⟩ := XMSSMT.sign_eq msg SK_MT hM hi
  have hidx_eq : idxBV = BitVec.ofNatLT SK_MT.idx hlt64 :=
    BitVec.eq_of_toNat_eq (by simp [hidxBV])
  subst hidx_eq
  obtain ⟨hsig_fmt, hlayer_std⟩ := hall hlt256 hltn (by show P.n + P.n + P.n = 3 * P.n; omega) hceil
  set rStd : 𝔹 P.n := P.PRF SK_MT.SK_PRF (toByte SK_MT.idx 32 hlt256)
  set M'Std : 𝔹 P.n := P.H_msg ((rStd ++ SK_MT.root ++ toByte SK_MT.idx P.n hltn).cast (by show P.n + P.n + P.n = 3 * P.n; omega)) msg hM
  have hparts := XMSSMT.parts_signature (h₁ := hceil) hlt64 rStd SigVec
  have htot : (extraLayers + 1) * params.h = P.h := by rw [hd_eq, hh_eq, hd_range.2.2]
  have hplace : ∀ (l : Fin (extraLayers + 1)),
      baseStdADRS (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l) =
        XMSSMT.place (BitVec.ofNatLT SK_MT.idx hlt64) l.val := fun l => by
    have h1 : BitVec.ofFin (Fin.ofNat (2 ^ 32) l.val) = BitVec.ofNat 32 l.val :=
      BitVec.eq_of_toNat_eq (by simp [Fin.ofNat])
    have h2 : BitVec.ofFin (xmssmtTreeAddr params SK_MT.idx l) =
        XMSSMT.tree (BitVec.ofNatLT SK_MT.idx hlt64) l.val :=
      BitVec.eq_of_toNat_eq (by simpa using xmssmtTreeAddr_equiv hh_eq SK_MT.idx hlt64 l)
    simp only [baseStdADRS, XMSSMT.place, h1, h2]
  have hgen_root : ∀ (l : Fin (extraLayers + 1)),
      (xmssGenPK spec params (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l)
          (ofStdVec SK_MT.SEED) (layerSKs l)).root =
        ofStdVec (XMSSMT.root SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) l.val (hd_eq ▸ l.isLt)) := by
    intro l
    apply toStdBytes_injective
    rw [toStdBytes_ofStdVec]
    have hnd := xmssNode_equiv_Node (h := P.h / P.d) hh hm hh_eq
      (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l)
      (XMSSMT.key SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) l.val (hd_eq ▸ l.isLt))
      (layerSKs l) (fun u i => hsk l u i) params.h 0 (le_refl _) (by simp) (by simp [hh_eq])
    rw [hplace l, node_congr_level _ _ hh_eq 0 _ (by simp)] at hnd
    simpa [xmssGenPK, xmssTreeRoot, xmssNode, merkleTreeRoot, XMSSMT.root, XMSSMT.key] using hnd
  have htop_tree : xmssmtTreeAddr params SK_MT.idx ⟨extraLayers, Nat.lt_succ_self _⟩ = 0 :=
    xmssmtTreeAddr_top params (htot.symm ▸ hi)
  have htop_root : (xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0
        (ofStdVec SK_MT.SEED) (layerSKs ⟨extraLayers, Nat.lt_succ_self _⟩)).root =
      ofStdVec SK_MT.root := by
    rw [← htop_tree, hgen_root ⟨extraLayers, Nat.lt_succ_self _⟩]
    congr 1
    exact XMSSMT.root_top hpair (by simpa using hi) extraLayers (by omega) (by omega)
  have hdig : xmssMessageDigest spec params (ofStdVec rStd)
        (xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0
          (ofStdVec SK_MT.SEED) (layerSKs ⟨extraLayers, Nat.lt_succ_self _⟩)).root
        SK_MT.idx (ofStdBytes msg) = ofStdVec M'Std := by
    apply toStdBytes_injective
    rw [htop_root, xmssMessageDigest_equiv hh hm rStd SK_MT.root SK_MT.idx hltn msg hM,
      toStdBytes_ofStdVec]
  dsimp only
  rw [hsig_fmt]
  refine ⟨by rw [hparts.2.1]; simp [xmssmtSign]; rfl, fun l => ?_⟩
  rw [hparts.2.2 l.val (hd_eq ▸ l.isLt), hlayer_std l.val (hd_eq ▸ l.isLt)]
  have hts := xmssTreeSig_equiv (h := P.h / P.d) hh hm hh_eq
    (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l)
    (XMSSMT.key SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) l.val (hd_eq ▸ l.isLt))
    (layerSKs l) (fun u i => hsk l u i) (xmssmtLeafIdx params SK_MT.idx l)
    (XMSSMT.signed SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) M'Std l.val (hd_eq ▸ l.isLt))
    (by simp [hm.n_eq])
  rw [hplace l] at hts
  have hleaf_fin : (⟨(xmssmtLeafIdx params SK_MT.idx l).val, hh_eq ▸ (xmssmtLeafIdx params SK_MT.idx l).isLt⟩ :
        Fin (2 ^ (P.h / P.d))) = XMSSMT.leaf (BitVec.ofNatLT SK_MT.idx hlt64) l.val :=
    Fin.ext (xmssmtLeafIdx_equiv hh_eq SK_MT.idx hlt64 l)
  rw [hleaf_fin] at hts
  simp only [xmssmtSign, FixedBytes.toList_ofListExact]
  by_cases hl0 : l.val = 0
  · have hl_zero : l = ⟨0, Nat.zero_lt_succ extraLayers⟩ := Fin.ext hl0
    subst hl_zero
    simp only [↓reduceDIte]
    have hcongr : xmssTreeSig spec params (Fin.ofNat (2 ^ 32) 0)
          (xmssmtTreeAddr params SK_MT.idx ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (ofStdVec SK_MT.SEED) (layerSKs ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (xmssmtLeafIdx params SK_MT.idx ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (xmssMessageDigest spec params (ofStdVec rStd)
            (xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0
              (ofStdVec SK_MT.SEED) (layerSKs ⟨extraLayers, Nat.lt_succ_self _⟩)).root
            SK_MT.idx (ofStdBytes msg)) (by rw [hdig]; simp [hm.n_eq]) =
        xmssTreeSig spec params (Fin.ofNat (2 ^ 32) 0)
          (xmssmtTreeAddr params SK_MT.idx ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (ofStdVec SK_MT.SEED) (layerSKs ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (xmssmtLeafIdx params SK_MT.idx ⟨0, Nat.zero_lt_succ extraLayers⟩)
          (ofStdVec M'Std) (by simp [hm.n_eq]) := by
      simp only [xmssTreeSig]
      congr 1
      exact wotsSign_congr_msg _ _ _ _ _ hdig _ _
    rw [hcongr]
    exact hts
  · simp only [hl0, ↓reduceDIte]
    set prev : Fin (extraLayers + 1) := ⟨l.val - 1, by omega⟩
    have hsigned : XMSSMT.signed SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) M'Std l.val (hd_eq ▸ l.isLt) =
        XMSSMT.root SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) prev.val (hd_eq ▸ prev.isLt) := by
      cases l with
      | mk lv hlv =>
        cases lv with
        | zero => exact absurd rfl hl0
        | succ k => rfl
    have hchild : (xmssGenPK spec params (Fin.ofNat (2 ^ 32) prev.val)
          (xmssmtTreeAddr params SK_MT.idx prev) (ofStdVec SK_MT.SEED) (layerSKs prev)).root =
        ofStdVec (XMSSMT.signed SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) M'Std l.val (hd_eq ▸ l.isLt)) := by
      rw [hsigned, hgen_root prev]
    have hcongr : xmssTreeSig spec params (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l)
          (ofStdVec SK_MT.SEED) (layerSKs l) (xmssmtLeafIdx params SK_MT.idx l)
          (xmssGenPK spec params (Fin.ofNat (2 ^ 32) prev.val)
            (xmssmtTreeAddr params SK_MT.idx prev) (ofStdVec SK_MT.SEED) (layerSKs prev)).root
          (by rw [hchild]; simp [hm.n_eq]) =
        xmssTreeSig spec params (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params SK_MT.idx l)
          (ofStdVec SK_MT.SEED) (layerSKs l) (xmssmtLeafIdx params SK_MT.idx l)
          (ofStdVec (XMSSMT.signed SK_MT (BitVec.ofNatLT SK_MT.idx hlt64) M'Std l.val (hd_eq ▸ l.isLt)))
          (by simp [hm.n_eq]) := by
      simp only [xmssTreeSig]
      congr 1
      exact wotsSign_congr_msg _ _ _ _ _ hchild _ _
    rw [hcongr]
    exact hts

/-! ### 2.4 RFC 8391 Boundary and Defect Witnesses -/

/-- Constant-zero `Standards.Rfc8391.XMSS` instance (`n = 32, w = 16, h = 10`) used for the
out-of-range `idx_sig = 2 ^ h` boundary witness. -/
@[instance_reducible] def zeroStdXMSS : Standards.Rfc8391.XMSS where
  n := 32
  w := 16
  h := 10
  OID := 1
  F := fun _ _ => Vector.replicate 32 0
  PRF := fun _ _ => Vector.replicate 32 0
  H := fun _ _ => Vector.replicate 32 0
  fits := fun _ => True
  H_msg := fun _ _ _ => Vector.replicate 32 0

/-- Constant-zero `XMSSHashSpec` (`n = 32`) matching `zeroStdXMSS`. -/
def zeroCslibXMSSSpec : XMSSHashSpec where
  n := 32
  f := fun _ _ => List.replicate 32 0
  prf := fun _ _ => List.replicate 32 0
  f_length := fun _ _ _ _ => List.length_replicate
  prf_length := fun _ _ _ _ => List.length_replicate
  h := fun _ _ => List.replicate 32 0
  h_length := fun _ _ _ _ => List.length_replicate
  hMsg := fun _ _ => List.replicate 32 0
  hMsg_length := fun _ _ _ => List.length_replicate

private theorem zeroStdXMSS_randHash (L R seed : 𝔹 32) (A : Address) :
    @RAND_HASH zeroStdXMSS.toFunctions L R seed A = Vector.replicate 32 0 := rfl

section ZeroXMSSWitness

local instance : Standards.Rfc8391.XMSS := zeroStdXMSS

private theorem zeroStdXMSS_verify_any (sigWire : XMSS.Signature) :
    let z : 𝔹 32 := Vector.replicate 32 0
    let pkWire : PublicKey := Standards.bytesBE (n := 4) XMSS.OID ++ z ++ z
    XMSS_verify sigWire [] pkWire trivial = true := by
  dsimp only
  have hroot : getRoot (Standards.bytesBE (n := 4) XMSS.OID ++
      Vector.replicate 32 (0 : Standards.Byte) ++ Vector.replicate 32 (0 : Standards.Byte)) =
      Vector.replicate 32 (0 : Standards.Byte) := by
    unfold getRoot
    exact (part_three (Standards.bytesBE (n := 4) XMSS.OID)
      (Vector.replicate 32 (0 : Standards.Byte)) (Vector.replicate 32 (0 : Standards.Byte))).2.1
  unfold XMSS_verify
  rw [hroot]
  simp only [decide_eq_true_eq]
  unfold XMSS_rootFromSig
  simp only [Standards.ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  exact (Standards.Rfc8391.foldl_finRange (k := 10)
    (fun k (r : Address × 𝔹 32) => k > 0 → r.2 = Vector.replicate 32 0)
    _
    (fun h0 => absurd h0 (by decide))
    (fun k r _ _ => by split <;> exact zeroStdXMSS_randHash _ _ _ _)) (by decide)

/-- **Boundary design witness (RFC 8391 Algorithm 14 `XMSS_verify` vs `xmssVerify`)**:
for an out-of-range leaf index `idx = 2 ^ h` (`h = 10`, `idx = 1024`), `xmssVerify` rejects with
`false`, whereas `Standards.Rfc8391.XMSS_verify` follows RFC 8391 Algorithm 14 literally (which
does not check `idx_sig < 2 ^ h`) and returns `true` under `zeroStdXMSS`. -/
theorem xmssVerify_vs_rfc8391_oob_idx_witness :
    let z : 𝔹 32 := Vector.replicate 32 0
    let sigWire : XMSS.Signature :=
      toByte 1024 4 (by decide) ++ z ++
        (Vector.replicate len z ++ Vector.replicate 10 z).flatten
    let pkWire : PublicKey := Standards.bytesBE (n := 4) XMSS.OID ++ z ++ z
    let sigCslib : XMSSSignature XMSSParams.sha256H10 :=
      ⟨1024, ofStdVec z, ⟨fun _ => ofStdVec z, fun _ => ofStdVec z⟩⟩
    let pkCslib : XMSSPublicKey := ⟨ofStdVec z, ofStdVec z⟩
    xmssVerify zeroCslibXMSSSpec XMSSParams.sha256H10 rfl 0 0 pkCslib [] sigCslib = false ∧
      XMSS_verify sigWire [] pkWire trivial = true :=
  ⟨by simp [xmssVerify, XMSSParams.sha256H10], zeroStdXMSS_verify_any _⟩

end ZeroXMSSWitness

/-- **XMSS^MT defect witness (tree-address 64-bit wraparound, RFC 8391 Section 4.2.4)**:
for `XMSSParams.sha256H16` (`h = 16`) and `extraLayers = 5`, both `globalIdx = 0` and
`globalIdx = 2 ^ 80` lie below `2 ^ ((extraLayers + 1) * h) = 2 ^ 96`, yet `xmssmtTreeAddr`
collides modulo `2 ^ 64` at layer `0`. -/
theorem xmssmt_treeAddr_wrap_witness :
    0 < 2 ^ ((5 + 1) * XMSSParams.sha256H16.h) ∧
      2 ^ 80 < 2 ^ ((5 + 1) * XMSSParams.sha256H16.h) ∧
      xmssmtTreeAddr XMSSParams.sha256H16 (extraLayers := 5) 0 ⟨0, by decide⟩ =
        xmssmtTreeAddr XMSSParams.sha256H16 (extraLayers := 5) (2 ^ 80) ⟨0, by decide⟩ := by
  decide

/-- **XMSS^MT defect witness (missing exhaustion guard in `xmssmtSign`, RFC 8391 Section 4.2.4)**:
at the exhausted index `globalIdx = 2 ^ ((extraLayers + 1) * h)`, `xmssmtSign` returns a signature
that `xmssmtVerify` rejects with `false`. -/
theorem xmssmt_exhausted_sign_witness (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (extraLayers : ℕ)
    (seed r : FixedBytes params.wots.n)
    (layerSKs : Fin (extraLayers + 1) → Fin (2 ^ params.h) → Fin params.wots.len →
      FixedBytes params.wots.n)
    (msg : List Cslib.Crypto.Byte) :
    let globalIdx := 2 ^ ((extraLayers + 1) * params.h)
    let pk := xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0 seed.toList
      (layerSKs ⟨extraLayers, Nat.lt_succ_self _⟩)
    let sig := xmssmtSign spec params hspec extraLayers seed r globalIdx layerSKs msg
    xmssmtVerify spec params hspec extraLayers pk globalIdx msg sig = false := by
  simp [xmssmtVerify]

end Rfc8391

/-! ## Section 3: RFC 8554 (LM-OTS, LMS, HSS) -/

section Rfc8554

set_option linter.concreteInstances false

open Standards.Rfc8554

/-! ### 3.1 Domain-Separation Constants and `u8str` (RFC 8554 Sections 3.1, 7.1) -/

private theorem u16str_two_bytes (b0 b1 : Cslib.Crypto.Byte) (x : ℕ)
    (hx : x < 2 ^ 16) (heq : b0.val * 256 + b1.val = x) :
    toStdBytes [b0, b1] = (Standards.Rfc8554.u16str x hx).toList := by
  have hv := Standards.Rfc8554.bytesBE_natOfBytesBE #v[toStdByte b0, toStdByte b1]
  have hnat : Standards.natOfBytesBE (#v[toStdByte b0, toStdByte b1]).toList = x := by
    simp [Standards.natOfBytesBE, Standards.natOfBytesLE, toStdByte]; omega
  have hbv : BitVec.ofNat (8 * 2) x = BitVec.ofNatLT x hx :=
    BitVec.eq_of_toNat_eq (by simp; omega)
  rw [hnat, hbv] at hv
  simpa [Standards.Rfc8554.u16str, toStdBytes] using (congrArg Vector.toList hv).symm

/-- **RFC 8554 Section 7.1 (`D_PBLC = 0x8080`) equivalence**. -/
theorem lmotsDPblc_equiv :
    toStdBytes lmotsDPblc = (Standards.Rfc8554.u16str D_PBLC D_PBLC.isLt).toList :=
  u16str_two_bytes 0x80 0x80 D_PBLC.val D_PBLC.isLt (by decide)

/-- **RFC 8554 Section 7.1 (`D_MESG = 0x8181`) equivalence**. -/
theorem lmotsDMesg_equiv :
    toStdBytes lmotsDMesg = (Standards.Rfc8554.u16str D_MESG D_MESG.isLt).toList :=
  u16str_two_bytes 0x81 0x81 D_MESG.val D_MESG.isLt (by decide)

/-- **RFC 8554 Section 7.1 (`D_LEAF = 0x8282`) equivalence**. -/
theorem lmsDLeaf_equiv :
    toStdBytes lmsDLeaf = (Standards.Rfc8554.u16str D_LEAF D_LEAF.isLt).toList :=
  u16str_two_bytes 0x82 0x82 D_LEAF.val D_LEAF.isLt (by decide)

/-- **RFC 8554 Section 7.1 (`D_INTR = 0x8383`) equivalence**. -/
theorem lmsDIntr_equiv :
    toStdBytes lmsDIntr = (Standards.Rfc8554.u16str D_INTR D_INTR.isLt).toList :=
  u16str_two_bytes 0x83 0x83 D_INTR.val D_INTR.isLt (by decide)

/-- Single-byte `[b]` matches `Standards.Rfc8554.u8str`. -/
theorem u8str_equiv (b : Cslib.Crypto.Byte) :
    toStdBytes [b] = (Standards.Rfc8554.u8str b.val b.isLt).toList := by
  have hv := Standards.Rfc8554.bytesBE_natOfBytesBE #v[toStdByte b]
  have hnat : Standards.natOfBytesBE #v[toStdByte b].toList = b.val := by
    simp [Standards.natOfBytesBE, Standards.natOfBytesLE, toStdByte]
  have hbv : BitVec.ofNat (8 * 1) b.val = BitVec.ofNatLT b.val b.isLt :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hnat, hbv] at hv
  simpa [Standards.Rfc8554.u8str, toStdBytes] using (congrArg Vector.toList hv).symm

/-! ### 3.2 LM-OTS Parameters, `coef`, `Cksm`, Chains, KeyGen, Sign, Verify -/

/-- Agreement between `Cslib`'s `LMOTSParams` and a normative `Standards.Rfc8554.LMOTS.ParameterSet`. -/
structure LMOTSParamsMatch (params : LMOTSParams) (P : LMOTS.ParameterSet) : Prop where
  n_eq : params.n = P.n
  w_eq : params.w = P.w

theorem LMOTSParamsMatch.u_eq {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) : params.u = @LMOTS.B.u P.n P.w P.positive := by
  have hw := P.valid.2.2.1
  unfold LMOTSParams.u LMOTS.B.u Standards.ceilDiv
  rw [hm.n_eq, hm.w_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h <;> rw [h] <;> omega

theorem LMOTSParamsMatch.u_eq_mul_div {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) : params.u = P.n * 8 / P.w := by
  unfold LMOTSParams.u
  rw [hm.n_eq, hm.w_eq, Nat.mul_comm]

theorem LMOTSParamsMatch.v_eq {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) : params.v = @LMOTS.B.v P.n P.w P.positive := by
  have hu := hm.u_eq
  have hw := hm.w_eq
  have hpos : 0 < params.u * (2 ^ params.w - 1) :=
    Nat.mul_pos (by have := params.u_mul_w; have := params.n_pos; have := params.w_pos; nlinarith)
      params.base_sub_one_pos
  unfold LMOTSParams.v LMOTSParams.base LMOTS.B.v Standards.ceilDiv
  rw [nat_log_two_pow_eq_log2_div params.w_pos hpos, ← hu, ← hw, Nat.mul_comm (2 ^ params.w - 1)]
  have h1 : (params.u * (2 ^ params.w - 1)).log2 + 1 + (params.w - 1) =
      (params.u * (2 ^ params.w - 1)).log2 + params.w := by have := params.w_pos; omega
  rw [h1, Nat.add_div_right _ params.w_pos]

theorem LMOTSParamsMatch.chains_eq {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) : params.chains = P.p := by
  have hp := P.valid.2.2.2.1
  unfold LMOTSParams.chains
  rw [hp, LMOTS.B.p, hm.u_eq, hm.v_eq]

theorem LMOTSParamsMatch.ls_eq {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) : params.ls = P.ls := by
  have hls := P.valid.2.2.2.2.1
  unfold LMOTS.B.ls at hls
  have hv := hm.v_eq
  have hw := hm.w_eq
  have hvalid := params.ls_valid
  unfold LMOTSParams.ls
  change 16 - params.v * params.w = P.ls
  rw [← hv, ← hw] at hls
  omega

/-- **RFC 8554 Section 3.1.3 (`coef`) equivalence**: `SLHDSA.base2b` agrees digit-by-digit with
`Standards.Rfc8554.coef` for every `w ∈ {1, 2, 4, 8}`. -/
theorem coef_eq_base2b {w outLen : ℕ} {S : List Cslib.Crypto.Byte}
    (hw : w ∈ [1, 2, 4, 8]) (hin : SLHDSA.Base2bInput S w outLen) (i : Fin outLen)
    (hcoef : w ∈ [1, 2, 4, 8] ∧ i.val * w < 8 * (toStdBytes S).length) :
    (SLHDSA.base2b S w outLen hin i).val =
      (Standards.Rfc8554.coef (toStdBytes S) i.val w hcoef).val := by
  rw [base2b_val_eq_div_mod]
  unfold Standards.Rfc8554.coef Standards.Rfc8554.byte
  dsimp only
  have hwm : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
    simpa [List.mem_cons] using hw
  have h8w : w * (8 / w) = 8 := by rcases hwm with rfl | rfl | rfl | rfl <;> decide
  have hw_pos : 0 < w := by omega
  have h8w_pos : 0 < 8 / w := by rcases hwm with rfl | rfl | rfl | rfl <;> decide
  set k := i.val * w / 8
  set r := i.val % (8 / w)
  have hk_lt : k < S.length := by
    have := hcoef.2; rw [length_toStdBytes] at this; omega
  have hmul_decomp : i.val * w = 8 * k + w * r := by
    have hdiv : i.val = (i.val / (8 / w)) * (8 / w) + r := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod i.val (8 / w)).symm
    have hmul : i.val * w = 8 * (i.val / (8 / w)) + w * r := by
      calc i.val * w = ((i.val / (8 / w)) * (8 / w) + r) * w := by rw [← hdiv]
        _ = (i.val / (8 / w)) * (w * (8 / w)) + w * r := by ring
        _ = 8 * (i.val / (8 / w)) + w * r := by rw [h8w]; ring
    have hr_lt : w * r < 8 := by
      have : r < 8 / w := Nat.mod_lt i.val h8w_pos
      have : w * (r + 1) ≤ w * (8 / w) := Nat.mul_le_mul_left w (Nat.succ_le_of_lt this)
      rw [h8w] at this; nlinarith
    have hk_eq : k = i.val / (8 / w) := by
      change i.val * w / 8 = _
      rw [hmul, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
    rw [hk_eq]; exact hmul
  have hwr_le : w * r + w ≤ 8 := by
    have : r + 1 ≤ 8 / w := Nat.succ_le_of_lt (Nat.mod_lt i.val h8w_pos)
    have := Nat.mul_le_mul_left w this
    rw [h8w] at this; nlinarith
  set s := 8 - (w * r + w)
  have hs_le : s + w ≤ 8 := by omega
  have hexp : 8 * S.length - w * (i.val + 1) = 8 * (S.length - 1 - k) + s := by
    have : w * (i.val + 1) = 8 * k + (w * r + w) := by linarith
    omega
  have hS_split : S = S.take k ++ (S[k]'hk_lt :: S.drop (k + 1)) := by
    have h1 := List.take_append_drop k S
    have h2 : S.drop k = S[k]'hk_lt :: S.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    rw [← h2, h1]
  have htail_len : (S.drop (k + 1)).length = S.length - 1 - k := by
    rw [List.length_drop]; omega
  have htail_lt : os2ip (S.drop (k + 1)) < 2 ^ (8 * (S.length - 1 - k)) := by
    rw [os2ip_eq_natOfBytesBE]
    have hlt := Standards.Rfc8554.natOfBytesBE_lt (toStdVec (S.length - 1 - k) (S.drop (k + 1)) htail_len)
    simpa only [toList_toStdVec] using hlt
  have hnat_decomp : Standards.natOfBytesBE (toStdBytes S) =
      2 ^ (8 * (S.length - 1 - k)) * (2 ^ 8 * os2ip (S.take k) + (S[k]'hk_lt).val) +
        os2ip (S.drop (k + 1)) := by
    rw [← os2ip_eq_natOfBytesBE]
    conv_lhs => rw [hS_split]
    rw [os2ip_append, os2ip_cons, List.length_cons, htail_len]
    have hpow : (256 : ℕ) ^ (S.length - 1 - k) = 2 ^ (8 * (S.length - 1 - k)) := by
      rw [Nat.pow_mul]
    rw [Nat.pow_succ, hpow]
    ring
  rw [hexp, hnat_decomp, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt htail_lt, Nat.add_zero]
  have h256 : (2 ^ 8 : ℕ) = 2 ^ s * 2 ^ (8 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have h256' : 2 ^ 8 * os2ip (S.take k) = 2 ^ s * (2 ^ (8 - s) * os2ip (S.take k)) := by
    rw [← Nat.mul_assoc, h256]
  have hdiv_s : (2 ^ 8 * os2ip (S.take k) + (S[k]'hk_lt).val) / 2 ^ s =
      2 ^ (8 - s) * os2ip (S.take k) + (S[k]'hk_lt).val / 2 ^ s := by
    rw [h256', Nat.mul_add_div (Nat.two_pow_pos _)]
  have hdvd : 2 ^ w ∣ 2 ^ (8 - s) := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [hdiv_s, hq, Nat.mul_assoc, Nat.mul_add_mod]
  have hrhs_byte : (toStdBytes S)[k]'(by rw [length_toStdBytes]; exact hk_lt) =
      toStdByte (S[k]'hk_lt) := by
    simp [toStdBytes]
  rw [hrhs_byte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have htoNat : (toStdByte (S[k]'hk_lt)).toNat = (S[k]'hk_lt).val := by simp [toStdByte]
  rw [htoNat, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

/-- **RFC 8554 Section 4.1/4.4 (`lmotsDigestDigits` vs `coef`) equivalence**. -/
theorem lmotsDigestDigits_equiv {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) (Q : Vector Standards.Byte P.n)
    (hQ : (ofStdVec Q).length = params.n := by simp [hm.n_eq]) (i : Fin params.u) :
    (lmotsDigestDigits params (ofStdVec Q) hQ i).val =
      (Standards.Rfc8554.coef Q.toList i.val P.w
        (LMOTS.digit_defined (Or.inl ⟨by simp, hm.u_eq_mul_div ▸ i.isLt⟩))).val := by
  have hcoef : params.w ∈ [1, 2, 4, 8] ∧ i.val * params.w < 8 * (toStdBytes (ofStdVec Q)).length := by
    refine ⟨hm.w_eq ▸ P.valid.2.2.1, ?_⟩
    rw [toStdBytes_ofStdVec, Vector.length_toList]
    have hmul := params.u_mul_w
    have hlt := i.isLt
    have hwpos := params.w_pos
    have h1 : (i.val + 1) * params.w ≤ params.u * params.w := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    rw [hmul, hm.n_eq] at h1; nlinarith
  unfold lmotsDigestDigits
  rw [coef_eq_base2b (hm.w_eq ▸ P.valid.2.2.1) _ i hcoef]
  simp only [toStdBytes_ofStdVec]
  have hw := hm.w_eq
  generalize_proofs hp1
  revert hp1
  rw [hw]
  intro _
  rfl

private theorem foldl_bitvec16_sub_sum {α : Type*} (xs : List α) (f : α → ℕ) (w : ℕ)
    (hw : ((2 ^ w - 1 : BitVec 16)).toNat = 2 ^ w - 1)
    (hf : ∀ x ∈ xs, f x ≤ 2 ^ w - 1) (acc : ℕ) :
    xs.foldl (fun (s : BitVec 16) x => s + (2 ^ w - 1) - ↑(f x))
        (BitVec.ofNat 16 acc) =
      BitVec.ofNat 16 (acc + (xs.map (fun x => 2 ^ w - 1 - f x)).sum) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hx : f x ≤ 2 ^ w - 1 := hf x (List.mem_cons_self ..)
    have hstep : BitVec.ofNat 16 acc + (2 ^ w - 1) - ↑(f x) =
        BitVec.ofNat 16 (acc + (2 ^ w - 1 - f x)) := by
      have hcast : ∀ n : ℕ, ((n : BitVec 16)).toNat = n % 2 ^ 16 := fun _ => BitVec.toNat_ofNat ..
      have h1 : BitVec.ofNat 16 (acc + (2 ^ w - 1 - f x)) + ↑(f x) =
          BitVec.ofNat 16 acc + (2 ^ w - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hcast, hw]
        have : acc + (2 ^ w - 1 - f x) + f x = acc + (2 ^ w - 1) := by omega
        rw [← Nat.add_mod, this]
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [← h1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hcast]
      omega
    rw [hstep, ih (fun y hy => hf y (List.mem_cons_of_mem x hy)), Nat.add_assoc]

/-- **RFC 8554 Algorithm 2 (`Cksm`) equivalence**: `lmotsChecksum` equals `(LMOTS.Cksm Q).toNat`. -/
theorem lmotsChecksum_equiv {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) (Q : Vector Standards.Byte P.n)
    (hQ : (ofStdVec Q).length = params.n := by simp [hm.n_eq]) :
    lmotsChecksum params (ofStdVec Q) hQ = (LMOTS.Cksm Q).toNat := by
  have hu : params.u = P.n * 8 / P.w := hm.u_eq_mul_div
  have hls : params.ls = P.ls := hm.ls_eq
  have hlt16 : lmotsChecksum params (ofStdVec Q) hQ < 2 ^ 16 := lmotsChecksum_lt params hQ
  have hraw_eq : lmotsRawChecksum params (lmotsDigestDigits params (ofStdVec Q) hQ) =
      ((List.finRange (P.n * 8 / P.w)).map
        (fun i => 2 ^ P.w - 1 -
          (Standards.Rfc8554.coef Q.toList i.val P.w
            (LMOTS.digit_defined (Or.inl ⟨by simp, i.isLt⟩))).val)).sum := by
    unfold lmotsRawChecksum LMOTSParams.base
    rw [Fin.sum_univ_def]
    congr 1
    refine List.ext_getElem (by simp [hu]) fun k hk₁ hk₂ => ?_
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hd := lmotsDigestDigits_equiv hm Q hQ ⟨k, by simpa using hk₁⟩
    rw [hd]
    have hw := hm.w_eq
    exact congrArg (fun x => 2 ^ x - 1 - _) hw
  unfold LMOTS.Cksm
  simp only [List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  have hwm : P.w = 1 ∨ P.w = 2 ∨ P.w = 4 ∨ P.w = 8 := by
    have := P.valid.2.2.1; simpa [List.mem_cons] using this
  have hbv_w : ((2 ^ P.w - 1 : BitVec 16)).toNat = 2 ^ P.w - 1 := by
    rcases hwm with h | h | h | h <;> rw [h] <;> decide
  have hfold := foldl_bitvec16_sub_sum (List.finRange (P.n * 8 / P.w))
    (fun i => (Standards.Rfc8554.coef Q.toList i.val P.w
      (LMOTS.digit_defined (Or.inl ⟨by simp, i.isLt⟩))).val) P.w hbv_w
    (fun i _ => Nat.le_sub_one_of_lt (Standards.Rfc8554.coef Q.toList i.val P.w _).isLt) 0
  have hfold' : (List.finRange (P.n * 8 / P.w)).foldl
        (fun (sum : BitVec 16) i =>
          sum + ↑(2 ^ P.w - 1) -
            ↑(Standards.Rfc8554.coef Q.toList i.val P.w
              (LMOTS.digit_defined (Or.inl ⟨by simp, i.isLt⟩))).val)
        (0 : BitVec 16) =
      BitVec.ofNat 16 (lmotsRawChecksum params (lmotsDigestDigits params (ofStdVec Q) hQ)) := by
    rw [hraw_eq]
    simpa only [Nat.zero_add, BitVec.ofNat_eq_ofNat] using hfold
  change lmotsChecksum params (ofStdVec Q) hQ =
    (((List.finRange (P.n * 8 / P.w)).foldl _ (0 : BitVec 16)) <<< P.ls).toNat
  rw [hfold', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ← hls]
  have hraw_lt : lmotsRawChecksum params (lmotsDigestDigits params (ofStdVec Q) hQ) < 2 ^ 16 := by
    have : 1 ≤ 2 ^ params.ls := Nat.one_le_two_pow
    unfold lmotsChecksum at hlt16; nlinarith
  rw [Nat.mod_eq_of_lt hraw_lt]
  unfold lmotsChecksum at hlt16 ⊢
  rw [Nat.mod_eq_of_lt hlt16]

/-- **RFC 8554 Algorithms 3/4b (`lmotsMsgWithChecksum` vs `LMOTS.digit`) equivalence**. -/
theorem lmotsMsgWithChecksum_equiv {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hm : LMOTSParamsMatch params P) (Q : Vector Standards.Byte P.n)
    (hQ : (ofStdVec Q).length = params.n := by simp [hm.n_eq]) (i : Fin params.chains) :
    (lmotsMsgWithChecksum params (ofStdVec Q) hQ i).val =
      LMOTS.digit Q ⟨i.val, hm.chains_eq ▸ i.isLt⟩ := by
  have hw := P.valid.2.2.1
  have hwm : P.w = 1 ∨ P.w = 2 ∨ P.w = 4 ∨ P.w = 8 := by simpa [List.mem_cons] using hw
  have h8w : P.w * (8 / P.w) = 8 := by rcases hwm with h | h | h | h <;> simp [h]
  have hu_mul : params.u * P.w = 8 * P.n := by rw [← hm.w_eq, ← hm.n_eq]; exact params.u_mul_w
  by_cases hi : i.val < params.u
  · have hfi : i = Fin.castAdd params.v ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [hfi, lmotsMsgWithChecksum, Fin.append_left]
    rw [lmotsDigestDigits_equiv hm Q hQ ⟨i.val, hi⟩]
    unfold LMOTS.digit Standards.Rfc8554.coef Standards.Rfc8554.byte
    dsimp only
    have hbyte_lt : i.val * P.w / 8 < P.n := by
      have h1 : (i.val + 1) * P.w ≤ params.u * P.w := Nat.mul_le_mul_right P.w (Nat.succ_le_of_lt hi)
      have hwpos : 0 < P.w := by omega
      have h2 : i.val * P.w < 8 * P.n := by nlinarith
      omega
    have hget : (Q.toList ++ (u16str (LMOTS.Cksm Q).toFin (LMOTS.Cksm Q).toFin.isLt).toList)[i.val * P.w / 8]'(by
          simp; omega) = Q.toList[i.val * P.w / 8]'(by simp; exact hbyte_lt) :=
      List.getElem_append_left (by simp; exact hbyte_lt)
    rw [hget]
  · have hj : i.val - params.u < params.v := by
      have hlt := i.isLt; unfold LMOTSParams.chains at hlt; omega
    have hfi : i = Fin.natAdd params.u ⟨i.val - params.u, hj⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hfi, lmotsMsgWithChecksum, Fin.append_right]
    unfold lmotsChecksumDigits
    have hcoef_cs : params.w ∈ [1, 2, 4, 8] ∧
        (i.val - params.u) * params.w < 8 * (toStdBytes (lmotsChecksumBytes params (ofStdVec Q) hQ)).length := by
      refine ⟨hm.w_eq ▸ hw, ?_⟩
      rw [length_toStdBytes, lmotsChecksumBytes, u16Bytes_length]
      have h1 : (i.val - params.u + 1) * params.w ≤ params.v * params.w :=
        Nat.mul_le_mul_right params.w (Nat.succ_le_of_lt hj)
      have h2 : params.v * params.w ≤ 16 := params.ls_valid
      have := params.w_pos; nlinarith
    rw [coef_eq_base2b (hm.w_eq ▸ hw) _ ⟨i.val - params.u, hj⟩ hcoef_cs]
    have hcs_bytes : toStdBytes (lmotsChecksumBytes params (ofStdVec Q) hQ) =
        (u16str (LMOTS.Cksm Q).toFin (LMOTS.Cksm Q).toFin.isLt).toList := by
      unfold lmotsChecksumBytes
      rw [u16Bytes_equiv]
      congr 1
      have hcs := lmotsChecksum_equiv hm Q hQ
      change u16str (lmotsChecksum params (ofStdVec Q) hQ) _ = u16str (LMOTS.Cksm Q).toNat _
      congr 1
    unfold LMOTS.digit Standards.Rfc8554.coef Standards.Rfc8554.byte
    dsimp only
    have hi_eq : i.val = params.u + (i.val - params.u) := by omega
    have hmul_j : i.val * P.w = 8 * P.n + (i.val - params.u) * P.w := by
      conv_lhs => rw [hi_eq, Nat.add_mul, hu_mul]
    have hdiv_j : i.val * P.w / 8 = P.n + (i.val - params.u) * P.w / 8 := by
      rw [hmul_j, Nat.mul_add_div (by decide : 0 < 8)]
    have hu_mod : params.u = P.n * (8 / P.w) := by
      have : params.u * P.w = P.n * (8 / P.w) * P.w := by
        rw [Nat.mul_assoc, Nat.mul_comm (8 / P.w) P.w, h8w, Nat.mul_comm P.n 8, hu_mul]
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hmod_j : i.val % (8 / P.w) = (i.val - params.u) % (8 / P.w) := by
      have hi_split : i.val = P.n * (8 / P.w) + (i.val - params.u) := by omega
      conv_lhs => rw [hi_split, Nat.mul_add_mod']
    have hcs_lt : (i.val - params.u) * P.w / 8 < 2 := by
      have h1 : (i.val - params.u + 1) * P.w ≤ params.v * P.w :=
        Nat.mul_le_mul_right P.w (Nat.succ_le_of_lt hj)
      have h2 : params.v * P.w ≤ 16 := by rw [← hm.w_eq]; exact params.ls_valid
      have : 0 < P.w := by omega
      have : (i.val - params.u) * P.w < 16 := by nlinarith
      omega
    have hget : (Q.toList ++ (u16str (LMOTS.Cksm Q).toFin (LMOTS.Cksm Q).toFin.isLt).toList)[i.val * P.w / 8]'(by
          simp only [List.length_append, Vector.length_toList]
          rw [hdiv_j]; omega) =
        (u16str (LMOTS.Cksm Q).toFin (LMOTS.Cksm Q).toFin.isLt).toList[(i.val - params.u) * P.w / 8]'(by
          simp only [Vector.length_toList]; exact hcs_lt) := by
      simp only [hdiv_j]
      rw [List.getElem_append_right (by simp)]
      congr 1; simp
    have hcs_get : (toStdBytes (lmotsChecksumBytes params (ofStdVec Q) hQ))[(i.val - params.u) * params.w / 8]'(by
          rw [hcs_bytes, Vector.length_toList, hm.w_eq]; exact hcs_lt) =
        (u16str (LMOTS.Cksm Q).toFin (LMOTS.Cksm Q).toFin.isLt).toList[(i.val - params.u) * P.w / 8]'(by
          rw [Vector.length_toList]; exact hcs_lt) := by
      simp only [hcs_bytes, hm.w_eq]
    rw [hget, hcs_get, hmod_j, hm.w_eq]

/-- Pointwise agreement between `Cslib`'s `LMOTSHashSpec` and `Standards.Rfc8554.LMOTS.H`. -/
structure LMOTSHashAgrees (spec : LMOTSHashSpec) (P : LMOTS.ParameterSet) : Prop where
  n_eq : spec.n = P.n
  h_eq : ∀ (M : Standards.Bytes) (hM : M.length < 22 + P.n + limit),
    toStdBytes (spec.h (ofStdBytes M)) = (LMOTS.H M hM).toList

/-- **RFC 8554 Section 4 (`lmotsChain` vs `LMOTS.chain`) equivalence**. -/
theorem lmotsChain_equiv {spec : LMOTSHashSpec} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32))
    (i : Fin P.p) (x : Vector Standards.Byte P.n) (start steps : ℕ)
    (hlt : start + steps < 2 ^ 8) :
    have := LMOTS.bounds (P := P)
    toStdBytes (lmotsChain spec (ofStdVec I) q ⟨i.val, by omega⟩ (ofStdVec x) start steps hlt) =
      (LMOTS.chain I q i start (start + steps) x).toList := by
  intro hb
  induction steps with
  | zero => simp [lmotsChain, LMOTS.chain]
  | succ s ih =>
    rw [lmotsChain, LMOTS.chain, show start + (s + 1) - start = s + 1 by omega,
      List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have hprev := ih (by omega)
    rw [LMOTS.chain, Nat.add_sub_cancel_left] at hprev
    set cur := (List.range' start s).foldl (LMOTS.F I q i) x
    have hprev' : lmotsChain spec (ofStdVec I) q ⟨i.val, by omega⟩ (ofStdVec x) start s (by omega) =
        ofStdVec cur := by
      apply toStdBytes_injective; rw [hprev, toStdBytes_ofStdVec]
    rw [hprev']
    unfold lmotsChainStep lmotsChainInput
    have hj_lt : start + s < 256 := by omega
    have hF : LMOTS.F I q i cur (start + s) =
        LMOTS.H (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str i.val (by omega)).toList ++
          (u8str (start + s) hj_lt).toList ++ cur.toList) (by simp; omega) := by
      unfold LMOTS.F; simp only [hj_lt, ↓reduceDIte]
    rw [hF]
    have hin : ofStdVec I ++ u32Bytes q ++ u16Bytes ⟨i.val, by omega⟩ ++ [⟨start + s, hj_lt⟩] ++
          ofStdVec cur =
        ofStdBytes (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str i.val (by omega)).toList ++
          (u8str (start + s) hj_lt).toList ++ cur.toList) := by
      apply toStdBytes_injective
      rw [toStdBytes_ofStdBytes, toStdBytes_append, toStdBytes_append, toStdBytes_append,
        toStdBytes_append, toStdBytes_ofStdVec, u32Bytes_equiv, u16Bytes_equiv,
        u8str_equiv ⟨start + s, hj_lt⟩, toStdBytes_ofStdVec]
    rw [hin, hh.h_eq]

/-- **RFC 8554 Algorithm 3/4b (`lmotsMessageHash` vs `LMOTS.Q`) equivalence**. -/
theorem lmotsMessageHash_equiv {spec : LMOTSHashSpec} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32))
    (C : Vector Standards.Byte P.n) (msg : Standards.Bytes) (hM : msg.length < limit) :
    toStdBytes (lmotsMessageHash spec (ofStdVec I) q (ofStdVec C) (ofStdBytes msg)) =
      (LMOTS.Q I q C msg hM).toList := by
  unfold lmotsMessageHash LMOTS.Q
  have hin : ofStdVec I ++ u32Bytes q ++ lmotsDMesg ++ ofStdVec C ++ ofStdBytes msg =
      ofStdBytes (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str D_MESG D_MESG.isLt).toList ++
        C.toList ++ msg) := by
    apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, toStdBytes_append, toStdBytes_append, toStdBytes_append,
      toStdBytes_append, toStdBytes_ofStdVec, u32Bytes_equiv, lmotsDMesg_equiv,
      toStdBytes_ofStdVec, toStdBytes_ofStdBytes]
  rw [hin, hh.h_eq]

/-- **RFC 8554 Algorithm 1/4b (`lmotsPublicKeyHash` vs `LMOTS.compress`) equivalence**. -/
theorem lmotsPublicKeyHash_equiv {spec : LMOTSHashSpec} {params : LMOTSParams}
    [P : LMOTS.ParameterSet] (hh : LMOTSHashAgrees spec P) (hm : LMOTSParamsMatch params P)
    (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32)) (ys : Fin P.p → Vector Standards.Byte P.n) :
    toStdBytes (lmotsPublicKeyHash spec params (ofStdVec I) q
        (fun i => ofStdVec (ys ⟨i.val, hm.chains_eq ▸ i.isLt⟩))) =
      (LMOTS.compress I q ys).toList := by
  unfold lmotsPublicKeyHash LMOTS.compress
  have hflat : (List.ofFn (fun i : Fin params.chains => ofStdVec (ys ⟨i.val, hm.chains_eq ▸ i.isLt⟩))).flatten =
      ofStdVec (Vector.ofFn ys).flatten := by
    rw [← ofStdVec_flatten (Vector.ofFn ys)]
    congr 1
    refine List.ext_getElem (by simp [hm.chains_eq]) fun k hk₁ hk₂ => ?_
    simp
  have hin : ofStdVec I ++ u32Bytes q ++ lmotsDPblc ++
        (List.ofFn (fun i : Fin params.chains => ofStdVec (ys ⟨i.val, hm.chains_eq ▸ i.isLt⟩))).flatten =
      ofStdBytes (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str D_PBLC D_PBLC.isLt).toList ++
        (Vector.ofFn ys).flatten.toList) := by
    apply toStdBytes_injective
    rw [hflat, toStdBytes_ofStdBytes, toStdBytes_append, toStdBytes_append, toStdBytes_append,
      toStdBytes_ofStdVec, u32Bytes_equiv, lmotsDPblc_equiv, toStdBytes_ofStdVec]
  rw [hin, hh.h_eq]

/-- **RFC 8554 Algorithm 1 (`LMOTS.K`) equivalence**. -/
theorem lmotsGenPK_equiv {spec : LMOTSHashSpec} {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (hm : LMOTSParamsMatch params P) (sk : LMOTS.PrivateKey) :
    toStdBytes (lmotsGenPK spec params (ofStdVec sk.I) sk.q
        (fun i => ofStdVec (sk.x[i.val]'(hm.chains_eq ▸ i.isLt)))) =
      (LMOTS.K sk).toList := by
  rw [LMOTS.K_eq]
  unfold lmotsGenPK
  have hends : lmotsChainEnds spec params (ofStdVec sk.I) sk.q
        (fun i => ofStdVec (sk.x[i.val]'(hm.chains_eq ▸ i.isLt))) =
      fun i : Fin params.chains =>
        ofStdVec (LMOTS.chain sk.I sk.q ⟨i.val, hm.chains_eq ▸ i.isLt⟩ 0 (2 ^ P.w - 1)
          (sk.x[i.val]'(hm.chains_eq ▸ i.isLt))) := by
    funext i
    apply toStdBytes_injective
    unfold lmotsChainEnds
    have hch := lmotsChain_equiv hh sk.I sk.q ⟨i.val, hm.chains_eq ▸ i.isLt⟩
      (sk.x[i.val]'(hm.chains_eq ▸ i.isLt)) 0 (params.base - 1) (params.chain_bound (by omega))
    rw [hch, toStdBytes_ofStdVec]
    have hb : params.base - 1 = 2 ^ P.w - 1 := by unfold LMOTSParams.base; rw [hm.w_eq]
    simp only [Nat.zero_add, hb]
  rw [hends]
  have hpub := lmotsPublicKeyHash_equiv hh hm sk.I sk.q
    (fun i : Fin P.p => LMOTS.chain sk.I sk.q i 0 (2 ^ P.w - 1) sk.x[i])
  simpa only [Fin.getElem_fin] using hpub

/-- **RFC 8554 Algorithm 3 (`LMOTS.sign`) equivalence**. -/
theorem lmotsSign_equiv {spec : LMOTSHashSpec} {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (hm : LMOTSParamsMatch params P)
    (sk : LMOTS.PrivateKey) (C : Vector Standards.Byte P.n)
    (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
    let sig := lmotsSign spec params hspec (ofStdVec sk.I) sk.q
      (fun i => ofStdVec (sk.x[i.val]'(hm.chains_eq ▸ i.isLt))) (ofStdVec C) (ofStdBytes msg)
    let sigWire := (u32str P.type P.type.isLt).toList ++ toStdBytes sig.c ++
      (List.ofFn (fun i : Fin params.chains => toStdBytes (sig.y i))).flatten
    (LMOTS.sign sk msg (some C) hM).map Vector.toList = some sigWire := by
  have hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
  dsimp only
  rw [LMOTS.sign_eq, Option.map_some]
  congr 1
  simp only [Vector.toList_cast, Vector.toList_append, List.append_assoc, lmotsSign,
    toStdBytes_ofStdVec]
  congr 2
  set QStd := LMOTS.Q sk.I sk.q C msg hM
  have hQ_eq : lmotsMessageHash spec (ofStdVec sk.I) sk.q (ofStdVec C) (ofStdBytes msg) =
      ofStdVec QStd := by
    apply toStdBytes_injective
    rw [lmotsMessageHash_equiv hh sk.I sk.q C msg hM, toStdBytes_ofStdVec]
  have hy_eq : ∀ i : Fin params.chains,
      toStdBytes (lmotsChain spec (ofStdVec sk.I) sk.q ⟨i.val, lt_trans i.isLt params.p_lt⟩
          (ofStdVec (sk.x[i.val]'(hm.chains_eq ▸ i.isLt))) 0
          (lmotsMsgWithChecksum params
            (lmotsMessageHash spec (ofStdVec sk.I) sk.q (ofStdVec C) (ofStdBytes msg))
            ((spec.h_length _).trans hspec) i).val
          (params.chain_bound (by
            have := (lmotsMsgWithChecksum params
              (lmotsMessageHash spec (ofStdVec sk.I) sk.q (ofStdVec C) (ofStdBytes msg))
              ((spec.h_length _).trans hspec) i).isLt
            omega))) =
        (LMOTS.chain sk.I sk.q ⟨i.val, hm.chains_eq ▸ i.isLt⟩ 0
          (LMOTS.digit QStd ⟨i.val, hm.chains_eq ▸ i.isLt⟩)
          (sk.x[i.val]'(hm.chains_eq ▸ i.isLt))).toList := by
    intro i
    have hd : (lmotsMsgWithChecksum params
          (lmotsMessageHash spec (ofStdVec sk.I) sk.q (ofStdVec C) (ofStdBytes msg))
          ((spec.h_length _).trans hspec) i).val =
        LMOTS.digit QStd ⟨i.val, hm.chains_eq ▸ i.isLt⟩ := by
      have h1 := congrArg (fun f => (f i).val)
        (lmotsMsgWithChecksum_congr params ((spec.h_length _).trans hspec) (by simp [hm.n_eq]) hQ_eq)
      exact h1.trans (lmotsMsgWithChecksum_equiv hm QStd (by simp [hm.n_eq]) i)
    set d := lmotsMsgWithChecksum params
      (lmotsMessageHash spec (ofStdVec sk.I) sk.q (ofStdVec C) (ofStdBytes msg))
      ((spec.h_length _).trans hspec)
    have hch := lmotsChain_equiv hh sk.I sk.q ⟨i.val, hm.chains_eq ▸ i.isLt⟩
      (sk.x[i.val]'(hm.chains_eq ▸ i.isLt)) 0 (d i).val
      (params.chain_bound (by have := (d i).isLt; omega))
    rw [hch]
    simp only [Nat.zero_add, hd]
  have hflat := congrArg toStdBytes
    (ofStdVec_flatten (Vector.ofFn fun i : Fin P.p =>
      LMOTS.chain sk.I sk.q i 0 (LMOTS.digit QStd i) sk.x[i]))
  rw [toStdBytes_ofStdVec, toStdBytes_flatten] at hflat
  rw [← hflat]
  congr 1
  refine List.ext_getElem (by simp [hm.chains_eq]) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, Vector.getElem_ofFn, toStdBytes_ofStdVec, Fin.getElem_fin]
  exact (hy_eq ⟨k, by simpa [hm.chains_eq] using hk₁⟩).symm

/-- **RFC 8554 Algorithm 4b (`lmotsPKFromSig` vs `LMOTS.candidate`) equivalence**. -/
theorem lmotsPKFromSig_equiv {spec : LMOTSHashSpec} {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (hm : LMOTSParamsMatch params P)
    (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32))
    (C : Vector Standards.Byte P.n) (y : Vector (Vector Standards.Byte P.n) P.p)
    (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
    let sig : LMOTSSignature params :=
      ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩
    let sigWire : Standards.Bytes := (u32str P.type P.type.isLt).toList ++ C.toList ++ y.flatten.toList
    some (toStdBytes (lmotsPKFromSig spec params hspec (ofStdVec I) q sig (ofStdBytes msg))) =
      (LMOTS.candidate sigWire msg I q hM).map Vector.toList := by
  have hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
  dsimp only
  rw [LMOTS.candidate_append C y msg I q hM rfl, Option.map_some]
  congr 1
  unfold lmotsPKFromSig lmotsReconstructEnds lmotsReconstructEndsOfDigest
  set QStd := LMOTS.Q I q C msg hM
  have hQ_eq : lmotsMessageHash spec (ofStdVec I) q (ofStdVec C) (ofStdBytes msg) =
      ofStdVec QStd := by
    apply toStdBytes_injective
    rw [lmotsMessageHash_equiv hh I q C msg hM, toStdBytes_ofStdVec]
  have hrec : (fun i : Fin params.chains =>
        let d := lmotsMsgWithChecksum params
          (lmotsMessageHash spec (ofStdVec I) q (ofStdVec C) (ofStdBytes msg))
          ((spec.h_length _).trans hspec)
        lmotsChain spec (ofStdVec I) q ⟨i.val, lt_trans i.isLt params.p_lt⟩
          (ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))) (d i).val (params.base - 1 - (d i).val)
          (params.chain_bound (by have := (d i).isLt; omega))) =
      fun i : Fin params.chains =>
        ofStdVec (LMOTS.chain I q ⟨i.val, hm.chains_eq ▸ i.isLt⟩
          (LMOTS.digit QStd ⟨i.val, hm.chains_eq ▸ i.isLt⟩) (2 ^ P.w - 1)
          (y[i.val]'(hm.chains_eq ▸ i.isLt))) := by
    funext i
    apply toStdBytes_injective
    dsimp only
    have hd : (lmotsMsgWithChecksum params
          (lmotsMessageHash spec (ofStdVec I) q (ofStdVec C) (ofStdBytes msg))
          ((spec.h_length _).trans hspec) i).val =
        LMOTS.digit QStd ⟨i.val, hm.chains_eq ▸ i.isLt⟩ := by
      have h1 := congrArg (fun f => (f i).val)
        (lmotsMsgWithChecksum_congr params ((spec.h_length _).trans hspec) (by simp [hm.n_eq]) hQ_eq)
      exact h1.trans (lmotsMsgWithChecksum_equiv hm QStd (by simp [hm.n_eq]) i)
    set d := lmotsMsgWithChecksum params
      (lmotsMessageHash spec (ofStdVec I) q (ofStdVec C) (ofStdBytes msg))
      ((spec.h_length _).trans hspec)
    have hch := lmotsChain_equiv hh I q ⟨i.val, hm.chains_eq ▸ i.isLt⟩
      (y[i.val]'(hm.chains_eq ▸ i.isLt))
      (d i).val (params.base - 1 - (d i).val)
      (params.chain_bound (by have := (d i).isLt; omega))
    rw [hch, toStdBytes_ofStdVec]
    have hsum : (d i).val + (params.base - 1 - (d i).val) = 2 ^ P.w - 1 := by
      have hlt := (d i).isLt
      have hb : params.base = 2 ^ P.w := by unfold LMOTSParams.base; rw [hm.w_eq]
      omega
    rw [hsum, hd]
  dsimp only
  rw [hrec]
  have hpub := lmotsPublicKeyHash_equiv hh hm I q
    (fun i : Fin P.p => LMOTS.chain I q i (LMOTS.digit QStd i) (2 ^ P.w - 1) y[i])
  simpa only [Fin.getElem_fin] using hpub

/-- **RFC 8554 Algorithm 4a (`lmotsVerify` vs `LMOTS.verify`) equivalence**. -/
theorem lmotsVerify_equiv {spec : LMOTSHashSpec} {params : LMOTSParams} [P : LMOTS.ParameterSet]
    (hh : LMOTSHashAgrees spec P) (hm : LMOTSParamsMatch params P)
    (table1 : List LMOTS.ParameterSet) (ht : table1.find? (·.type = P.type) = some P)
    (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32))
    (K C : Vector Standards.Byte P.n) (y : Vector (Vector Standards.Byte P.n) P.p)
    (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
    let sig : LMOTSSignature params :=
      ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩
    let pkWire : Standards.Bytes :=
      (u32str P.type P.type.isLt).toList ++ I.toList ++ (u32str q.val q.isLt).toList ++ K.toList
    let sigWire : Standards.Bytes :=
      (u32str P.type P.type.isLt).toList ++ C.toList ++ y.flatten.toList
    lmotsVerify spec params hspec (ofStdVec I) q (ofStdVec K) (ofStdBytes msg) sig =
      LMOTS.verify table1 pkWire sigWire msg hM := by
  have hspec : spec.n = params.n := hh.n_eq.trans hm.n_eq.symm
  dsimp only
  set pkWire : Standards.Bytes :=
    (u32str P.type P.type.isLt).toList ++ I.toList ++ (u32str q.val q.isLt).toList ++ K.toList
  set sigWire : Standards.Bytes :=
    (u32str P.type P.type.isLt).toList ++ C.toList ++ y.flatten.toList
  have e₁ (h) : Standards.first 4 pkWire h = u32str P.type P.type.isLt :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have e₂ (h) : Standards.first 16 (pkWire.drop 4) h = I :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have e₃ (h) : Standards.first 4 (pkWire.drop 20) h = u32str q.val q.isLt :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have e₄ (h) : Standards.first P.n (pkWire.drop 24) h = K :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have hlen_pk : pkWire.length = 24 + P.n := by simp [pkWire]; omega
  have hcand := lmotsPKFromSig_equiv hh hm I q C y msg hM
  dsimp only at hcand
  cases hc : LMOTS.candidate sigWire msg I q hM with
  | none => rw [hc] at hcand; simp at hcand
  | some Kc =>
    rw [hc, Option.map_some] at hcand
    have hKc : toStdBytes (lmotsPKFromSig spec params hspec (ofStdVec I) q
        ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩ (ofStdBytes msg)) =
        Kc.toList := Option.some.inj hcand
    unfold LMOTS.verify
    simp only [e₁, strTou32_u32str, ht, hlen_pk, show ¬(24 + P.n < 4) by omega, ↓reduceDIte,
      ne_eq, not_true_eq_false, e₂, e₃, e₄, hc, VALID, INVALID]
    unfold lmotsVerify
    split_ifs with hKK
    · simp only [Id.run_pure, decide_eq_true_eq]
      refine ⟨by simp [hm.n_eq], fun i => by simp [hm.n_eq], ?_⟩
      apply toStdBytes_injective
      rw [hKc, hKK, toStdBytes_ofStdVec]
    · simp only [Id.run_pure, decide_eq_false_iff_not]
      rintro ⟨_, _, heq⟩
      have h2 := congrArg toStdBytes heq
      rw [hKc, toStdBytes_ofStdVec] at h2
      exact hKK (Vector.toList_inj.mp h2)

/-! ### 3.3 LMS Merkle Tree, KeyGen, Sign, and Verify (RFC 8554 Section 5, Algorithms 6/6a, App D) -/

/-- Agreement between a shared `LMOTSHashSpec` and a pair of RFC 8554 `(LMS, LMOTS)` parameter
sets using the same hash function (`P.m = O.n`, RFC 8554 Section 5.1 recommendation). -/
structure LMSHashAgrees (spec : LMOTSHashSpec) (P : LMS.ParameterSet) (O : LMOTS.ParameterSet) :
    Prop where
  toLMOTS : LMOTSHashAgrees spec O
  m_eq : P.m = O.n
  lms_h_eq : ∀ (M : Standards.Bytes) (hM : M.length < limit),
    toStdBytes (spec.h (ofStdBytes M)) = (LMS.H M hM).toList

/-- **RFC 8554 Section 5.3 (`lmsLeafHash`) equivalence**. -/
theorem lmsLeafHash_equiv {spec : LMOTSHashSpec} [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (I : Vector Standards.Byte 16) (r : Fin (2 ^ 32))
    (K : Vector Standards.Byte O.n) :
    have := LMS.bounds (P := P)
    have := LMOTS.bounds (P := O)
    toStdBytes (lmsLeafHash spec (ofStdVec I) r (ofStdVec K)) =
      (LMS.H (I.toList ++ (u32str r.val r.isLt).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++ K.toList)
        (by simp; omega)).toList := by
  intro _ _
  unfold lmsLeafHash lmsLeafHashInput
  have hin : ofStdVec I ++ u32Bytes r ++ lmsDLeaf ++ ofStdVec K =
      ofStdBytes (I.toList ++ (u32str r.val r.isLt).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++ K.toList) := by
    apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, toStdBytes_append, toStdBytes_append, toStdBytes_append,
      toStdBytes_ofStdVec, u32Bytes_equiv, lmsDLeaf_equiv, toStdBytes_ofStdVec]
  rw [hin, hh.lms_h_eq]

/-- **RFC 8554 Section 5.3 (`lmsInternalHash`) equivalence**. -/
theorem lmsInternalHash_equiv {spec : LMOTSHashSpec} [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (I : Vector Standards.Byte 16) (r : Fin (2 ^ 32))
    (L R : Vector Standards.Byte P.m) :
    have := LMS.bounds (P := P)
    toStdBytes (lmsInternalHash spec (ofStdVec I) r (ofStdVec L) (ofStdVec R)) =
      (LMS.H (I.toList ++ (u32str r.val r.isLt).toList ++ (u16str D_INTR D_INTR.isLt).toList ++
        L.toList ++ R.toList) (by simp; omega)).toList := by
  intro _
  unfold lmsInternalHash lmsInternalHashInput
  have hin : ofStdVec I ++ u32Bytes r ++ lmsDIntr ++ ofStdVec L ++ ofStdVec R =
      ofStdBytes (I.toList ++ (u32str r.val r.isLt).toList ++ (u16str D_INTR D_INTR.isLt).toList ++
        L.toList ++ R.toList) := by
    apply toStdBytes_injective
    rw [toStdBytes_ofStdBytes, toStdBytes_append, toStdBytes_append, toStdBytes_append,
      toStdBytes_append, toStdBytes_ofStdVec, u32Bytes_equiv, lmsDIntr_equiv,
      toStdBytes_ofStdVec, toStdBytes_ofStdVec]
  rw [hin, hh.lms_h_eq]

/-- **RFC 8554 Section 5.3 (`lmsNode` vs `LMS.T`) equivalence**: every 1-indexed heap node
`r = 2 ^ (h - level) + pos` matches `Standards.Rfc8554.LMS.T`. -/
theorem lmsNode_equiv_T {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hh_eq : params.h = P.h)
    (I : Vector Standards.Byte 16) (otsPub : Fin (2 ^ P.h) → Vector Standards.Byte O.n)
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level))
    (hr : 1 ≤ 2 ^ (P.h - level) + pos ∧ 2 ^ (P.h - level) + pos < 2 ^ (P.h + 1)) :
    toStdBytes (lmsNode spec params (ofStdVec I)
        (fun u => ofStdVec (otsPub ⟨u.val, hh_eq ▸ u.isLt⟩)) level pos hle hpos) =
      (LMS.T I otsPub (2 ^ (P.h - level) + pos) hr).toList := by
  induction level generalizing pos with
  | zero =>
    simp only [lmsNode, merkleNode, Nat.sub_zero]
    rw [LMS.T_leaf I otsPub ⟨pos, by simpa [hh_eq] using hpos⟩]
    have hlh := lmsLeafHash_equiv hh I
      ⟨2 ^ params.h + pos, params.node_lt (l := 0) (by simpa using hpos)⟩
      (otsPub ⟨pos, by simpa [hh_eq] using hpos⟩)
    rw [hlh]
    congr 2
    simp only [hh_eq]
  | succ l ih =>
    simp only [lmsNode, merkleNode]
    have hlt_r : 2 ^ (P.h - (l + 1)) + pos < 2 ^ P.h := by
      have h1 : 2 ^ (P.h - (l + 1)) + 2 ^ (P.h - (l + 1)) = 2 ^ (P.h - l) := by
        have : P.h - l = P.h - (l + 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have h2 : 2 ^ (P.h - l) ≤ 2 ^ P.h := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
      have h3 : pos < 2 ^ (P.h - (l + 1)) := hh_eq ▸ hpos
      omega
    rw [LMS.T_interior I otsPub ⟨hr.1, hlt_r⟩]
    have h2l : 2 * (2 ^ (P.h - (l + 1)) + pos) = 2 ^ (P.h - l) + 2 * pos := by
      have : P.h - l = P.h - (l + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ring
    have h2r : 2 * (2 ^ (P.h - (l + 1)) + pos) + 1 = 2 ^ (P.h - l) + (2 * pos + 1) := by omega
    have hposL : 2 * pos < 2 ^ (params.h - l) := by
      have := two_mul_lt_pow_sub hle hpos; omega
    have hposR : 2 * pos + 1 < 2 ^ (params.h - l) := two_mul_lt_pow_sub hle hpos
    have hL := ih (2 * pos) (by omega) hposL (by rw [← h2l]; rw [Nat.pow_succ]; omega)
    have hR := ih (2 * pos + 1) (by omega) hposR (by rw [← h2r]; rw [Nat.pow_succ]; omega)
    have hL' : lmsNode spec params (ofStdVec I)
          (fun u => ofStdVec (otsPub ⟨u.val, hh_eq ▸ u.isLt⟩)) l (2 * pos) (by omega) hposL =
        ofStdVec (LMS.T I otsPub (2 * (2 ^ (P.h - (l + 1)) + pos)) (by rw [Nat.pow_succ]; omega)) := by
      apply toStdBytes_injective; rw [hL, toStdBytes_ofStdVec]; congr 2; exact h2l.symm
    have hR' : lmsNode spec params (ofStdVec I)
          (fun u => ofStdVec (otsPub ⟨u.val, hh_eq ▸ u.isLt⟩)) l (2 * pos + 1) (by omega) hposR =
        ofStdVec (LMS.T I otsPub (2 * (2 ^ (P.h - (l + 1)) + pos) + 1) (by rw [Nat.pow_succ]; omega)) := by
      apply toStdBytes_injective; rw [hR, toStdBytes_ofStdVec]; congr 2; exact h2r.symm
    change toStdBytes (lmsInternalHash spec (ofStdVec I)
        ⟨2 ^ (params.h - (l + 1)) + pos, params.node_lt hpos⟩
        (lmsNode spec params (ofStdVec I) _ l (2 * pos) _ _)
        (lmsNode spec params (ofStdVec I) _ l (2 * pos + 1) _ _)) = _
    rw [hL', hR', lmsInternalHash_equiv hh]
    congr 2
    simp only [hh_eq]

/-- **RFC 8554 Section 5.3 (`lmsTreeRoot` vs `LMS.T 1`) equivalence**. -/
theorem lmsTreeRoot_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hh_eq : params.h = P.h)
    (I : Vector Standards.Byte 16) (otsPub : Fin (2 ^ P.h) → Vector Standards.Byte O.n) :
    have := LMS.bounds (P := P)
    toStdBytes (lmsTreeRoot spec params (ofStdVec I)
        (fun u => ofStdVec (otsPub ⟨u.val, hh_eq ▸ u.isLt⟩))) =
      (LMS.T I otsPub 1 (by omega)).toList := by
  intro _
  have hnd := lmsNode_equiv_T hh hh_eq I otsPub params.h 0 (le_refl _) (by simp)
    (by rw [hh_eq, Nat.sub_self, Nat.pow_zero, Nat.add_zero, Nat.pow_succ]; omega)
  simpa [lmsTreeRoot, merkleTreeRoot, lmsNode, hh_eq] using hnd

private theorem add_two_mul_xor_one (k a : ℕ) : (2 * k + a) ^^^ 1 = 2 * k + (a ^^^ 1) := by
  rw [← merkleSibling_eq_xor_one, ← merkleSibling_eq_xor_one]
  unfold merkleSibling
  split_ifs <;> omega

/-- **RFC 8554 Appendix D (`lmsAuthPath` vs `LMS.sibling`) equivalence**. -/
theorem lmsAuthPath_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hh_eq : params.h = P.h)
    (I : Vector Standards.Byte 16) (otsPub : Fin (2 ^ P.h) → Vector Standards.Byte O.n)
    (q : Fin (2 ^ params.h)) (l : Fin params.h) :
    toStdBytes (lmsAuthPath spec params (ofStdVec I)
        (fun u => ofStdVec (otsPub ⟨u.val, hh_eq ▸ u.isLt⟩)) q l) =
      (LMS.T I otsPub
        (LMS.sibling ⟨q.val, hh_eq ▸ q.isLt⟩ ⟨l.val, hh_eq ▸ l.isLt⟩).val
        (LMS.sibling ⟨q.val, hh_eq ▸ q.isLt⟩ ⟨l.val, hh_eq ▸ l.isLt⟩).2).toList := by
  have hsib_lt := merkleSibling_lt l.isLt (div_two_pow_lt q.isLt)
  have hnd := lmsNode_equiv_T hh hh_eq I otsPub l.val (merkleSibling (q.val / 2 ^ l.val))
    (Nat.le_of_lt l.isLt) hsib_lt (by
      have h1 : 1 ≤ 2 ^ (P.h - l.val) := Nat.one_le_two_pow
      have h2 : 2 ^ (P.h - l.val) ≤ 2 ^ P.h := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
      have h3 : merkleSibling (q.val / 2 ^ l.val) < 2 ^ (P.h - l.val) := hh_eq ▸ hsib_lt
      rw [Nat.pow_succ]; omega)
  have hsib_eq : 2 ^ (P.h - l.val) + merkleSibling (q.val / 2 ^ l.val) =
      (LMS.sibling ⟨q.val, hh_eq ▸ q.isLt⟩ ⟨l.val, hh_eq ▸ l.isLt⟩).val := by
    unfold LMS.sibling
    dsimp only
    have hpow : 2 ^ P.h = 2 ^ (P.h - l.val) * 2 ^ l.val := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (2 ^ P.h + q.val) / 2 ^ l.val = 2 ^ (P.h - l.val) + q.val / 2 ^ l.val := by
      rw [hpow, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _)]
    have heven : 2 ^ (P.h - l.val) = 2 * 2 ^ (P.h - l.val - 1) := by
      have : P.h - l.val = P.h - l.val - 1 + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv, heven, add_two_mul_xor_one, merkleSibling_eq_xor_one]
  simpa only [lmsAuthPath, merkleAuthPath, lmsNode, hsib_eq] using hnd

private theorem lms_H_congr [P : LMS.ParameterSet] {M₁ M₂ : Standards.Bytes} (h : M₁ = M₂)
    (h₁ : M₁.length < limit) (h₂ : M₂.length < limit) :
    LMS.H M₁ h₁ = LMS.H M₂ h₂ := by
  subst h; rfl

private theorem lms_while_congr [P : LMS.ParameterSet] (I : Vector Standards.Byte 16)
    (path : Vector (Vector Standards.Byte P.m) P.h) {r₁ r₂ i : ℕ} (hr : r₁ = r₂)
    {cur₁ cur₂ : Vector Standards.Byte P.m} (hcur : cur₁ = cur₂)
    (hn₁ : r₁ * 2 ^ i < 2 ^ (P.h + 1)) (hn₂ : r₂ * 2 ^ i < 2 ^ (P.h + 1)) :
    LMS.candidate.while I path r₁ i cur₁ hn₁ = LMS.candidate.while I path r₂ i cur₂ hn₂ := by
  subst hr; subst hcur; rfl

private theorem lmsClimb_equiv_while {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hh_eq : params.h = P.h)
    (I : Vector Standards.Byte 16) (q : Fin (2 ^ params.h))
    (leafHash : List Cslib.Crypto.Byte) (path : Vector (Vector Standards.Byte P.m) P.h)
    (k i : ℕ) (hik : i + k = P.h)
    (cur : Vector Standards.Byte P.m)
    (hcur : toStdBytes (lmsClimb spec params (ofStdVec I) q leafHash
        (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) i (by omega)) = cur.toList)
    (hn : (2 ^ (P.h - i) + q.val / 2 ^ i) * 2 ^ i < 2 ^ (P.h + 1)) :
    toStdBytes (lmsClimb spec params (ofStdVec I) q leafHash
        (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) params.h (le_refl _)) =
      (LMS.candidate.while I path (2 ^ (P.h - i) + q.val / 2 ^ i) i cur hn).toList := by
  induction k generalizing i cur with
  | zero =>
    have hi : i = params.h := by omega
    have hr1 : 2 ^ (P.h - i) + q.val / 2 ^ i = 1 := by
      have : P.h - i = 0 := by omega
      have hdiv : q.val / 2 ^ i = 0 := Nat.div_eq_of_lt (by rw [hi]; exact q.isLt)
      rw [this, hdiv]; rfl
    rw [LMS.candidate.while]
    simp only [show ¬(2 ^ (P.h - i) + q.val / 2 ^ i > 1) by omega, ↓reduceDIte]
    have hcl : lmsClimb spec params (ofStdVec I) q leafHash
          (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) params.h (le_refl _) =
        lmsClimb spec params (ofStdVec I) q leafHash
          (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) i (by omega) := by
      subst hi; rfl
    rw [hcl]
    exact hcur
  | succ k ih =>
    have hi_lt : i < P.h := by omega
    have hi_p : i < params.h := hh_eq.symm ▸ hi_lt
    have heven : 2 ^ (P.h - i) = 2 * 2 ^ (P.h - (i + 1)) := by
      have : P.h - i = P.h - (i + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hgt1 : 2 ^ (P.h - i) + q.val / 2 ^ i > 1 := by
      have h1 : 1 ≤ 2 ^ (P.h - (i + 1)) := Nat.one_le_two_pow
      rw [heven]
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
    have hhalf_r : (2 ^ (P.h - i) + q.val / 2 ^ i) / 2 =
        2 ^ (P.h - (i + 1)) + q.val / 2 ^ (i + 1) := by
      rw [heven, Nat.mul_add_div (by decide : 0 < 2), Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hmod_r : (2 ^ (P.h - i) + q.val / 2 ^ i) % 2 = (q.val / 2 ^ i) % 2 := by
      rw [heven, Nat.mul_add_mod]
    have hcur' : lmsClimb spec params (ofStdVec I) q leafHash
          (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) i (Nat.le_of_lt hi_p) =
        ofStdVec cur := by
      apply toStdBytes_injective; rw [hcur, toStdBytes_ofStdVec]
    rw [LMS.candidate.while]
    simp only [hgt1, ↓reduceDIte]
    have hnode_eq : 2 ^ (params.h - (i + 1)) + q.val / 2 ^ (i + 1) =
        (2 ^ (P.h - i) + q.val / 2 ^ i) / 2 := by
      rw [hhalf_r]
      exact congrArg (fun x => 2 ^ (x - (i + 1)) + q.val / 2 ^ (i + 1)) hh_eq
    have hu32_eq : ∀ (h₁ : 2 ^ (params.h - (i + 1)) + q.val / 2 ^ (i + 1) < 2 ^ 32)
        (h₂ : (2 ^ (P.h - i) + q.val / 2 ^ i) / 2 < 2 ^ 32),
        u32str (2 ^ (params.h - (i + 1)) + q.val / 2 ^ (i + 1)) h₁ =
          u32str ((2 ^ (P.h - i) + q.val / 2 ^ i) / 2) h₂ := fun h₁ h₂ => by
      congr 1
    set nextCur :=
      if (2 ^ (P.h - i) + q.val / 2 ^ i) % 2 = 1 then
        LMS.H (I.toList ++ (u32str ((2 ^ (P.h - i) + q.val / 2 ^ i) / 2) _).toList ++
          (u16str D_INTR _).toList ++ path[i].toList ++ cur.toList) _
      else
        LMS.H (I.toList ++ (u32str ((2 ^ (P.h - i) + q.val / 2 ^ i) / 2) _).toList ++
          (u16str D_INTR _).toList ++ cur.toList ++ path[i].toList) _
    have hnext : toStdBytes (lmsClimb spec params (ofStdVec I) q leafHash
          (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) (i + 1) (by omega)) =
        nextCur.toList := by
      simp only [lmsClimb, merkleClimb, nextCur, hmod_r]
      by_cases hpar : q.val / 2 ^ i % 2 = 0
      · simp only [hpar, show ¬(0 = 1) by decide, ↓reduceIte]
        change toStdBytes (lmsInternalHash spec (ofStdVec I)
            ⟨2 ^ (params.h - (i + 1)) + q.val / 2 ^ (i + 1), params.node_lt (div_two_pow_lt q.isLt)⟩
            (lmsClimb spec params (ofStdVec I) q leafHash _ i _) (ofStdVec (path[i]'hi_lt))) = _
        rw [hcur', lmsInternalHash_equiv hh]
        exact congrArg Vector.toList (lms_H_congr (by rw [hu32_eq]) _ _)
      · have heq1 : q.val / 2 ^ i % 2 = 1 := by omega
        simp only [heq1, show ¬(1 = 0) by decide, ↓reduceIte]
        change toStdBytes (lmsInternalHash spec (ofStdVec I)
            ⟨2 ^ (params.h - (i + 1)) + q.val / 2 ^ (i + 1), params.node_lt (div_two_pow_lt q.isLt)⟩
            (ofStdVec (path[i]'hi_lt)) (lmsClimb spec params (ofStdVec I) q leafHash _ i _)) = _
        rw [hcur', lmsInternalHash_equiv hh]
        exact congrArg Vector.toList (lms_H_congr (by rw [hu32_eq]) _ _)
    have hrec := ih (i + 1) (by omega) nextCur hnext (by
      have h1 : (2 ^ (P.h - (i + 1)) + q.val / 2 ^ (i + 1)) * 2 ^ (i + 1) =
          (2 ^ (P.h - (i + 1)) + q.val / 2 ^ (i + 1)) * 2 * 2 ^ i := by
        rw [Nat.pow_succ]; ring
      rw [h1, ← hhalf_r]
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 2)) hn)
    rw [hrec]
    exact congrArg Vector.toList (lms_while_congr I path hhalf_r.symm rfl _ _)

/-- **RFC 8554 Algorithm 6a (`lmsRootFromLeaf` vs `LMS.candidate.while`) equivalence**. -/
theorem lmsRootFromLeaf_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hh_eq : params.h = P.h)
    (I : Vector Standards.Byte 16) (q : Fin (2 ^ params.h))
    (Kc : Vector Standards.Byte O.n) (path : Vector (Vector Standards.Byte P.m) P.h) :
    have := LMS.bounds (P := P)
    have := LMOTS.bounds (P := O)
    have hqP : q.val < 2 ^ P.h := hh_eq ▸ q.isLt
    toStdBytes (lmsRootFromLeaf spec params (ofStdVec I) q (ofStdVec Kc)
        (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt)))) =
      (LMS.candidate.while I path (2 ^ P.h + q.val) 0
        (LMS.H (I.toList ++ (u32str (2 ^ P.h + q.val) (by omega)).toList ++
          (u16str D_LEAF D_LEAF.isLt).toList ++ Kc.toList) (by simp; omega))
        (by rw [Nat.pow_succ]; omega)).toList := by
  intro _ _ hqP
  unfold lmsRootFromLeaf
  have hleaf := lmsLeafHash_equiv hh I
    ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩ Kc
  have hcur : toStdBytes (lmsClimb spec params (ofStdVec I) q
        (lmsLeafHash spec (ofStdVec I) ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
          (ofStdVec Kc))
        (fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))) 0 (Nat.zero_le _)) =
      (LMS.H (I.toList ++ (u32str (2 ^ P.h + q.val) (by omega)).toList ++
        (u16str D_LEAF D_LEAF.isLt).toList ++ Kc.toList) (by simp; omega)).toList := by
    simp only [lmsClimb, merkleClimb]
    rw [hleaf]
    congr 2; simp only [hh_eq]
  have hcl := lmsClimb_equiv_while hh hh_eq I q _ path P.h 0 (Nat.zero_add P.h) _ hcur
    (by simp; rw [Nat.pow_succ]; omega)
  simpa only [Nat.sub_zero, Nat.pow_zero, Nat.div_one] using hcl

/-- **RFC 8554 Section 5.3 (`lmsGenPK` vs `LMS.publicKey`) equivalence**. -/
theorem lmsGenPK_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hm : LMOTSParamsMatch params.ots O) (hh_eq : params.h = P.h)
    (sk : LMS.PrivateKey) (hI : sk.Identified)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.ots.chains),
      (leafSKs u i).toList =
        ofStdVec ((sk.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).x[i.val]'(hm.chains_eq ▸ i.isLt))) :
    let pk := lmsGenPK spec params (ofStdVec sk.I) leafSKs
    let pkWire := LMS.publicKey sk
    toStdBytes pk.ident = (Standards.first 16 (pkWire.toList.drop 8) (by simp [pkWire]; omega)).toList ∧
      toStdBytes pk.root = (Standards.first P.m (pkWire.toList.drop 24) (by simp [pkWire])).toList := by
  have eI : Standards.first 16 ((LMS.publicKey sk).toList.drop 8) (by simp [LMS.publicKey]; omega) = sk.I :=
    Standards.Rfc8554.first_eq (by unfold LMS.publicKey; cut)
  have eT : Standards.first P.m ((LMS.publicKey sk).toList.drop 24) (by simp [LMS.publicKey]) =
      LMS.T sk.I (LMS.OTS_PUB_HASH sk) 1 (by have := LMS.bounds (P := P); omega) :=
    Standards.Rfc8554.first_eq (by unfold LMS.publicKey; cut)
  dsimp only
  rw [eI, eT]
  refine ⟨by simp [lmsGenPK], ?_⟩
  have hleaves : lmsHonestLeaves spec params (ofStdVec sk.I) leafSKs =
      fun u => ofStdVec (LMS.OTS_PUB_HASH sk ⟨u.val, hh_eq ▸ u.isLt⟩) := by
    funext u
    apply toStdBytes_injective
    unfold lmsHonestLeaves LMS.OTS_PUB_HASH
    have ⟨hI_u, hq_u⟩ := hI u.val (hh_eq ▸ u.isLt)
    have hq_fin : (sk.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).q =
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ := Fin.ext hq_u
    have hvec : toByteListVec (leafSKs u) =
        fun i : Fin params.ots.chains =>
          ofStdVec ((sk.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).x[i.val]'(hm.chains_eq ▸ i.isLt)) :=
      funext fun i => hsk u i
    rw [hvec, ← hI_u, ← hq_fin, lmotsGenPK_equiv hh.toLMOTS hm, toStdBytes_ofStdVec]
    simp only [Fin.getElem_fin]
  simp only [lmsGenPK, hleaves]
  exact lmsTreeRoot_equiv hh hh_eq sk.I (LMS.OTS_PUB_HASH sk)

/-- **RFC 8554 Section 5.4 / Appendix D (`lmsSign` vs `LMS.sign`) equivalence**:
matches both unexhausted signing (`sk.q < 2 ^ h`) and key exhaustion (`sk.q = 2 ^ h`). -/
theorem lmsSign_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hm : LMOTSParamsMatch params.ots O) (hh_eq : params.h = P.h)
    (skStd : LMS.PrivateKey) (hI : skStd.Identified)
    (skCslib : LMSSecretKey params)
    (hident : skCslib.ident.toList = ofStdVec skStd.I)
    (hidx : skCslib.idx = skStd.q.val)
    (hsk : ∀ (u : Fin (2 ^ params.h)) (i : Fin params.ots.chains),
      (skCslib.leafSKs u i).toList =
        ofStdVec ((skStd.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).x[i.val]'(hm.chains_eq ▸ i.isLt)))
    (C : Vector Standards.Byte O.n) (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
    let CF : FixedBytes params.ots.n := FixedBytes.ofListExact (ofStdVec C) (by simp [hm.n_eq])
    match lmsSign spec params hspec skCslib CF (ofStdBytes msg),
          LMS.sign skStd msg (some C) hM with
    | none, none => True
    | some (sig, nextCslib), some (sigWire, nextStd) =>
        nextCslib.idx = nextStd.q.val ∧
        sig.q = skStd.q.val ∧
        ∃ hlt32 : sig.q < 2 ^ 32,
          sigWire.toList =
            (u32str sig.q hlt32).toList ++
            (u32str O.type O.type.isLt).toList ++ toStdBytes sig.otsSig.c ++
            (List.ofFn (fun i : Fin params.ots.chains => toStdBytes (sig.otsSig.y i))).flatten ++
            (u32str P.type P.type.isLt).toList ++
            (List.ofFn (fun l : Fin params.h => toStdBytes (sig.authPath l))).flatten
    | _, _ => False := by
  have hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
  dsimp only
  by_cases hq : skStd.q.val < 2 ^ P.h
  · have hq' : skCslib.idx < 2 ^ params.h := by rw [hidx, hh_eq]; exact hq
    have hlt32 : skStd.q.val < 2 ^ 32 := lt_trans (hh_eq.symm ▸ hq) params.two_pow_h_lt
    simp only [lmsSign, hq', ↓reduceDIte]
    have hots_std := lmotsSign_equiv hh.toLMOTS hm (skStd.OTS_PRIV[skStd.q.val]'hq) C msg hM
    dsimp only at hots_std
    cases hots_eq : LMOTS.sign (skStd.OTS_PRIV[skStd.q.val]'hq) msg (some C) hM with
    | none => rw [hots_eq] at hots_std; simp at hots_std
    | some otsWire =>
      rw [hots_eq, Option.map_some] at hots_std
      have hots_wire : otsWire.toList = _ := Option.some.inj hots_std
      have hsign_std : LMS.sign skStd msg (some C) hM =
          some ((u32str skStd.q.val hlt32 ++ otsWire ++ u32str P.type P.type.isLt ++
            (Vector.ofFn fun i : Fin P.h =>
              LMS.T skStd.I (LMS.OTS_PUB_HASH skStd)
                (LMS.sibling ⟨skStd.q.val, hq⟩ i).val
                (LMS.sibling ⟨skStd.q.val, hq⟩ i).2).flatten).cast (by bound),
            { skStd with q := ⟨skStd.q.val + 1, by omega⟩ }) := by
        unfold LMS.sign
        simp only [hq, ↓reduceDIte, Fin.getElem_fin, hots_eq, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
      rw [hsign_std]
      refine ⟨by simp [hidx], hidx, by dsimp only; omega, ?_⟩
      have ⟨hI_q, hq_q⟩ := hI skStd.q.val hq
      have hq_fin : (skStd.OTS_PRIV[skStd.q.val]'hq).q = ⟨skStd.q.val, hlt32⟩ := Fin.ext hq_q
      have hots_same : (lmotsSignFixed spec params.ots hspec skCslib.ident.toList
            ⟨skCslib.idx, lt_trans hq' params.two_pow_h_lt⟩
            (skCslib.leafSKs ⟨skCslib.idx, hq'⟩)
            (FixedBytes.ofListExact (n := params.ots.n) (ofStdVec C) (by simp [hm.n_eq])) (ofStdBytes msg)).toByteSig =
          lmotsSign spec params.ots hspec (ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I)
            (skStd.OTS_PRIV[skStd.q.val]'hq).q
            (fun i => ofStdVec ((skStd.OTS_PRIV[skStd.q.val]'hq).x[i.val]'(hm.chains_eq ▸ i.isLt)))
            (ofStdVec C) (ofStdBytes msg) := by
        have hq_eq : (⟨skCslib.idx, lt_trans hq' params.two_pow_h_lt⟩ : Fin (2 ^ 32)) =
            (skStd.OTS_PRIV[skStd.q.val]'hq).q := by rw [hq_fin]; exact Fin.ext hidx
        have hI_eq : skCslib.ident.toList = ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I := by
          rw [hident, hI_q]
        have hC_eq : (FixedBytes.ofListExact (n := params.ots.n) (ofStdVec C) (by simp [hm.n_eq])).toList =
            ofStdVec C :=
          FixedBytes.toList_ofListExact ..
        have hvec : ∀ i : Fin params.ots.chains,
            (skCslib.leafSKs ⟨skCslib.idx, hq'⟩ i).toList =
              ofStdVec ((skStd.OTS_PRIV[skStd.q.val]'hq).x[i.val]'(hm.chains_eq ▸ i.isLt)) := fun i => by
          simpa only [hidx] using hsk ⟨skCslib.idx, hq'⟩ i
        ext1
        · simp [LMOTSFixedSig.toByteSig, lmotsSignFixed, lmotsSign, hC_eq]
        · funext i
          simp only [LMOTSFixedSig.toByteSig, lmotsSignFixed, lmotsSign, toByteListVec,
            toList_lmotsChainFixed]
          rw [hI_eq, hq_eq]
          have hQ_same : lmotsMessageHash spec (ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I)
                (skStd.OTS_PRIV[skStd.q.val]'hq).q
                (FixedBytes.ofListExact (n := params.ots.n) (ofStdVec C) (by simp [hm.n_eq])).toList (ofStdBytes msg) =
              lmotsMessageHash spec (ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I)
                (skStd.OTS_PRIV[skStd.q.val]'hq).q (ofStdVec C) (ofStdBytes msg) := by
            rw [hC_eq]
          have hd_same : (lmotsMsgWithChecksum params.ots
                (lmotsMessageHash spec (ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I)
                  (skStd.OTS_PRIV[skStd.q.val]'hq).q
                  (FixedBytes.ofListExact (n := params.ots.n) (ofStdVec C) (by simp [hm.n_eq])).toList (ofStdBytes msg))
                ((spec.h_length _).trans hspec) i).val =
              (lmotsMsgWithChecksum params.ots
                (lmotsMessageHash spec (ofStdVec (skStd.OTS_PRIV[skStd.q.val]'hq).I)
                  (skStd.OTS_PRIV[skStd.q.val]'hq).q (ofStdVec C) (ofStdBytes msg))
                ((spec.h_length _).trans hspec) i).val :=
            congrArg (fun f => (f i).val)
              (lmotsMsgWithChecksum_congr params.ots ((spec.h_length _).trans hspec)
                ((spec.h_length _).trans hspec) hQ_same)
          exact lmotsChain_congr_args spec _ _ _ (hvec i) rfl hd_same _ _
      have hleaves : lmsHonestLeaves spec params skCslib.ident.toList skCslib.leafSKs =
          fun u => ofStdVec (LMS.OTS_PUB_HASH skStd ⟨u.val, hh_eq ▸ u.isLt⟩) := by
        funext u
        apply toStdBytes_injective
        unfold lmsHonestLeaves LMS.OTS_PUB_HASH
        have ⟨hI_u, hq_u⟩ := hI u.val (hh_eq ▸ u.isLt)
        have hq_u_fin : (skStd.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).q =
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ := Fin.ext hq_u
        have hvec : toByteListVec (skCslib.leafSKs u) =
            fun i : Fin params.ots.chains =>
              ofStdVec ((skStd.OTS_PRIV[u.val]'(hh_eq ▸ u.isLt)).x[i.val]'(hm.chains_eq ▸ i.isLt)) :=
          funext fun i => hsk u i
        rw [hident, hvec, ← hI_u, ← hq_u_fin, lmotsGenPK_equiv hh.toLMOTS hm, toStdBytes_ofStdVec]
        simp only [Fin.getElem_fin]
      have hpath_flat : (Vector.ofFn fun i : Fin P.h =>
            LMS.T skStd.I (LMS.OTS_PUB_HASH skStd)
              (LMS.sibling ⟨skStd.q.val, hq⟩ i).val
              (LMS.sibling ⟨skStd.q.val, hq⟩ i).2).flatten.toList =
          (List.ofFn (fun l : Fin params.h =>
            toStdBytes (lmsAuthPath spec params skCslib.ident.toList
              (lmsHonestLeaves spec params skCslib.ident.toList skCslib.leafSKs)
              ⟨skCslib.idx, hq'⟩ l))).flatten := by
        have hflat := congrArg toStdBytes
          (ofStdVec_flatten (Vector.ofFn fun i : Fin P.h =>
            LMS.T skStd.I (LMS.OTS_PUB_HASH skStd)
              (LMS.sibling ⟨skStd.q.val, hq⟩ i).val
              (LMS.sibling ⟨skStd.q.val, hq⟩ i).2))
        rw [toStdBytes_ofStdVec, toStdBytes_flatten] at hflat
        rw [← hflat]
        congr 1
        refine List.ext_getElem (by simp [hh_eq]) fun k hk₁ hk₂ => ?_
        have hk_p : k < params.h := by simpa using hk₂
        simp only [List.getElem_map, List.getElem_ofFn, toStdBytes_ofStdVec]
        have harg : lmsAuthPath spec params skCslib.ident.toList
              (lmsHonestLeaves spec params skCslib.ident.toList skCslib.leafSKs)
              ⟨skCslib.idx, hq'⟩ ⟨k, hk_p⟩ =
            lmsAuthPath spec params (ofStdVec skStd.I)
              (fun u => ofStdVec (LMS.OTS_PUB_HASH skStd ⟨u.val, hh_eq ▸ u.isLt⟩))
              ⟨skCslib.idx, hq'⟩ ⟨k, hk_p⟩ := by
          rw [hleaves, hident]
        rw [show (⟨k, _⟩ : Fin params.h) = ⟨k, hk_p⟩ from rfl, harg]
        have hap := lmsAuthPath_equiv hh hh_eq skStd.I (LMS.OTS_PUB_HASH skStd)
          ⟨skCslib.idx, hq'⟩ ⟨k, hk_p⟩
        have hq_eq : (⟨skCslib.idx, hh_eq ▸ hq'⟩ : Fin (2 ^ P.h)) = ⟨skStd.q.val, hq⟩ := Fin.ext hidx
        rw [hq_eq] at hap
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact hap.symm
      rw [hots_same]
      simp only [Vector.toList_cast, Vector.toList_append, List.append_assoc,
        hots_wire, hpath_flat, hidx]
  · have hq' : ¬ skCslib.idx < 2 ^ params.h := by rw [hidx, hh_eq]; exact hq
    simp [lmsSign, LMS.sign, hq, hq']

/-- **RFC 8554 Algorithm 6 (`lmsVerify` vs `LMS.verify`) equivalence**. -/
theorem lmsVerify_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hm : LMOTSParamsMatch params.ots O) (hh_eq : params.h = P.h)
    (table1 : List LMOTS.ParameterSet) (ht1 : table1.find? (·.type = O.type) = some O)
    (table2 : List LMS.ParameterSet) (ht2 : table2.find? (·.type = P.type) = some P)
    (I : Vector Standards.Byte 16) (T1 : Vector Standards.Byte P.m)
    (q : Fin (2 ^ params.h))
    (C : Vector Standards.Byte O.n) (y : Vector (Vector Standards.Byte O.n) O.p)
    (path : Vector (Vector Standards.Byte P.m) P.h)
    (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
    let pk : LMSPublicKey := ⟨ofStdVec I, ofStdVec T1⟩
    let sig : LMSSignature params :=
      ⟨q.val, ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩,
        fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))⟩
    let pkWire : Standards.Bytes :=
      (u32str P.type P.type.isLt).toList ++ (u32str O.type O.type.isLt).toList ++ I.toList ++ T1.toList
    let otsSigWire : Vector Standards.Byte (4 + O.n * (O.p + 1)) :=
      (u32str O.type O.type.isLt ++ C ++ y.flatten).cast (by bound)
    let sigWire : Standards.Bytes :=
      (u32str q.val (lt_trans q.isLt params.two_pow_h_lt)).toList ++ otsSigWire.toList ++
        (u32str P.type P.type.isLt).toList ++ path.flatten.toList
    lmsVerify spec params hspec pk (ofStdBytes msg) sig =
      LMS.verify table1 table2 pkWire sigWire msg hM := by
  have hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
  have hlt32 : q.val < 2 ^ 32 := lt_trans q.isLt params.two_pow_h_lt
  dsimp only
  set pkWire : Standards.Bytes :=
    (u32str P.type P.type.isLt).toList ++ (u32str O.type O.type.isLt).toList ++ I.toList ++ T1.toList
  set otsSigWire : Vector Standards.Byte (4 + O.n * (O.p + 1)) :=
    (u32str O.type O.type.isLt ++ C ++ y.flatten).cast (by bound)
  set sigWire : Standards.Bytes :=
    (u32str q.val hlt32).toList ++ otsSigWire.toList ++
      (u32str P.type P.type.isLt).toList ++ path.flatten.toList
  have hp1 (h) : Standards.first 4 pkWire h = u32str P.type P.type.isLt :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have hp2 (h) : Standards.first 4 (pkWire.drop 4) h = u32str O.type O.type.isLt :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have hp3 (h) : Standards.first 16 (pkWire.drop 8) h = I :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have hp4 (h) : Standards.first P.m (pkWire.drop 24) h = T1 :=
    Standards.Rfc8554.first_eq (by dsimp [pkWire]; cut)
  have hots_eq_list : otsSigWire.toList =
      (u32str O.type O.type.isLt).toList ++ C.toList ++ y.flatten.toList := by
    dsimp [otsSigWire]; simp [Vector.toList_cast, Vector.toList_append]
  have hs0 : otsSigWire.toList.take 4 = (u32str O.type O.type.isLt).toList := by
    rw [hots_eq_list]; cut
  have hs1 (h) : Standards.first 4 sigWire h = u32str q.val hlt32 :=
    Standards.Rfc8554.first_eq (by dsimp [sigWire]; cut)
  have hs2 (h) : Standards.first 4 (sigWire.drop 4) h = u32str O.type O.type.isLt :=
    Standards.Rfc8554.first_eq (by
      dsimp [sigWire]; cut; rw [List.take_append_of_le_length (by simp), hs0])
  have hs3 (h) : Standards.Rfc8554.bytes sigWire 4 (7 + O.n * (O.p + 1)) h = otsSigWire :=
    Standards.Rfc8554.first_eq (by dsimp [sigWire]; cut)
  have hs4 (h) : Standards.Rfc8554.bytes sigWire (8 + O.n * (O.p + 1)) (11 + O.n * (O.p + 1)) h =
      u32str P.type P.type.isLt :=
    Standards.Rfc8554.first_eq (by dsimp [sigWire]; cut; rw [show _ - _ = 0 by omega]; cut)
  have hs5 (i : Fin P.h) (h) :
      Standards.first P.m (sigWire.drop (12 + O.n * (O.p + 1) + P.m * i.val)) h = path[i] :=
    Standards.Rfc8554.first_eq (by
      dsimp [sigWire]; cut; rw [show _ - _ = P.m * i.val by omega]
      simpa using Standards.Rfc8554.take_drop_flatten path i i.isLt [])
  have hcand_ots := lmotsPKFromSig_equiv hh.toLMOTS hm I ⟨q.val, hlt32⟩ C y msg hM
  dsimp only at hcand_ots
  rw [← hots_eq_list] at hcand_ots
  cases hc : LMOTS.candidate otsSigWire.toList msg I ⟨q.val, hlt32⟩ hM with
  | none => rw [hc] at hcand_ots; simp at hcand_ots
  | some Kc =>
    rw [hc, Option.map_some] at hcand_ots
    have hKc : lmotsPKFromSig spec params.ots hspec (ofStdVec I) ⟨q.val, hlt32⟩
        ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩ (ofStdBytes msg) =
        ofStdVec Kc := by
      apply toStdBytes_injective; rw [Option.some.inj hcand_ots, toStdBytes_ofStdVec]
    have hlen_pk : pkWire.length = 24 + P.m := by simp [pkWire]; omega
    have hlen_sig : sigWire.length = 12 + O.n * (O.p + 1) + P.m * P.h := by
      simp [sigWire, Nat.mul_comm P.h P.m]; omega
    have hpath_vec : ∀ (hp : ∀ i : Fin P.h,
          P.m ≤ (sigWire.drop (12 + O.n * (O.p + 1) + P.m * i.val)).length),
        (Vector.ofFn fun i : Fin P.h =>
          Standards.first P.m (sigWire.drop (12 + O.n * (O.p + 1) + P.m * i.val)) (hp i)) = path := by
      intro hp
      ext1 i hi
      simp only [Vector.getElem_ofFn, hs5 ⟨i, hi⟩, Fin.getElem_fin]
    have hq_not_ge : ¬ q.val ≥ 2 ^ P.h := by have h1 : q.val < 2 ^ P.h := hh_eq ▸ q.isLt; omega
    unfold LMS.verify LMS.candidate
    simp only [hp1, hp2, hp3, hp4, hs1, hs2, hs3, hs4, strTou32_u32str, ht1, ht2,
      hlen_pk, hlen_sig, show ¬(24 + P.m < 8) by omega,
      show ¬(12 + O.n * (O.p + 1) + P.m * P.h < 8) by omega,
      show ¬(12 + O.n * (O.p + 1) + P.m * P.h < 12 + O.n * (O.p + 1)) by omega,
      hq_not_ge, ne_eq, not_true_eq_false, or_self, ↓reduceDIte, ↓reduceIte,
      hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, VALID, INVALID]
    have hwhile : ∀ (hp : ∀ i : Fin P.h,
          P.m ≤ (sigWire.drop (12 + O.n * (O.p + 1) + P.m * i.val)).length)
        (h1 h2 h3),
        LMS.candidate.while I
          (Vector.ofFn fun i : Fin P.h =>
            Standards.first P.m (sigWire.drop (12 + O.n * (O.p + 1) + P.m * i.val)) (hp i))
          (2 ^ P.h + q.val) 0
          (LMS.H (I.toList ++ (u32str (2 ^ P.h + q.val) h1).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++ Kc.toList) h2) h3 =
        LMS.candidate.while I path (2 ^ P.h + q.val) 0
          (LMS.H (I.toList ++ (u32str (2 ^ P.h + q.val) h1).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++ Kc.toList) h2) h3 := by
      intro hp _ _ _
      rw [hpath_vec hp]
    rw [hwhile]
    have hroot := lmsRootFromLeaf_equiv hh hh_eq I q Kc path
    unfold lmsVerify
    simp only [q.isLt, ↓reduceDIte, hKc]
    split_ifs with hTT
    · simp only [Id.run_pure, decide_eq_true_eq]
      refine ⟨by simp [hm.n_eq], fun i => by simp [hm.n_eq],
        fun l => by simp [hh.m_eq, hm.n_eq], ?_⟩
      apply toStdBytes_injective
      rw [hroot, hTT, toStdBytes_ofStdVec]
    · simp only [Id.run_pure, decide_eq_false_iff_not]
      rintro ⟨_, _, _, heq⟩
      have h2 := congrArg toStdBytes heq
      rw [hroot, toStdBytes_ofStdVec] at h2
      exact hTT (Vector.toList_inj.mp h2)

/-! ### 3.4 HSS `L = 1` Equivalence and Section 6 Divergence Witnesses -/

/-- **RFC 8554 Section 6.3 (`HSS.verify` at `L = 1`, `k = 0`) equivalence**: single-level HSS
verification agrees identically with `Standards.Rfc8554.HSS.verify`. -/
theorem hssVerify_level1_equiv {spec : LMOTSHashSpec} {params : LMSParams}
    [P : LMS.ParameterSet] [O : LMOTS.ParameterSet]
    (hh : LMSHashAgrees spec P O) (hm : LMOTSParamsMatch params.ots O) (hh_eq : params.h = P.h)
    (table1 : List LMOTS.ParameterSet) (ht1 : table1.find? (·.type = O.type) = some O)
    (table2 : List LMS.ParameterSet) (ht2 : table2.find? (·.type = P.type) = some P)
    (I : Vector Standards.Byte 16) (T1 : Vector Standards.Byte P.m)
    (q : Fin (2 ^ params.h))
    (C : Vector Standards.Byte O.n) (y : Vector (Vector Standards.Byte O.n) O.p)
    (path : Vector (Vector Standards.Byte P.m) P.h)
    (msg : Standards.Bytes) (hM : msg.length < limit) :
    let hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
    let pk : LMSPublicKey := ⟨ofStdVec I, ofStdVec T1⟩
    let sig : LMSSignature params :=
      ⟨q.val, ⟨ofStdVec C, fun i => ofStdVec (y[i.val]'(hm.chains_eq ▸ i.isLt))⟩,
        fun l => ofStdVec (path[l.val]'(hh_eq ▸ l.isLt))⟩
    let pkWire : Standards.Bytes :=
      (u32str P.type P.type.isLt).toList ++ (u32str O.type O.type.isLt).toList ++ I.toList ++ T1.toList
    let otsSigWire : Vector Standards.Byte (4 + O.n * (O.p + 1)) :=
      (u32str O.type O.type.isLt ++ C ++ y.flatten).cast (by bound)
    let sigWire : Standards.Bytes :=
      (u32str q.val (lt_trans q.isLt params.two_pow_h_lt)).toList ++ otsSigWire.toList ++
        (u32str P.type P.type.isLt).toList ++ path.flatten.toList
    let hssPub : Standards.Bytes := (u32str 1 (by decide)).toList ++ pkWire
    let hssSig : Standards.Bytes := (u32str 0 (by decide)).toList ++ sigWire
    hssVerify spec params hspec pk (ofStdBytes msg) (.leaf sig) =
      HSS.verify table1 table2 hssPub hssSig msg hM := by
  have hspec : spec.n = params.ots.n := hh.toLMOTS.n_eq.trans hm.n_eq.symm
  have hlt32 : q.val < 2 ^ 32 := lt_trans q.isLt params.two_pow_h_lt
  dsimp only
  set pkWire : Standards.Bytes :=
    (u32str P.type P.type.isLt).toList ++ (u32str O.type O.type.isLt).toList ++ I.toList ++ T1.toList
  set otsSigWire : Vector Standards.Byte (4 + O.n * (O.p + 1)) :=
    (u32str O.type O.type.isLt ++ C ++ y.flatten).cast (by bound)
  set sigWire : Standards.Bytes :=
    (u32str q.val hlt32).toList ++ otsSigWire.toList ++
      (u32str P.type P.type.isLt).toList ++ path.flatten.toList
  set hssPub : Standards.Bytes := (u32str 1 (by decide)).toList ++ pkWire
  set hssSig : Standards.Bytes := (u32str 0 (by decide)).toList ++ sigWire
  have hlen_sig : sigWire.length = 12 + O.n * (O.p + 1) + P.m * P.h := by
    simp [sigWire, Nat.mul_comm P.h P.m]; omega
  have hparse : HSS.parseSignature table1 table2 sigWire = some (sigWire, []) := by
    have hots_eq_list : otsSigWire.toList =
        (u32str O.type O.type.isLt).toList ++ C.toList ++ y.flatten.toList := by
      dsimp [otsSigWire]; simp [Vector.toList_cast, Vector.toList_append]
    have hs0 : otsSigWire.toList.take 4 = (u32str O.type O.type.isLt).toList := by
      rw [hots_eq_list]; cut
    have hb1 (h) : Standards.Rfc8554.bytes sigWire 4 7 h = u32str O.type O.type.isLt :=
      Standards.Rfc8554.first_eq (by
        dsimp [sigWire]; cut; rw [List.take_append_of_le_length (by simp), hs0])
    have hb2 (h) : Standards.Rfc8554.bytes sigWire (8 + O.n * (O.p + 1)) (11 + O.n * (O.p + 1)) h =
        u32str P.type P.type.isLt :=
      Standards.Rfc8554.first_eq (by dsimp [sigWire]; cut; rw [show _ - _ = 0 by omega]; cut)
    unfold HSS.parseSignature
    simp only [hlen_sig, show ¬(12 + O.n * (O.p + 1) + P.m * P.h < 8) by omega,
      show ¬(12 + O.n * (O.p + 1) + P.m * P.h < 12 + O.n * (O.p + 1)) by omega,
      lt_irrefl, ↓reduceDIte, hb1, hb2, strTou32_u32str, ht1, ht2,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 1
    exact Prod.ext (by simp [Standards.first, List.take_of_length_le (le_of_eq hlen_sig)])
      (List.drop_eq_nil_of_le (le_of_eq hlen_sig))
  have eL (h) : Standards.first 4 hssPub h = u32str 1 (by decide) :=
    Standards.Rfc8554.first_eq (by dsimp [hssPub]; cut)
  have eN (h) : Standards.first 4 hssSig h = u32str 0 (by decide) :=
    Standards.Rfc8554.first_eq (by dsimp [hssSig]; cut)
  have hdPub : hssPub.drop 4 = pkWire := by dsimp [hssPub]; cut
  have hdSig : hssSig.drop 4 = sigWire := by dsimp [hssSig]; cut
  unfold HSS.verify
  simp only [show ¬(hssPub.length < 4 ∨ hssSig.length < 4) by simp [hssPub, hssSig], ↓reduceDIte,
    eL, strTou32_u32str, hdPub, hdSig]
  have hN0 : strTou32 (Standards.first 4 hssSig (by simp [hssSig])) = ⟨0, by decide⟩ := by
    rw [eN, strTou32_u32str]
  generalize hNv : strTou32 (Standards.first 4 hssSig _) = Nspk
  have hNeq : Nspk = ⟨0, by decide⟩ := by rw [← hNv, eN, strTou32_u32str]
  subst hNeq
  have hcond : ¬ ((⟨0, by decide⟩ : Fin (2 ^ 32)).val + 1 ≠ (⟨1, by decide⟩ : Fin (2 ^ 32)).val ∨
      (⟨0, by decide⟩ : Fin (2 ^ 32)) > 7) := by decide
  simp only [hcond, ↓reduceIte, List.finRange_zero, List.forIn_nil, pure_bind, hparse,
    Id.run_pure, hssVerify]
  exact lmsVerify_equiv hh hm hh_eq table1 ht1 table2 ht2 I T1 q C y path msg hM

/-! #### Formal Divergence Witnesses for `Cslib`'s HSS Implementation (`DIVERGENT_OURS_WRONG`) -/

/-- Domain-aware 32-byte toy hash function distinguishing the 56-byte RFC 8554 `pub[1]` from
`Cslib`'s 48-byte `encodeLMSPublicKey`. -/
def diffHashByte (M : Standards.Bytes) : Standards.Byte :=
  let tag := M.getD 20 0
  if tag = 0x81#8 then BitVec.ofNat 8 M.length
  else if tag = 0x00#8 then M.getD 23 0 + 1#8
  else if tag = 0x80#8 then M.getD 54 0
  else M.getD 22 0

def diffStdHash : Standards.Hash where
  B := 64
  L := 32
  max := 2 ^ 61
  hash M _ := Vector.replicate 32 (diffHashByte M)
  sizes := by decide

def diffCslibSpec : LMOTSHashSpec where
  n := 32
  h M := List.replicate 32 (ofStdByte (diffHashByte (toStdBytes M)))
  h_length _ := List.length_replicate

@[instance_reducible] def diffLMOTS : LMOTS.ParameterSet :=
  ⟨0x00000003, diffStdHash, 32, 4, 67, 4, by decide⟩

@[instance_reducible] def diffLMS : LMS.ParameterSet :=
  ⟨0x00000005, diffStdHash, 32, 5, by decide⟩

theorem diffHash_agrees : LMSHashAgrees diffCslibSpec diffLMS diffLMOTS where
  toLMOTS := {
    n_eq := rfl
    h_eq := fun M _ => by
      simp only [diffCslibSpec, toStdBytes_ofStdBytes]
      change List.map toStdByte (List.replicate 32 (ofStdByte (diffHashByte M))) =
        (Vector.replicate 32 (diffHashByte M)).toList
      simp [toStdByte_ofStdByte]
  }
  m_eq := rfl
  lms_h_eq := fun M _ => by
    simp only [diffCslibSpec, toStdBytes_ofStdBytes]
    change List.map toStdByte (List.replicate 32 (ofStdByte (diffHashByte M))) =
      (Vector.replicate 32 (diffHashByte M)).toList
    simp [toStdByte_ofStdByte]

theorem diffLMOTS_params_match : LMOTSParamsMatch LMOTSParams.sha256N32W4 diffLMOTS :=
  ⟨rfl, rfl⟩

section DiffHSSWitness

local instance : LMOTS.ParameterSet := diffLMOTS
local instance : LMS.ParameterSet := diffLMS

private theorem diffLMOTS_n : LMOTS.n = 32 := rfl
private theorem diffLMOTS_w : LMOTS.w = 4 := rfl
private theorem diffLMOTS_p : LMOTS.p = 67 := rfl
private theorem diffLMS_m : LMS.m = 32 := rfl
private theorem diffLMS_h : LMS.h = 5 := rfl

private theorem diffLMOTS_H_eq (M : Standards.Bytes) (hM : M.length < 22 + LMOTS.n + limit) :
    LMOTS.H M hM = Vector.replicate 32 (diffHashByte M) :=
  rfl

private theorem diffLMS_H_eq (M : Standards.Bytes) (hM : M.length < limit) :
    LMS.H M hM = Vector.replicate 32 (diffHashByte M) :=
  rfl

private theorem u16str_D_PBLC_list : (u16str D_PBLC D_PBLC.isLt).toList = [0x80#8, 0x80#8] := by
  simpa [lmotsDPblc, toStdBytes, toStdByte] using lmotsDPblc_equiv.symm

private theorem u16str_D_MESG_list : (u16str D_MESG D_MESG.isLt).toList = [0x81#8, 0x81#8] := by
  simpa [lmotsDMesg, toStdBytes, toStdByte] using lmotsDMesg_equiv.symm

private theorem u16str_D_LEAF_list : (u16str D_LEAF D_LEAF.isLt).toList = [0x82#8, 0x82#8] := by
  simpa [lmsDLeaf, toStdBytes, toStdByte] using lmsDLeaf_equiv.symm

private theorem u16str_D_INTR_list : (u16str D_INTR D_INTR.isLt).toList = [0x83#8, 0x83#8] := by
  simpa [lmsDIntr, toStdBytes, toStdByte] using lmsDIntr_equiv.symm

private theorem getD_20_prefix (I : Vector Standards.Byte 16) (q : Vector Standards.Byte 4)
    (b0 b1 : Standards.Byte) (rest : Standards.Bytes) :
    (I.toList ++ q.toList ++ [b0, b1] ++ rest).getD 20 0 = b0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
  simp

private theorem getD_22_prefix (I : Vector Standards.Byte 16) (q : Vector Standards.Byte 4)
    (b0 b1 : Standards.Byte) (rest : Standards.Bytes) (h : 0 < rest.length) :
    (I.toList ++ q.toList ++ [b0, b1] ++ rest).getD 22 0 = rest[0]'h := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
  simp

private theorem diffChain_eval (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32))
    (i : Fin 67) (b : Standards.Byte) (start steps : ℕ) (h : start + steps < 256) :
    LMOTS.chain I q i start (start + steps) (Vector.replicate 32 b) =
      Vector.replicate 32 (b + BitVec.ofNat 8 steps) := by
  induction steps with
  | zero => simp [LMOTS.chain]
  | succ s ih =>
    rw [LMOTS.chain, show start + (s + 1) - start = s + 1 by omega,
      List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    have hprev := ih (by omega)
    rw [LMOTS.chain, Nat.add_sub_cancel_left] at hprev
    rw [hprev]
    have hs_lt : start + s < 256 := by omega
    have hF : LMOTS.F I q i (Vector.replicate 32 (b + BitVec.ofNat 8 s)) (start + s) =
        LMOTS.H (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str i.val (by omega)).toList ++
          (u8str (start + s) hs_lt).toList ++ (Vector.replicate 32 (b + BitVec.ofNat 8 s)).toList)
          (by simp [limit]) := by
      unfold LMOTS.F; simp only [hs_lt, ↓reduceDIte]
    rw [hF, diffLMOTS_H_eq]
    congr 1
    have h16 : (u16str i.val (by omega)).toList = [0x00#8, BitVec.ofNat 8 i.val] := by
      have hi_lt : i.val < 256 := by omega
      have h1 := Standards.Rfc8554.bytesBE_natOfBytesBE #v[0x00#8, BitVec.ofNat 8 i.val]
      have hnat : Standards.natOfBytesBE (#v[0x00#8, BitVec.ofNat 8 i.val]).toList = i.val := by
        simp [Standards.natOfBytesBE, Standards.natOfBytesLE, Nat.mod_eq_of_lt hi_lt]
      have hbv : BitVec.ofNat (8 * 2) i.val = BitVec.ofNatLT i.val (by omega) :=
        BitVec.eq_of_toNat_eq (by simp; omega)
      rw [hnat, hbv] at h1
      simpa [u16str] using congrArg Vector.toList h1
    have hget20 : (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str i.val (by omega)).toList ++
        (u8str (start + s) hs_lt).toList ++ (Vector.replicate 32 (b + BitVec.ofNat 8 s)).toList).getD 20 0 =
        0x00#8 := by
      rw [h16, List.append_assoc (I.toList ++ _ ++ _)]
      exact getD_20_prefix I (u32str q.val q.isLt) 0x00#8 (BitVec.ofNat 8 i.val) _
    have hget23 : (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str i.val (by omega)).toList ++
        (u8str (start + s) hs_lt).toList ++ (Vector.replicate 32 (b + BitVec.ofNat 8 s)).toList).getD 23 0 =
        b + BitVec.ofNat 8 s := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp),
        List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
      simp
    unfold diffHashByte
    rw [hget20, hget23]
    simp only [show ¬(0x00#8 = 0x81#8) by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem diffK_zero (I : Vector Standards.Byte 16) (q : Fin (2 ^ 32)) :
    LMOTS.K ⟨I, q, Vector.replicate 67 (Vector.replicate 32 0)⟩ =
      Vector.replicate 32 15#8 := by
  rw [LMOTS.K_eq]
  unfold LMOTS.compress
  rw [diffLMOTS_H_eq]
  congr 1
  have hch1 : LMOTS.chain I q ⟨1, by decide⟩ 0 15 (Vector.replicate 32 0) =
      Vector.replicate 32 15#8 := by
    simpa using diffChain_eval I q ⟨1, by decide⟩ 0 0 15 (by decide)
  have hget20 : (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str D_PBLC D_PBLC.isLt).toList ++
      (Vector.ofFn fun i : Fin 67 =>
        LMOTS.chain I q i 0 15 (Vector.replicate 67 (Vector.replicate 32 0))[i]).flatten.toList).getD 20 0 =
      0x80#8 := by
    rw [u16str_D_PBLC_list]
    exact getD_20_prefix I (u32str q.val q.isLt) 0x80#8 0x80#8 _
  have hget54 : (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str D_PBLC D_PBLC.isLt).toList ++
      (Vector.ofFn fun i : Fin 67 =>
        LMOTS.chain I q i 0 15 (Vector.replicate 67 (Vector.replicate 32 0))[i]).flatten.toList).getD 54 0 =
      15#8 := by
    rw [List.getD_eq_getElem _ _ (by simp; change 54 < 16 + (4 + (2 + 67 * 32)); decide)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp),
      List.getElem_append_right (by simp)]
    simp only [Vector.length_toList, Vector.getElem_toList, Vector.getElem_flatten,
      Vector.getElem_ofFn]
    change (LMOTS.chain I q ⟨1, by decide⟩ 0 15 (Vector.replicate 32 0))[0] = 15#8
    rw [hch1]; rfl
  change diffHashByte (I.toList ++ (u32str q.val q.isLt).toList ++ (u16str D_PBLC D_PBLC.isLt).toList ++
    (Vector.ofFn fun i : Fin 67 =>
      LMOTS.chain I q i 0 15 (Vector.replicate 67 (Vector.replicate 32 0))[i]).flatten.toList) = 15#8
  unfold diffHashByte
  rw [hget20, hget54]
  simp only [show ¬(0x80#8 = 0x81#8) by decide, show ¬(0x80#8 = 0x00#8) by decide, ↓reduceIte]

private theorem diffLMS_T_const (I : Vector Standards.Byte 16) (b : Standards.Byte)
    (r : ℕ) (hr : 1 ≤ r ∧ r < 2 ^ (5 + 1)) :
    LMS.T I (fun _ => Vector.replicate 32 b) r hr = Vector.replicate 32 b := by
  induction hn : 2 ^ (5 + 1) - r using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    unfold LMS.T
    change (if h : r ≥ 2 ^ 5 then _ else _) = _
    by_cases hge : r ≥ 2 ^ 5
    · simp only [hge, ↓reduceDIte]
      rw [diffLMS_H_eq]
      congr 1
      have hget20 : (I.toList ++ (u32str r (by omega)).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++
          (Vector.replicate 32 b).toList).getD 20 0 = 0x82#8 := by
        rw [u16str_D_LEAF_list]; exact getD_20_prefix I (u32str r _) 0x82#8 0x82#8 _
      have hget22 : (I.toList ++ (u32str r (by omega)).toList ++ (u16str D_LEAF D_LEAF.isLt).toList ++
          (Vector.replicate 32 b).toList).getD 22 0 = b := by
        rw [u16str_D_LEAF_list]
        exact (getD_22_prefix I (u32str r _) 0x82#8 0x82#8 (Vector.replicate 32 b).toList (by simp)).trans (by simp)
      unfold diffHashByte
      rw [hget20, hget22]
      simp [show ¬(0x82#8 = 0x81#8) by decide, show ¬(0x82#8 = 0x00#8) by decide,
        show ¬(0x82#8 = 0x80#8) by decide]
    · simp only [hge, ↓reduceDIte]
      have hL := ih (2 ^ (5 + 1) - 2 * r) (by omega) (2 * r) (by omega) rfl
      have hR := ih (2 ^ (5 + 1) - (2 * r + 1)) (by omega) (2 * r + 1) (by omega) rfl
      rw [hL, hR, diffLMS_H_eq]
      congr 1
      have hget20 : (I.toList ++ (u32str r (by omega)).toList ++ (u16str D_INTR D_INTR.isLt).toList ++
          (Vector.replicate 32 b).toList ++ (Vector.replicate 32 b).toList).getD 20 0 = 0x83#8 := by
        rw [u16str_D_INTR_list, List.append_assoc (I.toList ++ _ ++ _)]
        exact getD_20_prefix I (u32str r _) 0x83#8 0x83#8 _
      have hget22 : (I.toList ++ (u32str r (by omega)).toList ++ (u16str D_INTR D_INTR.isLt).toList ++
          (Vector.replicate 32 b).toList ++ (Vector.replicate 32 b).toList).getD 22 0 = b := by
        rw [u16str_D_INTR_list, List.append_assoc (I.toList ++ _ ++ _)]
        have h2 := getD_22_prefix I (u32str r (by omega)) 0x83#8 0x83#8
          ((Vector.replicate 32 b).toList ++ (Vector.replicate 32 b).toList) (by simp)
        exact h2.trans (by simp)
      unfold diffHashByte
      rw [hget20, hget22]
      simp [show ¬(0x83#8 = 0x81#8) by decide, show ¬(0x83#8 = 0x00#8) by decide,
        show ¬(0x83#8 = 0x80#8) by decide]

private theorem diffLMS_while_q0 (I : Vector Standards.Byte 16)
    (path : Vector (Vector Standards.Byte 32) 5) (b : Standards.Byte)
    (k i : ℕ) (hik : i + k = 5) (hn : 2 ^ (5 - i) * 2 ^ i < 2 ^ (5 + 1)) :
    LMS.candidate.while I path (2 ^ (5 - i)) i (Vector.replicate 32 b) hn =
      Vector.replicate 32 b := by
  induction k generalizing i with
  | zero =>
    have hi : i = 5 := by omega
    subst hi
    rw [LMS.candidate.while]
    simp only [show ¬(2 ^ (5 - 5) > 1) by decide, ↓reduceDIte]
  | succ k ih =>
    have hgt1 : 2 ^ (5 - i) > 1 := Nat.one_lt_two_pow (by omega)
    have heven : 2 ^ (5 - i) % 2 = 0 := by
      have : 5 - i = 5 - (i + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hhalf : 2 ^ (5 - i) / 2 = 2 ^ (5 - (i + 1)) := by
      have : 5 - i = 5 - (i + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hdiv_lt : 2 ^ (5 - i) / 2 < 2 ^ 32 := by
      have : 2 ^ (5 - i) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [LMS.candidate.while]
    simp only [hgt1, ↓reduceDIte, heven, show ¬(0 = 1) by decide, ↓reduceIte]
    have hstep : ∀ (hd : 2 ^ (5 - i) / 2 < 2 ^ 32)
        (hl : (I.toList ++ (u32str (2 ^ (5 - i) / 2) hd).toList ++
          (u16str D_INTR D_INTR.isLt).toList ++ (Vector.replicate 32 b).toList ++
          (path[i]'(by omega)).toList).length < limit),
        LMS.H (I.toList ++ (u32str (2 ^ (5 - i) / 2) hd).toList ++
        (u16str D_INTR D_INTR.isLt).toList ++ (Vector.replicate 32 b).toList ++
        (path[i]'(by omega)).toList) hl = Vector.replicate 32 b := fun hd hl => by
      rw [diffLMS_H_eq]
      congr 1
      have hget20 : (I.toList ++ (u32str (2 ^ (5 - i) / 2) hd).toList ++
          (u16str D_INTR D_INTR.isLt).toList ++ (Vector.replicate 32 b).toList ++
          (path[i]'(by omega)).toList).getD 20 0 = 0x83#8 := by
        rw [u16str_D_INTR_list, List.append_assoc (I.toList ++ _ ++ _)]
        exact getD_20_prefix I (u32str (2 ^ (5 - i) / 2) hd) 0x83#8 0x83#8 _
      have hget22 : (I.toList ++ (u32str (2 ^ (5 - i) / 2) hd).toList ++
          (u16str D_INTR D_INTR.isLt).toList ++ (Vector.replicate 32 b).toList ++
          (path[i]'(by omega)).toList).getD 22 0 = b := by
        rw [u16str_D_INTR_list, List.append_assoc (I.toList ++ _ ++ _)]
        have h2 := getD_22_prefix I (u32str (2 ^ (5 - i) / 2) hd) 0x83#8 0x83#8
          ((Vector.replicate 32 b).toList ++ (path[i]'(by omega)).toList) (by simp)
        exact h2.trans (by simp)
      unfold diffHashByte
      rw [hget20, hget22]
      simp [show ¬(0x83#8 = 0x81#8) by decide, show ¬(0x83#8 = 0x00#8) by decide,
        show ¬(0x83#8 = 0x80#8) by decide]
    rw [hstep]
    have hrec := ih (i + 1) (by omega) (by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]; decide)
    exact (lms_while_congr I path hhalf rfl _ _).trans hrec

/-- **Formal Divergence Witness (`DIVERGENT_OURS_WRONG`, RFC 8554 Sections 5.3 & 6.1–6.3)**:
`Cslib`'s `encodeLMSPublicKey` signs only `I || T[1]` (48 bytes) instead of the full RFC 8554
`(24 + m)`-byte child LMS public key `u32str(type) || u32str(otstype) || I || T[1]` (56 bytes).
On standard Table 1+2 dimensions (`n = m = 32, w = 4, p = 67, ls = 4, h = 5`) instantiated with
`diffStdHash` / `diffCslibSpec` (which satisfy `LMSHashAgrees`):
1. An honest 2-level RFC 8554 HSS signature verifies under `Standards.Rfc8554.HSS.verify` (`= true`),
   yet `Cslib`'s `hssVerify` **rejects** it (`= false`).
2. An honest 2-level `Cslib` `hssSign` signature verifies under `hssVerify` (`= true`),
   yet `Standards.Rfc8554.HSS.verify` **rejects** its RFC 8554 wire encoding (`= false`). -/
theorem hss_level2_encoding_divergence_witness :
    let z16 : Vector Standards.Byte 16 := Vector.replicate 16 0
    let z32 : Vector Standards.Byte 32 := Vector.replicate 32 0
    let skStd : LMS.PrivateKey :=
      ⟨z16, Vector.ofFn fun q : Fin 32 => ⟨z16, ⟨q.val, by omega⟩, Vector.replicate 67 z32⟩, ⟨0, by decide⟩⟩
    let pkWire : Vector Standards.Byte 56 := LMS.publicKey skStd
    let pkCslib : LMSPublicKey := ⟨ofStdVec z16, ofStdVec (Vector.replicate 32 15#8)⟩
    let hssPub : Standards.Bytes := (u32str 2 (by decide)).toList ++ pkWire.toList
    (∃ (topSig botSig : LMSSignature LMSParams.sha256M32H5)
       (topWire botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)),
      HSS.verify [diffLMOTS] [diffLMS] hssPub
        ((u32str 1 (by decide)).toList ++ topWire.toList ++ pkWire.toList ++ botWire.toList) [] (by decide) = true ∧
      hssVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib []
        (.step ⟨topSig, pkCslib⟩ (.leaf botSig)) = false) ∧
    (∃ (sigCslib : HSSSignature LMSParams.sha256M32H5 1)
       (topWire botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)),
      hssVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] sigCslib = true ∧
      HSS.verify [diffLMOTS] [diffLMS] hssPub
        ((u32str 1 (by decide)).toList ++ topWire.toList ++ pkWire.toList ++ botWire.toList) [] (by decide) = false) := by
  dsimp only
  set z16 : Vector Standards.Byte 16 := Vector.replicate 16 0
  set z32 : Vector Standards.Byte 32 := Vector.replicate 32 0
  set skStd : LMS.PrivateKey :=
    ⟨z16, Vector.ofFn fun q : Fin 32 => ⟨z16, ⟨q.val, by omega⟩, Vector.replicate 67 z32⟩, ⟨0, by decide⟩⟩
  have hOTS_pub : LMS.OTS_PUB_HASH skStd = fun _ => Vector.replicate 32 15#8 := funext fun q => by
    unfold LMS.OTS_PUB_HASH
    have hq_lt : q.val < 32 := q.isLt
    have hq_entry : skStd.OTS_PRIV[q] = ⟨z16, ⟨q.val, by omega⟩, Vector.replicate 67 z32⟩ := by
      simp [skStd]
    rw [hq_entry]
    exact diffK_zero z16 ⟨q.val, by omega⟩
  have hT_all : ∀ r (hr : 1 ≤ r ∧ r < 2 ^ (5 + 1)),
      LMS.T z16 (LMS.OTS_PUB_HASH skStd) r hr = Vector.replicate 32 15#8 := fun r hr => by
    rw [hOTS_pub]; exact diffLMS_T_const z16 15#8 r hr
  have hpkWire_eq : (LMS.publicKey skStd).toList =
      (u32str diffLMS.type diffLMS.type.isLt).toList ++
        (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z16.toList ++ (Vector.replicate 32 15#8).toList := by
    unfold LMS.publicKey
    simp only [skStd, hT_all 1 (by decide), Vector.toList_cast, Vector.toList_append]
  set pkWire := LMS.publicKey skStd
  set pkCslib : LMSPublicKey := ⟨ofStdVec z16, ofStdVec (Vector.replicate 32 15#8)⟩
  set hssPub : Standards.Bytes := (u32str 2 (by decide)).toList ++ pkWire.toList
  have ht1 : [diffLMOTS].find? (·.type = diffLMOTS.type) = some diffLMOTS := by simp
  have ht2 : [diffLMS].find? (·.type = diffLMS.type) = some diffLMS := by simp
  have hparse_hss : ∀ (w1 w2 : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)),
      (∃ (C1 : Vector Standards.Byte 32) (y1 : Vector (Vector Standards.Byte 32) 67)
         (p1 : Vector (Vector Standards.Byte 32) 5),
        w1.toList = (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
          C1.toList ++ y1.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++ p1.flatten.toList) →
      (∃ (C2 : Vector Standards.Byte 32) (y2 : Vector (Vector Standards.Byte 32) 67)
         (p2 : Vector (Vector Standards.Byte 32) 5),
        w2.toList = (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
          C2.toList ++ y2.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++ p2.flatten.toList) →
      HSS.verify [diffLMOTS] [diffLMS] hssPub
        ((u32str 1 (by decide)).toList ++ w1.toList ++ pkWire.toList ++ w2.toList) [] (by decide) =
        (LMS.verify [diffLMOTS] [diffLMS] pkWire.toList w1.toList pkWire.toList (by simp [pkWire]; decide) &&
         LMS.verify [diffLMOTS] [diffLMS] pkWire.toList w2.toList [] (by decide)) := by
    intro w1 w2 ⟨C1, y1, p1, hw1⟩ ⟨C2, y2, p2, hw2⟩
    have hps : ∀ (w : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)) (rest : Standards.Bytes),
        (∃ (C : Vector Standards.Byte 32) (y : Vector (Vector Standards.Byte 32) 67)
           (p : Vector (Vector Standards.Byte 32) 5),
          w.toList = (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
            C.toList ++ y.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++ p.flatten.toList) →
        HSS.parseSignature [diffLMOTS] [diffLMS] (w.toList ++ rest) = some (w.toList, rest) := by
      intro w rest ⟨C, y, p, hw⟩
      have hb1 (h) : Standards.Rfc8554.bytes (w.toList ++ rest) 4 7 h =
          u32str diffLMOTS.type diffLMOTS.type.isLt :=
        Standards.Rfc8554.first_eq (by rw [hw]; cut)
      have hb2 (h) : Standards.Rfc8554.bytes (w.toList ++ rest)
          (8 + diffLMOTS.n * (diffLMOTS.p + 1)) (11 + diffLMOTS.n * (diffLMOTS.p + 1)) h =
          u32str diffLMS.type diffLMS.type.isLt :=
        Standards.Rfc8554.first_eq (by rw [hw]; simp only [diffLMOTS_n, diffLMOTS_p]; cut)
      have hn1 : ¬ (w.toList ++ rest).length < 8 := by simp; omega
      have hn2 : ¬ (w.toList ++ rest).length < 12 + diffLMOTS.n * (diffLMOTS.p + 1) := by
        simp [diffLMOTS_n, diffLMOTS_p]; omega
      have hn3 : ¬ (w.toList ++ rest).length <
          12 + diffLMOTS.n * (diffLMOTS.p + 1) + diffLMS.m * diffLMS.h := by
        simp [diffLMOTS_n, diffLMOTS_p, diffLMS_m, diffLMS_h]
      unfold HSS.parseSignature
      simp only [hn1, ↓reduceDIte, hb1, strTou32_u32str, ht1, Option.bind_eq_bind, Option.bind_some,
        hn2, hb2, ht2, hn3, Option.pure_def]
      congr 1
      refine Prod.ext ?_ ?_
      · simp [Standards.first, diffLMOTS_n, diffLMOTS_p, diffLMS_m, diffLMS_h, List.take_left']
      · dsimp only
        rw [show 12 + diffLMOTS.n * (diffLMOTS.p + 1) + diffLMS.m * diffLMS.h = w.toList.length by
          simp [diffLMOTS_n, diffLMOTS_p, diffLMS_m, diffLMS_h]]
        simp
    have hpk_parse : HSS.parsePublicKey [diffLMS] (pkWire.toList ++ w2.toList) =
        some (⟨pkWire.toList, by simp [pkWire]; decide⟩, w2.toList) := by
      have hb (h) : Standards.first 4 (pkWire.toList ++ w2.toList) h =
          u32str diffLMS.type diffLMS.type.isLt :=
        Standards.Rfc8554.first_eq (by rw [hpkWire_eq]; cut)
      have hn1 : ¬ (pkWire.toList ++ w2.toList).length < 4 := by simp [pkWire]
      have hn2 : ¬ (pkWire.toList ++ w2.toList).length < 24 + diffLMS.m := by
        simp [pkWire]
      unfold HSS.parsePublicKey
      simp only [hn1, ↓reduceDIte, hb, strTou32_u32str, ht2, Option.bind_eq_bind, Option.bind_some,
        hn2, Option.pure_def]
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [Standards.first, pkWire, List.take_left']
      · dsimp only
        simp [pkWire]
    have eL (h) : Standards.first 4 hssPub h = u32str 2 (by decide) :=
      Standards.Rfc8554.first_eq (by dsimp [hssPub]; cut)
    have eN (h) : Standards.first 4 ((u32str 1 (by decide)).toList ++ w1.toList ++ pkWire.toList ++ w2.toList) h =
        u32str 1 (by decide) :=
      Standards.Rfc8554.first_eq (by simp only [List.append_assoc]; cut)
    have hdPub : hssPub.drop 4 = pkWire.toList := by dsimp [hssPub]; cut
    have hdSig : ((u32str 1 (by decide)).toList ++ w1.toList ++ pkWire.toList ++ w2.toList).drop 4 =
        w1.toList ++ (pkWire.toList ++ w2.toList) := by simp only [List.append_assoc]; cut
    unfold HSS.verify
    simp only [show ¬(hssPub.length < 4 ∨
        ((u32str 1 (by decide)).toList ++ w1.toList ++ pkWire.toList ++ w2.toList).length < 4) by
      simp [hssPub], ↓reduceDIte, eL, strTou32_u32str, hdPub, hdSig]
    generalize hNv : strTou32 (Standards.first 4 ((u32str 1 (by decide)).toList ++ w1.toList ++ pkWire.toList ++ w2.toList) _) = Nspk
    have hNeq : Nspk = ⟨1, by decide⟩ := by rw [← hNv, eN, strTou32_u32str]
    subst hNeq
    have hcond : ¬ ((⟨1, by decide⟩ : Fin (2 ^ 32)).val + 1 ≠ (⟨2, by decide⟩ : Fin (2 ^ 32)).val ∨
        (⟨1, by decide⟩ : Fin (2 ^ 32)) > 7) := by decide
    have hps2 : HSS.parseSignature [diffLMOTS] [diffLMS] w2.toList = some (w2.toList, []) := by
      simpa using hps w2 [] ⟨C2, y2, p2, hw2⟩
    simp only [hcond, ↓reduceIte, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.forIn_cons, List.forIn_nil, hps w1 (pkWire.toList ++ w2.toList) ⟨C1, y1, p1, hw1⟩,
      hpk_parse, hps2, List.nil_append, pure_bind]
    dsimp only [VALID, INVALID]
    cases LMS.verify [diffLMOTS] [diffLMS] pkWire.toList w1.toList pkWire.toList (by simp [pkWire]; decide) <;> simp
  have hQ_len : ∀ (M : Standards.Bytes) (hM : M.length < limit),
      LMOTS.Q z16 0 z32 M hM = Vector.replicate 32 (BitVec.ofNat 8 (54 + M.length)) := fun M hM => by
    unfold LMOTS.Q
    rw [diffLMOTS_H_eq]
    congr 1
    have hget20 : (z16.toList ++ (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt).toList ++
        (u16str D_MESG D_MESG.isLt).toList ++ z32.toList ++ M).getD 20 0 = 0x81#8 := by
      rw [u16str_D_MESG_list, List.append_assoc (z16.toList ++ _ ++ _)]
      exact getD_20_prefix z16 (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt) 0x81#8 0x81#8 _
    unfold diffHashByte
    rw [hget20]
    simp only [↓reduceIte, List.length_append, Vector.length_toList]
    congr 1
  have hdig1_byte : ∀ (b : Standards.Byte),
      LMOTS.digit (Vector.replicate 32 b) ⟨1, by decide⟩ = b.toNat % 16 := fun b => by
    unfold LMOTS.digit Standards.Rfc8554.coef Standards.Rfc8554.byte
    simp only [diffLMOTS_w, show 1 * 4 / 8 = 0 by decide, show 8 - (4 * (1 % (8 / 4)) + 4) = 0 by decide,
      BitVec.ushiftRight_zero, show 2 ^ 4 - 1 = 15 by decide]
    rw [List.getElem_append_left (by simp : 0 < (Vector.replicate 32 b).toList.length)]
    simp only [Vector.getElem_toList, Vector.getElem_replicate]
    rw [Nat.and_comm, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hlms_cand_byte : ∀ (y : Vector (Vector Standards.Byte 32) 67) (a : Standards.Byte)
      (hy1 : y[1] = Vector.replicate 32 a)
      (p : Vector (Vector Standards.Byte 32) 5) (M : Standards.Bytes) (hM : M.length < limit),
      let sigW : Standards.Bytes :=
        (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
          z32.toList ++ y.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++ p.flatten.toList
      LMS.verify [diffLMOTS] [diffLMS] pkWire.toList sigW M hM =
        decide (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16) = 15#8) := by
    intro y a hy1 p M hM
    dsimp only
    set sigW : Standards.Bytes :=
      (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z32.toList ++ y.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++ p.flatten.toList
    have hv := lmsVerify_equiv (params := LMSParams.sha256M32H5) diffHash_agrees diffLMOTS_params_match rfl
      [diffLMOTS] ht1 [diffLMS] ht2 z16 (Vector.replicate 32 15#8) ⟨0, by decide⟩ z32 y p M hM
    dsimp only at hv
    have hsig_eq : (u32str 0 (by decide)).toList ++
        ((u32str diffLMOTS.type diffLMOTS.type.isLt ++ z32 ++ y.flatten).cast (by decide) :
          Vector Standards.Byte (4 + 32 * (67 + 1))).toList ++
        (u32str diffLMS.type diffLMS.type.isLt).toList ++ p.flatten.toList = sigW := by
      rw [Vector.toList_cast, Vector.toList_append, Vector.toList_append]
      simp only [sigW, List.append_assoc]
    rw [← hpkWire_eq, hsig_eq] at hv
    rw [← hv]
    have hcand := lmotsPKFromSig_equiv diffHash_agrees.toLMOTS diffLMOTS_params_match z16 0 z32 y M hM
    dsimp only at hcand
    rw [LMOTS.candidate_append z32 y M z16 0 hM rfl, Option.map_some] at hcand
    have hKc_vec : LMOTS.compress z16 0 (fun i =>
          LMOTS.chain z16 0 i (LMOTS.digit (LMOTS.Q z16 0 z32 M hM) i) 15 y[i]) =
        Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16)) := by
      unfold LMOTS.compress
      rw [diffLMOTS_H_eq]
      apply congrArg (Vector.replicate 32)
      have hget20 : (z16.toList ++ (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt).toList ++
          (u16str D_PBLC D_PBLC.isLt).toList ++
          (Vector.ofFn fun i : Fin 67 =>
            LMOTS.chain z16 0 i (LMOTS.digit (LMOTS.Q z16 0 z32 M hM) i) 15 y[i]).flatten.toList).getD 20 0 =
          0x80#8 := by
        rw [u16str_D_PBLC_list]
        exact getD_20_prefix z16 (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt) 0x80#8 0x80#8 _
      have hd1 : LMOTS.digit (LMOTS.Q z16 0 z32 M hM) ⟨1, by decide⟩ = (54 + M.length) % 256 % 16 := by
        rw [hQ_len M hM, hdig1_byte]; simp
      have hch1 : LMOTS.chain z16 0 ⟨1, by decide⟩ ((54 + M.length) % 256 % 16) 15 y[1] =
          Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16)) := by
        rw [hy1]
        have hsum : (54 + M.length) % 256 % 16 + (15 - (54 + M.length) % 256 % 16) = 15 := by omega
        have he := diffChain_eval z16 0 ⟨1, by decide⟩ a ((54 + M.length) % 256 % 16)
          (15 - (54 + M.length) % 256 % 16) (by omega)
        rwa [hsum] at he
      have hget54 : (z16.toList ++ (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt).toList ++
          (u16str D_PBLC D_PBLC.isLt).toList ++
          (Vector.ofFn fun i : Fin 67 =>
            LMOTS.chain z16 0 i (LMOTS.digit (LMOTS.Q z16 0 z32 M hM) i) 15 y[i]).flatten.toList).getD 54 0 =
          a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16) := by
        rw [List.getD_eq_getElem _ _ (by simp; change 54 < 16 + (4 + (2 + 67 * 32)); decide)]
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp),
          List.getElem_append_right (by simp)]
        simp only [Vector.length_toList, Vector.getElem_toList, Vector.getElem_flatten,
          Vector.getElem_ofFn]
        change (LMOTS.chain z16 0 ⟨1, by decide⟩ (LMOTS.digit (LMOTS.Q z16 0 z32 M hM) ⟨1, by decide⟩) 15 y[1])[0] = _
        rw [hd1, hch1]; rfl
      change diffHashByte (z16.toList ++ (u32str (0 : Fin (2 ^ 32)).val (0 : Fin (2 ^ 32)).isLt).toList ++
        (u16str D_PBLC D_PBLC.isLt).toList ++
        (Vector.ofFn fun i : Fin 67 =>
          LMOTS.chain z16 0 i (LMOTS.digit (LMOTS.Q z16 0 z32 M hM) i) 15 y[i]).flatten.toList) = _
      unfold diffHashByte
      rw [hget20, hget54]
      simp only [show ¬(0x80#8 = 0x81#8) by decide, show ¬(0x80#8 = 0x00#8) by decide, ↓reduceIte]
    have hKc_cslib : lmotsPKFromSig diffCslibSpec LMSParams.sha256M32H5.ots rfl (ofStdVec z16)
        (⟨0, by decide⟩ : Fin (2 ^ 32))
        ⟨ofStdVec z32, fun i => ofStdVec y[i.val]⟩
        (ofStdBytes M) =
        ofStdVec (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))) := by
      apply toStdBytes_injective
      change toStdBytes (lmotsPKFromSig diffCslibSpec LMOTSParams.sha256N32W4 rfl (ofStdVec z16) 0
          ⟨ofStdVec z32, fun i => ofStdVec y[i.val]⟩ (ofStdBytes M)) = _
      rw [Option.some.inj hcand]
      simp only [diffLMOTS_w, show 2 ^ 4 - 1 = 15 by decide]
      rw [hKc_vec, toStdBytes_ofStdVec]
    have hroot := lmsRootFromLeaf_equiv (params := LMSParams.sha256M32H5) diffHash_agrees rfl z16 ⟨0, by decide⟩
      (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))) p
    have hleaf_const : LMS.H (z16.toList ++ (u32str (2 ^ 5 + 0) (by decide)).toList ++
        (u16str D_LEAF D_LEAF.isLt).toList ++
        (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))).toList) (by simp [limit]) =
        Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16)) := by
      rw [diffLMS_H_eq]
      apply congrArg (Vector.replicate 32)
      have hget20 : (z16.toList ++ (u32str (2 ^ 5 + 0) (by decide)).toList ++
          (u16str D_LEAF D_LEAF.isLt).toList ++
          (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))).toList).getD 20 0 = 0x82#8 := by
        rw [u16str_D_LEAF_list]; exact getD_20_prefix z16 (u32str (2 ^ 5 + 0) (by decide)) 0x82#8 0x82#8 _
      have hget22 : (z16.toList ++ (u32str (2 ^ 5 + 0) (by decide)).toList ++
          (u16str D_LEAF D_LEAF.isLt).toList ++
          (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))).toList).getD 22 0 =
          a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16) := by
        rw [u16str_D_LEAF_list]
        exact (getD_22_prefix z16 (u32str (2 ^ 5 + 0) (by decide)) 0x82#8 0x82#8 _ (by simp)).trans (by simp)
      unfold diffHashByte
      rw [hget20, hget22]
      simp [show ¬(0x82#8 = 0x81#8) by decide, show ¬(0x82#8 = 0x00#8) by decide,
        show ¬(0x82#8 = 0x80#8) by decide]
    dsimp only at hroot
    simp only [diffLMS_h] at hroot
    have hwh := diffLMS_while_q0 z16 p (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16)) 5 0 rfl (by decide)
    have hroot_eq : toStdBytes (lmsRootFromLeaf diffCslibSpec LMSParams.sha256M32H5 (ofStdVec z16) ⟨0, by decide⟩
          (ofStdVec (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))))
          (fun l => ofStdVec p[l.val])) =
        (Vector.replicate 32 (a + BitVec.ofNat 8 (15 - (54 + M.length) % 256 % 16))).toList := by
      refine hroot.trans ?_
      exact congrArg Vector.toList ((lms_while_congr z16 p (by decide) hleaf_const _ _).trans hwh)
    unfold lmsVerify
    simp only [show (0 : ℕ) < 2 ^ LMSParams.sha256M32H5.h by decide, ↓reduceDIte, hKc_cslib]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, _, heq⟩
      have h2 := congrArg toStdBytes heq
      rw [hroot_eq, toStdBytes_ofStdVec] at h2
      have h3 := congrArg (fun l => l.getD 0 0) h2
      simp at h3
      rwa [show (54 + M.length) % 256 % 16 = (54 + M.length) % 16 by omega]
    · intro heq
      refine ⟨length_ofStdVec z32, fun i => length_ofStdVec y[i.val],
        fun l => length_ofStdVec p[l.val], ?_⟩
      apply toStdBytes_injective
      rw [hroot_eq, heq, toStdBytes_ofStdVec]
  have hpath0 : Vector (Vector Standards.Byte 32) 5 := Vector.replicate 5 (Vector.replicate 32 15#8)
  have hdir1 : ∃ (topSig botSig : LMSSignature LMSParams.sha256M32H5)
      (topWire botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)),
      HSS.verify [diffLMOTS] [diffLMS] hssPub
        ((u32str 1 (by decide)).toList ++ topWire.toList ++ pkWire.toList ++ botWire.toList) [] (by decide) = true ∧
      hssVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib []
        (.step ⟨topSig, pkCslib⟩ (.leaf botSig)) = false := by
    let yTop : Vector (Vector Standards.Byte 32) 67 := Vector.replicate 67 (Vector.replicate 32 14#8)
    let yBot : Vector (Vector Standards.Byte 32) 67 := Vector.replicate 67 (Vector.replicate 32 6#8)
    let topSig : LMSSignature LMSParams.sha256M32H5 :=
      ⟨0, ⟨ofStdVec z32, fun i => ofStdVec yTop[i.val]⟩, fun l => ofStdVec hpath0[l.val]⟩
    let botSig : LMSSignature LMSParams.sha256M32H5 :=
      ⟨0, ⟨ofStdVec z32, fun i => ofStdVec yBot[i.val]⟩, fun l => ofStdVec hpath0[l.val]⟩
    let topWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5) :=
      ⟨((u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z32.toList ++ yTop.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
        hpath0.flatten.toList).toArray, by simp⟩
    let botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5) :=
      ⟨((u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z32.toList ++ yBot.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
        hpath0.flatten.toList).toArray, by simp⟩
    have htw : topWire.toList = (u32str 0 (by decide)).toList ++
        (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++ z32.toList ++ yTop.flatten.toList ++
        (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList := by
      simp [topWire]
    have hbw : botWire.toList = (u32str 0 (by decide)).toList ++
        (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++ z32.toList ++ yBot.flatten.toList ++
        (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList := by
      simp [botWire]
    refine ⟨topSig, botSig, topWire, botWire, ?_, ?_⟩
    · rw [hparse_hss topWire botWire ⟨z32, yTop, hpath0, htw⟩ ⟨z32, yBot, hpath0, hbw⟩, htw, hbw]
      have hv1 := hlms_cand_byte yTop 14#8 (by simp [yTop]) hpath0 pkWire.toList (by simp [pkWire]; decide)
      have hv2 := hlms_cand_byte yBot 6#8 (by simp [yBot]) hpath0 [] (by decide)
      have hlen56 : pkWire.toList.length = 56 := by simp [pkWire, diffLMS_m]
      dsimp only at hv1 hv2
      rw [hv1, hv2, hlen56]
      decide
    · change (lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib
          (encodeLMSPublicKey pkCslib) topSig &&
        lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] botSig) = false
      have hcs := lmsVerify_equiv (params := LMSParams.sha256M32H5) diffHash_agrees diffLMOTS_params_match rfl
        [diffLMOTS] ht1 [diffLMS] ht2 z16 (Vector.replicate 32 15#8) ⟨0, by decide⟩ z32 yTop hpath0
        (toStdBytes (encodeLMSPublicKey pkCslib)) (by simp [encodeLMSPublicKey, pkCslib]; decide)
      dsimp only at hcs
      have hlen48 : (toStdBytes (encodeLMSPublicKey pkCslib)).length = 48 := by
        simp [encodeLMSPublicKey, pkCslib]
      rw [ofStdBytes_toStdBytes, ← hpkWire_eq] at hcs
      have hv1 := hlms_cand_byte yTop 14#8 (by simp [yTop]) hpath0
        (toStdBytes (encodeLMSPublicKey pkCslib)) (by rw [hlen48]; decide)
      dsimp only at hv1
      have hsig_eq : (u32str 0 (by decide)).toList ++
          ((u32str diffLMOTS.type diffLMOTS.type.isLt ++ z32 ++ yTop.flatten).cast (by decide) :
            Vector Standards.Byte (4 + 32 * (67 + 1))).toList ++
          (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList =
          (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
            z32.toList ++ yTop.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
            hpath0.flatten.toList := by
        rw [Vector.toList_cast, Vector.toList_append, Vector.toList_append]
        simp only [List.append_assoc]
      rw [hsig_eq, hv1, hlen48] at hcs
      have htop_false : lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib
          (encodeLMSPublicKey pkCslib) topSig = false := by
        exact hcs.trans (by decide)
      rw [htop_false]; rfl
  have hdir2 : ∃ (sigCslib : HSSSignature LMSParams.sha256M32H5 1)
      (topWire botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5)),
      hssVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] sigCslib = true ∧
      HSS.verify [diffLMOTS] [diffLMS] hssPub
        ((u32str 1 (by decide)).toList ++ topWire.toList ++ pkWire.toList ++ botWire.toList) [] (by decide) = false := by
    let yTop : Vector (Vector Standards.Byte 32) 67 := Vector.replicate 67 (Vector.replicate 32 6#8)
    let yBot : Vector (Vector Standards.Byte 32) 67 := Vector.replicate 67 (Vector.replicate 32 6#8)
    let topSig : LMSSignature LMSParams.sha256M32H5 :=
      ⟨0, ⟨ofStdVec z32, fun i => ofStdVec yTop[i.val]⟩, fun l => ofStdVec hpath0[l.val]⟩
    let botSig : LMSSignature LMSParams.sha256M32H5 :=
      ⟨0, ⟨ofStdVec z32, fun i => ofStdVec yBot[i.val]⟩, fun l => ofStdVec hpath0[l.val]⟩
    let topWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5) :=
      ⟨((u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z32.toList ++ yTop.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
        hpath0.flatten.toList).toArray, by simp⟩
    let botWire : Vector Standards.Byte (12 + 32 * (67 + 1) + 32 * 5) :=
      ⟨((u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
        z32.toList ++ yBot.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
        hpath0.flatten.toList).toArray, by simp⟩
    have htw : topWire.toList = (u32str 0 (by decide)).toList ++
        (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++ z32.toList ++ yTop.flatten.toList ++
        (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList := by
      simp [topWire]
    have hbw : botWire.toList = (u32str 0 (by decide)).toList ++
        (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++ z32.toList ++ yBot.flatten.toList ++
        (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList := by
      simp [botWire]
    refine ⟨.step ⟨topSig, pkCslib⟩ (.leaf botSig), topWire, botWire, ?_, ?_⟩
    · change (lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib
          (encodeLMSPublicKey pkCslib) topSig &&
        lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] botSig) = true
      have hcs1 := lmsVerify_equiv (params := LMSParams.sha256M32H5) diffHash_agrees diffLMOTS_params_match rfl
        [diffLMOTS] ht1 [diffLMS] ht2 z16 (Vector.replicate 32 15#8) ⟨0, by decide⟩ z32 yTop hpath0
        (toStdBytes (encodeLMSPublicKey pkCslib)) (by simp [encodeLMSPublicKey, pkCslib]; decide)
      have hcs2 := lmsVerify_equiv (params := LMSParams.sha256M32H5) diffHash_agrees diffLMOTS_params_match rfl
        [diffLMOTS] ht1 [diffLMS] ht2 z16 (Vector.replicate 32 15#8) ⟨0, by decide⟩ z32 yBot hpath0
        [] (by decide)
      dsimp only at hcs1 hcs2
      have hlen48 : (toStdBytes (encodeLMSPublicKey pkCslib)).length = 48 := by
        simp [encodeLMSPublicKey, pkCslib]
      rw [ofStdBytes_toStdBytes, ← hpkWire_eq] at hcs1
      rw [← hpkWire_eq] at hcs2
      have hv1 := hlms_cand_byte yTop 6#8 (by simp [yTop]) hpath0
        (toStdBytes (encodeLMSPublicKey pkCslib)) (by rw [hlen48]; decide)
      have hv2 := hlms_cand_byte yBot 6#8 (by simp [yBot]) hpath0 [] (by decide)
      dsimp only at hv1 hv2
      have hsig_eq : (u32str 0 (by decide)).toList ++
          ((u32str diffLMOTS.type diffLMOTS.type.isLt ++ z32 ++ yTop.flatten).cast (by decide) :
            Vector Standards.Byte (4 + 32 * (67 + 1))).toList ++
          (u32str diffLMS.type diffLMS.type.isLt).toList ++ hpath0.flatten.toList =
          (u32str 0 (by decide)).toList ++ (u32str diffLMOTS.type diffLMOTS.type.isLt).toList ++
            z32.toList ++ yTop.flatten.toList ++ (u32str diffLMS.type diffLMS.type.isLt).toList ++
            hpath0.flatten.toList := by
        rw [Vector.toList_cast, Vector.toList_append, Vector.toList_append]
        simp only [List.append_assoc]
      rw [hsig_eq, hv1, hlen48] at hcs1
      rw [hsig_eq, hv2] at hcs2
      have h1 : lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib
          (encodeLMSPublicKey pkCslib) topSig = true := by
        exact hcs1.trans (by decide)
      have h2 : lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] botSig = true := by
        exact (by simpa only [ofStdBytes, List.map_nil] using hcs2 :
          lmsVerify diffCslibSpec LMSParams.sha256M32H5 rfl pkCslib [] botSig = _).trans (by decide)
      rw [h1, h2]; rfl
    · rw [hparse_hss topWire botWire ⟨z32, yTop, hpath0, htw⟩ ⟨z32, yBot, hpath0, hbw⟩, htw]
      have hv1 := hlms_cand_byte yTop 6#8 (by simp [yTop]) hpath0 pkWire.toList (by simp [pkWire]; decide)
      have hlen56 : pkWire.toList.length = 56 := by simp [pkWire, diffLMS_m]
      dsimp only at hv1
      rw [hv1, hlen56]
      simp only [show decide (6#8 + BitVec.ofNat 8 (15 - (54 + 56) % 256 % 16) = 15#8) = false by decide,
        Bool.false_and]
  exact ⟨hdir1, hdir2⟩

end DiffHSSWitness

/-- **Formal Divergence Witness (`DIVERGENT_OURS_WRONG`, RFC 8554 Section 6.3, missing `L` level binding)**:
1. `Cslib`'s `hssVerify` takes a bare `LMSPublicKey` without `L` and leaves the depth `{k}`
   implicit, so any valid 2-level signature `.step deleg rest` implies that the stripped 1-level
   signature `.leaf deleg.sig` also verifies on `encodeLMSPublicKey deleg.pk` under the same
   `rootPK`.
2. In RFC 8554 Section 6.3 (`Standards.Rfc8554.HSS.verify`), an `L = 2` HSS public key
   `u32str(2) || pub[0]` unconditionally rejects every `Nspk = 0` signature because `Nspk + 1 ≠ L`. -/
theorem hss_level_stripping_divergence_witness :
    (∀ (spec : LMOTSHashSpec) (params : LMSParams) (hspec : spec.n = params.ots.n)
        {k : ℕ} (rootPK : LMSPublicKey) (msg : List Cslib.Crypto.Byte)
        (deleg : HSSSignedPublicKey params) (rest : HSSSignature params k),
      hssVerify spec params hspec rootPK msg (.step deleg rest) = true →
      hssVerify spec params hspec rootPK (encodeLMSPublicKey deleg.pk) (.leaf deleg.sig) = true) ∧
    (∀ (table1 : List LMOTS.ParameterSet) (table2 : List LMS.ParameterSet)
        (rootPKWire sigRest msg : Standards.Bytes) (hM : msg.length < limit),
      HSS.verify table1 table2 ((u32str 2 (by decide)).toList ++ rootPKWire)
        ((u32str 0 (by decide)).toList ++ sigRest) msg hM = false) := by
  refine ⟨?_, ?_⟩
  · intro spec params hspec k rootPK msg deleg rest h
    unfold hssVerify at h ⊢
    exact (Bool.and_eq_true ..).mp h |>.1
  · intro table1 table2 rootPKWire sigRest msg hM
    have eL (h) : Standards.first 4 ((u32str 2 (by decide)).toList ++ rootPKWire) h =
        u32str 2 (by decide) := Standards.Rfc8554.first_eq (by cut)
    have eN (h) : Standards.first 4 ((u32str 0 (by decide)).toList ++ sigRest) h =
        u32str 0 (by decide) := Standards.Rfc8554.first_eq (by cut)
    unfold HSS.verify
    simp only [show ¬(((u32str 2 (by decide)).toList ++ rootPKWire).length < 4 ∨
        ((u32str 0 (by decide)).toList ++ sigRest).length < 4) by simp, ↓reduceDIte,
      eL, eN, strTou32_u32str]
    have hcond : (0 : Fin (2 ^ 32)).val + 1 ≠ (2 : Fin (2 ^ 32)).val ∨
        (0 : Fin (2 ^ 32)) > 7 := by decide
    simp [INVALID]

/-- Constant-zero `LMOTSHashSpec` (`n = 32`) for the `L = 9 > 8` HSS depth witness. -/
def zeroLMOTSSpec : LMOTSHashSpec where
  n := 32
  h _ := List.replicate 32 0
  h_length _ := List.length_replicate

/-- **Formal Divergence Witness (`DIVERGENT_OURS_WRONG`, RFC 8554 Sections 6 and 6.3, missing `1 ≤ L ≤ 8` check)**:
1. `Cslib`'s `hssVerify` accepts a 9-level (`k = 8`, `L = 9 > 8`) signature chain under
   `zeroLMOTSSpec` and `LMSParams.sha256M32H5`.
2. RFC 8554 Sections 6 and 6.3 (`Standards.Rfc8554.HSS.verify`) unconditionally reject every
   signature with `Nspk = 8` (`Nspk > 7`, i.e., `L = 9 > 8`). -/
theorem hss_levels_gt_8_divergence_witness :
    let zeroPK : LMSPublicKey := ⟨List.replicate 16 0, List.replicate 32 0⟩
    let zeroSig : LMSSignature LMSParams.sha256M32H5 :=
      ⟨0, ⟨List.replicate 32 0, fun _ => List.replicate 32 0⟩, fun _ => List.replicate 32 0⟩
    let mkChain : (k : ℕ) → HSSSignature LMSParams.sha256M32H5 k :=
      Nat.rec (motive := HSSSignature LMSParams.sha256M32H5)
        (.leaf zeroSig) (fun _ rest => .step ⟨zeroSig, zeroPK⟩ rest)
    hssVerify zeroLMOTSSpec LMSParams.sha256M32H5 rfl zeroPK [] (mkChain 8) = true ∧
    (∀ (table1 : List LMOTS.ParameterSet) (table2 : List LMS.ParameterSet)
        (pubRest sigRest msg : Standards.Bytes) (hM : msg.length < limit),
      HSS.verify table1 table2 ((u32str 9 (by decide)).toList ++ pubRest)
        ((u32str 8 (by decide)).toList ++ sigRest) msg hM = false) := by
  refine ⟨?_, ?_⟩
  · have hlms : ∀ (msg : List Cslib.Crypto.Byte),
        lmsVerify zeroLMOTSSpec LMSParams.sha256M32H5 rfl
          ⟨List.replicate 16 0, List.replicate 32 0⟩ msg
          ⟨0, ⟨List.replicate 32 0, fun _ => List.replicate 32 0⟩, fun _ => List.replicate 32 0⟩ = true := by
      intro msg
      unfold lmsVerify
      simp only [show (0 : ℕ) < 2 ^ LMSParams.sha256M32H5.h by decide, ↓reduceDIte,
        decide_eq_true_eq]
      refine ⟨by rfl, fun _ => by rfl, fun _ => by rfl, ?_⟩
      rfl
    have hall : ∀ k, hssVerify zeroLMOTSSpec LMSParams.sha256M32H5 rfl
        ⟨List.replicate 16 0, List.replicate 32 0⟩ []
        (Nat.rec (motive := HSSSignature LMSParams.sha256M32H5)
          (.leaf ⟨0, ⟨List.replicate 32 0, fun _ => List.replicate 32 0⟩, fun _ => List.replicate 32 0⟩)
          (fun _ rest => .step ⟨⟨0, ⟨List.replicate 32 0, fun _ => List.replicate 32 0⟩, fun _ => List.replicate 32 0⟩,
            ⟨List.replicate 16 0, List.replicate 32 0⟩⟩ rest) k) = true := by
      intro k
      induction k with
      | zero => exact hlms []
      | succ k ih =>
        change (lmsVerify zeroLMOTSSpec LMSParams.sha256M32H5 rfl _ _ _ && _) = true
        rw [hlms _, ih]; rfl
    exact hall 8
  · intro table1 table2 pubRest sigRest msg hM
    have eL (h) : Standards.first 4 ((u32str 9 (by decide)).toList ++ pubRest) h =
        u32str 9 (by decide) := Standards.Rfc8554.first_eq (by cut)
    have eN (h) : Standards.first 4 ((u32str 8 (by decide)).toList ++ sigRest) h =
        u32str 8 (by decide) := Standards.Rfc8554.first_eq (by cut)
    unfold HSS.verify
    simp only [show ¬(((u32str 9 (by decide)).toList ++ pubRest).length < 4 ∨
        ((u32str 8 (by decide)).toList ++ sigRest).length < 4) by simp, ↓reduceDIte,
      eL, eN, strTou32_u32str]
    simp [INVALID]

end Rfc8554

/-! ## Section 4: Concrete Non-Vacuity Witnesses on Standard RFC Parameter Sets -/

section NonVacuity

/-- Concrete `XMSSHashSpec` wrapping normative `Standards.Rfc8391.SHA2_256`. -/
def sha256CslibXMSSSpec : XMSSHashSpec where
  n := 32
  f key msg :=
    if h : key.length = 32 ∧ msg.length = 32 then
      ofStdVec (Standards.Rfc8391.SHA2_256.F (toStdVec 32 key h.1) (toStdVec 32 msg h.2))
    else List.replicate 32 0
  prf key adrs :=
    if h : key.length = 32 ∧ adrs.length = 32 then
      ofStdVec (Standards.Rfc8391.SHA2_256.PRF (toStdVec 32 key h.1) (toStdVec 32 adrs h.2))
    else List.replicate 32 0
  f_length key msg _ _ := by
    split_ifs
    · exact length_ofStdVec _
    · exact List.length_replicate
  prf_length key adrs _ _ := by
    split_ifs
    · exact length_ofStdVec _
    · exact List.length_replicate
  h key m :=
    if hk : key.length = 32 ∧ m.length = 64 then
      ofStdVec (Standards.Rfc8391.SHA2_256.H (toStdVec 32 key hk.1) (toStdVec 64 m hk.2))
    else List.replicate 32 0
  h_length key m _ _ := by
    split_ifs
    · exact length_ofStdVec _
    · exact List.length_replicate
  hMsg key m :=
    if hk : key.length = 96 ∧ 128 + m.length < 2 ^ 61 then
      ofStdVec (Standards.Rfc8391.SHA2_256.H_msg (toStdVec 96 key hk.1) (toStdBytes m)
        (by simpa [Standards.Rfc8391.SHA2_256, Standards.Rfc8391.Functions.fits] using hk.2))
    else List.replicate 32 0
  hMsg_length key m _ := by
    split_ifs
    · exact length_ofStdVec _
    · exact List.length_replicate

/-- **Non-vacuity for RFC 8391 (`WOTSP_SHA2_256`, `XMSS_SHA2_10_256`, `XMSSMT_SHA2_20_2_256`)**:
proves all parameter-matching and hash-agreement preconditions of Section 2 are simultaneously
satisfied by RFC 8391's concrete SHA2-256 instances. -/
theorem rfc8391_sha256_nonvacuity :
    XMSSHashAgrees sha256CslibXMSSSpec Standards.Rfc8391.SHA2_256 ∧
    WOTSParamsMatch WOTSParams.sha256W16 Standards.Rfc8391.WOTSP_SHA2_256 ∧
    XMSSParams.sha256H10.h = Standards.Rfc8391.XMSS_SHA2_10_256.h ∧
    XMSSParams.sha256H10.h =
      Standards.Rfc8391.XMSSMT_SHA2_20_2_256.h / Standards.Rfc8391.XMSSMT_SHA2_20_2_256.d ∧
    1 + 1 = Standards.Rfc8391.XMSSMT_SHA2_20_2_256.d := by
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  have hMsg_congr : ∀ {k₁ k₂ : Standards.Rfc8391.𝔹 96} {m₁ m₂ : Standards.Bytes}
      (hk : k₁ = k₂) (hm : m₁ = m₂)
      (h₁ : Standards.Rfc8391.SHA2_256.fits m₁.length)
      (h₂ : Standards.Rfc8391.SHA2_256.fits m₂.length),
      Standards.Rfc8391.SHA2_256.H_msg k₁ m₁ h₁ = Standards.Rfc8391.SHA2_256.H_msg k₂ m₂ h₂ := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  exact {
    toWOTS := {
      n_eq := rfl
      f_eq := fun key msg => by
        have hcond : (ofStdVec key).length = 32 ∧ (ofStdVec msg).length = 32 :=
          ⟨length_ofStdVec key, length_ofStdVec msg⟩
        change toStdBytes (if h : (ofStdVec key).length = 32 ∧ (ofStdVec msg).length = 32 then
            ofStdVec (Standards.Rfc8391.SHA2_256.F (toStdVec 32 (ofStdVec key) h.1)
              (toStdVec 32 (ofStdVec msg) h.2))
          else List.replicate 32 0) = (Standards.Rfc8391.SHA2_256.F key msg).toList
        rw [dite_eq_left_of_eq_true (eq_true hcond), toStdBytes_ofStdVec]
        exact congrArg Vector.toList (congrArg₂ Standards.Rfc8391.SHA2_256.F
          (toStdVec_ofStdVec key) (toStdVec_ofStdVec msg))
      prf_eq := fun key adrs => by
        have hcond : (ofStdVec key).length = 32 ∧ (ofStdVec adrs).length = 32 :=
          ⟨length_ofStdVec key, length_ofStdVec adrs⟩
        change toStdBytes (if h : (ofStdVec key).length = 32 ∧ (ofStdVec adrs).length = 32 then
            ofStdVec (Standards.Rfc8391.SHA2_256.PRF (toStdVec 32 (ofStdVec key) h.1)
              (toStdVec 32 (ofStdVec adrs) h.2))
          else List.replicate 32 0) = (Standards.Rfc8391.SHA2_256.PRF key adrs).toList
        rw [dite_eq_left_of_eq_true (eq_true hcond), toStdBytes_ofStdVec]
        exact congrArg Vector.toList (congrArg₂ Standards.Rfc8391.SHA2_256.PRF
          (toStdVec_ofStdVec key) (toStdVec_ofStdVec adrs))
    }
    h_eq := fun key m => by
      have hcond : (ofStdVec key).length = 32 ∧ (ofStdVec m).length = 64 :=
        ⟨length_ofStdVec key, length_ofStdVec m⟩
      change toStdBytes (if h : (ofStdVec key).length = 32 ∧ (ofStdVec m).length = 64 then
          ofStdVec (Standards.Rfc8391.SHA2_256.H (toStdVec 32 (ofStdVec key) h.1)
            (toStdVec 64 (ofStdVec m) h.2))
        else List.replicate 32 0) = (Standards.Rfc8391.SHA2_256.H key m).toList
      rw [dite_eq_left_of_eq_true (eq_true hcond), toStdBytes_ofStdVec]
      exact congrArg Vector.toList (congrArg₂ Standards.Rfc8391.SHA2_256.H
        (toStdVec_ofStdVec key) (toStdVec_ofStdVec m))
    hMsg_eq := fun key m hm => by
      have hfit : 128 + (ofStdBytes m).length < 2 ^ 61 := by
        simpa [Standards.Rfc8391.SHA2_256, Standards.Rfc8391.Functions.fits] using hm
      have hcond : (ofStdVec key).length = 96 ∧ 128 + (ofStdBytes m).length < 2 ^ 61 :=
        ⟨length_ofStdVec key, hfit⟩
      change toStdBytes (if hk : (ofStdVec key).length = 96 ∧ 128 + (ofStdBytes m).length < 2 ^ 61 then
          ofStdVec (Standards.Rfc8391.SHA2_256.H_msg (toStdVec 96 (ofStdVec key) hk.1)
            (toStdBytes (ofStdBytes m))
            (by simpa [Standards.Rfc8391.SHA2_256, Standards.Rfc8391.Functions.fits] using hk.2))
        else List.replicate 32 0) = (Standards.Rfc8391.SHA2_256.H_msg key m hm).toList
      rw [dite_eq_left_of_eq_true (eq_true hcond), toStdBytes_ofStdVec]
      exact congrArg Vector.toList
        (hMsg_congr (toStdVec_ofStdVec key) (toStdBytes_ofStdBytes m) _ hm)
  }

example :
    XMSSHashAgrees sha256CslibXMSSSpec Standards.Rfc8391.SHA2_256 ∧
    WOTSParamsMatch WOTSParams.sha256W16 Standards.Rfc8391.WOTSP_SHA2_256 ∧
    XMSSParams.sha256H10.h = Standards.Rfc8391.XMSS_SHA2_10_256.h ∧
    XMSSParams.sha256H10.h =
      Standards.Rfc8391.XMSSMT_SHA2_20_2_256.h / Standards.Rfc8391.XMSSMT_SHA2_20_2_256.d ∧
    1 + 1 = Standards.Rfc8391.XMSSMT_SHA2_20_2_256.d :=
  rfc8391_sha256_nonvacuity

/-- Concrete `LMOTSHashSpec` wrapping normative `Standards.Fips180.SHA256.bytes`. -/
def sha256CslibLMOTSSpec : LMOTSHashSpec where
  n := 32
  h m :=
    if hm : m.length < 2 ^ 61 then
      ofStdVec (Standards.Fips180.SHA256.bytes (toStdBytes m) (by simpa using hm))
    else List.replicate 32 0
  h_length m := by split_ifs <;> simp

/-- **Non-vacuity for RFC 8554 (`LMOTS_SHA256_N32_W4/W8`, `LMS_SHA256_M32_H5/H10`, `Table1`, `Table2`)**:
proves all hash-agreement, parameter-matching, and table-lookup preconditions of Section 3 are
simultaneously satisfied by RFC 8554's concrete SHA-256 instances. -/
theorem rfc8554_sha256_nonvacuity :
    LMSHashAgrees sha256CslibLMOTSSpec
      Standards.Rfc8554.LMS.LMS_SHA256_M32_H5 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    LMOTSParamsMatch LMOTSParams.sha256N32W4 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    LMOTSParamsMatch LMOTSParams.sha256N32W8 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W8 ∧
    LMSParams.sha256M32H5.h = Standards.Rfc8554.LMS.LMS_SHA256_M32_H5.h ∧
    LMSParams.sha256M32H10.h = Standards.Rfc8554.LMS.LMS_SHA256_M32_H10.h ∧
    Standards.Rfc8554.LMOTS.Table1.find? (·.type = Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4.type) =
      some Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    Standards.Rfc8554.LMS.Table2.find? (·.type = Standards.Rfc8554.LMS.LMS_SHA256_M32_H5.type) =
      some Standards.Rfc8554.LMS.LMS_SHA256_M32_H5 := by
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact {
    toLMOTS := {
      n_eq := rfl
      h_eq := fun M hM => by
        have hlt : (ofStdBytes M).length < 2 ^ 61 := by
          simp only [length_ofStdBytes]
          simp only [Standards.Rfc8554.limit] at hM
          change M.length < 22 + 32 + (2 ^ 61 - 54) at hM
          omega
        simp only [sha256CslibLMOTSSpec, hlt, ↓reduceDIte, toStdBytes_ofStdVec, toStdBytes_ofStdBytes]
        rfl
    }
    m_eq := rfl
    lms_h_eq := fun M hM => by
      have hlt : (ofStdBytes M).length < 2 ^ 61 := by
        simp only [length_ofStdBytes]
        simp only [Standards.Rfc8554.limit] at hM
        omega
      simp only [sha256CslibLMOTSSpec, hlt, ↓reduceDIte, toStdBytes_ofStdVec, toStdBytes_ofStdBytes]
      rfl
  }

example :
    LMSHashAgrees sha256CslibLMOTSSpec
      Standards.Rfc8554.LMS.LMS_SHA256_M32_H5 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    LMOTSParamsMatch LMOTSParams.sha256N32W4 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    LMOTSParamsMatch LMOTSParams.sha256N32W8 Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W8 ∧
    LMSParams.sha256M32H5.h = Standards.Rfc8554.LMS.LMS_SHA256_M32_H5.h ∧
    LMSParams.sha256M32H10.h = Standards.Rfc8554.LMS.LMS_SHA256_M32_H10.h ∧
    Standards.Rfc8554.LMOTS.Table1.find? (·.type = Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4.type) =
      some Standards.Rfc8554.LMOTS.LMOTS_SHA256_N32_W4 ∧
    Standards.Rfc8554.LMS.Table2.find? (·.type = Standards.Rfc8554.LMS.LMS_SHA256_M32_H5.type) =
      some Standards.Rfc8554.LMS.LMS_SHA256_M32_H5 :=
  rfc8554_sha256_nonvacuity

end NonVacuity

end SpecEquiv.Rfc8391XmssRfc8554Lms
