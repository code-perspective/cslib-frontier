import CslibFrontier.Crypto.Protocols.SSH.Wire
import CslibFrontier.Crypto.Protocols.SSH.HybridKEX
import SpecEquiv.Basic
import Standards.Sp800135

/-!
# Specification Equivalence: NIST SP 800-135 Rev. 1 Section 5.2 (SSH KDF / RFC 4253 Section 7.2)

Formal equivalence proofs comparing `CslibFrontier/Crypto/Protocols/SSH/Wire.lean` and
`CslibFrontier/Crypto/Protocols/SSH/HybridKEX.lean` against `Standards.Sp800135`
(`Standards.Sp800135.SSH.KEY` and `Standards.Sp800135.SSH.Rfc4253.*`).

## Scope

1. **RFC 4251 Section 5 `uint32` and `string` wire framing:**
   `encodeUint32`, `encodeUint32BE`, `encodeSSHString`, `encodeSSHStringBytes`, and
   `decodeSSHString` against `Standards.bytesBE` and `Standards.Sp800135.SSH.Rfc4253.string`.
2. **RFC 4253 Section 7.2 key-derivation labels `'A'` through `'F'`:**
   `KeyLabel.toByte` against `Standards.Sp800135.SSH.Rfc4253.{IV_client_to_server,
   IV_server_to_client, encryption_client_to_server, encryption_server_to_client,
   integrity_client_to_server, integrity_server_to_client}`.
3. **RFC 4253 Section 7.2 / SP 800-135 Section 5.2 key derivation:**
   `deriveKeyInitialInput`, `deriveKeyInitial`, `deriveKeyExpand`, and `deriveKey64` against
   `Standards.Sp800135.SSH.Rfc4253.extend` and `Standards.Sp800135.SSH.KEY`, both generically
   (parameterized by `HashAgrees`) and specialized to RFC 10042 `mlkem768x25519-sha256` and
   RFC 9941 `sntrup761x25519-sha512`.
4. **RFC 10042 / RFC 9941 `string(K)` vs classic RFC 4253 `mpint(K)`:**
   Exact bridge to `Standards.Sp800135.SSH.Rfc4253.key` when `sharedK` carries canonical
   `mpint.data K_int`, plus concrete separation witnesses showing `string(K) ≠ mpint(K)` for
   high-bit-set (`0x80...`), leading-zero (`0x00...0x01`), and all-zero 32-byte shared secrets.
5. **Boundary and non-vacuity witnesses:**
   Short-hash boundary (`HASH.L = 20 < 32`) for `deriveKey64`, overlong-string domain boundary
   (`2 ^ 32 ≤ bs.length`), and concrete non-vacuity witnesses discharging all theorem hypotheses.

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

namespace SpecEquiv.Sp800135SshKdf

open Cslib.Crypto
open Cslib.Crypto.Protocols.SSH
open Standards
open Standards.Sp800135
open Standards.Sp800135.SSH

/-! ## 1. RFC 4251 Section 5 `uint32` and `string` equivalence -/

/-- `encodeUint32BE` matches `Standards.bytesBE (n := 4)` under the canonical byte isomorphism. -/
theorem cslibBytesToStd_encodeUint32BE (n : ℕ) :
    cslibBytesToStd (encodeUint32BE n).toList =
      (Standards.bytesBE (n := 4) (BitVec.ofNat 32 n)).toList := by
  rw [← toList_fixedBytesToStdVec]
  simpa [encodeUint32BE] using congrArg Vector.toList (fixedBytesToStdVec_natToFixedBytesBE 4 n)

/-- On the RFC 4251 `uint32` range `n < 2 ^ 32`, `encodeUint32` matches `Standards.bytesBE`. -/
theorem encodeUint32_equiv_bytesBE {n : ℕ} (hn : n < 2 ^ 32) :
    Option.map cslibBytesToStd (encodeUint32 n) =
      some (Standards.bytesBE (n := 4) (BitVec.ofNatLT n hn)).toList := by
  have hn' : n < 256 ^ 4 := by
    have hpow : (256 : ℕ) ^ 4 = 2 ^ 32 := by decide
    omega
  rw [encodeUint32, i2osp_eq_some_bytesBE hn']
  simp only [Option.map_some, cslibBytesToStd_stdBytesToCslib, BitVec.ofNatLT_eq_ofNat]

/-- `encodeUint32 n` fails (`none`) iff `2 ^ 32 ≤ n`. -/
theorem encodeUint32_eq_none_iff (n : ℕ) : encodeUint32 n = none ↔ 2 ^ 32 ≤ n := by
  have h := encodeUint32_isSome_iff n
  cases hEnc : encodeUint32 n with
  | none =>
    simp only [hEnc, Option.isSome_none, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => Nat.le_of_not_lt h, fun _ => rfl⟩
  | some bs =>
    simp only [hEnc, Option.isSome_some, true_iff] at h
    exact ⟨by simp, fun hge => False.elim (Nat.not_lt_of_ge hge h)⟩

/-- On byte strings shorter than `2 ^ 32`, total `encodeSSHStringBytes` agrees identically with
`Standards.Sp800135.SSH.Rfc4253.string`. -/
theorem encodeSSHStringBytes_equiv_rfc4253_string (bs : List Cslib.Crypto.Byte)
    (hlt : bs.length < 2 ^ 32) :
    cslibBytesToStd (encodeSSHStringBytes bs) =
      Rfc4253.string (cslibBytesToStd bs) (by simpa using hlt) := by
  rw [encodeSSHStringBytes, cslibBytesToStd_append, cslibBytesToStd_encodeUint32BE]
  simp only [Rfc4253.string, length_cslibBytesToStd, BitVec.ofNatLT_eq_ofNat]

/-- On byte strings shorter than `2 ^ 32`, checked `encodeSSHString` returns `some` of the exact
`Standards.Sp800135.SSH.Rfc4253.string` encoding. -/
theorem encodeSSHString_equiv_rfc4253_string (bs : List Cslib.Crypto.Byte)
    (hlt : bs.length < 2 ^ 32) :
    Option.map cslibBytesToStd (encodeSSHString bs) =
      some (Rfc4253.string (cslibBytesToStd bs) (by simpa using hlt)) := by
  rw [encodeSSHString_eq_some_bytes hlt, Option.map_some,
    encodeSSHStringBytes_equiv_rfc4253_string bs hlt]

/-- `encodeSSHString` expressed directly in `Cslib.Crypto.Byte` coordinates via `stdBytesToCslib`. -/
theorem encodeSSHString_eq_some_stdBytesToCslib_string (bs : List Cslib.Crypto.Byte)
    (hlt : bs.length < 2 ^ 32) :
    encodeSSHString bs =
      some (stdBytesToCslib (Rfc4253.string (cslibBytesToStd bs) (by simpa using hlt))) := by
  rw [encodeSSHString_eq_some_bytes hlt, ← encodeSSHStringBytes_equiv_rfc4253_string bs hlt,
    stdBytesToCslib_cslibBytesToStd]

/-- `encodeSSHString` returns `none` iff `2 ^ 32 ≤ bs.length`, matching the exact domain proof
obligation of `Standards.Sp800135.SSH.Rfc4253.string`. -/
theorem encodeSSHString_eq_none_iff (bs : List Cslib.Crypto.Byte) :
    encodeSSHString bs = none ↔ 2 ^ 32 ≤ bs.length := by
  simp only [encodeSSHString, Option.map_eq_none_iff, encodeUint32_eq_none_iff]

/-- `decodeSSHString` inverts `Standards.Sp800135.SSH.Rfc4253.string` followed by any trailing
bytes. -/
theorem decodeSSHString_rfc4253_string_append (x : Standards.Bytes) (hx : x.length < 2 ^ 32)
    (rest : List Cslib.Crypto.Byte) :
    decodeSSHString (stdBytesToCslib (Rfc4253.string x hx) ++ rest) =
      some (stdBytesToCslib x, rest) := by
  have hlen : (stdBytesToCslib x).length < 2 ^ 32 := by simpa using hx
  have hEnc : encodeSSHString (stdBytesToCslib x) = some (stdBytesToCslib (Rfc4253.string x hx)) := by
    simpa [cslibBytesToStd_stdBytesToCslib] using
      encodeSSHString_eq_some_stdBytesToCslib_string (stdBytesToCslib x) hlen
  exact decodeSSHString_encodeSSHString_append hEnc rest

/-! ## 2. RFC 4253 Section 7.2 key-derivation label equivalence -/

/-- Canonical mapping from `Cslib.Crypto.Protocols.SSH.KeyLabel` to the six RFC 4253 Section 7.2
constants in `Standards.Sp800135.SSH.Rfc4253`. -/
def keyLabelToRfc4253 : KeyLabel → Standards.Byte
  | .ivC2S => Rfc4253.IV_client_to_server
  | .ivS2C => Rfc4253.IV_server_to_client
  | .encC2S => Rfc4253.encryption_client_to_server
  | .encS2C => Rfc4253.encryption_server_to_client
  | .macC2S => Rfc4253.integrity_client_to_server
  | .macS2C => Rfc4253.integrity_server_to_client

/-- Every `KeyLabel.toByte` matches its corresponding `Standards.Sp800135.SSH.Rfc4253` constant. -/
@[simp] theorem keyLabel_toByte_equiv (lbl : KeyLabel) :
    cslibByteToStd lbl.toByte = keyLabelToRfc4253 lbl := by
  cases lbl <;> decide

/-- Explicit per-label equivalences for `'A'` through `'F'`. -/
theorem keyLabel_all_six_equiv :
    cslibByteToStd KeyLabel.ivC2S.toByte = Rfc4253.IV_client_to_server ∧
    cslibByteToStd KeyLabel.ivS2C.toByte = Rfc4253.IV_server_to_client ∧
    cslibByteToStd KeyLabel.encC2S.toByte = Rfc4253.encryption_client_to_server ∧
    cslibByteToStd KeyLabel.encS2C.toByte = Rfc4253.encryption_server_to_client ∧
    cslibByteToStd KeyLabel.macC2S.toByte = Rfc4253.integrity_client_to_server ∧
    cslibByteToStd KeyLabel.macS2C.toByte = Rfc4253.integrity_server_to_client := by
  decide

/-- The image of `KeyLabel.toByte` under `cslibByteToStd` is precisely the six RFC 4253 Section 7.2
label bytes `'A'` through `'F'`. -/
theorem keyLabel_toByte_surj_rfc4253 (b : Standards.Byte) :
    b ∈ [Rfc4253.IV_client_to_server, Rfc4253.IV_server_to_client,
      Rfc4253.encryption_client_to_server, Rfc4253.encryption_server_to_client,
      Rfc4253.integrity_client_to_server, Rfc4253.integrity_server_to_client] ↔
      ∃ lbl : KeyLabel, cslibByteToStd lbl.toByte = b := by
  constructor
  · intro hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.ivC2S, by decide⟩
    · exact ⟨.ivS2C, by decide⟩
    · exact ⟨.encC2S, by decide⟩
    · exact ⟨.encS2C, by decide⟩
    · exact ⟨.macC2S, by decide⟩
    · exact ⟨.macS2C, by decide⟩
  · rintro ⟨lbl, rfl⟩
    cases lbl <;> simp [keyLabel_toByte_equiv, keyLabelToRfc4253]

/-! ## 3. Compositional hash agreement and `SSH.KEY` / `Rfc4253.extend` bridge -/

/-- Compositional hash agreement between a `CslibFrontier` byte-list hash function and a
`Standards.Hash` over all whole-byte messages within `HASH.max`. -/
def HashAgrees (hCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (HASH : Standards.Hash) : Prop :=
  ∀ (msg : List Cslib.Crypto.Byte) (h : msg.length < HASH.max),
    cslibBytesToStd (hCslib msg) = (HASH (cslibBytesToStd msg) (by simpa using h)).toList

/-- Any `HashAgrees` function produces digests of exact length `HASH.L` on valid inputs. -/
theorem HashAgrees.length_eq {hCslib : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte}
    {HASH : Standards.Hash} (hHash : HashAgrees hCslib HASH)
    {msg : List Cslib.Crypto.Byte} (h : msg.length < HASH.max) :
    (hCslib msg).length = HASH.L := by
  have hlen := congrArg List.length (hHash msg h)
  simpa using hlen

private theorem toList_termsTo {α : Type} {n : Nat}
    (f : (i : Fin n) → Vector α i → α) {j k : Nat} (hk : k ≤ n) (h : j ≤ k) :
    (termsTo f j (by omega)).toList = (termsTo f k hk).toList.take j := by
  induction h with
  | refl => rw [List.take_of_length_le (by simp)]
  | step h ih =>
    rw [termsTo, Vector.toList_push, List.take_append_of_le_length (by simpa using h), ih]

private theorem getElem_terms {α : Type} {n : Nat}
    (f : (i : Fin n) → Vector α i → α) (i : Nat) (h : i < n) :
    (terms f)[i] = f ⟨i, h⟩ (first i (terms f)) := by
  have e : termsTo f i (by omega) = first i (terms f) :=
    Vector.toList_inj.1 (toList_termsTo f _ (by omega))
  have h1 := congrArg (·[i]?) (toList_termsTo f (Nat.le_refl n) (show i + 1 ≤ n from h))
  simpa [termsTo, e, h, terms] using h1.symm

private theorem toList_leftmost {α : Type} (L r : Nat) [NeZero r]
    (K : Vector (Vector α r) (ceilDiv L r)) :
    (leftmost L K).toList = (K.toList.flatMap (·.toList)).take L := by
  simp [leftmost, Vector.flatten, List.flatMap]
  rfl

/-- Direct self-contained proof that NIST SP 800-135 Section 5.2 `SSH.KEY` on whole-byte lengths
`L = 8 * n` equals the MSB-first bit serialization of RFC 4253 Section 7.2 `Rfc4253.extend`
(valid for any pre-encoded shared secret `K : Standards.Bytes`, including both RFC 4253 `mpint(K)`
and RFC 10042 / RFC 9941 `string(K)`). -/
theorem ssh_key_eq_extend (HASH : Standards.Hash) (K H : Standards.Bytes) (X : Standards.Byte)
    (session_id : Standards.Bytes) (n : Nat)
    (h : K.length + H.length + 1 + session_id.length < HASH.max ∧
      8 * (K.length + H.length) + 8 * n ≤ 8 * HASH.max)
    (h1 : (K ++ H ++ [X] ++ session_id).length < HASH.max)
    (h2 : K.length + H.length + n ≤ HASH.max) :
    (SSH.KEY HASH K H X session_id (8 * n) h).toList =
      bitsOfBytesMsb
        (Rfc4253.extend HASH K H (HASH (K ++ H ++ [X] ++ session_id) h1).toList n h2).toList := by
  have hSizes := HASH.sizes
  rw [SSH.KEY]
  dsimp only
  rw [toList_leftmost]
  generalize hKs : terms _ = Ks
  have lt (i : Nat) : i < ceilDiv (8 * n) (8 * HASH.L) ↔ i * HASH.L < n :=
    ⟨fun hi => by
      have := Nat.mul_left_comm .. ▸ mul_lt_of_lt_ceilDiv hi
      omega,
     fun hi => Nat.lt_of_not_le fun hle => by
      have := Nat.mul_left_comm .. ▸ Nat.le_trans (le_ceilDiv_mul ..)
        (Nat.mul_le_mul_right (8 * HASH.L) hle)
      omega⟩
  let upTo (j : Nat) : Standards.Bytes := (Ks.toList.take j).flatMap (·.toList)
  have flat (j : Nat) (hj : j ≤ Ks.toList.length) :
      (first j Ks.toList hj).flatten.toList = upTo j := by
    simp [upTo, first, Vector.flatten, List.flatMap]
    rfl
  have hLenUpTo (j : Nat) (hj : j ≤ ceilDiv (8 * n) (8 * HASH.L)) :
      (upTo j).length = j * HASH.L := by
    rw [← flat j (by simpa), Vector.length_toList]
  have hNext (j : Nat) (hj : j < ceilDiv (8 * n) (8 * HASH.L)) :
      upTo (j + 1) = upTo j ++ (Ks[j]'hj).toList := by
    simp [upTo, List.take_succ_eq_append_getElem (l := Ks.toList) (by simpa)]
  have main (j : Nat) (h0 : 0 < j) (hj : j ≤ ceilDiv (8 * n) (8 * HASH.L)) :
      (Rfc4253.extend HASH K H (upTo j) n h2).toList =
        (upTo (ceilDiv (8 * n) (8 * HASH.L))).take n := by
    induction hd : ceilDiv (8 * n) (8 * HASH.L) - j generalizing j with
    | zero =>
      obtain rfl : j = ceilDiv (8 * n) (8 * HASH.L) := by omega
      rw [Rfc4253.extend, dif_no (by rw [hLenUpTo _ hj]; exact fun hlt => Nat.lt_irrefl _ ((lt _).2 hlt)),
        toList_first]
    | succ d ih =>
      rw [Rfc4253.extend, dif_yes (by rw [hLenUpTo _ hj]; exact (lt _).1 (by omega)),
        ← ih (j + 1) (by omega) (by omega) (by omega), hNext j (by omega)]
      subst hKs
      rw [getElem_terms]
      simp only [flat, if_no (Nat.ne_of_gt h0)]
  have hBits (l : List (Vector Standards.Byte HASH.L)) :
      (l.map fun Ki => first (8 * HASH.L) (bitsOfBytesMsb Ki.toList)).flatMap (·.toList) =
        bitsOfBytesMsb (l.flatMap (·.toList)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.flatMap_cons, ih, toList_first]
      rw [List.take_of_length_le (by simp)]
      exact List.flatMap_append.symm
  rw [Vector.toList_map, hBits, ← bitsOfBytesMsb_take]
  cases n with
  | zero =>
    exact congrArg _ (List.eq_nil_of_length_eq_zero Vector.length_toList).symm
  | succ n =>
    have hpos : 0 < ceilDiv (8 * (n + 1)) (8 * HASH.L) := (lt 0).2 (by omega)
    have hOne : upTo 1 = (HASH (K ++ H ++ [X] ++ session_id) h1).toList := by
      rw [hNext 0 hpos]
      subst hKs
      rw [getElem_terms]
      rfl
    simp only [← hOne, main 1 (by omega) hpos]
    simp only [upTo]
    rw [List.take_of_length_le (l := Ks.toList) (by simp)]

/-! ## 4. Equivalence of `deriveKeyInitial`, `deriveKeyExpand`, and `deriveKey64` -/

/-- `deriveKeyInitialInput` produces the exact initial RFC 4253 Section 7.2 / SP 800-135
Section 5.2 hash input `string(K) ‖ H ‖ X ‖ session_id` (using `string(K)` per RFC 10042 and
RFC 9941). -/
theorem deriveKeyInitialInput_equiv (sharedK exchangeH sessionId : List Cslib.Crypto.Byte)
    (lbl : KeyLabel) (hK : sharedK.length < 2 ^ 32) :
    Option.map cslibBytesToStd (deriveKeyInitialInput sharedK exchangeH sessionId lbl) =
      some (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
        cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId) := by
  simp only [deriveKeyInitialInput, encodeSSHString_eq_some_bytes hK, Option.map_some,
    cslibBytesToStd_append, cslibBytesToStd_cons, cslibBytesToStd_nil,
    encodeSSHStringBytes_equiv_rfc4253_string sharedK hK, keyLabel_toByte_equiv]

/-- `deriveKeyInitial` computes the exact initial block `K1 = HASH(string(K) ‖ H ‖ X ‖ session_id)`
for any `HybridKexMethod` whose hash agrees with `HASH`. -/
theorem deriveKeyInitial_equiv_hash (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < HASH.max) :
    Option.map cslibBytesToStd (deriveKeyInitial m sharedK exchangeH sessionId lbl) =
      some (HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
          cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
        (by simp [Rfc4253.string]; omega)).toList := by
  have hMsgLen : (encodeSSHStringBytes sharedK ++ exchangeH ++ [lbl.toByte] ++ sessionId).length <
      HASH.max := by
    simp only [List.length_append, length_encodeSSHStringBytes, List.length_singleton]
    omega
  simp only [deriveKeyInitial, deriveKeyInitialInput, encodeSSHString_eq_some_bytes hK,
    Option.map_some]
  rw [hHash _ hMsgLen]
  simp only [cslibBytesToStd_append, cslibBytesToStd_cons, cslibBytesToStd_nil,
    encodeSSHStringBytes_equiv_rfc4253_string sharedK hK, keyLabel_toByte_equiv]

/-- `deriveKeyInitial` agrees byte-for-byte with 1-block `Standards.Sp800135.SSH.Rfc4253.extend`
(requesting `n = HASH.L` bytes) using `string(K)`. -/
theorem deriveKeyInitial_equiv_extend (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < HASH.max)
    (hExt : 4 + sharedK.length + exchangeH.length + HASH.L ≤ HASH.max) :
    Option.map cslibBytesToStd (deriveKeyInitial m sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (HASH
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        HASH.L
        (by simp [Rfc4253.string]; omega)).toList := by
  rw [deriveKeyInitial_equiv_hash m HASH hHash sharedK exchangeH sessionId lbl hK hIn]
  congr 1
  rw [Rfc4253.extend, dif_no (by simp), toList_first, List.take_of_length_le (by simp)]

/-- `deriveKeyInitial` agrees bit-for-bit (MSB-first via `bytesToBitsBE`) with NIST SP 800-135
Section 5.2 `Standards.Sp800135.SSH.KEY` at `L = 8 * HASH.L` bits using `string(K)`. -/
theorem deriveKeyInitial_equiv_sp800135_key (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < HASH.max)
    (hExt : 4 + sharedK.length + exchangeH.length + HASH.L ≤ HASH.max) :
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKeyInitial m sharedK exchangeH sessionId lbl) =
      some (SSH.KEY HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        (8 * HASH.L)
        (by simp [Rfc4253.string]; omega)).toList := by
  have hBits : Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKeyInitial m sharedK exchangeH sessionId lbl) =
      Option.map bitsOfBytesMsb
        (Option.map cslibBytesToStd (deriveKeyInitial m sharedK exchangeH sessionId lbl)) := by
    rw [Option.map_map]
    congr 1
    funext bs
    exact bytesToBitsBE_eq_bitsOfBytesMsb bs
  rw [hBits, deriveKeyInitial_equiv_extend m HASH hHash sharedK exchangeH sessionId lbl hK hIn hExt,
    Option.map_some, ssh_key_eq_extend]

/-- `deriveKeyExpand` computes the exact RFC 4253 Section 7.2 expansion block
`K_{i+1} = HASH(string(K) ‖ H ‖ prevBlocks)` for any `HybridKexMethod` agreeing with `HASH`. -/
theorem deriveKeyExpand_equiv_hash (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (sharedK exchangeH prevBlocks : List Cslib.Crypto.Byte)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + prevBlocks.length < HASH.max) :
    Option.map cslibBytesToStd (deriveKeyExpand m sharedK exchangeH prevBlocks) =
      some (HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
          cslibBytesToStd exchangeH ++ cslibBytesToStd prevBlocks)
        (by simp [Rfc4253.string]; omega)).toList := by
  have hMsgLen : (encodeSSHStringBytes sharedK ++ exchangeH ++ prevBlocks).length < HASH.max := by
    simp only [List.length_append, length_encodeSSHStringBytes]
    omega
  simp only [deriveKeyExpand, encodeSSHString_eq_some_bytes hK, Option.map_some]
  rw [hHash _ hMsgLen]
  simp only [cslibBytesToStd_append,
    encodeSSHStringBytes_equiv_rfc4253_string sharedK hK]

/-- One call to `deriveKeyExpand` matches one recursive unfolding step of
`Standards.Sp800135.SSH.Rfc4253.extend` whenever `prevBlocks.length < n`. -/
theorem deriveKeyExpand_equiv_extend_step (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (sharedK exchangeH prevBlocks : List Cslib.Crypto.Byte) (n : Nat)
    (hK : sharedK.length < 2 ^ 32)
    (hLt : prevBlocks.length < n)
    (hExt : 4 + sharedK.length + exchangeH.length + n ≤ HASH.max) :
    (deriveKeyExpand m sharedK exchangeH prevBlocks).map (fun next =>
      Rfc4253.extend HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (cslibBytesToStd (prevBlocks ++ next))
        n (by simp [Rfc4253.string]; omega)) =
      some (Rfc4253.extend HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (cslibBytesToStd prevBlocks)
        n (by simp [Rfc4253.string]; omega)) := by
  have hIn : 4 + sharedK.length + exchangeH.length + prevBlocks.length < HASH.max := by omega
  have hExp := deriveKeyExpand_equiv_hash m HASH hHash sharedK exchangeH prevBlocks hK hIn
  cases hD : deriveKeyExpand m sharedK exchangeH prevBlocks with
  | none =>
    simp [hD] at hExp
  | some next =>
    simp only [hD, Option.map_some, Option.some.injEq] at hExp ⊢
    conv_rhs => rw [Rfc4253.extend, dif_yes (by simp; omega)]
    rw [cslibBytesToStd_append, hExp]

/-- Generic byte-level equivalence of `deriveKey64` against `Standards.Sp800135.SSH.Rfc4253.extend`
at `n = 64` for every `HybridKexMethod` with `m.hashLen = HASH.L`, `32 ≤ HASH.L` (covering SHA-256,
SHA-384, and SHA-512), and `HashAgrees m.hashBytes HASH`. -/
theorem deriveKey64_equiv_extend (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (hLen : m.hashLen = HASH.L) (hMin : 32 ≤ HASH.L)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < HASH.max)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ HASH.max) :
    Option.map cslibBytesToStd (deriveKey64 m sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (HASH
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        64
        (by simp [Rfc4253.string]; omega)).toList := by
  have hInit := deriveKeyInitial_equiv_hash m HASH hHash sharedK exchangeH sessionId lbl hK hIn
  cases hK1 : deriveKeyInitial m sharedK exchangeH sessionId lbl with
  | none =>
    simp [hK1] at hInit
  | some k1 =>
    simp only [hK1, Option.map_some, Option.some.injEq] at hInit
    simp only [deriveKey64, hK1, Option.bind_some, hLen]
    by_cases h64 : 64 ≤ HASH.L
    · simp only [h64, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [cslibBytesToStd_take, hInit]
      rw [Rfc4253.extend, dif_no (by simp; omega), toList_first]
    · simp only [h64, ↓reduceIte]
      have hK1Len : k1.length = HASH.L := by
        have := congrArg List.length hInit
        simpa using this
      have hIn2 : 4 + sharedK.length + exchangeH.length + k1.length < HASH.max := by omega
      have hExp := deriveKeyExpand_equiv_hash m HASH hHash sharedK exchangeH k1 hK hIn2
      cases hK2 : deriveKeyExpand m sharedK exchangeH k1 with
      | none =>
        simp [hK2] at hExp
      | some k2 =>
        simp only [hK2, Option.map_some, Option.some.injEq] at hExp ⊢
        rw [cslibBytesToStd_take, cslibBytesToStd_append, hExp]
        conv_rhs =>
          rw [Rfc4253.extend, dif_yes (by simp; omega)]
          rw [Rfc4253.extend, dif_no (by simp; omega)]
          rw [toList_first]
        simp only [hInit]

/-- Generic bit-level equivalence of `deriveKey64` against NIST SP 800-135 Section 5.2
`Standards.Sp800135.SSH.KEY` at `L = 512` bits (`64` bytes) using `string(K)`. -/
theorem deriveKey64_equiv_sp800135_key (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (hLen : m.hashLen = HASH.L) (hMin : 32 ≤ HASH.L)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < HASH.max)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ HASH.max) :
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKey64 m sharedK exchangeH sessionId lbl) =
      some (SSH.KEY HASH
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        512
        (by simp [Rfc4253.string]; omega)).toList := by
  have hBits : Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKey64 m sharedK exchangeH sessionId lbl) =
      Option.map bitsOfBytesMsb
        (Option.map cslibBytesToStd (deriveKey64 m sharedK exchangeH sessionId lbl)) := by
    rw [Option.map_map]
    congr 1
    funext bs
    exact bytesToBitsBE_eq_bitsOfBytesMsb bs
  rw [hBits, deriveKey64_equiv_extend m HASH hHash hLen hMin sharedK exchangeH sessionId lbl hK hIn hExt,
    Option.map_some]
  exact congrArg some (ssh_key_eq_extend HASH _ _ _ _ 64 _ _ _).symm

/-! ## 5. Concrete RFC 10042 (`mlkem768x25519-sha256`) and RFC 9941 (`sntrup761x25519-sha512`) -/

/-- `Standards.Fips180.SHA256.bytes` is an SP 800-135 Section 5.2 permitted hash function. -/
theorem mlkem768x25519Sha256_permittedHash :
    Standards.Sp800135.PermittedHash Standards.Fips180.SHA256.bytes := by
  simp [Standards.Sp800135.PermittedHash]

/-- `Standards.Fips180.SHA512.bytes` is an SP 800-135 Section 5.2 permitted hash function. -/
theorem sntrup761x25519Sha512_permittedHash :
    Standards.Sp800135.PermittedHash Standards.Fips180.SHA512.bytes := by
  simp [Standards.Sp800135.PermittedHash]

/-- `deriveKeyInitial` for `mlkem768x25519Sha256` agrees byte-for-byte with 1-block
`Standards.Sp800135.SSH.Rfc4253.extend` over `SHA256.bytes`, parameterized by `h_sha256`. -/
theorem deriveKeyInitial_mlkem768x25519Sha256_equiv_extend
    (h_sha256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 61)
    (hExt : 4 + sharedK.length + exchangeH.length + 32 ≤ 2 ^ 61) :
    Option.map cslibBytesToStd
      (deriveKeyInitial mlkem768x25519Sha256 sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend Standards.Fips180.SHA256.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (Standards.Fips180.SHA256.bytes
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        32
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyInitial_equiv_extend mlkem768x25519Sha256 Standards.Fips180.SHA256.bytes
    h_sha256 sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKeyInitial` for `mlkem768x25519Sha256` agrees bit-for-bit with NIST SP 800-135
Section 5.2 `Standards.Sp800135.SSH.KEY` over `SHA256.bytes` at `256` bits, parameterized by
`h_sha256`. -/
theorem deriveKeyInitial_mlkem768x25519Sha256_equiv_sp800135_key
    (h_sha256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 61)
    (hExt : 4 + sharedK.length + exchangeH.length + 32 ≤ 2 ^ 61) :
    Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKeyInitial mlkem768x25519Sha256 sharedK exchangeH sessionId lbl) =
      some (SSH.KEY Standards.Fips180.SHA256.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        256
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyInitial_equiv_sp800135_key mlkem768x25519Sha256 Standards.Fips180.SHA256.bytes
    h_sha256 sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKeyExpand` for `mlkem768x25519Sha256` computes the exact RFC 4253 Section 7.2 SHA-256
expansion block `HASH(string(K) ‖ H ‖ prevBlocks)`, parameterized by `h_sha256`. -/
theorem deriveKeyExpand_mlkem768x25519Sha256_equiv_hash
    (h_sha256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (sharedK exchangeH prevBlocks : List Cslib.Crypto.Byte)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + prevBlocks.length < 2 ^ 61) :
    Option.map cslibBytesToStd
      (deriveKeyExpand mlkem768x25519Sha256 sharedK exchangeH prevBlocks) =
      some (Standards.Fips180.SHA256.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
          cslibBytesToStd exchangeH ++ cslibBytesToStd prevBlocks)
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyExpand_equiv_hash mlkem768x25519Sha256 Standards.Fips180.SHA256.bytes
    h_sha256 sharedK exchangeH prevBlocks hK hIn

/-- `deriveKey64` for `mlkem768x25519Sha256` agrees byte-for-byte with
`Standards.Sp800135.SSH.Rfc4253.extend` over `SHA256.bytes` (2-block expansion `K1 ‖ K2`),
parameterized by `h_sha256`. -/
theorem deriveKey64_mlkem768x25519Sha256_equiv_extend
    (h_sha256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 61)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 61) :
    Option.map cslibBytesToStd
      (deriveKey64 mlkem768x25519Sha256 sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend Standards.Fips180.SHA256.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (Standards.Fips180.SHA256.bytes
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        64
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKey64_equiv_extend mlkem768x25519Sha256 Standards.Fips180.SHA256.bytes
    h_sha256 rfl (by decide) sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKey64` for `mlkem768x25519Sha256` agrees bit-for-bit with NIST SP 800-135 Section 5.2
`Standards.Sp800135.SSH.KEY` over `SHA256.bytes` at `512` bits, parameterized by `h_sha256`. -/
theorem deriveKey64_mlkem768x25519Sha256_equiv_sp800135_key
    (h_sha256 : HashAgrees Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 61)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 61) :
    Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKey64 mlkem768x25519Sha256 sharedK exchangeH sessionId lbl) =
      some (SSH.KEY Standards.Fips180.SHA256.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        512
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKey64_equiv_sp800135_key mlkem768x25519Sha256 Standards.Fips180.SHA256.bytes
    h_sha256 rfl (by decide) sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKeyInitial` for `sntrup761x25519Sha512` agrees byte-for-byte with 1-block
`Standards.Sp800135.SSH.Rfc4253.extend` over `SHA512.bytes`, parameterized by `h_sha512`. -/
theorem deriveKeyInitial_sntrup761x25519Sha512_equiv_extend
    (h_sha512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 125)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 125) :
    Option.map cslibBytesToStd
      (deriveKeyInitial sntrup761x25519Sha512 sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend Standards.Fips180.SHA512.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (Standards.Fips180.SHA512.bytes
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        64
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyInitial_equiv_extend sntrup761x25519Sha512 Standards.Fips180.SHA512.bytes
    h_sha512 sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKeyInitial` for `sntrup761x25519Sha512` agrees bit-for-bit with NIST SP 800-135
Section 5.2 `Standards.Sp800135.SSH.KEY` over `SHA512.bytes` at `512` bits, parameterized by
`h_sha512`. -/
theorem deriveKeyInitial_sntrup761x25519Sha512_equiv_sp800135_key
    (h_sha512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 125)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 125) :
    Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKeyInitial sntrup761x25519Sha512 sharedK exchangeH sessionId lbl) =
      some (SSH.KEY Standards.Fips180.SHA512.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        512
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyInitial_equiv_sp800135_key sntrup761x25519Sha512 Standards.Fips180.SHA512.bytes
    h_sha512 sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKeyExpand` for `sntrup761x25519Sha512` computes the exact RFC 4253 Section 7.2 SHA-512
expansion block `HASH(string(K) ‖ H ‖ prevBlocks)`, parameterized by `h_sha512`. -/
theorem deriveKeyExpand_sntrup761x25519Sha512_equiv_hash
    (h_sha512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (sharedK exchangeH prevBlocks : List Cslib.Crypto.Byte)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + prevBlocks.length < 2 ^ 125) :
    Option.map cslibBytesToStd
      (deriveKeyExpand sntrup761x25519Sha512 sharedK exchangeH prevBlocks) =
      some (Standards.Fips180.SHA512.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
          cslibBytesToStd exchangeH ++ cslibBytesToStd prevBlocks)
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKeyExpand_equiv_hash sntrup761x25519Sha512 Standards.Fips180.SHA512.bytes
    h_sha512 sharedK exchangeH prevBlocks hK hIn

/-- `deriveKey64` for `sntrup761x25519Sha512` agrees byte-for-byte with
`Standards.Sp800135.SSH.Rfc4253.extend` over `SHA512.bytes` (1-block `K1`), parameterized by
`h_sha512`. -/
theorem deriveKey64_sntrup761x25519Sha512_equiv_extend
    (h_sha512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 125)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 125) :
    Option.map cslibBytesToStd
      (deriveKey64 sntrup761x25519Sha512 sharedK exchangeH sessionId lbl) =
      some (Rfc4253.extend Standards.Fips180.SHA512.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (Standards.Fips180.SHA512.bytes
          (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK) ++
            cslibBytesToStd exchangeH ++ [keyLabelToRfc4253 lbl] ++ cslibBytesToStd sessionId)
          (by simp [Rfc4253.string]; omega)).toList
        64
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKey64_equiv_extend sntrup761x25519Sha512 Standards.Fips180.SHA512.bytes
    h_sha512 rfl (by decide) sharedK exchangeH sessionId lbl hK hIn hExt

/-- `deriveKey64` for `sntrup761x25519Sha512` agrees bit-for-bit with NIST SP 800-135 Section 5.2
`Standards.Sp800135.SSH.KEY` over `SHA512.bytes` at `512` bits, parameterized by `h_sha512`. -/
theorem deriveKey64_sntrup761x25519Sha512_equiv_sp800135_key
    (h_sha512 : HashAgrees Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes)
    (sharedK exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : sharedK.length < 2 ^ 32)
    (hIn : 4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 125)
    (hExt : 4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 125) :
    Option.map Cslib.Crypto.bytesToBitsBE
      (deriveKey64 sntrup761x25519Sha512 sharedK exchangeH sessionId lbl) =
      some (SSH.KEY Standards.Fips180.SHA512.bytes
        (Rfc4253.string (cslibBytesToStd sharedK) (by simpa using hK))
        (cslibBytesToStd exchangeH)
        (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId)
        512
        (by simp [Rfc4253.string]; omega)).toList :=
  deriveKey64_equiv_sp800135_key sntrup761x25519Sha512 Standards.Fips180.SHA512.bytes
    h_sha512 rfl (by decide) sharedK exchangeH sessionId lbl hK hIn hExt

/-! ## 6. RFC 10042 / RFC 9941 `string(K)` vs classic RFC 4253 `mpint(K)` -/

/-- Whenever `sharedK` is already the canonical `mpint.data K_int` byte sequence, `deriveKeyInitial`
agrees verbatim with 1-block `Standards.Sp800135.SSH.Rfc4253.key`. -/
theorem deriveKeyInitial_mpintData_equiv_rfc4253_key (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (K_int : Int) (exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : (Rfc4253.mpint.data K_int).length < 2 ^ 32)
    (hIn : 4 + (Rfc4253.mpint.data K_int).length + exchangeH.length + 1 + sessionId.length <
      HASH.max)
    (hExt : 4 + (Rfc4253.mpint.data K_int).length + exchangeH.length + HASH.L ≤ HASH.max) :
    Option.map cslibBytesToStd
      (deriveKeyInitial m (stdBytesToCslib (Rfc4253.mpint.data K_int)) exchangeH sessionId lbl) =
      some (Rfc4253.key HASH K_int (cslibBytesToStd exchangeH) (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId) HASH.L hK
        (by simp [Rfc4253.mpint, Rfc4253.string]; omega)).toList := by
  have hK' : (stdBytesToCslib (Rfc4253.mpint.data K_int)).length < 2 ^ 32 := by simpa using hK
  have hIn' : 4 + (stdBytesToCslib (Rfc4253.mpint.data K_int)).length + exchangeH.length + 1 +
      sessionId.length < HASH.max := by simpa using hIn
  have hExt' : 4 + (stdBytesToCslib (Rfc4253.mpint.data K_int)).length + exchangeH.length +
      HASH.L ≤ HASH.max := by simpa using hExt
  have hEq := deriveKeyInitial_equiv_extend m HASH hHash
    (stdBytesToCslib (Rfc4253.mpint.data K_int)) exchangeH sessionId lbl hK' hIn' hExt'
  simpa only [cslibBytesToStd_stdBytesToCslib, Rfc4253.key, Rfc4253.mpint] using hEq

/-- Whenever `sharedK` is already the canonical `mpint.data K_int` byte sequence (for instance,
empty for `0` or big-endian positive with first byte in `1..127`), `deriveKey64` agrees verbatim
with classic `Standards.Sp800135.SSH.Rfc4253.key` (which encodes `K_int` via `mpint`). -/
theorem deriveKey64_mpintData_equiv_rfc4253_key (m : HybridKexMethod) (HASH : Standards.Hash)
    (hHash : HashAgrees m.hashBytes HASH)
    (hLen : m.hashLen = HASH.L) (hMin : 32 ≤ HASH.L)
    (K_int : Int) (exchangeH sessionId : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hK : (Rfc4253.mpint.data K_int).length < 2 ^ 32)
    (hIn : 4 + (Rfc4253.mpint.data K_int).length + exchangeH.length + 1 + sessionId.length <
      HASH.max)
    (hExt : 4 + (Rfc4253.mpint.data K_int).length + exchangeH.length + 64 ≤ HASH.max) :
    Option.map cslibBytesToStd
      (deriveKey64 m (stdBytesToCslib (Rfc4253.mpint.data K_int)) exchangeH sessionId lbl) =
      some (Rfc4253.key HASH K_int (cslibBytesToStd exchangeH) (keyLabelToRfc4253 lbl)
        (cslibBytesToStd sessionId) 64 hK
        (by simp [Rfc4253.mpint, Rfc4253.string]; omega)).toList := by
  have hK' : (stdBytesToCslib (Rfc4253.mpint.data K_int)).length < 2 ^ 32 := by simpa using hK
  have hIn' : 4 + (stdBytesToCslib (Rfc4253.mpint.data K_int)).length + exchangeH.length + 1 +
      sessionId.length < HASH.max := by simpa using hIn
  have hExt' : 4 + (stdBytesToCslib (Rfc4253.mpint.data K_int)).length + exchangeH.length + 64 ≤
      HASH.max := by simpa using hExt
  have hEq := deriveKey64_equiv_extend m HASH hHash hLen hMin
    (stdBytesToCslib (Rfc4253.mpint.data K_int)) exchangeH sessionId lbl hK' hIn' hExt'
  simpa only [cslibBytesToStd_stdBytesToCslib, Rfc4253.key, Rfc4253.mpint] using hEq

private theorem twosComplement_128_mul_pow256 (k : Nat) :
    X690.twosComplement ((128 : Int) * (256 : Int) ^ k) =
      (0x00#8) :: (0x80#8) :: List.replicate k (0x00#8) := by
  induction k with
  | zero =>
    rw [X690.twosComplement]
    simp only [Int.pow_zero, Int.mul_one, show ¬ ((-128 : Int) ≤ 128 ∧ (128 : Int) < 128) by omega,
      ↓reduceIte, show (128 : Int) / 256 = 0 by omega]
    rw [X690.twosComplement]
    simp
  | succ k ih =>
    have hpow : (1 : Int) ≤ (256 : Int) ^ k := by
      exact_mod_cast Nat.one_le_pow k 256 (by omega)
    have hge : ¬ ((-128 : Int) ≤ (128 : Int) * (256 : Int) ^ (k + 1) ∧
        (128 : Int) * (256 : Int) ^ (k + 1) < 128) := by
      rw [Int.pow_succ]
      omega
    have hdiv : ((128 : Int) * (256 : Int) ^ (k + 1)) / 256 = (128 : Int) * (256 : Int) ^ k := by
      rw [Int.pow_succ, ← Int.mul_assoc]
      exact Int.mul_ediv_cancel _ (by omega)
    have hofInt : BitVec.ofInt 8 ((128 : Int) * (256 : Int) ^ (k + 1)) = 0x00#8 := by
      apply BitVec.eq_of_toNat_eq
      rw [Int.pow_succ, ← Int.mul_assoc, BitVec.toNat_ofInt]
      simp [Int.mul_emod_left]
    rw [X690.twosComplement, if_no hge, hdiv, ih, hofInt]
    simp [List.replicate_succ']

private theorem natOfBytesBE_highBit_32 :
    natOfBytesBE ((0x80#8) :: List.replicate 31 (0x00#8)) = 128 * 256 ^ 31 := by
  decide

private theorem mpint_data_highBit_32 :
    Rfc4253.mpint.data (Int.ofNat (natOfBytesBE ((0x80#8) :: List.replicate 31 (0x00#8)))) =
      (0x00#8) :: (0x80#8) :: List.replicate 31 (0x00#8) := by
  rw [natOfBytesBE_highBit_32, Rfc4253.mpint.data]
  have hne : Int.ofNat (128 * 256 ^ 31) ≠ 0 := by decide
  rw [if_no hne]
  simpa using twosComplement_128_mul_pow256 31

private theorem natOfBytesBE_leadingZero_32 :
    natOfBytesBE (List.replicate 31 (0x00#8) ++ [0x01#8]) = 1 := by
  decide

private theorem mpint_data_one : Rfc4253.mpint.data 1 = [0x01#8] := by
  rw [Rfc4253.mpint.data, if_no (by decide), X690.twosComplement]
  simp

private theorem natOfBytesBE_allZero_32 :
    natOfBytesBE (List.replicate 32 (0x00#8)) = 0 := by
  decide

private theorem mpint_data_zero : Rfc4253.mpint.data 0 = [] := rfl

private theorem mpint_data_0x1234 : Rfc4253.mpint.data 0x1234 = [0x12#8, 0x34#8] := by
  rw [Rfc4253.mpint.data, if_no (by decide), X690.twosComplement]
  rw [if_no (by omega), show (0x1234 : Int) / 256 = 0x12 by omega, X690.twosComplement]
  simp

/-- Concrete RFC 10042 vs RFC 4253 `string(K)` vs `mpint(K)` separation (high-bit-set 32-byte
shared secret): `string(K)` keeps 32 bytes (total wire length `36`), while `mpint(natOfBytesBE K)`
prepends a `0x00` sign byte (total wire length `37`). -/
theorem string_ne_mpint_high_bit_32 :
    let K : Standards.Bytes := (0x80#8) :: List.replicate 31 (0x00#8)
    let hStr : K.length < 2 ^ 32 := by decide
    let z : Int := Int.ofNat (natOfBytesBE K)
    let hMp : (Rfc4253.mpint.data z).length < 2 ^ 32 := by
      dsimp only [z, K]
      rw [mpint_data_highBit_32]
      decide
    (Rfc4253.string K hStr).length = 36 ∧
    (Rfc4253.mpint z hMp).length = 37 ∧
    Rfc4253.string K hStr ≠ Rfc4253.mpint z hMp := by
  intro K hStr z hMp
  have h1 : (Rfc4253.string K hStr).length = 36 := by
    simp [Rfc4253.string, K]
  have h2 : (Rfc4253.mpint z hMp).length = 37 := by
    simp only [Rfc4253.mpint, Rfc4253.string, List.length_append, Vector.length_toList]
    dsimp only [z, K]
    rw [mpint_data_highBit_32]
    decide
  refine ⟨h1, h2, fun hEq => ?_⟩
  have hLen := congrArg List.length hEq
  omega

/-- Concrete RFC 10042 vs RFC 4253 `string(K)` vs `mpint(K)` separation (leading-zero 32-byte
shared secret): `string(K)` preserves all 32 bytes (total wire length `36`), while
`mpint(natOfBytesBE K)` strips leading zero bytes (total wire length `5`). -/
theorem string_ne_mpint_leading_zero_32 :
    let K : Standards.Bytes := List.replicate 31 (0x00#8) ++ [0x01#8]
    let hStr : K.length < 2 ^ 32 := by decide
    let z : Int := Int.ofNat (natOfBytesBE K)
    let hMp : (Rfc4253.mpint.data z).length < 2 ^ 32 := by
      dsimp only [z, K]
      rw [natOfBytesBE_leadingZero_32, show Int.ofNat 1 = (1 : Int) from rfl, mpint_data_one]
      decide
    (Rfc4253.string K hStr).length = 36 ∧
    (Rfc4253.mpint z hMp).length = 5 ∧
    Rfc4253.string K hStr ≠ Rfc4253.mpint z hMp := by
  intro K hStr z hMp
  have h1 : (Rfc4253.string K hStr).length = 36 := by
    simp [Rfc4253.string, K]
  have h2 : (Rfc4253.mpint z hMp).length = 5 := by
    simp only [Rfc4253.mpint, Rfc4253.string, List.length_append, Vector.length_toList]
    dsimp only [z, K]
    rw [natOfBytesBE_leadingZero_32, show Int.ofNat 1 = (1 : Int) from rfl, mpint_data_one]
    decide
  refine ⟨h1, h2, fun hEq => ?_⟩
  have hLen := congrArg List.length hEq
  omega

/-- Concrete RFC 10042 vs RFC 4253 `string(K)` vs `mpint(K)` separation (all-zero 32-byte shared
secret): `string(0^32)` has wire length `36`, while `mpint(0)` has wire length `4`. -/
theorem string_ne_mpint_all_zero_32 :
    let K : Standards.Bytes := List.replicate 32 (0x00#8)
    let hStr : K.length < 2 ^ 32 := by decide
    let z : Int := Int.ofNat (natOfBytesBE K)
    let hMp : (Rfc4253.mpint.data z).length < 2 ^ 32 := by
      dsimp only [z, K]
      rw [natOfBytesBE_allZero_32, show Int.ofNat 0 = (0 : Int) from rfl, mpint_data_zero]
      decide
    (Rfc4253.string K hStr).length = 36 ∧
    (Rfc4253.mpint z hMp).length = 4 ∧
    Rfc4253.string K hStr ≠ Rfc4253.mpint z hMp := by
  intro K hStr z hMp
  have h1 : (Rfc4253.string K hStr).length = 36 := by
    simp [Rfc4253.string, K]
  have h2 : (Rfc4253.mpint z hMp).length = 4 := by
    simp only [Rfc4253.mpint, Rfc4253.string, List.length_append, Vector.length_toList]
    dsimp only [z, K]
    rw [natOfBytesBE_allZero_32, show Int.ofNat 0 = (0 : Int) from rfl, mpint_data_zero]
    decide
  refine ⟨h1, h2, fun hEq => ?_⟩
  have hLen := congrArg List.length hEq
  omega

/-! ## 7. Boundary and non-vacuity witnesses -/

/-- Tiny length-recording `Standards.Hash` with block size `B`, digest size `L`, and limit `2 ^ 61`
(first digest byte records `M.length % 256`, remaining `L - 1` bytes are `0`), used solely for
concrete boundary and non-vacuity witnesses. -/
private def witnessHash (B L : Nat) (hSizes : 0 < L ∧ L ≤ B ∧ B + L < 2 ^ 61) : Standards.Hash where
  B := B
  L := L
  max := 2 ^ 61
  hash M _ := Vector.ofFn fun i : Fin L =>
    if i.val = 0 then BitVec.ofNat 8 M.length else 0#8
  sizes := hSizes

private def witnessHashCslib (L : Nat) (msg : List Cslib.Crypto.Byte) : List Cslib.Crypto.Byte :=
  List.ofFn fun i : Fin L =>
    if i.val = 0 then ⟨msg.length % 256, Nat.mod_lt _ (by decide)⟩ else 0

private def witnessMethod (L : Nat) : HybridKexMethod where
  name := "witness"
  pqEkLen := 32
  pqCtLen := 32
  pqSsLen := 32
  clPkLen := 32
  clSsLen := 32
  hashBytes := witnessHashCslib L
  hashLen := L

private theorem witnessHash_agrees (B L : Nat) (hSizes : 0 < L ∧ L ≤ B ∧ B + L < 2 ^ 61) :
    HashAgrees (witnessHashCslib L) (witnessHash B L hSizes) := by
  intro msg _
  apply List.ext_getElem
  · simp [witnessHashCslib, witnessHash]
  · intro i hi _
    simp only [witnessHashCslib, witnessHash, getElem_cslibBytesToStd, List.getElem_ofFn,
      Vector.getElem_toList, Vector.getElem_ofFn, length_cslibBytesToStd]
    split
    · apply BitVec.eq_of_toNat_eq
      simp [cslibByteToStd]
    · simp

/-- End-to-end key-derivation separation witness: on a 32-byte shared secret with high bit set,
RFC 10042 `deriveKey64` (using `string(K)`) and classic RFC 4253 `Rfc4253.key` (using `mpint(K)`)
produce distinct 64-byte keys even under the same 32-byte hash function (their first bytes are
`37` vs `38`, reflecting `string(K).length + 1 = 37` vs `mpint(K).length + 1 = 38`). -/
theorem deriveKey64_ne_rfc4253_key_on_high_bit_32 :
    let H32 := witnessHash 64 32 (by decide)
    let m32 := witnessMethod 32
    let K : List Cslib.Crypto.Byte := (⟨0x80, by decide⟩ : Cslib.Crypto.Byte) :: List.replicate 31 0
    let z : Int := Int.ofNat (natOfBytesBE (cslibBytesToStd K))
    let hMp : (Rfc4253.mpint.data z).length < 2 ^ 32 := by
      have hKstd : cslibBytesToStd K = (0x80#8) :: List.replicate 31 (0x00#8) := by
        simp [K, cslibByteToStd]
      dsimp only [z]
      rw [hKstd, mpint_data_highBit_32]
      decide
    Option.map cslibBytesToStd (deriveKey64 m32 K [] [] .encC2S) ≠
      some (Rfc4253.key H32 z [] Rfc4253.encryption_client_to_server [] 64 hMp
        (by
          have hKstd : cslibBytesToStd K = (0x80#8) :: List.replicate 31 (0x00#8) := by
            simp [K, cslibByteToStd]
          have hMpData : Rfc4253.mpint.data z = (0x00#8) :: (0x80#8) :: List.replicate 31 (0x00#8) := by
            dsimp only [z]
            rw [hKstd, mpint_data_highBit_32]
          simp only [H32, witnessHash, Rfc4253.mpint, Rfc4253.string, List.length_append,
            Vector.length_toList, List.length_nil, hMpData]
          decide)).toList := by
  intro H32 m32 K z hMp hEq
  have hKstd : cslibBytesToStd K = (0x80#8) :: List.replicate 31 (0x00#8) := by
    simp [K, cslibByteToStd]
  have hMpData : Rfc4253.mpint.data z = (0x00#8) :: (0x80#8) :: List.replicate 31 (0x00#8) := by
    dsimp only [z]
    rw [hKstd, mpint_data_highBit_32]
  have hLHS : Option.map cslibBytesToStd (deriveKey64 m32 K [] [] .encC2S) =
      some (Rfc4253.extend H32 (Rfc4253.string (cslibBytesToStd K) (by simp [K])) []
        (H32 (Rfc4253.string (cslibBytesToStd K) (by simp [K]) ++ [] ++
          [keyLabelToRfc4253 .encC2S] ++ []) (by simp [H32, witnessHash, Rfc4253.string, K])).toList
        64 (by simp [H32, witnessHash, Rfc4253.string, K])).toList :=
    deriveKey64_equiv_extend m32 H32 (witnessHash_agrees 64 32 (by decide)) rfl (by decide)
      K [] [] .encC2S (by simp [K]) (by simp [H32, witnessHash, K]) (by simp [H32, witnessHash, K])
  rw [hLHS, Option.some.injEq] at hEq
  have hElem := congrArg (fun l : Standards.Bytes => l[0]?) hEq
  have hL0 : (Rfc4253.extend H32 (Rfc4253.string (cslibBytesToStd K) (by simp [K])) []
      (H32 (Rfc4253.string (cslibBytesToStd K) (by simp [K]) ++ [] ++
        [keyLabelToRfc4253 .encC2S] ++ []) (by simp [H32, witnessHash, Rfc4253.string, K])).toList
      64 (by simp [H32, witnessHash, Rfc4253.string, K])).toList[0]? = some (37#8) := by
    rw [Rfc4253.extend, dif_yes (by simp [H32, witnessHash])]
    rw [Rfc4253.extend, dif_no (by simp [H32, witnessHash]), toList_first]
    simp [H32, witnessHash, Rfc4253.string, K]
  have hR0 : (Rfc4253.key H32 z [] Rfc4253.encryption_client_to_server [] 64 hMp
      (by
        simp only [H32, witnessHash, Rfc4253.mpint, Rfc4253.string, List.length_append,
          Vector.length_toList, List.length_nil, hMpData]
        decide)).toList[0]? = some (38#8) := by
    rw [Rfc4253.key]
    rw [Rfc4253.extend, dif_yes (by simp [H32, witnessHash])]
    rw [Rfc4253.extend, dif_no (by simp [H32, witnessHash]), toList_first]
    simp only [H32, witnessHash, Rfc4253.mpint, Rfc4253.string, List.take_append,
      List.length_append, Vector.length_toList, List.length_nil, List.length_singleton,
      List.getElem?_take, List.getElem?_append, Vector.toList_ofFn, List.getElem?_ofFn, hMpData]
    decide
  rw [hL0, hR0] at hElem
  exact absurd hElem (by decide)

/-- Short-hash boundary witness for `deriveKey64`: when instantiated with a 20-byte hash
(`HASH.L = 20 < 32`, matching SHA-1's output size), `deriveKey64` performs at most one expansion
step and outputs only `40` bytes, whereas `Rfc4253.extend` and `SSH.KEY ... 512` iterate to `64`
bytes (`512` bits). This certifies that the `32 ≤ HASH.L` precondition of `deriveKey64_equiv_extend`
is necessary. -/
theorem deriveKey64_short_hash_boundary_witness :
    let H20 := witnessHash 64 20 (by decide)
    let m20 := witnessMethod 20
    let K : List Cslib.Crypto.Byte := List.replicate 32 1
    let hK : (cslibBytesToStd K).length < 2 ^ 32 := by decide
    let Kenc := Rfc4253.string (cslibBytesToStd K) hK
    ∃ out : List Cslib.Crypto.Byte,
      deriveKey64 m20 K [] [] .encC2S = some out ∧
      out.length = 40 ∧
      (Rfc4253.extend H20 Kenc []
        (H20 (Kenc ++ [] ++ [Rfc4253.encryption_client_to_server] ++ [])
          (by simp [H20, witnessHash, Kenc, Rfc4253.string, K])).toList
        64 (by simp [H20, witnessHash, Kenc, Rfc4253.string, K])).toList.length = 64 ∧
      (SSH.KEY H20 Kenc [] Rfc4253.encryption_client_to_server [] 512
        (by simp [H20, witnessHash, Kenc, Rfc4253.string, K])).toList.length = 512 := by
  refine ⟨(witnessHashCslib 20 (encodeSSHStringBytes (List.replicate 32 1) ++ [] ++
      [KeyLabel.encC2S.toByte] ++ []) ++
      witnessHashCslib 20 (encodeSSHStringBytes (List.replicate 32 1) ++ [] ++
        witnessHashCslib 20 (encodeSSHStringBytes (List.replicate 32 1) ++ [] ++
          [KeyLabel.encC2S.toByte] ++ []))).take 64, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · simp
  · simp

/-- Overlong shared-secret domain boundary witness: when `2 ^ 32 ≤ sharedK.length`,
`encodeSSHString`, `deriveKeyInitial`, `deriveKeyExpand`, and `deriveKey64` all return `none`,
matching the `x.length < 2 ^ 32` domain obligation of `Standards.Sp800135.SSH.Rfc4253.string`. -/
theorem overlong_sharedK_returns_none (m : HybridKexMethod)
    (sharedK exchangeH sessionId prevBlocks : List Cslib.Crypto.Byte) (lbl : KeyLabel)
    (hBig : 2 ^ 32 ≤ sharedK.length) :
    encodeSSHString sharedK = none ∧
    deriveKeyInitial m sharedK exchangeH sessionId lbl = none ∧
    deriveKeyExpand m sharedK exchangeH prevBlocks = none ∧
    deriveKey64 m sharedK exchangeH sessionId lbl = none := by
  have hNone : encodeSSHString sharedK = none := (encodeSSHString_eq_none_iff sharedK).mpr hBig
  refine ⟨hNone, ?_, ?_, ?_⟩
  · simp [deriveKeyInitial, deriveKeyInitialInput, hNone]
  · simp [deriveKeyExpand, hNone]
  · simp [deriveKey64, deriveKeyInitial, deriveKeyInitialInput, hNone]

/-- Non-vacuity witness for `encodeSSHString_equiv_rfc4253_string` and
`decodeSSHString_rfc4253_string_append`. -/
example :
    let bs : List Cslib.Crypto.Byte := [1, 2, 3]
    Option.map cslibBytesToStd (encodeSSHString bs) =
      some (Rfc4253.string (cslibBytesToStd bs) (by decide)) ∧
    decodeSSHString (stdBytesToCslib (Rfc4253.string (cslibBytesToStd bs) (by decide)) ++ [4]) =
      some (bs, [4]) := by
  refine ⟨encodeSSHString_equiv_rfc4253_string [1, 2, 3] (by decide), ?_⟩
  simpa using decodeSSHString_rfc4253_string_append (cslibBytesToStd [1, 2, 3]) (by decide) [4]

/-- Non-vacuity witness for `deriveKeyInitial_equiv_sp800135_key`,
`deriveKeyExpand_equiv_extend_step`, and `deriveKey64_equiv_sp800135_key` in the 2-block
(`L = 32`, SHA-256 shape) branch. -/
example :
    let H32 := witnessHash 64 32 (by decide)
    let m32 := witnessMethod 32
    let K : List Cslib.Crypto.Byte := List.replicate 32 7
    let H : List Cslib.Crypto.Byte := List.replicate 32 9
    let sid : List Cslib.Crypto.Byte := List.replicate 32 11
    let prev : List Cslib.Crypto.Byte := List.replicate 32 13
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKeyInitial m32 K H sid .encC2S) =
      some (SSH.KEY H32 (Rfc4253.string (cslibBytesToStd K) (by decide))
        (cslibBytesToStd H) Rfc4253.encryption_client_to_server (cslibBytesToStd sid)
        256 (by simp [H32, witnessHash, Rfc4253.string, K, H, sid])).toList ∧
    (deriveKeyExpand m32 K H prev).map (fun next =>
      Rfc4253.extend H32 (Rfc4253.string (cslibBytesToStd K) (by decide)) (cslibBytesToStd H)
        (cslibBytesToStd (prev ++ next)) 64
        (by simp [H32, witnessHash, Rfc4253.string, K, H])) =
      some (Rfc4253.extend H32 (Rfc4253.string (cslibBytesToStd K) (by decide)) (cslibBytesToStd H)
        (cslibBytesToStd prev) 64
        (by simp [H32, witnessHash, Rfc4253.string, K, H])) ∧
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKey64 m32 K H sid .encC2S) =
      some (SSH.KEY H32 (Rfc4253.string (cslibBytesToStd K) (by decide))
        (cslibBytesToStd H) Rfc4253.encryption_client_to_server (cslibBytesToStd sid)
        512 (by simp [H32, witnessHash, Rfc4253.string, K, H, sid])).toList := by
  refine ⟨?_, ?_, ?_⟩
  · exact deriveKeyInitial_equiv_sp800135_key (witnessMethod 32) (witnessHash 64 32 (by decide))
      (witnessHash_agrees 64 32 (by decide)) (List.replicate 32 7) (List.replicate 32 9)
      (List.replicate 32 11) .encC2S (by decide) (by decide) (by decide)
  · exact deriveKeyExpand_equiv_extend_step (witnessMethod 32) (witnessHash 64 32 (by decide))
      (witnessHash_agrees 64 32 (by decide)) (List.replicate 32 7) (List.replicate 32 9)
      (List.replicate 32 13) 64 (by decide) (by decide) (by decide)
  · exact deriveKey64_equiv_sp800135_key (witnessMethod 32) (witnessHash 64 32 (by decide))
      (witnessHash_agrees 64 32 (by decide)) rfl (by decide) (List.replicate 32 7)
      (List.replicate 32 9) (List.replicate 32 11) .encC2S (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `deriveKey64_equiv_sp800135_key` in the 1-block (`L = 64`, SHA-512
shape) and truncated 2-block (`L = 48`, SHA-384 shape) branches, plus
`deriveKey64_mpintData_equiv_rfc4253_key`. -/
example :
    let H64 := witnessHash 128 64 (by decide)
    let m64 := witnessMethod 64
    let H48 := witnessHash 128 48 (by decide)
    let m48 := witnessMethod 48
    let K : List Cslib.Crypto.Byte := List.replicate 64 5
    let H : List Cslib.Crypto.Byte := List.replicate 64 6
    let sid : List Cslib.Crypto.Byte := List.replicate 64 7
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKey64 m64 K H sid .ivC2S) =
      some (SSH.KEY H64 (Rfc4253.string (cslibBytesToStd K) (by decide))
        (cslibBytesToStd H) Rfc4253.IV_client_to_server (cslibBytesToStd sid)
        512 (by simp [H64, witnessHash, Rfc4253.string, K, H, sid])).toList ∧
    Option.map Cslib.Crypto.bytesToBitsBE (deriveKey64 m48 K H sid .macS2C) =
      some (SSH.KEY H48 (Rfc4253.string (cslibBytesToStd K) (by decide))
        (cslibBytesToStd H) Rfc4253.integrity_server_to_client (cslibBytesToStd sid)
        512 (by simp [H48, witnessHash, Rfc4253.string, K, H, sid])).toList ∧
    Option.map cslibBytesToStd
      (deriveKey64 m64 (stdBytesToCslib (Rfc4253.mpint.data 0x1234)) H sid .encS2C) =
      some (Rfc4253.key H64 0x1234 (cslibBytesToStd H) Rfc4253.encryption_server_to_client
        (cslibBytesToStd sid) 64 (by simp [mpint_data_0x1234])
        (by simp [H64, witnessHash, Rfc4253.mpint, Rfc4253.string, mpint_data_0x1234, H, sid])).toList := by
  refine ⟨?_, ?_, ?_⟩
  · exact deriveKey64_equiv_sp800135_key (witnessMethod 64) (witnessHash 128 64 (by decide))
      (witnessHash_agrees 128 64 (by decide)) rfl (by decide) (List.replicate 64 5)
      (List.replicate 64 6) (List.replicate 64 7) .ivC2S (by decide) (by decide) (by decide)
  · exact deriveKey64_equiv_sp800135_key (witnessMethod 48) (witnessHash 128 48 (by decide))
      (witnessHash_agrees 128 48 (by decide)) rfl (by decide) (List.replicate 64 5)
      (List.replicate 64 6) (List.replicate 64 7) .macS2C (by decide) (by decide) (by decide)
  · exact deriveKey64_mpintData_equiv_rfc4253_key (witnessMethod 64) (witnessHash 128 64 (by decide))
      (witnessHash_agrees 128 64 (by decide)) rfl (by decide) 0x1234
      (List.replicate 64 6) (List.replicate 64 7) .encS2C
      (by simp [mpint_data_0x1234]) (by simp [witnessHash, mpint_data_0x1234])
      (by simp [witnessHash, mpint_data_0x1234])

/-- Non-vacuity joint satisfiability witness of the domain preconditions for concrete RFC 10042
(`mlkem768x25519Sha256`) and RFC 9941 (`sntrup761x25519Sha512`) key derivation. -/
example :
    ∃ (sharedK exchangeH sessionId : List Cslib.Crypto.Byte),
      sharedK.length = 32 ∧
      exchangeH.length = 32 ∧
      sessionId.length = 32 ∧
      sharedK.length < 2 ^ 32 ∧
      4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 61 ∧
      4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 61 ∧
      4 + sharedK.length + exchangeH.length + 1 + sessionId.length < 2 ^ 125 ∧
      4 + sharedK.length + exchangeH.length + 64 ≤ 2 ^ 125 :=
  ⟨List.replicate 32 1, List.replicate 32 2, List.replicate 32 3, by decide⟩

end SpecEquiv.Sp800135SshKdf
