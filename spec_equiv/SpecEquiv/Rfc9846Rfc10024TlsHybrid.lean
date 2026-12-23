/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Spec
import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridCore
import CslibFrontier.Crypto.Protocols.Handshake.ECH.Spec
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.Profiles
import SpecEquiv.Fips180SHA2
import SpecEquiv.HmacHkdf
import Standards.Rfc9846
import Standards.Rfc10024

/-!
# Specification Equivalence: RFC 9846 (TLS 1.3) and RFC 10024 (PQ/T Hybrid Groups for TLS 1.3)

This module proves machine-checked equivalence (and documents exact boundary divergences and
scope gaps) between `CslibFrontier`'s TLS 1.3 and hybrid key-exchange specifications:

* `CslibFrontier/Crypto/Protocols/Handshake/TLS13Core.lean`
* `CslibFrontier/Crypto/Protocols/Handshake/TLS13PQHybrid/Spec.lean`
* `CslibFrontier/Crypto/Protocols/Handshake/TLS13PQHybrid/HybridCore.lean`
* `CslibFrontier/Crypto/Protocols/Handshake/ECH/Spec.lean`
* `CslibFrontier/Crypto/Protocols/KEM/HybridCombiner/Concrete/Profiles.lean`

and the independent Lean 4 reference specifications of RFC 9846 and RFC 10024 from
`anthropics/crypto-notes` (`notes/000014-standards`, `Copyright (c) 2026 Anthropic PBC`,
dual-licensed `MIT OR CC0-1.0`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).

End-to-end SHA-256 hash, HMAC, and HKDF equivalence is discharged unconditionally via
`SpecEquiv.Fips180SHA2` and `SpecEquiv.HmacHkdf`.

## Main results

* **Representation & encoding bridge:**
  * `toStdBytes_asciiBytes`: `Cslib.Crypto.asciiBytes` matches `Standards.Rfc8032.ascii`.
  * `toStdBytes_i2osp_eq_bytesBE`: `Cslib.Crypto.i2osp` matches `Standards.bytesBE` for all widths.
  * `natOfBytesBE_toStdBytes`: `Standards.natOfBytesBE` matches `Cslib.Crypto.os2ip`.
* **RFC 9846 (TLS 1.3) framing, transcripts, `CertificateVerify`, `ClientHello`, and extensions:**
  * `frameHandshakeMessage_eq_rfc9846`, `frameHandshakeMessageBytes_eq_rfc9846`,
    `rfc9846_handshakeRead_frameHandshakeMessage`:
    exact `Handshake` wire framing and parser round-trip (Section 4).
  * `roleCertVerifyInput_eq_rfc9846_covered`, `certVerifyInput_eq_rfc9846_covered_server`:
    exact `CertificateVerify` signing content for both client and server (Section 4.5.2).
  * `tls13WireFormat_transcripts_eq_rfc9846`, `hash_tls13WireFormat_eq_rfc9846_Transcript_Hash`,
    `sha256_tls13WireFormat_eq_rfc9846_Transcript_Hash`,
    `hybridWireFormat_transcripts_eq_rfc9846`:
    exact 1-RTT non-HRR transcript framing and SHA-256 `Transcript-Hash` (Section 4.1).
  * `echExtensionTypes_eq_rfc9846`, `encodeTLSExtension_eq_rfc9846`,
    `overwriteServerRandomTail_eq_rfc9846_overwrite`,
    `rfc9846_clientHelloRead_encodeClientHelloBody`:
    exact `Extension` framing, `ServerHello.random` tail overwrite, and `ClientHello` parsing
    agreement for `ECH/Spec.lean` (Sections 4.2.2, 4.2.3, 4.3).
* **RFC 9846 `HkdfLabel`, `HKDF-Expand-Label`, `Derive-Secret`, and SHA-256 key schedule:**
  * `encodeHkdfLabel_eq_ech_hkdfLabel`, `encodeHkdfLabel_eq_rfc9846`, `ech_hkdfLabel_eq_rfc9846`:
    exact `HkdfLabel` agreement on valid RFC 9846 Section 7.1 labels (`1 ≤ label.length ≤ 249`).
  * `ech_hkdfExpandLabel_eq_rfc9846_generic`, `tls13ExpandLabelSHA256_eq_rfc9846`,
    `ech_hkdfExpandLabel_sha256_eq_rfc9846`, `tls13DeriveSecretSHA256_eq_rfc9846`,
    `tls13FinishedKeySHA256_eq_rfc9846`: generic and unconditional SHA-256 `HKDF-Expand-Label`,
    `Derive-Secret`, and `finished_key` equivalence (Sections 4.5.3, 7.1).
  * `tls13HybridKeyScheduleSHA256_eq_rfc9846_noPsk`,
    `tls13HybridKeyScheduleSHA256_eq_rfc9846_withPsk`: full 10-secret SHA-256 key schedule
    equivalence against `Standards.Rfc9846` Figure 5 and Section 4.5.3 `finished_key`, combined
    with `Standards.Rfc10024.HybridGroup.sharedSecret`.
  * `tls13HybridScheme_deriveKeySchedule_eq_concrete`,
    `tls13Scheme_deriveKeySchedule_eq_rfc9846`: exact SHA-256 instantiation of the abstract
    `TLS13Scheme` / `TLS13HybridScheme` key schedules against `Standards.Rfc9846`.
* **RFC 10024 (PQ/T hybrid groups for TLS 1.3):**
  * `hybridGroup_codepoint_eq`, `hybridGroup_codepointBytes_eq`, `hybridGroup_order_eq`,
    `hybridGroup_lengths_eq`: exact agreement across `X25519MLKEM768` (`0x11EC`, PQ-first),
    `SecP256r1MLKEM768` (`0x11EB`, ECDHE-first), and `SecP384r1MLKEM1024` (`0x11ED`, ECDHE-first).
  * `encodeClientKeyShare_eq_rfc10024_orderJoin`, `encodeClientKeyShare_eq_rfc10024_clientShare`,
    `decodeClientKeyShare_eq_rfc10024_orderSplit`, `decodeClientKeyShare_eq_none_of_length_ne`,
    `encodeServerKeyShare_eq_rfc10024_orderJoin`, `encodeServerKeyShare_eq_rfc10024_serverShare`,
    `decodeServerKeyShare_eq_rfc10024_orderSplit`, `decodeServerKeyShare_eq_none_of_length_ne`,
    `combineSharedSecret_eq_rfc10024_sharedSecret`: exact share and shared-secret concatenation
    and splitting equivalence (Sections 4.1-4.3).
  * `encodeKeyShareEntry_eq_rfc9846`: exact `KeyShareEntry` wire framing for non-empty shares
    (RFC 9846 Section 4.3.8).
  * `cfrg_profiles_vs_rfc10024_sizes`: clarifies that `HybridCombiner/Concrete/Profiles.lean`
    implements CFRG concrete hybrid KEMs (`draft-irtf-cfrg-concrete-hybrid-kems`) rather than
    RFC 10024 (matching component share sizes while differing in combiner and P-256/P-384 ordering).
* **Concrete boundary divergence witnesses & non-vacuity examples:**
  * `divergence_witness_empty_hkdfLabel`, `divergence_witness_empty_keyShareEntry`,
    `divergence_witness_ech_clientHelloBody_bounds`, `design_diff_witness_empty_psk_sentinel`,
    and concrete standard-axiom non-vacuity `example`s discharging all preconditions.
-/

namespace SpecEquiv.Rfc9846Rfc10024TlsHybrid

open Cslib.Crypto
open Cslib.Crypto.HKDF
open Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
open Cslib.Crypto.Protocols.Handshake.ECH
open Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
open SpecEquiv.HmacHkdf
open Standards

/-! ## Section 1: Representation and Big-Endian Encoding Bridge -/

@[simp] theorem length_fromStdBytes (bs : Standards.Bytes) :
    (fromStdBytes bs).length = bs.length := by
  simp [fromStdBytes]

@[simp] theorem fromStdBytes_nil : fromStdBytes [] = [] := rfl

@[simp] theorem fromStdBytes_cons (b : Standards.Byte) (bs : Standards.Bytes) :
    fromStdBytes (b :: bs) = fromStdByte b :: fromStdBytes bs := rfl

@[simp] theorem fromStdBytes_append (xs ys : Standards.Bytes) :
    fromStdBytes (xs ++ ys) = fromStdBytes xs ++ fromStdBytes ys := by
  simp [fromStdBytes]

@[simp] theorem toStdBytes_drop (n : Nat) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.drop n) = (toStdBytes bs).drop n := by
  simp [toStdBytes]

@[simp] theorem fromStdBytes_take (n : Nat) (bs : Standards.Bytes) :
    fromStdBytes (bs.take n) = (fromStdBytes bs).take n := by
  simp [fromStdBytes]

@[simp] theorem fromStdBytes_drop (n : Nat) (bs : Standards.Bytes) :
    fromStdBytes (bs.drop n) = (fromStdBytes bs).drop n := by
  simp [fromStdBytes]

@[simp] theorem toStdBytes_replicate (n : Nat) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) := by
  simp [toStdBytes]

private theorem vec_toList_append {α : Type} {m n : Nat} (a : Vector α m) (b : Vector α n) :
    (a ++ b).toList = a.toList ++ b.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [Vector.getElem_toList, Vector.getElem_append, List.getElem_append]
  simp only [Vector.length_toList]
  split <;> simp

private theorem vec_toList_cast {α : Type} {m n : Nat} (h : m = n) (v : Vector α m) :
    (v.cast h).toList = v.toList := by
  subst h; rfl

/-- `Cslib.Crypto.asciiBytes` agrees identically with `Standards.Rfc8032.ascii` under
`toStdBytes`. -/
theorem toStdBytes_asciiBytes (s : String) :
    toStdBytes (Cslib.Crypto.asciiBytes s) = Standards.Rfc8032.ascii s := by
  unfold toStdBytes Cslib.Crypto.asciiBytes Standards.Rfc8032.ascii
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte]

private theorem getElem_bytesBE {k : Nat} (x : BitVec (8 * k)) (i : Nat) (hi : i < k) :
    (Standards.bytesBE x)[i] = BitVec.ofNat 8 (x.toNat / 256 ^ (k - 1 - i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Standards.bytesBE, Standards.bytesLE, Vector.getElem_reverse, Vector.getElem_ofFn,
    BitVec.extractLsb', BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * (k - 1 - i)) = 256 ^ (k - 1 - i) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [hpow]

private theorem pow2_8_eq_256 (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem bytesBE_toList_congr {m n : Nat} (hmn : m = n) (x : BitVec (8 * m))
    (y : BitVec (8 * n)) (hval : x.toNat = y.toNat) :
    (Standards.bytesBE x).toList = (Standards.bytesBE y).toList := by
  subst hmn
  exact congrArg (fun z => (Standards.bytesBE z).toList) (BitVec.eq_of_toNat_eq hval)

/-- Exact equivalence between `Cslib.Crypto.i2osp k n` and `Standards.bytesBE` for every width `k`
and integer `n < 256 ^ k`. -/
theorem toStdBytes_i2osp_eq_bytesBE (k n : Nat) (h : n < 256 ^ k) :
    (Cslib.Crypto.i2osp k n).map toStdBytes =
      some (Standards.bytesBE (n := k) (BitVec.ofNatLT n (by rw [pow2_8_eq_256]; exact h))).toList := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn
    simp [Cslib.Crypto.i2osp, Standards.bytesBE, Standards.bytesLE]
  | succ k ih =>
    have hrem : n % 256 ^ k < 256 ^ k := Nat.mod_lt n (Nat.pos_of_ne_zero (by positivity))
    have hih := ih (n % 256 ^ k) hrem
    obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp hih
    have hbsLen : bs.length = k := by
      have := congrArg List.length hmap
      simpa using this
    simp only [Cslib.Crypto.i2osp, h, ↓reduceIte, hbs, Option.map_some, toStdBytes_cons,
      Option.some.injEq]
    refine List.ext_getElem ?_ fun i hi _ => ?_
    · rw [List.length_cons, hmap, Vector.length_toList, Vector.length_toList]
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Vector.getElem_toList, getElem_bytesBE]
        apply BitVec.eq_of_toNat_eq
        simp [toStdByte]
      | succ j =>
        have hj : j < k := by
          simp only [List.length_cons, length_toStdBytes, hbsLen] at hi
          omega
        simp only [List.getElem_cons_succ, hmap, Vector.getElem_toList, getElem_bytesBE]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT]
        have hpow : 256 ^ k = 256 ^ (j + 1) * 256 ^ (k - 1 - j) := by
          rw [← Nat.pow_add, show (j + 1) + (k - 1 - j) = k by omega]
        have hdiv : (n % 256 ^ k) / 256 ^ (k - 1 - j) =
            (n / 256 ^ (k - 1 - j)) % 256 ^ (j + 1) := by
          rw [hpow, Nat.mod_mul_left_div_self]
        have hdvd : 256 ∣ 256 ^ (j + 1) := by
          rw [Nat.pow_succ]
          exact Nat.dvd_mul_left 256 _
        rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, hdiv,
          Nat.mod_mod_of_dvd _ hdvd]

/-- Exact equivalence between `Standards.natOfBytesBE` and `Cslib.Crypto.os2ip`. -/
theorem natOfBytesBE_toStdBytes (bs : List Cslib.Crypto.Byte) :
    Standards.natOfBytesBE (toStdBytes bs) = Cslib.Crypto.os2ip bs := by
  have hle : ∀ xs : List Cslib.Crypto.Byte,
      Standards.natOfBytesLE (toStdBytes xs) = Cslib.Crypto.os2ip xs.reverse := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      simp only [toStdBytes_cons, Standards.natOfBytesLE, List.foldr_cons, List.reverse_cons,
        Cslib.Crypto.os2ip_append, List.length_singleton, pow_one, Cslib.Crypto.os2ip_cons,
        Cslib.Crypto.os2ip_nil, List.length_nil, pow_zero, Nat.mul_one, Nat.add_zero]
      have hfold : List.foldr (fun (b : Standards.Byte) (n : Nat) => b.toNat + 256 * n) 0
          (toStdBytes xs) = Standards.natOfBytesLE (toStdBytes xs) := rfl
      rw [hfold, ih]
      simp [toStdByte]
      omega
  unfold Standards.natOfBytesBE
  have hrev : (toStdBytes bs).reverse = toStdBytes bs.reverse := by
    simp [toStdBytes, List.map_reverse]
  rw [hrev, hle bs.reverse, List.reverse_reverse]

private theorem toStdBytes_frameOpaque1_eq_opaqueEncode (bs : List Cslib.Crypto.Byte)
    (h : bs.length ≤ 255) :
    (ECH.frameOpaque1 bs).map toStdBytes =
      some (Standards.Rfc9846.Opaque.encode (floor := 0) (ceiling := 255)
        ⟨toStdBytes bs, by simp; omega⟩) := by
  have hlt : bs.length < 256 := by omega
  simp only [ECH.frameOpaque1, hlt, ↓reduceDIte, Option.map_some, toStdBytes_cons,
    Option.some.injEq, Standards.Rfc9846.Opaque.encode]
  have hw : Standards.Rfc9846.width 255 = 1 := by decide
  have hi := toStdBytes_i2osp_eq_bytesBE 1 bs.length (by omega)
  simp only [Cslib.Crypto.i2osp, hlt, pow_zero, Nat.mod_one, ↓reduceIte,
    Nat.div_one, Option.map_some, toStdBytes_cons, toStdBytes_nil, Option.some.injEq] at hi
  have hcast := bytesBE_toList_congr hw
    (BitVec.ofNatLT (toStdBytes bs).length
      (Standards.Rfc9846.lt_width (x := (toStdBytes bs).length) (ceiling := 255) (by simp; omega)))
    (BitVec.ofNatLT bs.length (by rw [pow2_8_eq_256]; omega))
    (by simp)
  rw [hcast, ← hi]
  have hmod : bs.length % 256 = bs.length := Nat.mod_eq_of_lt hlt
  simp [toStdByte, hmod]

private theorem toStdBytes_lenPrefixed_eq_opaqueEncode (bs : List Cslib.Crypto.Byte)
    (h : bs.length ≤ 2 ^ 16 - 1) :
    (Wire.lenPrefixed bs).map toStdBytes =
      some (Standards.Rfc9846.Opaque.encode (floor := 0) (ceiling := 2 ^ 16 - 1)
        ⟨toStdBytes bs, by simp; omega⟩) := by
  have hlt : bs.length < 256 ^ 2 := by omega
  have hi := toStdBytes_i2osp_eq_bytesBE 2 bs.length hlt
  obtain ⟨hdr, hhdr, hhdrStd⟩ := Option.map_eq_some_iff.mp hi
  simp only [Wire.lenPrefixed, hhdr, Option.map_some, toStdBytes_append, hhdrStd,
    Option.some.injEq, Standards.Rfc9846.Opaque.encode]
  congr 1
  have hw : Standards.Rfc9846.width (2 ^ 16 - 1) = 2 := by decide
  exact (bytesBE_toList_congr hw
    (BitVec.ofNatLT (toStdBytes bs).length
      (Standards.Rfc9846.lt_width (x := (toStdBytes bs).length) (ceiling := 2 ^ 16 - 1)
        (by simp; omega)))
    (BitVec.ofNatLT bs.length (by rw [pow2_8_eq_256]; exact hlt))
    (by simp)).symm

/-! ## Section 2: RFC 9846 Handshake Framing, `CertificateVerify`, Transcripts, and `ECH` Helpers -/

/-- Map `Cslib.Crypto.Protocols.Handshake.TLS13HandshakeType` to
`Standards.Rfc9846.HandshakeType`. -/
def toStdHandshakeType : TLS13HandshakeType → Standards.Rfc9846.HandshakeType
  | .clientHello => Standards.Rfc9846.HandshakeType.client_hello
  | .serverHello => Standards.Rfc9846.HandshakeType.server_hello
  | .encryptedExtensions => Standards.Rfc9846.HandshakeType.encrypted_extensions
  | .certificate => Standards.Rfc9846.HandshakeType.certificate
  | .certificateVerify => Standards.Rfc9846.HandshakeType.certificate_verify
  | .finished => Standards.Rfc9846.HandshakeType.finished

/-- Exact wire-byte equality for all 6 `TLS13HandshakeType` tags (RFC 9846 Section 4). -/
@[simp] theorem toStdByte_handshakeType (ty : TLS13HandshakeType) :
    toStdByte ty.toByte = toStdHandshakeType ty := by
  cases ty <;> rfl

/-- Exact RFC 9846 Section 4 `Handshake` wire framing equivalence: `frameHandshakeMessage` matches
`Standards.Rfc9846.Handshake.encode` on every payload fitting in `uint24` (`≤ 2^24 - 1`). -/
theorem frameHandshakeMessage_eq_rfc9846 (ty : TLS13HandshakeType)
    (body : List Cslib.Crypto.Byte) (h : body.length ≤ 2 ^ 24 - 1) :
    (frameHandshakeMessage ty body).map toStdBytes =
      some (Standards.Rfc9846.Handshake.encode
        ⟨toStdHandshakeType ty, ⟨toStdBytes body, by simp; omega⟩⟩) := by
  have hlt : body.length < 256 ^ 3 := by omega
  have hi := toStdBytes_i2osp_eq_bytesBE 3 body.length hlt
  obtain ⟨lenB, hlenB, hlenStd⟩ := Option.map_eq_some_iff.mp hi
  have hw : Standards.Rfc9846.width (2 ^ 24 - 1) = 3 := by decide
  have hcast := (bytesBE_toList_congr hw
    (BitVec.ofNatLT (toStdBytes body).length
      (Standards.Rfc9846.lt_width (x := (toStdBytes body).length) (ceiling := 2 ^ 24 - 1)
        (by simp; omega)))
    (BitVec.ofNatLT body.length (by rw [pow2_8_eq_256]; exact hlt))
    (by simp)).symm
  simp only [frameHandshakeMessage, hlenB, Option.map_some, toStdBytes_cons, toStdBytes_append,
    toStdByte_handshakeType, hlenStd, Standards.Rfc9846.Handshake.encode,
    Standards.Rfc9846.Opaque.encode, List.nil_append, List.cons_append, hcast]

/-- Out-of-range rejection for `frameHandshakeMessage` when `2^24 ≤ body.length`. -/
theorem frameHandshakeMessage_eq_none_of_gt (ty : TLS13HandshakeType)
    (body : List Cslib.Crypto.Byte) (h : 2 ^ 24 ≤ body.length) :
    frameHandshakeMessage ty body = none := by
  unfold frameHandshakeMessage
  rw [Option.map_eq_none_iff, Cslib.Crypto.i2osp_eq_none_iff]
  omega

/-- Total wrapper `frameHandshakeMessageBytes` agrees with `Standards.Rfc9846.Handshake.encode`
for all bodies `< 2^24`. -/
theorem frameHandshakeMessageBytes_eq_rfc9846 (ty : TLS13HandshakeType)
    (body : List Cslib.Crypto.Byte) (h : body.length < 256 ^ 3) :
    toStdBytes (frameHandshakeMessageBytes ty body) =
      Standards.Rfc9846.Handshake.encode
        ⟨toStdHandshakeType ty, ⟨toStdBytes body, by simp; omega⟩⟩ := by
  have heq := frameHandshakeMessage_eq_rfc9846 ty body (by omega)
  obtain ⟨bs, hbs, hstd⟩ := Option.map_eq_some_iff.mp heq
  simp [frameHandshakeMessageBytes, hbs, hstd]

private theorem rfc9846_fixed_append {n : Nat} (v : Vector Standards.Byte n) (rest : Standards.Bytes) :
    Standards.Rfc9846.fixed n (v.toList ++ rest) = some (v, rest) := by
  unfold Standards.Rfc9846.fixed
  have hle : n ≤ (v.toList ++ rest).length := by simp
  simp only [hle, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
  constructor
  · apply Vector.toList_inj.mp
    simp [Standards.first]
  · simp [List.drop_left']

private theorem rfc9846_number_bytesBE_append {n : Nat} (x : BitVec (8 * n))
    (rest : Standards.Bytes) :
    Standards.Rfc9846.number n ((Standards.bytesBE x).toList ++ rest) = some (x, rest) := by
  simp only [Standards.Rfc9846.number, StateT.bind, StateT.pure, Bind.bind, Pure.pure,
    rfc9846_fixed_append, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
  have hnat : Standards.natOfBytesBE (Standards.bytesBE x).toList = x.toNat := by
    have h1 := Standards.natOfBitsMsb_bitsOfBytesMsb (Standards.bytesBE x).toList
    rw [Standards.bitsOfBytesMsb_bytesBE] at h1
    rw [← h1]
    simp [Standards.natOfBitsMsb, Standards.bitsMsb, Standards.natOfBitsLsb_bitsLsb]
  apply BitVec.eq_of_toNat_eq
  rw [hnat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

private theorem rfc9846_opaqueRead_encode_append {floor ceiling : Nat}
    (x : Standards.Rfc9846.Opaque floor ceiling) (rest : Standards.Bytes) :
    Standards.Rfc9846.Opaque.read floor ceiling (x.encode ++ rest) = some (x, rest) := by
  let n := Standards.natOfBytesBE
    (Standards.bytesBE (n := Standards.Rfc9846.width ceiling)
      (.ofNatLT x.val.length (Standards.Rfc9846.lt_width x.2.2))).toList
  have hnat : n = x.val.length := by
    dsimp only [n]
    have h1 := Standards.natOfBitsMsb_bitsOfBytesMsb
      (Standards.bytesBE (n := Standards.Rfc9846.width ceiling)
        (.ofNatLT x.val.length (Standards.Rfc9846.lt_width x.2.2))).toList
    rw [Standards.bitsOfBytesMsb_bytesBE] at h1
    rw [← h1]
    simp [Standards.natOfBitsMsb, Standards.bitsMsb, Standards.natOfBitsLsb_bitsLsb]
  let xv : Vector Standards.Byte n := (Vector.mk x.val.toArray (by simp)).cast hnat.symm
  have hxv : xv.toList = x.val := by simp [xv]
  have hfx : Standards.Rfc9846.fixed n (x.val ++ rest) = some (xv, rest) := by
    have h := rfc9846_fixed_append xv rest
    rwa [hxv] at h
  simp only [Standards.Rfc9846.Opaque.encode, List.append_assoc, Standards.Rfc9846.Opaque.read,
    StateT.bind, Bind.bind, Pure.pure, rfc9846_fixed_append, Option.bind_some]
  change ((Standards.Rfc9846.fixed n (x.val ++ rest)).bind fun a =>
    (if h : floor ≤ n ∧ n ≤ ceiling then
      StateT.pure ⟨a.1.toList, by simpa [hnat] using h⟩
    else failure) a.2) = some (x, rest)
  rw [hfx, Option.bind_some]
  split_ifs with hcond
  · simp only [StateT.pure, Pure.pure, Option.some.injEq, Prod.mk.injEq, and_true]
    exact Subtype.ext hxv
  · exfalso
    rw [hnat] at hcond
    exact hcond x.2

/-- `Standards.Rfc9846.Handshake.read` parses `frameHandshakeMessage` back to the exact
`Standards.Rfc9846.Handshake` record (RFC 9846 Section 4). -/
theorem rfc9846_handshakeRead_frameHandshakeMessage (ty : TLS13HandshakeType)
    (body : List Cslib.Crypto.Byte) (h : body.length ≤ 2 ^ 24 - 1) :
    (frameHandshakeMessage ty body).bind (fun bs =>
      Standards.Rfc9846.decode Standards.Rfc9846.Handshake.read (toStdBytes bs)) =
      some ⟨toStdHandshakeType ty, ⟨toStdBytes body, by simp; omega⟩⟩ := by
  have heq := frameHandshakeMessage_eq_rfc9846 ty body h
  obtain ⟨bs, hbs, hstd⟩ := Option.map_eq_some_iff.mp heq
  rw [hbs, Option.bind_some, hstd]
  unfold Standards.Rfc9846.decode Standards.Rfc9846.Handshake.read Standards.Rfc9846.Handshake.encode
  have h1 : [toStdHandshakeType ty] =
      (Standards.bytesBE (n := 1) (toStdHandshakeType ty)).toList := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [List.getElem_cons_zero, Vector.getElem_toList, getElem_bytesBE]
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h1]
  simp only [StateT.bind, StateT.pure, Bind.bind, Pure.pure,
    rfc9846_number_bytesBE_append, Option.bind_some]
  have hop := rfc9846_opaqueRead_encode_append (floor := 0) (ceiling := 2 ^ 24 - 1)
    ⟨toStdBytes body, by simp; omega⟩ []
  simp only [List.append_nil] at hop
  rw [hop]
  rfl

/-- Map `EndpointRole` to `Standards.Rfc9846.Sender`. -/
def toStdSender : EndpointRole → Standards.Rfc9846.Sender
  | .client => .client
  | .server => .server

/-- Exact RFC 9846 Section 4.5.2 `CertificateVerify` signing content equivalence for both
client and server roles. -/
theorem roleCertVerifyInput_eq_rfc9846_covered (H : Standards.Hash)
    (role : EndpointRole) (digest : Vector Standards.Byte H.L) :
    toStdBytes (roleCertVerifyInput role (fromStdBytes digest.toList)) =
      Standards.Rfc9846.covered H (toStdSender role) digest := by
  cases role <;>
    simp [roleCertVerifyInput, certVerifyContextBytes, toStdSender, Standards.Rfc9846.covered,
      Standards.Rfc9846.contextString, toStdBytes_asciiBytes, toStdByte]

/-- Exact RFC 9846 Section 4.5.2 server `CertificateVerify` signing content equivalence for
`TLS13Core.certVerifyInput`. -/
theorem certVerifyInput_eq_rfc9846_covered_server (H : Standards.Hash)
    (digest : Vector Standards.Byte H.L) :
    toStdBytes (certVerifyInput (fromStdBytes digest.toList)) =
      Standards.Rfc9846.covered H .server digest := by
  rw [← roleCertVerifyInput_server]
  exact roleCertVerifyInput_eq_rfc9846_covered H .server digest

/-- Build a 1-RTT server-authenticated non-HRR `Standards.Rfc9846.MainHandshake` from the 6
encoded handshake messages `(ch, sh, ee, cert, cv, fin)`. -/
def mk1RTTMainHandshake (ch sh ee cert cv fin : Standards.Bytes) :
    Standards.Rfc9846.MainHandshake
  | .ClientHello1 => some ch
  | .ServerHello => some sh
  | .EncryptedExtensions => some ee
  | .server_Certificate => some cert
  | .server_CertificateVerify => some cv
  | .server_Finished => some fin
  | _ => none

private theorem mk1RTTMainHandshake_upTo_SH (ch sh ee cert cv fin : Standards.Bytes) :
    (mk1RTTMainHandshake ch sh ee cert cv fin).upTo .ServerHello = [ch, sh] := rfl

private theorem mk1RTTMainHandshake_ctx_Server (ch sh ee cert cv fin : Standards.Bytes) :
    Standards.Rfc9846.Handshake_Context (mk1RTTMainHandshake ch sh ee cert cv fin) .Server =
      [ch, sh, ee] := rfl

private theorem mk1RTTMainHandshake_upTo_sFin (ch sh ee cert cv fin : Standards.Bytes) :
    (mk1RTTMainHandshake ch sh ee cert cv fin).upTo .server_Finished =
      [ch, sh, ee, cert, cv, fin] := rfl

/-- Exact RFC 9846 Section 4.1 transcript framing agreement for `TLS13WireFormat` on a 1-RTT
non-HRR handshake (when `¬ isHelloRetryRequest sh`). -/
theorem tls13WireFormat_transcripts_eq_rfc9846
    {G R Aux Sig K : Type} (W : TLS13WireFormat G R Aux Sig K)
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (t : TLS13FullTranscript G R Aux Sig K)
    (ch sh ee cert cv fin : Standards.Bytes)
    (hch : ch = toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
    (hsh : sh = toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
    (hee : ee = toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
    (hcert : cert = toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
    (hcv : cv = toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
    (hfin : fin = toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))
    (hNoHRR : Standards.Rfc9846.isHelloRetryRequest sh = false)
    (hFitsFull : Standards.Rfc9846.Fits H ((mk1RTTMainHandshake ch sh ee cert cv fin).upTo .server_Finished)) :
    let M := mk1RTTMainHandshake ch sh ee cert cv fin
    toStdBytes (W.encodeHsTranscript t.fin.cv.ch t.fin.cv.sh) =
      Standards.Rfc9846.transcript H (M.upTo .ServerHello) (by
        simp only [M, mk1RTTMainHandshake_upTo_sFin, mk1RTTMainHandshake_upTo_SH,
          Standards.Rfc9846.Fits, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_append] at hFitsFull ⊢
        omega) ∧
    toStdBytes (W.encodeCVTranscript t.fin.cv) =
      Standards.Rfc9846.transcript H (Standards.Rfc9846.Handshake_Context M .Server ++ [cert]) (by
        simp only [M, mk1RTTMainHandshake_upTo_sFin, mk1RTTMainHandshake_ctx_Server,
          Standards.Rfc9846.Fits, List.cons_append, List.nil_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.length_append] at hFitsFull ⊢
        omega) ∧
    toStdBytes (W.encodeFinTranscript t.fin) =
      Standards.Rfc9846.transcript H (Standards.Rfc9846.Handshake_Context M .Server ++ [cert, cv]) (by
        simp only [M, mk1RTTMainHandshake_upTo_sFin, mk1RTTMainHandshake_ctx_Server,
          Standards.Rfc9846.Fits, List.cons_append, List.nil_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.length_append] at hFitsFull ⊢
        omega) ∧
    toStdBytes (W.encodeFullTranscript t) =
      Standards.Rfc9846.transcript H (M.upTo .server_Finished) hFitsFull := by
  subst hch hsh hee hcert hcv hfin
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mk1RTTMainHandshake_upTo_SH, Standards.Rfc9846.transcript, hNoHRR,
      Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      TLS13WireFormat.encodeHsTranscript, toStdBytes_append]
  · simp only [mk1RTTMainHandshake_ctx_Server, List.cons_append, List.nil_append,
      Standards.Rfc9846.transcript, hNoHRR, Bool.false_eq_true, ↓reduceIte, List.flatten_cons,
      List.flatten_nil, List.append_nil, TLS13WireFormat.encodeCVTranscript,
      TLS13WireFormat.encodeHsTranscript, toStdBytes_append, List.append_assoc]
  · simp only [mk1RTTMainHandshake_ctx_Server, List.cons_append, List.nil_append,
      Standards.Rfc9846.transcript, hNoHRR, Bool.false_eq_true, ↓reduceIte, List.flatten_cons,
      List.flatten_nil, List.append_nil, TLS13WireFormat.encodeFinTranscript,
      TLS13WireFormat.encodeCVTranscript, TLS13WireFormat.encodeHsTranscript,
      toStdBytes_append, List.append_assoc]
  · simp only [mk1RTTMainHandshake_upTo_sFin, Standards.Rfc9846.transcript, hNoHRR,
      Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
      TLS13WireFormat.encodeFullTranscript, TLS13WireFormat.encodeFinTranscript,
      TLS13WireFormat.encodeCVTranscript, TLS13WireFormat.encodeHsTranscript,
      toStdBytes_append, List.append_assoc]

/-- Generic RFC 9846 Section 4.1 `Transcript-Hash` agreement on `TLS13WireFormat` for any hash
satisfying `HashAgrees hFun H`. -/
theorem hash_tls13WireFormat_eq_rfc9846_Transcript_Hash
    {G R Aux Sig K : Type} (W : TLS13WireFormat G R Aux Sig K)
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hFun : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte) (hHash : HashAgrees hFun H)
    (t : TLS13FullTranscript G R Aux Sig K)
    (hNoHRR : Standards.Rfc9846.isHelloRetryRequest
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh))) = false)
    (hFitsFull : Standards.Rfc9846.Fits H
      ((mk1RTTMainHandshake
        (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
        (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
        (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
        (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
        (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
        (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))).upTo
          .server_Finished)) :
    let M := mk1RTTMainHandshake
      (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
      (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
      (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
      (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
      (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))
    toStdBytes (hFun (W.encodeFullTranscript t)) =
      (Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsFull).toList := by
  intro M
  have htr : toStdBytes (W.encodeFullTranscript t) =
      Standards.Rfc9846.transcript H (M.upTo .server_Finished) hFitsFull :=
    (tls13WireFormat_transcripts_eq_rfc9846 W H t
      _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hNoHRR hFitsFull).2.2.2
  have htrLen := Standards.Rfc9846.length_transcript H (M.upTo .server_Finished) hFitsFull
  have hlen : (toStdBytes (W.encodeFullTranscript t)).length < H.max := by
    rw [htr]
    exact Nat.lt_of_le_of_lt htrLen hFitsFull
  rw [hHash (W.encodeFullTranscript t) hlen]
  unfold Standards.Rfc9846.Transcript_Hash
  congr 1
  have hcongr : ∀ {a b : Standards.Bytes} (e : a = b) (ha : a.length < H.max),
      H a ha = H b (e ▸ ha) := by
    intro a b e ha; subst e; rfl
  exact hcongr htr hlen

/-- Unconditional SHA-256 `Transcript-Hash` agreement on `TLS13WireFormat` (RFC 9846 Section 4.1). -/
theorem sha256_tls13WireFormat_eq_rfc9846_Transcript_Hash
    {G R Aux Sig K : Type} (W : TLS13WireFormat G R Aux Sig K)
    (t : TLS13FullTranscript G R Aux Sig K)
    (hNoHRR : Standards.Rfc9846.isHelloRetryRequest
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh))) = false)
    (hFitsFull : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes
      ((mk1RTTMainHandshake
        (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
        (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
        (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
        (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
        (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
        (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))).upTo
          .server_Finished)) :
    let M := mk1RTTMainHandshake
      (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
      (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
      (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
      (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
      (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))
    toStdBytes (SHA2.sha256Bytes (W.encodeFullTranscript t)) =
      (Standards.Rfc9846.Transcript_Hash Standards.Fips180.SHA256.bytes
        (M.upTo .server_Finished) hFitsFull).toList :=
  hash_tls13WireFormat_eq_rfc9846_Transcript_Hash W Standards.Fips180.SHA256.bytes
    SHA2.sha256Bytes sha256Bytes_hashAgrees t hNoHRR hFitsFull

/-- Exact RFC 9846 Section 4.1 transcript framing agreement for `HybridWireFormat` on a 1-RTT
non-HRR hybrid handshake. -/
theorem hybridWireFormat_transcripts_eq_rfc9846
    {PQPK PQCT G R Aux Sig K : Type} (W : HybridWireFormat PQPK PQCT G R Aux Sig K)
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (t : HybridFullTranscript PQPK PQCT G R Aux Sig K)
    (hNoHRR : Standards.Rfc9846.isHelloRetryRequest
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh))) = false)
    (hFitsFull : Standards.Rfc9846.Fits H
      ((mk1RTTMainHandshake
        (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
        (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
        (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
        (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
        (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
        (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))).upTo
          .server_Finished)) :
    let M := mk1RTTMainHandshake
      (toStdBytes (frameHandshakeMessageBytes .clientHello (W.encodeCH t.fin.cv.ch)))
      (toStdBytes (frameHandshakeMessageBytes .serverHello (W.encodeSH t.fin.cv.sh)))
      (toStdBytes (frameHandshakeMessageBytes .encryptedExtensions (W.encodeAux t.fin.cv.ee)))
      (toStdBytes (frameHandshakeMessageBytes .certificate (W.encodeAux t.fin.cv.cert)))
      (toStdBytes (frameHandshakeMessageBytes .certificateVerify (W.encodeSig t.fin.certVerify)))
      (toStdBytes (frameHandshakeMessageBytes .finished (W.encodeTag t.finished)))
    toStdBytes (W.encodeFullTranscript t) =
      Standards.Rfc9846.transcript H (M.upTo .server_Finished) hFitsFull := by
  simp only [mk1RTTMainHandshake_upTo_sFin, Standards.Rfc9846.transcript, hNoHRR,
    Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil,
    HybridWireFormat.encodeFullTranscript, HybridWireFormat.encodeFinTranscript,
    HybridWireFormat.encodeCVTranscript, HybridWireFormat.encodeHsTranscript,
    toStdBytes_append, List.append_assoc]

/-- ECH extension type constants in `ECH/Spec.lean` match RFC 9846 Section 4.3 Table 1. -/
theorem echExtensionTypes_eq_rfc9846 :
    BitVec.ofNat 16 ECH.echVersion = Standards.Rfc9846.ExtensionType.encrypted_client_hello ∧
    BitVec.ofNat 16 ECH.echOuterExtensionsType =
      Standards.Rfc9846.ExtensionType.ech_outer_extensions := by
  decide

/-- Exact RFC 9846 Section 4.3 `Extension` wire encoding equivalence for `ECH.encodeTLSExtension`. -/
theorem encodeTLSExtension_eq_rfc9846 (e : ECH.TLSExtension)
    (hty : e.extType < 2 ^ 16) (hd : e.data.length ≤ 2 ^ 16 - 1) :
    (ECH.encodeTLSExtension e).map toStdBytes =
      some (Standards.Rfc9846.Extension.encode
        ⟨BitVec.ofNatLT e.extType hty, ⟨toStdBytes e.data, by simp; omega⟩⟩) := by
  have hty' := toStdBytes_i2osp_eq_bytesBE 2 e.extType (by omega)
  obtain ⟨tb, htb, htbStd⟩ := Option.map_eq_some_iff.mp hty'
  have hd' := toStdBytes_lenPrefixed_eq_opaqueEncode e.data hd
  obtain ⟨db, hdb, hdbStd⟩ := Option.map_eq_some_iff.mp hd'
  simp only [ECH.encodeTLSExtension, Option.bind_eq_bind, Option.pure_def, htb, hdb,
    Option.bind_some, Option.map_some, toStdBytes_append, htbStd, hdbStd,
    Standards.Rfc9846.Extension.encode]

/-- Exact RFC 9846 Section 4.2.3 `ServerHello.random` tail overwrite equivalence for
`ECH.overwriteServerRandomTail`. -/
theorem overwriteServerRandomTail_eq_rfc9846_overwrite
    (r : Standards.Rfc9846.Random) (last : Vector Standards.Byte 8) :
    (ECH.overwriteServerRandomTail (fromStdBytes r.toList) (fromStdBytes last.toList)).map
        toStdBytes =
      some (Standards.Rfc9846.overwrite r last).toList := by
  simp only [ECH.overwriteServerRandomTail, length_fromStdBytes, Vector.length_toList, and_self,
    ↓reduceIte, Option.map_some, toStdBytes_append, toStdBytes_take, toStdBytes_fromStdBytes,
    Option.some.injEq, Standards.Rfc9846.overwrite, vec_toList_append, Standards.first]
  simp

private theorem rfc9846_elements_append {α : Type} (T : Standards.Rfc9846.Reader α)
    (enc : α → Standards.Bytes)
    (hstep : ∀ a rest, T (enc a ++ rest) = some (a, rest))
    (hpos : ∀ a, 0 < (enc a).length) (xs : List α) :
    Standards.Rfc9846.elements T (xs.flatMap enc) = some xs := by
  induction xs with
  | nil =>
    unfold Standards.Rfc9846.elements
    simp
  | cons a xs ih =>
    have hne : enc a ++ xs.flatMap enc ≠ [] := by
      intro h0
      have hlen : (enc a).length + (xs.flatMap enc).length = 0 := by
        simpa [List.length_append] using congrArg List.length h0
      have hp := hpos a
      omega
    have hlt : (xs.flatMap enc).length < (enc a ++ xs.flatMap enc).length := by
      have := hpos a; simp; omega
    rw [List.flatMap_cons]
    unfold Standards.Rfc9846.elements
    simp only [hne, ↓reduceIte, Bind.bind, Pure.pure, hstep a, Option.bind_some, hlt, ih]

private theorem rfc9846_extensionRead_encode_append (e : Standards.Rfc9846.Extension)
    (rest : Standards.Bytes) :
    Standards.Rfc9846.Extension.read (e.encode ++ rest) = some (e, rest) := by
  simp only [Standards.Rfc9846.Extension.encode, List.append_assoc,
    Standards.Rfc9846.Extension.read, StateT.bind, StateT.pure, Bind.bind, Pure.pure,
    rfc9846_number_bytesBE_append, rfc9846_opaqueRead_encode_append, Option.bind_some]

private theorem encodeListWith_tlsExt_eq (exts : List ECH.TLSExtension)
    (stdExts : List Standards.Rfc9846.Extension)
    (hexts : exts.mapM (fun e => (ECH.encodeTLSExtension e).map toStdBytes) =
      some (stdExts.map Standards.Rfc9846.Extension.encode)) :
    (ECH.encodeListWith ECH.encodeTLSExtension exts).map toStdBytes =
      some (stdExts.flatMap Standards.Rfc9846.Extension.encode) := by
  induction exts generalizing stdExts with
  | nil =>
    cases stdExts with
    | nil => rfl
    | cons _ _ =>
      simp only [List.mapM_nil, Pure.pure, List.map_cons, Option.some.injEq] at hexts
      cases hexts
  | cons e es ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hexts
    obtain ⟨be, ⟨eb, heb, hbe⟩, rest, hrest, hcons⟩ := hexts
    cases stdExts with
    | nil => cases hcons
    | cons se ses =>
      simp only [List.map_cons, List.cons.injEq] at hcons
      obtain ⟨hhead, htail⟩ := hcons
      have hih := ih ses (htail ▸ hrest)
      obtain ⟨bs, hbs, hstd⟩ := Option.map_eq_some_iff.mp hih
      simp [ECH.encodeListWith, heb, hbs, hbe, hhead, hstd]

/-- Exact RFC 9846 Section 4.2.2 `ClientHello` parsing equivalence between
`ECH.encodeClientHelloBody` and `Standards.Rfc9846.ClientHello.read` on every valid RFC 9846
`ClientHello` (`legacy_version = 0x0303`, `cipher_suites` of even length `2..2^16-2`, and
`extensions` of total encoded length `7..2^16-1`). -/
theorem rfc9846_clientHelloRead_encodeClientHelloBody
    (ch : ECH.TLSClientHelloBody)
    (hver : ch.legacyVersion = [0x03, 0x03])
    (hrnd : ch.random.length = 32)
    (hsid : ch.legacySessionId.length ≤ 32)
    (hcm : 1 ≤ ch.legacyCompressionMethods.length ∧ ch.legacyCompressionMethods.length ≤ 255)
    (suites : List (Vector Standards.Byte 2))
    (hsuites : toStdBytes ch.cipherSuites = suites.flatMap Vector.toList)
    (hsuitesLen : 2 ≤ ch.cipherSuites.length ∧ ch.cipherSuites.length ≤ 2 ^ 16 - 2)
    (stdExts : List Standards.Rfc9846.Extension)
    (hexts : ch.extensions.mapM (fun e => (ECH.encodeTLSExtension e).map toStdBytes) =
      some (stdExts.map Standards.Rfc9846.Extension.encode))
    (hextsLen : 7 ≤ (stdExts.flatMap Standards.Rfc9846.Extension.encode).length ∧
      (stdExts.flatMap Standards.Rfc9846.Extension.encode).length ≤ 2 ^ 16 - 1) :
    (ECH.encodeClientHelloBody ch).bind (fun bs =>
      Standards.Rfc9846.decode Standards.Rfc9846.ClientHello.read (toStdBytes bs)) =
      some ⟨0x0303, Vector.mk (toStdBytes ch.random).toArray (by simp [hrnd]),
        ⟨toStdBytes ch.legacySessionId, by simp; omega⟩, suites,
        ⟨toStdBytes ch.legacyCompressionMethods, by simp; omega⟩, stdExts⟩ := by
  have hencList := encodeListWith_tlsExt_eq ch.extensions stdExts hexts
  obtain ⟨extsRaw, hextsRaw, hextsRawStd⟩ := Option.map_eq_some_iff.mp hencList
  have hextsRawLen : extsRaw.length ≤ 2 ^ 16 - 1 := by
    have := congrArg List.length hextsRawStd
    simp only [length_toStdBytes] at this
    omega
  have hsidEnc := toStdBytes_frameOpaque1_eq_opaqueEncode ch.legacySessionId (by omega)
  obtain ⟨sidB, hsidB, hsidBStd⟩ := Option.map_eq_some_iff.mp hsidEnc
  have hcsEnc := toStdBytes_lenPrefixed_eq_opaqueEncode ch.cipherSuites (by omega)
  obtain ⟨csB, hcsB, hcsBStd⟩ := Option.map_eq_some_iff.mp hcsEnc
  have hcmEnc := toStdBytes_frameOpaque1_eq_opaqueEncode ch.legacyCompressionMethods hcm.2
  obtain ⟨cmB, hcmB, hcmBStd⟩ := Option.map_eq_some_iff.mp hcmEnc
  have hextsFEnc := toStdBytes_lenPrefixed_eq_opaqueEncode extsRaw hextsRawLen
  obtain ⟨extsFB, hextsFB, hextsFBStd⟩ := Option.map_eq_some_iff.mp hextsFEnc
  have hcsNonEmpty : ch.cipherSuites.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h0; simp [h0] at hsuitesLen
  have hcmNonEmpty : ch.legacyCompressionMethods.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h0; simp [h0] at hcm
  have hbody : ECH.encodeClientHelloBody ch =
      some (ch.legacyVersion ++ ch.random ++ sidB ++ csB ++ cmB ++ extsFB) := by
    simp [ECH.encodeClientHelloBody, hver, hrnd, show ¬ 32 < ch.legacySessionId.length by omega,
      hcsNonEmpty, hcmNonEmpty, hsidB, hcsB, hcmB, hextsRaw, hextsFB]
  rw [hbody, Option.bind_some]
  have hverStd : toStdBytes ch.legacyVersion = (Standards.bytesBE (n := 2) (0x0303 : BitVec 16)).toList := by
    rw [hver]
    have h := toStdBytes_i2osp_eq_bytesBE 2 0x0303 (by decide)
    have h2 : Cslib.Crypto.i2osp 2 0x0303 = some [0x03, 0x03] := by decide
    rw [h2] at h
    exact Option.some.inj h
  have hrndVec : toStdBytes ch.random =
      (Vector.mk (n := 32) (toStdBytes ch.random).toArray (by simp [hrnd])).toList := by simp
  have hsidOp : toStdBytes sidB =
      Standards.Rfc9846.Opaque.encode (floor := 0) (ceiling := 32)
        ⟨toStdBytes ch.legacySessionId, by simp; omega⟩ := by
    rw [hsidBStd]
    have hw : Standards.Rfc9846.width 255 = Standards.Rfc9846.width 32 := by decide
    simp only [Standards.Rfc9846.Opaque.encode]
    congr 1
  have hcsOp : toStdBytes csB =
      Standards.Rfc9846.Opaque.encode (floor := 2) (ceiling := 2 ^ 16 - 2)
        ⟨toStdBytes ch.cipherSuites, by simp; omega⟩ := by
    rw [hcsBStd]
    have hw : Standards.Rfc9846.width (2 ^ 16 - 1) = Standards.Rfc9846.width (2 ^ 16 - 2) := by
      decide
    simp only [Standards.Rfc9846.Opaque.encode]
    congr 1
  have hcmOp : toStdBytes cmB =
      Standards.Rfc9846.Opaque.encode (floor := 1) (ceiling := 2 ^ 8 - 1)
        ⟨toStdBytes ch.legacyCompressionMethods, by simp; omega⟩ := hcmBStd
  have hextsOp : toStdBytes extsFB =
      Standards.Rfc9846.Opaque.encode (floor := 7) (ceiling := 2 ^ 16 - 1)
        ⟨stdExts.flatMap Standards.Rfc9846.Extension.encode, hextsLen⟩ := by
    rw [hextsFBStd]
    simp only [Standards.Rfc9846.Opaque.encode, hextsRawStd]
  simp only [toStdBytes_append, List.append_assoc, hverStd, hsidOp, hcsOp, hcmOp, hextsOp]
  conv_lhs => rw [hrndVec]
  unfold Standards.Rfc9846.decode Standards.Rfc9846.ClientHello.read Standards.Rfc9846.constant
    Standards.Rfc9846.vector
  simp only [StateT.bind, StateT.pure, Bind.bind, Pure.pure,
    rfc9846_number_bytesBE_append, ↓reduceIte, rfc9846_fixed_append,
    rfc9846_opaqueRead_encode_append, Option.bind_some]
  have hsuitesEl : Standards.Rfc9846.elements (Standards.Rfc9846.fixed 2)
      (toStdBytes ch.cipherSuites) = some suites := by
    rw [hsuites]
    exact rfc9846_elements_append (Standards.Rfc9846.fixed 2) Vector.toList
      (fun v rest => rfc9846_fixed_append v rest) (fun v => by simp) suites
  have hextsEl : Standards.Rfc9846.elements Standards.Rfc9846.Extension.read
      (stdExts.flatMap Standards.Rfc9846.Extension.encode) = some stdExts :=
    rfc9846_elements_append Standards.Rfc9846.Extension.read Standards.Rfc9846.Extension.encode
      rfc9846_extensionRead_encode_append
      (fun e => by simp [Standards.Rfc9846.Extension.encode]) stdExts
  have htail := rfc9846_opaqueRead_encode_append (floor := 7) (ceiling := 2 ^ 16 - 1)
    ⟨stdExts.flatMap Standards.Rfc9846.Extension.encode, hextsLen⟩ []
  simp only [List.append_nil] at htail
  have hlift : ∀ {α : Type} (a : α) (s : Standards.Bytes),
      (liftM (m := Option) (n := Standards.Rfc9846.Reader) (some a)) s = some (a, s) :=
    fun _ _ => rfl
  simp only [hsuitesEl, hlift, Option.bind_some, rfc9846_opaqueRead_encode_append, htail,
    hextsEl, ↓reduceIte]

/-! ## Section 3: RFC 9846 `HkdfLabel`, `HKDF-Expand-Label`, `Derive-Secret`, and SHA-256 Key Schedule -/

/-- `TLS13PQHybrid.encodeHkdfLabel` and `ECH.hkdfLabel` are unconditionally equal on all inputs. -/
theorem encodeHkdfLabel_eq_ech_hkdfLabel (outLen : Nat) (label context : List Cslib.Crypto.Byte) :
    TLS13PQHybrid.encodeHkdfLabel outLen label context = ECH.hkdfLabel label context outLen := by
  have hf : ∀ bs : List Cslib.Crypto.Byte,
      (Cslib.Crypto.i2osp 1 bs.length).map (· ++ bs) = ECH.frameOpaque1 bs := by
    intro bs
    by_cases h : bs.length < 256
    · simp only [Cslib.Crypto.i2osp, ECH.frameOpaque1, h, pow_zero, Nat.mod_one,
        Nat.div_one, ↓reduceIte, ↓reduceDIte, Option.map_some, List.cons_append, List.nil_append,
        Option.some.injEq, List.cons.injEq, and_true]
      exact Fin.ext (Nat.mod_eq_of_lt h)
    · simp [Cslib.Crypto.i2osp, ECH.frameOpaque1, h]
  simp only [TLS13PQHybrid.encodeHkdfLabel, ECH.hkdfLabel, Bind.bind, Pure.pure]
  have hpre : TLS13PQHybrid.tls13LabelPrefix = ECH.tls13LabelPrefix := rfl
  rw [hpre, ← hf (ECH.tls13LabelPrefix ++ label), ← hf context]
  cases Cslib.Crypto.i2osp 2 outLen with
  | none => rfl
  | some lenB =>
    cases Cslib.Crypto.i2osp 1 (ECH.tls13LabelPrefix ++ label).length with
    | none => rfl
    | some lblLenB =>
      cases Cslib.Crypto.i2osp 1 context.length with
      | none => rfl
      | some ctxLenB => simp [List.append_assoc]

/-- Exact RFC 9846 Section 7.1 `HkdfLabel` wire encoding equivalence on the full RFC 9846 domain
(`outLen < 2^16`, `1 ≤ label.length ≤ 249`, `context.length ≤ 255`). -/
theorem encodeHkdfLabel_eq_rfc9846 (outLen : Nat) (label context : List Cslib.Crypto.Byte)
    (hLen : outLen < 2 ^ 16) (hLbl : 1 ≤ label.length ∧ label.length ≤ 249)
    (hCtx : context.length ≤ 255) :
    (TLS13PQHybrid.encodeHkdfLabel outLen label context).map toStdBytes =
      some (Standards.Rfc9846.HkdfLabel.encode
        (Standards.Rfc9846.hkdfLabel
          ⟨toStdBytes label, by simp; omega⟩
          ⟨toStdBytes context, by simp; omega⟩
          outLen hLen)) := by
  rw [encodeHkdfLabel_eq_ech_hkdfLabel]
  have hlen := toStdBytes_i2osp_eq_bytesBE 2 outLen (by omega)
  obtain ⟨lenB, hlenB, hlenStd⟩ := Option.map_eq_some_iff.mp hlen
  have hfl := toStdBytes_frameOpaque1_eq_opaqueEncode (ECH.tls13LabelPrefix ++ label)
    (by simp [ECH.tls13LabelPrefix, Cslib.Crypto.asciiBytes]; omega)
  obtain ⟨flB, hflB, hflStd⟩ := Option.map_eq_some_iff.mp hfl
  have hctx := toStdBytes_frameOpaque1_eq_opaqueEncode context hCtx
  obtain ⟨ctxB, hctxB, hctxStd⟩ := Option.map_eq_some_iff.mp hctx
  have hLenBE :
      (Standards.bytesBE (n := 2) (BitVec.ofNatLT outLen (by rw [pow2_8_eq_256]; omega))).toList =
      (Standards.bytesBE (n := 2) (BitVec.ofNatLT outLen hLen)).toList :=
    bytesBE_toList_congr rfl _ _ (by simp)
  have hPre : toStdBytes ECH.tls13LabelPrefix = Standards.Rfc8032.ascii "tls13 " := by
    simp [ECH.tls13LabelPrefix, toStdBytes_asciiBytes]
  simp only [ECH.hkdfLabel, Bind.bind, Pure.pure, hlenB, hflB, hctxB, Option.bind_some,
    Option.map_some, toStdBytes_append, hlenStd, hflStd, hctxStd, Option.some.injEq,
    Standards.Rfc9846.HkdfLabel.encode, Standards.Rfc9846.hkdfLabel,
    Standards.Rfc9846.Opaque.encode]
  rw [hLenBE]
  simp only [hPre]

/-- Exact RFC 9846 Section 7.1 `HkdfLabel` equivalence for `ECH.hkdfLabel`. -/
theorem ech_hkdfLabel_eq_rfc9846 (label context : List Cslib.Crypto.Byte) (outLen : Nat)
    (hLen : outLen < 2 ^ 16) (hLbl : 1 ≤ label.length ∧ label.length ≤ 249)
    (hCtx : context.length ≤ 255) :
    (ECH.hkdfLabel label context outLen).map toStdBytes =
      some (Standards.Rfc9846.HkdfLabel.encode
        (Standards.Rfc9846.hkdfLabel
          ⟨toStdBytes label, by simp; omega⟩
          ⟨toStdBytes context, by simp; omega⟩
          outLen hLen)) := by
  rw [← encodeHkdfLabel_eq_ech_hkdfLabel]
  exact encodeHkdfLabel_eq_rfc9846 outLen label context hLen hLbl hCtx

/-- Generic RFC 9846 Section 7.1 `HKDF-Expand-Label` equivalence for `ECH.hkdfExpandLabel`
parameterized by any byte-level `expand` matching `Standards.Rfc5869.HKDF_Expand H` (e.g.,
SHA-256 or SHA-384). -/
theorem ech_hkdfExpandLabel_eq_rfc9846_generic
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (expand : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → Nat → Option (List Cslib.Crypto.Byte))
    (hExpand : ∀ (prk info : List Cslib.Crypto.Byte) (L : Nat)
      (hL : H.L ≤ (toStdBytes prk).length ∧ L ≤ 255 * H.L)
      (h : (toStdBytes prk).length < H.max ∧ H.B + H.L + (toStdBytes info).length + 1 < H.max),
      (expand prk info L).map toStdBytes =
        some (Standards.Rfc5869.HKDF_Expand H (toStdBytes prk) (toStdBytes info) L hL h).toList)
    (secret : Standards.Rfc9846.Secret H) (lbl : Standards.Rfc9846.Label)
    (ctx : Standards.Rfc9846.Opaque 0 255) (outLen : Nat) (hLen : outLen ≤ 255 * H.L) :
    (ECH.hkdfExpandLabel expand (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen).map toStdBytes =
      some (Standards.Rfc9846.HKDF_Expand_Label H secret lbl ctx outLen hLen).toList := by
  have hsizes := Standards.Rfc9846.SuiteHash.sizes (Hash := H)
  have hHsizes := H.sizes
  have hLen16 : outLen < 2 ^ 16 := by omega
  have hLblBounds : 1 ≤ (fromStdBytes lbl.val).length ∧ (fromStdBytes lbl.val).length ≤ 249 := by
    simpa using lbl.2
  have hCtxBounds : (fromStdBytes ctx.val).length ≤ 255 := by
    simpa using ctx.2.2
  have hinfoEq := ech_hkdfLabel_eq_rfc9846 (fromStdBytes lbl.val) (fromStdBytes ctx.val)
    outLen hLen16 hLblBounds hCtxBounds
  obtain ⟨info, hinfo, hinfoStd⟩ := Option.map_eq_some_iff.mp hinfoEq
  have hlblSub : (⟨toStdBytes (fromStdBytes lbl.val), by simp; omega⟩ :
      Standards.Rfc9846.Label) = lbl := Subtype.ext (by simp)
  have hctxSub : (⟨toStdBytes (fromStdBytes ctx.val), by simp; omega⟩ :
      Standards.Rfc9846.Opaque 0 255) = ctx := Subtype.ext (by simp)
  rw [hlblSub, hctxSub] at hinfoStd
  unfold ECH.hkdfExpandLabel Standards.Rfc9846.HKDF_Expand_Label
  rw [hinfo, Option.bind_some]
  have hInfoLen : (toStdBytes info).length ≤ 514 := by
    rw [hinfoStd]
    exact Standards.Rfc9846.HkdfLabel.length_encode _
  have hL : H.L ≤ (toStdBytes (fromStdBytes secret.toList)).length ∧ outLen ≤ 255 * H.L := by
    simp [hLen]
  have hDom : (toStdBytes (fromStdBytes secret.toList)).length < H.max ∧
      H.B + H.L + (toStdBytes info).length + 1 < H.max := by
    simp only [toStdBytes_fromStdBytes, Vector.length_toList]
    omega
  rw [hExpand (fromStdBytes secret.toList) info outLen hL hDom]
  congr 2
  have hcongr : ∀ {p1 p2 i1 i2 : Standards.Bytes} (ep : p1 = p2) (ei : i1 = i2) (hp1 : _) (hd1 : _),
      Standards.Rfc5869.HKDF_Expand H p1 i1 outLen hp1 hd1 =
        Standards.Rfc5869.HKDF_Expand H p2 i2 outLen (ep ▸ hp1) (ep ▸ ei ▸ hd1) := by
    intro p1 p2 i1 i2 ep ei hp1 hd1; subst ep; subst ei; rfl
  exact hcongr (toStdBytes_fromStdBytes secret.toList) hinfoStd hL hDom

private theorem tls13ExpandLabelSHA256_eq_rfc9846_of_mac
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hL32 : H.L = 32)
    (hMac : MacAgrees HMAC.hmacSHA256Bytes H)
    (secret : Standards.Rfc9846.Secret H)
    (lbl : Standards.Rfc9846.Label)
    (ctx : Standards.Rfc9846.Opaque 0 255)
    (outLen : Nat) (hLen : outLen ≤ 255 * H.L) :
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen).map toStdBytes =
      some (Standards.Rfc9846.HKDF_Expand_Label H secret lbl ctx outLen hLen).toList := by
  have hEq : TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes secret.toList)
      (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen =
      ECH.hkdfExpandLabel HKDF.hkdfExpandSHA256 (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen := by
    unfold TLS13PQHybrid.tls13ExpandLabelSHA256 ECH.hkdfExpandLabel
    rw [encodeHkdfLabel_eq_ech_hkdfLabel]
  rw [hEq]
  refine ech_hkdfExpandLabel_eq_rfc9846_generic H HKDF.hkdfExpandSHA256 ?_ secret lbl ctx outLen hLen
  intro prk info L hL hDom
  have hExp : HKDF.hkdfExpandSHA256 prk info L =
      HKDF.hkdfExpandWith HMAC.hmacSHA256Bytes H.L prk info L := by
    simp [HKDF.hkdfExpandSHA256, hL32]
  rw [hExp]
  exact hkdfExpandWith_eq_some_rfc5869_HKDF_Expand H HMAC.hmacSHA256Bytes hMac prk info L hL hDom

/-- Unconditional RFC 9846 Section 7.1 `HKDF-Expand-Label` equivalence for SHA-256
(`TLS13PQHybrid.tls13ExpandLabelSHA256`), discharging SHA-256, HMAC, and HKDF end-to-end via
`SpecEquiv.HmacHkdf`. -/
theorem tls13ExpandLabelSHA256_eq_rfc9846
    (secret : Standards.Rfc9846.Secret Standards.Fips180.SHA256.bytes)
    (lbl : Standards.Rfc9846.Label)
    (ctx : Standards.Rfc9846.Opaque 0 255)
    (outLen : Nat) (hLen : outLen ≤ 255 * Standards.Fips180.SHA256.bytes.L) :
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen).map toStdBytes =
      some (Standards.Rfc9846.HKDF_Expand_Label Standards.Fips180.SHA256.bytes
        secret lbl ctx outLen hLen).toList :=
  tls13ExpandLabelSHA256_eq_rfc9846_of_mac Standards.Fips180.SHA256.bytes rfl
    (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) secret lbl ctx outLen hLen

/-- Unconditional RFC 9846 Section 7.1 `HKDF-Expand-Label` equivalence for
`ECH.hkdfExpandLabel HKDF.hkdfExpandSHA256`. -/
theorem ech_hkdfExpandLabel_sha256_eq_rfc9846
    (secret : Standards.Rfc9846.Secret Standards.Fips180.SHA256.bytes)
    (lbl : Standards.Rfc9846.Label)
    (ctx : Standards.Rfc9846.Opaque 0 255)
    (outLen : Nat) (hLen : outLen ≤ 255 * Standards.Fips180.SHA256.bytes.L) :
    (ECH.hkdfExpandLabel HKDF.hkdfExpandSHA256 (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen).map toStdBytes =
      some (Standards.Rfc9846.HKDF_Expand_Label Standards.Fips180.SHA256.bytes
        secret lbl ctx outLen hLen).toList := by
  have hEq : ECH.hkdfExpandLabel HKDF.hkdfExpandSHA256 (fromStdBytes secret.toList)
      (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen =
      TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes secret.toList)
        (fromStdBytes lbl.val) (fromStdBytes ctx.val) outLen := by
    unfold TLS13PQHybrid.tls13ExpandLabelSHA256 ECH.hkdfExpandLabel
    rw [encodeHkdfLabel_eq_ech_hkdfLabel]
  rw [hEq]
  exact tls13ExpandLabelSHA256_eq_rfc9846 secret lbl ctx outLen hLen

private theorem tls13DeriveSecretSHA256_eq_rfc9846_of_mac
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hL32 : H.L = 32)
    (hMac : MacAgrees HMAC.hmacSHA256Bytes H)
    (secret : Standards.Rfc9846.Secret H)
    (lbl : Standards.Rfc9846.Label)
    (Messages : List Standards.Bytes)
    (hFits : Standards.Rfc9846.Fits H Messages) :
    (TLS13PQHybrid.tls13DeriveSecretSHA256 (fromStdBytes secret.toList) (fromStdBytes lbl.val)
        (fromStdBytes (Standards.Rfc9846.Transcript_Hash H Messages hFits).toList)).map toStdBytes =
      some (Standards.Rfc9846.Derive_Secret H secret lbl Messages hFits).toList := by
  have hEq : TLS13PQHybrid.tls13DeriveSecretSHA256 (fromStdBytes secret.toList) (fromStdBytes lbl.val)
      (fromStdBytes (Standards.Rfc9846.Transcript_Hash H Messages hFits).toList) =
      TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes secret.toList) (fromStdBytes lbl.val)
        (fromStdBytes (Standards.Rfc9846.Transcript_Hash H Messages hFits).toList) H.L := by
    simp [TLS13PQHybrid.tls13DeriveSecretSHA256, hL32]
  rw [hEq]
  exact tls13ExpandLabelSHA256_eq_rfc9846_of_mac H hL32 hMac secret lbl
    (Standards.Rfc9846.context H (Standards.Rfc9846.Transcript_Hash H Messages hFits))
    H.L (by omega)

/-- Unconditional RFC 9846 Section 7.1 `Derive-Secret` equivalence for SHA-256
(`TLS13PQHybrid.tls13DeriveSecretSHA256`). -/
theorem tls13DeriveSecretSHA256_eq_rfc9846
    (secret : Standards.Rfc9846.Secret Standards.Fips180.SHA256.bytes)
    (lbl : Standards.Rfc9846.Label)
    (Messages : List Standards.Bytes)
    (hFits : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes Messages) :
    (TLS13PQHybrid.tls13DeriveSecretSHA256 (fromStdBytes secret.toList) (fromStdBytes lbl.val)
        (fromStdBytes (Standards.Rfc9846.Transcript_Hash Standards.Fips180.SHA256.bytes
          Messages hFits).toList)).map toStdBytes =
      some (Standards.Rfc9846.Derive_Secret Standards.Fips180.SHA256.bytes
        secret lbl Messages hFits).toList :=
  tls13DeriveSecretSHA256_eq_rfc9846_of_mac Standards.Fips180.SHA256.bytes rfl
    (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) secret lbl Messages hFits

private theorem sha256EmptyHash_eq_rfc9846_transcriptHash_nil_of_hash
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hHash : HashAgrees SHA2.sha256Bytes H) :
    toStdBytes TLS13PQHybrid.sha256EmptyHash =
      (Standards.Rfc9846.Transcript_Hash H [] (Standards.Rfc9846.fits_nil H)).toList := by
  have hsizes := H.sizes
  have h0 : (toStdBytes []).length < H.max := by simp; omega
  unfold TLS13PQHybrid.sha256EmptyHash Standards.Rfc9846.Transcript_Hash
  exact hHash [] h0

/-- `TLS13PQHybrid.sha256EmptyHash` equals `Standards.Rfc9846.Transcript_Hash SHA256.bytes []`. -/
theorem sha256EmptyHash_eq_rfc9846_transcriptHash_nil :
    toStdBytes TLS13PQHybrid.sha256EmptyHash =
      (Standards.Rfc9846.Transcript_Hash Standards.Fips180.SHA256.bytes []
        (Standards.Rfc9846.fits_nil Standards.Fips180.SHA256.bytes)).toList :=
  sha256EmptyHash_eq_rfc9846_transcriptHash_nil_of_hash Standards.Fips180.SHA256.bytes
    sha256Bytes_hashAgrees

private theorem tls13FinishedKeySHA256_eq_rfc9846_of_mac
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hL32 : H.L = 32)
    (hMac : MacAgrees HMAC.hmacSHA256Bytes H)
    (baseKey : Standards.Rfc9846.Secret H) :
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes baseKey.toList)
        (Cslib.Crypto.asciiBytes "finished") [] 32).map toStdBytes =
      some (Standards.Rfc9846.finished_key H baseKey).toList := by
  have hlbl : Cslib.Crypto.asciiBytes "finished" =
      fromStdBytes (Standards.Rfc9846.label "finished").val := by
    apply toStdBytes_injective
    simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  rw [hlbl, ← hL32]
  exact tls13ExpandLabelSHA256_eq_rfc9846_of_mac H hL32 hMac baseKey
    (Standards.Rfc9846.label "finished") Standards.Rfc9846.empty H.L (by omega)

/-- Exact SHA-256 `finished_key` equivalence (RFC 9846 Section 4.5.3). -/
theorem tls13FinishedKeySHA256_eq_rfc9846
    (baseKey : Standards.Rfc9846.Secret Standards.Fips180.SHA256.bytes) :
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes baseKey.toList)
        (Cslib.Crypto.asciiBytes "finished") [] 32).map toStdBytes =
      some (Standards.Rfc9846.finished_key Standards.Fips180.SHA256.bytes baseKey).toList :=
  tls13FinishedKeySHA256_eq_rfc9846_of_mac Standards.Fips180.SHA256.bytes rfl
    (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees) baseKey

/-! ## Section 4: RFC 10024 PQ/T Hybrid Groups and Key-Share / Shared-Secret Equivalence -/

/-- Map `TLS13PQHybrid.HybridNamedGroup` to `Standards.Rfc10024.HybridGroup`. -/
def toStdHybridGroup : HybridNamedGroup → Standards.Rfc10024.HybridGroup
  | .x25519MLKEM768 => Standards.Rfc10024.X25519MLKEM768
  | .secP256r1MLKEM768 => Standards.Rfc10024.SecP256r1MLKEM768
  | .secP384r1MLKEM1024 => Standards.Rfc10024.SecP384r1MLKEM1024

set_option exponentiation.threshold 512 in
private theorem p384_lengths :
    Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength = 97 ∧
    Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.secretLength = 48 := by
  decide

/-- Exact IANA `NamedGroup` codepoint agreement for all three RFC 10024 groups (Sections 7.1-7.3). -/
theorem hybridGroup_codepoint_eq (g : HybridNamedGroup) :
    BitVec.ofNat 16 g.codepoint = (toStdHybridGroup g).value := by
  cases g <;> decide

/-- Exact 2-byte big-endian wire codepoint agreement for all three RFC 10024 groups. -/
theorem hybridGroup_codepointBytes_eq (g : HybridNamedGroup) :
    toStdBytes g.codepointBytes = (Standards.bytesBE (n := 2) (toStdHybridGroup g).value).toList := by
  have hi := toStdBytes_i2osp_eq_bytesBE 2 g.codepoint (by cases g <;> decide)
  rw [HybridNamedGroup.i2osp_codepoint] at hi
  have h1 : toStdBytes g.codepointBytes =
      (Standards.bytesBE (n := 2) (BitVec.ofNatLT g.codepoint (by cases g <;> decide))).toList :=
    Option.some.inj hi
  rw [h1]
  have hval : g.codepoint = (toStdHybridGroup g).value.toNat := by cases g <;> decide
  exact bytesBE_toList_congr rfl _ _ (by simpa using hval)

/-- Exact concatenation-order agreement across all three RFC 10024 groups:
`X25519MLKEM768` places ML-KEM first (`mlkemFirst`), while `SecP256r1MLKEM768` and
`SecP384r1MLKEM1024` place ECDHE first (`ecdheFirst`). -/
theorem hybridGroup_order_eq (g : HybridNamedGroup) :
    g.pqFirst = match (toStdHybridGroup g).order with
      | .mlkemFirst => true
      | .ecdheFirst => false := by
  cases g <;> rfl

set_option exponentiation.threshold 512 in
/-- Exact component and combined byte-length agreement for all three RFC 10024 groups
(Sections 4.1-4.3). -/
theorem hybridGroup_lengths_eq (g : HybridNamedGroup) :
    g.pqPkLen = (toStdHybridGroup g).ekLength ∧
    g.pqCtLen = (toStdHybridGroup g).cLength ∧
    g.pqSsLen = 32 ∧
    g.tradShareLen = (toStdHybridGroup g).ECDHE.shareLength ∧
    g.tradSsLen = (toStdHybridGroup g).ECDHE.secretLength ∧
    g.clientShareLen = (toStdHybridGroup g).ekLength + (toStdHybridGroup g).ECDHE.shareLength ∧
    g.serverShareLen = (toStdHybridGroup g).cLength + (toStdHybridGroup g).ECDHE.shareLength ∧
    g.combinedSsLen = 32 + (toStdHybridGroup g).ECDHE.secretLength := by
  cases g with
  | x25519MLKEM768 => decide
  | secP256r1MLKEM768 => decide
  | secP384r1MLKEM1024 =>
    have ⟨hs, hss⟩ := p384_lengths
    have hek : Standards.Rfc10024.SecP384r1MLKEM1024.ekLength = 1568 := rfl
    have hc : Standards.Rfc10024.SecP384r1MLKEM1024.cLength = 1568 := rfl
    refine ⟨hek.symm, hc.symm, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change 97 = Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength; exact hs.symm
    · change 48 = Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.secretLength; exact hss.symm
    · change 1665 = Standards.Rfc10024.SecP384r1MLKEM1024.ekLength +
        Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength
      rw [hek, hs]
    · change 1665 = Standards.Rfc10024.SecP384r1MLKEM1024.cLength +
        Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength
      rw [hc, hs]
    · change 80 = 32 + Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.secretLength
      rw [hss]

/-- Exact RFC 10024 Section 4.1 client share concatenation equivalence against `Order.join`. -/
theorem encodeClientKeyShare_eq_rfc10024_orderJoin (g : HybridNamedGroup)
    (ek : Vector Standards.Byte (toStdHybridGroup g).ekLength)
    (ecdhe : Vector Standards.Byte (toStdHybridGroup g).ECDHE.shareLength) :
    toStdBytes (encodeClientKeyShare g ⟨fromStdBytes ek.toList, fromStdBytes ecdhe.toList⟩) =
      ((toStdHybridGroup g).order.join ek ecdhe).toList := by
  cases g with
  | x25519MLKEM768 =>
    change toStdBytes (fromStdBytes ek.toList ++ fromStdBytes ecdhe.toList) = (ek ++ ecdhe).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes, vec_toList_append]
  | secP256r1MLKEM768 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes ek.toList) =
      ((ecdhe ++ ek).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]
  | secP384r1MLKEM1024 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes ek.toList) =
      ((ecdhe ++ ek).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]

/-- Exact RFC 10024 Section 4.1 client share equivalence against `HybridGroup.clientShare`. -/
theorem encodeClientKeyShare_eq_rfc10024_clientShare (g : HybridNamedGroup)
    (ek : Vector Standards.Byte (toStdHybridGroup g).ekLength)
    (key : (toStdHybridGroup g).ECDHE.Key) :
    toStdBytes (encodeClientKeyShare g
        ⟨fromStdBytes ek.toList, fromStdBytes ((toStdHybridGroup g).ECDHE.key_exchange key).toList⟩) =
      ((toStdHybridGroup g).clientShare ek key).toList :=
  encodeClientKeyShare_eq_rfc10024_orderJoin g ek ((toStdHybridGroup g).ECDHE.key_exchange key)

set_option exponentiation.threshold 512 in
/-- Exact RFC 10024 Section 4.2 client share splitting equivalence against `Order.split`. -/
theorem decodeClientKeyShare_eq_rfc10024_orderSplit (g : HybridNamedGroup)
    (X : Standards.Bytes)
    (h : X.length = (toStdHybridGroup g).ekLength + (toStdHybridGroup g).ECDHE.shareLength) :
    (decodeClientKeyShare g (fromStdBytes X)).map
        (fun ks => (toStdBytes ks.pqPK, toStdBytes ks.tradShare)) =
      let p := (toStdHybridGroup g).order.split (toStdHybridGroup g).ekLength
        (toStdHybridGroup g).ECDHE.shareLength X h
      some (p.1.toList, p.2.toList) := by
  have ⟨hpk, _, _, htr, _, hcli, _, _⟩ := hybridGroup_lengths_eq g
  have hlen : (fromStdBytes X).length = g.clientShareLen := by rw [length_fromStdBytes, hcli, h]
  simp only [decodeClientKeyShare, hlen, ↓reduceIte]
  cases g with
  | x25519MLKEM768 =>
    simp only [HybridNamedGroup.pqFirst, ↓reduceIte, Option.map_some, toStdBytes_take,
      toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hpk]; rfl
    · rw [hpk]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
  | secP256r1MLKEM768 =>
    simp only [HybridNamedGroup.pqFirst, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      toStdBytes_take, toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [htr]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
    · rw [htr]; rfl
  | secP384r1MLKEM1024 =>
    simp only [HybridNamedGroup.pqFirst, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      toStdBytes_take, toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [htr]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
    · rw [htr]; rfl

/-- Wrong-length client shares are rejected by `decodeClientKeyShare`, matching the length guard
in `Standards.Rfc10024.HybridGroup.server` (Section 4.2). -/
theorem decodeClientKeyShare_eq_none_of_length_ne (g : HybridNamedGroup)
    (X : Standards.Bytes)
    (hne : X.length ≠ (toStdHybridGroup g).ekLength + (toStdHybridGroup g).ECDHE.shareLength) :
    decodeClientKeyShare g (fromStdBytes X) = none := by
  have hlen := (hybridGroup_lengths_eq g).2.2.2.2.2.1
  simp [decodeClientKeyShare, hlen, hne]

/-- Exact RFC 10024 Section 4.2 server share concatenation equivalence against `Order.join`. -/
theorem encodeServerKeyShare_eq_rfc10024_orderJoin (g : HybridNamedGroup)
    (c : Vector Standards.Byte (toStdHybridGroup g).cLength)
    (ecdhe : Vector Standards.Byte (toStdHybridGroup g).ECDHE.shareLength) :
    toStdBytes (encodeServerKeyShare g ⟨fromStdBytes c.toList, fromStdBytes ecdhe.toList⟩) =
      ((toStdHybridGroup g).order.join c ecdhe).toList := by
  cases g with
  | x25519MLKEM768 =>
    change toStdBytes (fromStdBytes c.toList ++ fromStdBytes ecdhe.toList) = (c ++ ecdhe).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes, vec_toList_append]
  | secP256r1MLKEM768 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes c.toList) =
      ((ecdhe ++ c).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]
  | secP384r1MLKEM1024 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes c.toList) =
      ((ecdhe ++ c).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]

/-- Exact RFC 10024 Section 4.2 server share equivalence against `HybridGroup.serverShare`. -/
theorem encodeServerKeyShare_eq_rfc10024_serverShare (g : HybridNamedGroup)
    (c : Vector Standards.Byte (toStdHybridGroup g).cLength)
    (key : (toStdHybridGroup g).ECDHE.Key) :
    toStdBytes (encodeServerKeyShare g
        ⟨fromStdBytes c.toList, fromStdBytes ((toStdHybridGroup g).ECDHE.key_exchange key).toList⟩) =
      ((toStdHybridGroup g).serverShare c key).toList :=
  encodeServerKeyShare_eq_rfc10024_orderJoin g c ((toStdHybridGroup g).ECDHE.key_exchange key)

set_option exponentiation.threshold 512 in
/-- Exact RFC 10024 Section 4.2 server share splitting equivalence against `Order.split`. -/
theorem decodeServerKeyShare_eq_rfc10024_orderSplit (g : HybridNamedGroup)
    (X : Standards.Bytes)
    (h : X.length = (toStdHybridGroup g).cLength + (toStdHybridGroup g).ECDHE.shareLength) :
    (decodeServerKeyShare g (fromStdBytes X)).map
        (fun ks => (toStdBytes ks.pqCT, toStdBytes ks.tradShare)) =
      let p := (toStdHybridGroup g).order.split (toStdHybridGroup g).cLength
        (toStdHybridGroup g).ECDHE.shareLength X h
      some (p.1.toList, p.2.toList) := by
  have ⟨_, hct, _, htr, _, _, hsrv, _⟩ := hybridGroup_lengths_eq g
  have hlen : (fromStdBytes X).length = g.serverShareLen := by rw [length_fromStdBytes, hsrv, h]
  simp only [decodeServerKeyShare, hlen, ↓reduceIte]
  cases g with
  | x25519MLKEM768 =>
    simp only [HybridNamedGroup.pqFirst, ↓reduceIte, Option.map_some, toStdBytes_take,
      toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hct]; rfl
    · rw [hct]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
  | secP256r1MLKEM768 =>
    simp only [HybridNamedGroup.pqFirst, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      toStdBytes_take, toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [htr]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
    · rw [htr]; rfl
  | secP384r1MLKEM1024 =>
    simp only [HybridNamedGroup.pqFirst, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      toStdBytes_take, toStdBytes_drop, toStdBytes_fromStdBytes, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [htr]
      change X.drop _ = (X.drop _).take _
      rw [List.take_of_length_le (by rw [List.length_drop, h]; omega)]
    · rw [htr]; rfl

/-- Wrong-length server shares are rejected by `decodeServerKeyShare`, matching the length guard
in `Standards.Rfc10024.HybridGroup.client` (Section 4.2). -/
theorem decodeServerKeyShare_eq_none_of_length_ne (g : HybridNamedGroup)
    (X : Standards.Bytes)
    (hne : X.length ≠ (toStdHybridGroup g).cLength + (toStdHybridGroup g).ECDHE.shareLength) :
    decodeServerKeyShare g (fromStdBytes X) = none := by
  have hlen := (hybridGroup_lengths_eq g).2.2.2.2.2.2.1
  simp [decodeServerKeyShare, hlen, hne]

/-- Exact RFC 10024 Section 4.3 bare hybrid shared-secret concatenation equivalence against
`HybridGroup.sharedSecret`. -/
theorem combineSharedSecret_eq_rfc10024_sharedSecret (g : HybridNamedGroup)
    (mlkem : Vector Standards.Byte 32)
    (ecdhe : Vector Standards.Byte (toStdHybridGroup g).ECDHE.secretLength) :
    toStdBytes (combineSharedSecret g (fromStdBytes mlkem.toList) (fromStdBytes ecdhe.toList)) =
      ((toStdHybridGroup g).sharedSecret mlkem ecdhe).toList := by
  cases g with
  | x25519MLKEM768 =>
    change toStdBytes (fromStdBytes mlkem.toList ++ fromStdBytes ecdhe.toList) =
      (mlkem ++ ecdhe).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes, vec_toList_append]
  | secP256r1MLKEM768 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes mlkem.toList) =
      ((ecdhe ++ mlkem).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]
  | secP384r1MLKEM1024 =>
    change toStdBytes (fromStdBytes ecdhe.toList ++ fromStdBytes mlkem.toList) =
      ((ecdhe ++ mlkem).cast (Nat.add_comm _ _)).toList
    rw [toStdBytes_append, toStdBytes_fromStdBytes, toStdBytes_fromStdBytes,
      vec_toList_cast, vec_toList_append]

/-- Exact RFC 9846 Section 4.3.8 `KeyShareEntry` wire framing equivalence for
`TLS13PQHybrid.encodeKeyShareEntry` on non-empty shares (`1 ≤ keyExchange.length ≤ 2^16 - 1`). -/
theorem encodeKeyShareEntry_eq_rfc9846 (g : HybridNamedGroup)
    (keyExchange : List Cslib.Crypto.Byte)
    (h : 1 ≤ keyExchange.length ∧ keyExchange.length ≤ 2 ^ 16 - 1) :
    (encodeKeyShareEntry g keyExchange).map toStdBytes =
      some (Standards.Rfc9846.KeyShareEntry.encode
        ⟨(toStdHybridGroup g).value, ⟨toStdBytes keyExchange, by simp; omega⟩⟩) := by
  have hi := toStdBytes_i2osp_eq_bytesBE 2 keyExchange.length (by omega)
  obtain ⟨lenB, hlenB, hlenStd⟩ := Option.map_eq_some_iff.mp hi
  have hw : Standards.Rfc9846.width (2 ^ 16 - 1) = 2 := by decide
  have hcast := (bytesBE_toList_congr hw
    (BitVec.ofNatLT (toStdBytes keyExchange).length
      (Standards.Rfc9846.lt_width (x := (toStdBytes keyExchange).length) (ceiling := 2 ^ 16 - 1)
        (by simp; omega)))
    (BitVec.ofNatLT keyExchange.length (by rw [pow2_8_eq_256]; omega))
    (by simp)).symm
  simp only [encodeKeyShareEntry, hlenB, Option.map_some, toStdBytes_append,
    hybridGroup_codepointBytes_eq, hlenStd,
    Standards.Rfc9846.KeyShareEntry.encode, Standards.Rfc9846.Opaque.encode, List.append_assoc,
    hcast]

/-! ## Section 5: End-to-End 10-Secret SHA-256 Hybrid Key Schedule Equivalence (RFC 9846 + RFC 10024) -/

private theorem hybridGroup_sharedSecret_length_le (g : HybridNamedGroup) :
    32 + (toStdHybridGroup g).ECDHE.secretLength ≤ 80 := by
  have h := (hybridGroup_lengths_eq g).2.2.2.2.2.2.2
  cases g <;> simp [HybridNamedGroup.combinedSsLen, HybridNamedGroup.pqSsLen,
    HybridNamedGroup.tradSsLen] at h <;> omega

/-- Generic 10-secret key-schedule core over any SHA-256-shaped `H : Standards.Hash`
(`H.B = 64`, `H.L = 32`, `HashAgrees sha256Bytes H`, `MacAgrees hmacSHA256Bytes H`), avoiding
eager unfolding of `Standards.Fips180.SHA256.bytes` inside the proof. -/
private theorem tls13HybridKeyScheduleSHA256_eq_rfc9846_generic
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hL : H.L = 32)
    (hHash : HashAgrees SHA2.sha256Bytes H) (hMac : MacAgrees HMAC.hmacSHA256Bytes H)
    (g : HybridNamedGroup)
    (M : Standards.Rfc9846.MainHandshake)
    (hFitsHs : Standards.Rfc9846.Fits H (M.upTo .ServerHello))
    (hFitsAp : Standards.Rfc9846.Fits H (M.upTo .server_Finished))
    (psk : List Cslib.Crypto.Byte)
    (pskStd : Standards.Bytes)
    (hPskEq : toStdBytes (if psk.isEmpty then List.replicate 32 0 else psk) = pskStd)
    (hPskLen : H.B + pskStd.length < H.max)
    (ssPQ : Vector Standards.Byte 32)
    (ssTrad : Vector Standards.Byte (toStdHybridGroup g).ECDHE.secretLength)
    (hSharedLen : H.B + ((toStdHybridGroup g).sharedSecret ssPQ ssTrad).toList.length < H.max) :
    let G := toStdHybridGroup g
    let thHs := Standards.Rfc9846.Transcript_Hash H (M.upTo .ServerHello) hFitsHs
    let thAp := Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsAp
    let early := Standards.Rfc9846.Early_Secret H pskStd hPskLen
    let dEarly := Standards.Rfc9846.Derive_Secret H early (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let shared := (G.sharedSecret ssPQ ssTrad).toList
    let hs := Standards.Rfc9846.Handshake_Secret H early shared hSharedLen
    let cHTS := Standards.Rfc9846.client_handshake_traffic_secret H M hs hFitsHs
    let sHTS := Standards.Rfc9846.server_handshake_traffic_secret H M hs hFitsHs
    let sFK := Standards.Rfc9846.finished_key H sHTS
    let dHS := Standards.Rfc9846.Derive_Secret H hs (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let ms := Standards.Rfc9846.Main_Secret H hs
    let cATS := Standards.Rfc9846.client_application_traffic_secret_0 H M ms hFitsAp
    let sATS := Standards.Rfc9846.server_application_traffic_secret_0 H M ms hFitsAp
    (tls13HybridKeyScheduleSHA256 g psk (fromStdBytes ssPQ.toList) (fromStdBytes ssTrad.toList)
        (fromStdBytes thHs.toList) (fromStdBytes thAp.toList)).map
        (fun ks =>
          (toStdBytes ks.earlySecret, toStdBytes ks.derivedEarly, toStdBytes ks.handshakeSecret,
           toStdBytes ks.clientHandshakeTrafficSecret, toStdBytes ks.serverHandshakeTrafficSecret,
           toStdBytes ks.serverFinishedKey, toStdBytes ks.derivedHandshake,
           toStdBytes ks.masterSecret, toStdBytes ks.clientAppTrafficSecret,
           toStdBytes ks.serverAppTrafficSecret)) =
      some (early.toList, dEarly.toList, hs.toList, cHTS.toList, sHTS.toList, sFK.toList,
            dHS.toList, ms.toList, cATS.toList, sATS.toList) := by
  intro G thHs thAp early dEarly shared hs cHTS sHTS sFK dHS ms cATS sATS
  have hHsizes := H.sizes
  have hzeroStd : toStdBytes (List.replicate 32 (0 : Cslib.Crypto.Byte)) =
      (Standards.Rfc9846.zero H).toList := by
    simp [Standards.Rfc9846.zero, hL]
  have hextractCongr : ∀ {s1 s2 i1 i2 : Standards.Bytes} (es : s1 = s2) (ei : i1 = i2) (hd : _),
      Standards.Rfc5869.HKDF_Extract H s1 i1 hd =
        Standards.Rfc5869.HKDF_Extract H s2 i2 (es ▸ ei ▸ hd) := by
    intro s1 s2 i1 i2 es ei hd; subst es; subst ei; rfl
  have hextractEq : ∀ (salt ikm : List Cslib.Crypto.Byte)
      (hd : (toStdBytes salt).length < H.max ∧ H.B + (toStdBytes ikm).length < H.max),
      toStdBytes (hkdfExtractSHA256 salt ikm) =
        (Standards.Rfc5869.HKDF_Extract H (toStdBytes salt) (toStdBytes ikm) hd).toList := by
    intro salt ikm hd
    have h1 : hkdfExtractSHA256 salt ikm = hkdfExtractWith HMAC.hmacSHA256Bytes H.L salt ikm := by
      simp [hkdfExtractSHA256, hL]
    rw [h1]
    exact hkdfExtractWith_eq_rfc5869_HKDF_Extract H HMAC.hmacSHA256Bytes hMac salt ikm hd
  -- Step 1: earlySecret
  have hEarly : toStdBytes (hkdfExtractSHA256 (List.replicate 32 0)
      (if psk.isEmpty then List.replicate 32 0 else psk)) = early.toList := by
    have hdom : (toStdBytes (List.replicate 32 (0 : Cslib.Crypto.Byte))).length < H.max ∧
        H.B + (toStdBytes (if psk.isEmpty then List.replicate 32 (0 : Cslib.Crypto.Byte) else psk)).length < H.max := by
      rw [hPskEq]
      simp only [length_toStdBytes, List.length_replicate]
      exact ⟨by omega, hPskLen⟩
    rw [hextractEq _ _ hdom]
    unfold early Standards.Rfc9846.Early_Secret
    congr 1
    exact hextractCongr hzeroStd hPskEq _
  have hEarlyFrom : hkdfExtractSHA256 (List.replicate 32 0)
      (if psk.isEmpty then List.replicate 32 0 else psk) = fromStdBytes early.toList := by
    apply toStdBytes_injective; simpa using hEarly
  -- Step 2: derivedEarly
  have hLblDerived : Cslib.Crypto.asciiBytes "derived" =
      fromStdBytes (Standards.Rfc9846.label "derived").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hEmptyHashFrom : sha256EmptyHash =
      fromStdBytes (Standards.Rfc9846.Transcript_Hash H [] (Standards.Rfc9846.fits_nil H)).toList := by
    apply toStdBytes_injective
    simpa using sha256EmptyHash_eq_rfc9846_transcriptHash_nil_of_hash H hHash
  have hDEarlyMap :
      (tls13DeriveSecretSHA256 (fromStdBytes early.toList)
          (Cslib.Crypto.asciiBytes "derived") sha256EmptyHash).map toStdBytes =
        some dEarly.toList := by
    rw [hLblDerived, hEmptyHashFrom]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac early
      (Standards.Rfc9846.label "derived") [] (Standards.Rfc9846.fits_nil H)
  obtain ⟨dEarlyB, hdEarlyB, hdEarlyStd⟩ := Option.map_eq_some_iff.mp hDEarlyMap
  -- Step 3: handshakeSecret
  have hCombined : toStdBytes (combineSharedSecret g (fromStdBytes ssPQ.toList)
      (fromStdBytes ssTrad.toList)) = shared :=
    combineSharedSecret_eq_rfc10024_sharedSecret g ssPQ ssTrad
  have hHs : toStdBytes (hkdfExtractSHA256 dEarlyB
      (combineSharedSecret g (fromStdBytes ssPQ.toList) (fromStdBytes ssTrad.toList))) = hs.toList := by
    have hdLen : (toStdBytes dEarlyB).length = H.L := by rw [hdEarlyStd, Vector.length_toList]
    have hdom : (toStdBytes dEarlyB).length < H.max ∧
        H.B + (toStdBytes (combineSharedSecret g (fromStdBytes ssPQ.toList)
          (fromStdBytes ssTrad.toList))).length < H.max := by
      rw [hdLen, hCombined]
      exact ⟨by omega, hSharedLen⟩
    rw [hextractEq _ _ hdom]
    unfold hs Standards.Rfc9846.Handshake_Secret
    congr 1
    exact hextractCongr hdEarlyStd hCombined _
  have hHsFrom : hkdfExtractSHA256 dEarlyB
      (combineSharedSecret g (fromStdBytes ssPQ.toList) (fromStdBytes ssTrad.toList)) =
      fromStdBytes hs.toList := by
    apply toStdBytes_injective; simpa using hHs
  -- Step 4 & 5: cHTS, sHTS
  have hLblCHs : Cslib.Crypto.asciiBytes "c hs traffic" =
      fromStdBytes (Standards.Rfc9846.label "c hs traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hLblSHs : Cslib.Crypto.asciiBytes "s hs traffic" =
      fromStdBytes (Standards.Rfc9846.label "s hs traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hCHTSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList) (Cslib.Crypto.asciiBytes "c hs traffic")
          (fromStdBytes thHs.toList)).map toStdBytes = some cHTS.toList := by
    rw [hLblCHs]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "c hs traffic") (M.upTo .ServerHello) hFitsHs
  obtain ⟨cHTSB, hcHTSB, hcHTSStd⟩ := Option.map_eq_some_iff.mp hCHTSMap
  have hSHTSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList) (Cslib.Crypto.asciiBytes "s hs traffic")
          (fromStdBytes thHs.toList)).map toStdBytes = some sHTS.toList := by
    rw [hLblSHs]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "s hs traffic") (M.upTo .ServerHello) hFitsHs
  obtain ⟨sHTSB, hsHTSB, hsHTSStd⟩ := Option.map_eq_some_iff.mp hSHTSMap
  have hSHTSFrom : sHTSB = fromStdBytes sHTS.toList := by
    apply toStdBytes_injective; simpa using hsHTSStd
  -- Step 6: serverFinishedKey
  have hSFKMap :
      (tls13ExpandLabelSHA256 sHTSB (Cslib.Crypto.asciiBytes "finished") [] 32).map toStdBytes =
        some sFK.toList := by
    rw [hSHTSFrom]
    exact tls13FinishedKeySHA256_eq_rfc9846_of_mac H hL hMac sHTS
  obtain ⟨sFKB, hsFKB, hsFKStd⟩ := Option.map_eq_some_iff.mp hSFKMap
  -- Step 7: derivedHandshake
  have hDHSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList)
          (Cslib.Crypto.asciiBytes "derived") sha256EmptyHash).map toStdBytes =
        some dHS.toList := by
    rw [hLblDerived, hEmptyHashFrom]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "derived") [] (Standards.Rfc9846.fits_nil H)
  obtain ⟨dHSB, hdHSB, hdHSStd⟩ := Option.map_eq_some_iff.mp hDHSMap
  -- Step 8: masterSecret / Main_Secret
  have hMs : toStdBytes (hkdfExtractSHA256 dHSB (List.replicate 32 0)) = ms.toList := by
    have hdLen : (toStdBytes dHSB).length = H.L := by rw [hdHSStd, Vector.length_toList]
    have hdom : (toStdBytes dHSB).length < H.max ∧
        H.B + (toStdBytes (List.replicate 32 (0 : Cslib.Crypto.Byte))).length < H.max := by
      rw [hdLen, hzeroStd, Vector.length_toList]
      exact ⟨by omega, by omega⟩
    rw [hextractEq _ _ hdom]
    unfold ms Standards.Rfc9846.Main_Secret
    congr 1
    exact hextractCongr hdHSStd hzeroStd _
  have hMsFrom : hkdfExtractSHA256 dHSB (List.replicate 32 0) = fromStdBytes ms.toList := by
    apply toStdBytes_injective; simpa using hMs
  -- Step 9 & 10: cATS, sATS
  have hLblCAp : Cslib.Crypto.asciiBytes "c ap traffic" =
      fromStdBytes (Standards.Rfc9846.label "c ap traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hLblSAp : Cslib.Crypto.asciiBytes "s ap traffic" =
      fromStdBytes (Standards.Rfc9846.label "s ap traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hCATSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes ms.toList) (Cslib.Crypto.asciiBytes "c ap traffic")
          (fromStdBytes thAp.toList)).map toStdBytes = some cATS.toList := by
    rw [hLblCAp]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac ms
      (Standards.Rfc9846.label "c ap traffic") (M.upTo .server_Finished) hFitsAp
  obtain ⟨cATSB, hcATSB, hcATSStd⟩ := Option.map_eq_some_iff.mp hCATSMap
  have hSATSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes ms.toList) (Cslib.Crypto.asciiBytes "s ap traffic")
          (fromStdBytes thAp.toList)).map toStdBytes = some sATS.toList := by
    rw [hLblSAp]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac ms
      (Standards.Rfc9846.label "s ap traffic") (M.upTo .server_Finished) hFitsAp
  obtain ⟨sATSB, hsATSB, hsATSStd⟩ := Option.map_eq_some_iff.mp hSATSMap
  -- Assemble all 10 stages
  unfold tls13HybridKeyScheduleSHA256
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [hEarlyFrom, hdEarlyB, Option.bind_some, hHsFrom, hcHTSB, Option.bind_some,
    hsHTSB, Option.bind_some, hsFKB, Option.bind_some, hdHSB, Option.bind_some,
    hMsFrom, hcATSB, Option.bind_some, hsATSB, Option.bind_some]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, toStdBytes_fromStdBytes, true_and]
  exact ⟨hdEarlyStd, hcHTSStd, hsHTSStd, hsFKStd, hdHSStd, hcATSStd, hsATSStd⟩

private theorem sha256_sharedLen_lt (g : HybridNamedGroup)
    (ssPQ : Vector Standards.Byte 32)
    (ssTrad : Vector Standards.Byte (toStdHybridGroup g).ECDHE.secretLength) :
    Standards.Fips180.SHA256.bytes.B + ((toStdHybridGroup g).sharedSecret ssPQ ssTrad).toList.length <
      Standards.Fips180.SHA256.bytes.max := by
  have h := hybridGroup_sharedSecret_length_le g
  rw [Vector.length_toList]
  change 64 + (32 + (toStdHybridGroup g).ECDHE.secretLength) < 2 ^ 61
  omega

/-- End-to-end 10-secret SHA-256 hybrid key-schedule equivalence for a non-PSK handshake
(`psk = []` corresponding to `Standards.Rfc9846.Early_Secret`'s default 32 zero bytes). -/
theorem tls13HybridKeyScheduleSHA256_eq_rfc9846_noPsk
    (g : HybridNamedGroup)
    (M : Standards.Rfc9846.MainHandshake)
    (hFitsHs : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .ServerHello))
    (hFitsAp : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .server_Finished))
    (ssPQ : Vector Standards.Byte 32)
    (ssTrad : Vector Standards.Byte (toStdHybridGroup g).ECDHE.secretLength) :
    let H := Standards.Fips180.SHA256.bytes
    let G := toStdHybridGroup g
    let thHs := Standards.Rfc9846.Transcript_Hash H (M.upTo .ServerHello) hFitsHs
    let thAp := Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsAp
    let early := Standards.Rfc9846.Early_Secret H
    let dEarly := Standards.Rfc9846.Derive_Secret H early (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let shared := (G.sharedSecret ssPQ ssTrad).toList
    let hs := Standards.Rfc9846.Handshake_Secret H early shared (sha256_sharedLen_lt g ssPQ ssTrad)
    let cHTS := Standards.Rfc9846.client_handshake_traffic_secret H M hs hFitsHs
    let sHTS := Standards.Rfc9846.server_handshake_traffic_secret H M hs hFitsHs
    let sFK := Standards.Rfc9846.finished_key H sHTS
    let dHS := Standards.Rfc9846.Derive_Secret H hs (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let ms := Standards.Rfc9846.Main_Secret H hs
    let cATS := Standards.Rfc9846.client_application_traffic_secret_0 H M ms hFitsAp
    let sATS := Standards.Rfc9846.server_application_traffic_secret_0 H M ms hFitsAp
    (tls13HybridKeyScheduleSHA256 g [] (fromStdBytes ssPQ.toList) (fromStdBytes ssTrad.toList)
        (fromStdBytes thHs.toList) (fromStdBytes thAp.toList)).map
        (fun ks =>
          (toStdBytes ks.earlySecret, toStdBytes ks.derivedEarly, toStdBytes ks.handshakeSecret,
           toStdBytes ks.clientHandshakeTrafficSecret, toStdBytes ks.serverHandshakeTrafficSecret,
           toStdBytes ks.serverFinishedKey, toStdBytes ks.derivedHandshake,
           toStdBytes ks.masterSecret, toStdBytes ks.clientAppTrafficSecret,
           toStdBytes ks.serverAppTrafficSecret)) =
      some (early.toList, dEarly.toList, hs.toList, cHTS.toList, sHTS.toList, sFK.toList,
            dHS.toList, ms.toList, cATS.toList, sATS.toList) :=
  tls13HybridKeyScheduleSHA256_eq_rfc9846_generic Standards.Fips180.SHA256.bytes rfl
    sha256Bytes_hashAgrees (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees)
    g M hFitsHs hFitsAp []
    (Standards.Rfc9846.zero Standards.Fips180.SHA256.bytes).toList
    (by simp [Standards.Rfc9846.zero])
    (by change 64 + 32 < 2 ^ 61; omega) ssPQ ssTrad (sha256_sharedLen_lt g ssPQ ssTrad)

/-- End-to-end 10-secret SHA-256 hybrid key-schedule equivalence for an explicit non-empty PSK
(`psk ≠ []`). -/
theorem tls13HybridKeyScheduleSHA256_eq_rfc9846_withPsk
    (g : HybridNamedGroup)
    (M : Standards.Rfc9846.MainHandshake)
    (hFitsHs : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .ServerHello))
    (hFitsAp : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .server_Finished))
    (psk : List Cslib.Crypto.Byte) (hPskNe : psk ≠ [])
    (hPskLen : Standards.Fips180.SHA256.bytes.B + (toStdBytes psk).length <
      Standards.Fips180.SHA256.bytes.max)
    (ssPQ : Vector Standards.Byte 32)
    (ssTrad : Vector Standards.Byte (toStdHybridGroup g).ECDHE.secretLength) :
    let H := Standards.Fips180.SHA256.bytes
    let G := toStdHybridGroup g
    let thHs := Standards.Rfc9846.Transcript_Hash H (M.upTo .ServerHello) hFitsHs
    let thAp := Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsAp
    let early := Standards.Rfc9846.Early_Secret H (toStdBytes psk) hPskLen
    let dEarly := Standards.Rfc9846.Derive_Secret H early (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let shared := (G.sharedSecret ssPQ ssTrad).toList
    let hs := Standards.Rfc9846.Handshake_Secret H early shared (sha256_sharedLen_lt g ssPQ ssTrad)
    let cHTS := Standards.Rfc9846.client_handshake_traffic_secret H M hs hFitsHs
    let sHTS := Standards.Rfc9846.server_handshake_traffic_secret H M hs hFitsHs
    let sFK := Standards.Rfc9846.finished_key H sHTS
    let dHS := Standards.Rfc9846.Derive_Secret H hs (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let ms := Standards.Rfc9846.Main_Secret H hs
    let cATS := Standards.Rfc9846.client_application_traffic_secret_0 H M ms hFitsAp
    let sATS := Standards.Rfc9846.server_application_traffic_secret_0 H M ms hFitsAp
    (tls13HybridKeyScheduleSHA256 g psk (fromStdBytes ssPQ.toList) (fromStdBytes ssTrad.toList)
        (fromStdBytes thHs.toList) (fromStdBytes thAp.toList)).map
        (fun ks =>
          (toStdBytes ks.earlySecret, toStdBytes ks.derivedEarly, toStdBytes ks.handshakeSecret,
           toStdBytes ks.clientHandshakeTrafficSecret, toStdBytes ks.serverHandshakeTrafficSecret,
           toStdBytes ks.serverFinishedKey, toStdBytes ks.derivedHandshake,
           toStdBytes ks.masterSecret, toStdBytes ks.clientAppTrafficSecret,
           toStdBytes ks.serverAppTrafficSecret)) =
      some (early.toList, dEarly.toList, hs.toList, cHTS.toList, sHTS.toList, sFK.toList,
            dHS.toList, ms.toList, cATS.toList, sATS.toList) :=
  tls13HybridKeyScheduleSHA256_eq_rfc9846_generic Standards.Fips180.SHA256.bytes rfl
    sha256Bytes_hashAgrees (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees)
    g M hFitsHs hFitsAp psk (toStdBytes psk)
    (by simp [List.isEmpty_eq_false_iff.mpr hPskNe]) hPskLen ssPQ ssTrad
    (sha256_sharedLen_lt g ssPQ ssTrad)

/-- Concrete RFC 9846 SHA-256 `expand` adapter for the abstract `TLS13Scheme` /
`TLS13HybridScheme` interface: routes `.finished` to empty context `[]` (RFC 9846 Section 4.5.3)
rather than `S.emptyHash`, and all other labels to `tls13DeriveSecretSHA256`. -/
def sha256LabelExpand (secret : List Cslib.Crypto.Byte) (lbl : TLS13Label)
    (digest : List Cslib.Crypto.Byte) : List Cslib.Crypto.Byte :=
  match lbl with
  | .derived => (tls13DeriveSecretSHA256 secret (asciiBytes "derived") digest).getD []
  | .cHsTraffic => (tls13DeriveSecretSHA256 secret (asciiBytes "c hs traffic") digest).getD []
  | .sHsTraffic => (tls13DeriveSecretSHA256 secret (asciiBytes "s hs traffic") digest).getD []
  | .finished => (tls13ExpandLabelSHA256 secret (asciiBytes "finished") [] 32).getD []
  | .cApTraffic => (tls13DeriveSecretSHA256 secret (asciiBytes "c ap traffic") digest).getD []
  | .sApTraffic => (tls13DeriveSecretSHA256 secret (asciiBytes "s ap traffic") digest).getD []

/-- Any `TLS13HybridScheme` (in `HybridCore.lean`) instantiated with `sha256LabelExpand`,
`hkdfExtractSHA256`, and `combineSharedSecret` produces the exact same 10-secret key schedule as
`tls13HybridKeyScheduleSHA256` (and hence `Standards.Rfc9846` Figure 5 + Section 4.5.3). -/
theorem tls13HybridScheme_deriveKeySchedule_eq_concrete
    {PQPK PQSK PQCT G R Aux PK SK Sig : Type} {q : Nat}
    [AddCommGroup G] [Module (ZMod q) G]
    (S : TLS13HybridScheme PQPK PQSK PQCT (List Cslib.Crypto.Byte) G q R Aux
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) PK SK Sig)
    (encodeTrad : G → List Cslib.Crypto.Byte)
    (hEarly : S.earlySecret = hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0))
    (hEmpty : S.emptyHash = sha256EmptyHash)
    (hExtH : ∀ salt ssPQ dh, S.extractHybrid salt ssPQ dh =
      hkdfExtractSHA256 salt (combineSharedSecret S.group ssPQ (encodeTrad dh)))
    (hExtZ : ∀ salt, S.extractZero salt = hkdfExtractSHA256 salt (List.replicate 32 0))
    (hExp : S.expand = sha256LabelExpand)
    (ssPQ : List Cslib.Crypto.Byte) (dh : G) (thHs thAp : List Cslib.Crypto.Byte)
    (hHs : thHs.length < 256) (hAp : thAp.length < 256) :
    tls13HybridKeyScheduleSHA256 S.group [] ssPQ (encodeTrad dh) thHs thAp =
      some (S.deriveKeySchedule ssPQ dh thHs thAp) := by
  have hIsSome := (tls13HybridKeyScheduleSHA256_isSome_iff S.group [] ssPQ (encodeTrad dh)
    thHs thAp).mpr ⟨hHs, hAp⟩
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hIsSome
  rw [hks]
  congr 1
  simp only [tls13HybridKeyScheduleSHA256, List.isEmpty_nil, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hks
  obtain ⟨dEarly, hdEarly, cHTS, hcHTS, sHTS, hsHTS, sFK, hsFK, dHS, hdHS, cATS, hcATS,
    sATS, hsATS, rfl⟩ := hks
  unfold TLS13HybridScheme.deriveKeySchedule TLS13HybridScheme.derivedEarly
  rw [hEarly, hEmpty, hExp]
  simp only [sha256LabelExpand, hdEarly, Option.getD_some, hExtH, hcHTS, hsHTS, hsFK, hdHS,
    hExtZ, hcATS, hsATS]

private theorem tls13Scheme_deriveKeySchedule_eq_rfc9846_generic
    (H : Standards.Hash) [Standards.Rfc9846.SuiteHash H]
    (hL : H.L = 32)
    (hHash : HashAgrees SHA2.sha256Bytes H) (hMac : MacAgrees HMAC.hmacSHA256Bytes H)
    {G R Aux PK SK Sig : Type} {q : Nat} [AddCommGroup G] [Module (ZMod q) G]
    (S : TLS13Scheme G q R Aux (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) PK SK Sig)
    (encodeDH : G → List Cslib.Crypto.Byte)
    (hEarly : S.earlySecret = hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0))
    (hEmpty : S.emptyHash = sha256EmptyHash)
    (hExtDH : ∀ salt dh, S.extractDH salt dh = hkdfExtractSHA256 salt (encodeDH dh))
    (hExtZ : ∀ salt, S.extractZero salt = hkdfExtractSHA256 salt (List.replicate 32 0))
    (hExp : S.expand = sha256LabelExpand)
    (M : Standards.Rfc9846.MainHandshake)
    (hFitsHs : Standards.Rfc9846.Fits H (M.upTo .ServerHello))
    (hFitsAp : Standards.Rfc9846.Fits H (M.upTo .server_Finished))
    (dh : G) (hDH : (encodeDH dh).length = 32) :
    let thHs := Standards.Rfc9846.Transcript_Hash H (M.upTo .ServerHello) hFitsHs
    let thAp := Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsAp
    let early := Standards.Rfc9846.Early_Secret H (Standards.Rfc9846.zero H).toList
      (by have := H.sizes; simp; omega)
    let dEarly := Standards.Rfc9846.Derive_Secret H early (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let hs := Standards.Rfc9846.Handshake_Secret H early (toStdBytes (encodeDH dh))
      (by have := H.sizes; simp [hDH]; omega)
    let cHTS := Standards.Rfc9846.client_handshake_traffic_secret H M hs hFitsHs
    let sHTS := Standards.Rfc9846.server_handshake_traffic_secret H M hs hFitsHs
    let sFK := Standards.Rfc9846.finished_key H sHTS
    let dHS := Standards.Rfc9846.Derive_Secret H hs (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let ms := Standards.Rfc9846.Main_Secret H hs
    let cATS := Standards.Rfc9846.client_application_traffic_secret_0 H M ms hFitsAp
    let sATS := Standards.Rfc9846.server_application_traffic_secret_0 H M ms hFitsAp
    let ks := S.deriveKeySchedule dh (fromStdBytes thHs.toList) (fromStdBytes thAp.toList)
    (toStdBytes ks.earlySecret, toStdBytes ks.derivedEarly, toStdBytes ks.handshakeSecret,
     toStdBytes ks.clientHandshakeTrafficSecret, toStdBytes ks.serverHandshakeTrafficSecret,
     toStdBytes ks.serverFinishedKey, toStdBytes ks.derivedHandshake,
     toStdBytes ks.masterSecret, toStdBytes ks.clientAppTrafficSecret,
     toStdBytes ks.serverAppTrafficSecret) =
      (early.toList, dEarly.toList, hs.toList, cHTS.toList, sHTS.toList, sFK.toList,
       dHS.toList, ms.toList, cATS.toList, sATS.toList) := by
  intro thHs thAp early dEarly hs cHTS sHTS sFK dHS ms cATS sATS ks
  have hHsizes := H.sizes
  have hzeroStd : toStdBytes (List.replicate 32 (0 : Cslib.Crypto.Byte)) =
      (Standards.Rfc9846.zero H).toList := by
    simp [Standards.Rfc9846.zero, hL]
  have hextractCongr : ∀ {s1 s2 i1 i2 : Standards.Bytes} (es : s1 = s2) (ei : i1 = i2) (hd : _),
      Standards.Rfc5869.HKDF_Extract H s1 i1 hd =
        Standards.Rfc5869.HKDF_Extract H s2 i2 (es ▸ ei ▸ hd) := by
    intro s1 s2 i1 i2 es ei hd; subst es; subst ei; rfl
  have hextractEq : ∀ (salt ikm : List Cslib.Crypto.Byte)
      (hd : (toStdBytes salt).length < H.max ∧ H.B + (toStdBytes ikm).length < H.max),
      toStdBytes (hkdfExtractSHA256 salt ikm) =
        (Standards.Rfc5869.HKDF_Extract H (toStdBytes salt) (toStdBytes ikm) hd).toList := by
    intro salt ikm hd
    have h1 : hkdfExtractSHA256 salt ikm = hkdfExtractWith HMAC.hmacSHA256Bytes H.L salt ikm := by
      simp [hkdfExtractSHA256, hL]
    rw [h1]
    exact hkdfExtractWith_eq_rfc5869_HKDF_Extract H HMAC.hmacSHA256Bytes hMac salt ikm hd
  have hEarly : toStdBytes S.earlySecret = early.toList := by
    rw [hEarly, hextractEq _ _ (by simp; omega)]
    unfold early Standards.Rfc9846.Early_Secret
    congr 1; exact hextractCongr hzeroStd hzeroStd _
  have hEarlyFrom : S.earlySecret = fromStdBytes early.toList := by
    apply toStdBytes_injective; simpa using hEarly
  have hLblDerived : Cslib.Crypto.asciiBytes "derived" =
      fromStdBytes (Standards.Rfc9846.label "derived").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hEmptyHashFrom : sha256EmptyHash =
      fromStdBytes (Standards.Rfc9846.Transcript_Hash H [] (Standards.Rfc9846.fits_nil H)).toList := by
    apply toStdBytes_injective
    simpa using sha256EmptyHash_eq_rfc9846_transcriptHash_nil_of_hash H hHash
  have hDEarlyMap :
      (tls13DeriveSecretSHA256 (fromStdBytes early.toList) (asciiBytes "derived")
          sha256EmptyHash).map toStdBytes = some dEarly.toList := by
    rw [hLblDerived, hEmptyHashFrom]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac early
      (Standards.Rfc9846.label "derived") [] (Standards.Rfc9846.fits_nil H)
  obtain ⟨dEarlyB, hdEarlyB, hdEarlyStd⟩ := Option.map_eq_some_iff.mp hDEarlyMap
  have hDEarlyEq : S.derivedEarly = dEarlyB := by
    simp [TLS13Scheme.derivedEarly, hExp, hEarlyFrom, hEmpty, sha256LabelExpand, hdEarlyB]
  have hHs : toStdBytes (S.extractDH dEarlyB dh) = hs.toList := by
    have hdLen : (toStdBytes dEarlyB).length = H.L := by rw [hdEarlyStd, Vector.length_toList]
    rw [hExtDH, hextractEq _ _ (by rw [hdLen]; simp [hDH]; omega)]
    unfold hs Standards.Rfc9846.Handshake_Secret
    congr 1; exact hextractCongr hdEarlyStd rfl _
  have hHsFrom : S.extractDH dEarlyB dh = fromStdBytes hs.toList := by
    apply toStdBytes_injective; simpa using hHs
  have hLblCHs : asciiBytes "c hs traffic" = fromStdBytes (Standards.Rfc9846.label "c hs traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hLblSHs : asciiBytes "s hs traffic" = fromStdBytes (Standards.Rfc9846.label "s hs traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hCHTSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList) (asciiBytes "c hs traffic")
          (fromStdBytes thHs.toList)).map toStdBytes = some cHTS.toList := by
    rw [hLblCHs]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "c hs traffic") (M.upTo .ServerHello) hFitsHs
  obtain ⟨cHTSB, hcHTSB, hcHTSStd⟩ := Option.map_eq_some_iff.mp hCHTSMap
  have hSHTSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList) (asciiBytes "s hs traffic")
          (fromStdBytes thHs.toList)).map toStdBytes = some sHTS.toList := by
    rw [hLblSHs]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "s hs traffic") (M.upTo .ServerHello) hFitsHs
  obtain ⟨sHTSB, hsHTSB, hsHTSStd⟩ := Option.map_eq_some_iff.mp hSHTSMap
  have hSHTSFrom : sHTSB = fromStdBytes sHTS.toList := by
    apply toStdBytes_injective; simpa using hsHTSStd
  have hSFKMap :
      (tls13ExpandLabelSHA256 sHTSB (asciiBytes "finished") [] 32).map toStdBytes = some sFK.toList := by
    rw [hSHTSFrom]; exact tls13FinishedKeySHA256_eq_rfc9846_of_mac H hL hMac sHTS
  obtain ⟨sFKB, hsFKB, hsFKStd⟩ := Option.map_eq_some_iff.mp hSFKMap
  have hDHSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes hs.toList) (asciiBytes "derived")
          sha256EmptyHash).map toStdBytes = some dHS.toList := by
    rw [hLblDerived, hEmptyHashFrom]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac hs
      (Standards.Rfc9846.label "derived") [] (Standards.Rfc9846.fits_nil H)
  obtain ⟨dHSB, hdHSB, hdHSStd⟩ := Option.map_eq_some_iff.mp hDHSMap
  have hMs : toStdBytes (S.extractZero dHSB) = ms.toList := by
    have hdLen : (toStdBytes dHSB).length = H.L := by rw [hdHSStd, Vector.length_toList]
    rw [hExtZ, hextractEq _ _ (by rw [hdLen, hzeroStd, Vector.length_toList]; omega)]
    unfold ms Standards.Rfc9846.Main_Secret
    congr 1; exact hextractCongr hdHSStd hzeroStd _
  have hMsFrom : S.extractZero dHSB = fromStdBytes ms.toList := by
    apply toStdBytes_injective; simpa using hMs
  have hLblCAp : asciiBytes "c ap traffic" = fromStdBytes (Standards.Rfc9846.label "c ap traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hLblSAp : asciiBytes "s ap traffic" = fromStdBytes (Standards.Rfc9846.label "s ap traffic").val := by
    apply toStdBytes_injective; simp [toStdBytes_asciiBytes, Standards.Rfc9846.label]
  have hCATSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes ms.toList) (asciiBytes "c ap traffic")
          (fromStdBytes thAp.toList)).map toStdBytes = some cATS.toList := by
    rw [hLblCAp]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac ms
      (Standards.Rfc9846.label "c ap traffic") (M.upTo .server_Finished) hFitsAp
  obtain ⟨cATSB, hcATSB, hcATSStd⟩ := Option.map_eq_some_iff.mp hCATSMap
  have hSATSMap :
      (tls13DeriveSecretSHA256 (fromStdBytes ms.toList) (asciiBytes "s ap traffic")
          (fromStdBytes thAp.toList)).map toStdBytes = some sATS.toList := by
    rw [hLblSAp]
    exact tls13DeriveSecretSHA256_eq_rfc9846_of_mac H hL hMac ms
      (Standards.Rfc9846.label "s ap traffic") (M.upTo .server_Finished) hFitsAp
  obtain ⟨sATSB, hsATSB, hsATSStd⟩ := Option.map_eq_some_iff.mp hSATSMap
  dsimp only [ks, TLS13Scheme.deriveKeySchedule]
  rw [hDEarlyEq, hHsFrom, hExp, hEmpty]
  simp only [sha256LabelExpand, hcHTSB, hsHTSB, Option.getD_some, hsFKB, hdHSB, hMsFrom,
    hcATSB, hsATSB, toStdBytes_fromStdBytes, Prod.mk.injEq, true_and]
  exact ⟨hEarly, hdEarlyStd, hcHTSStd, hsHTSStd, hsFKStd, hdHSStd, hcATSStd, hsATSStd⟩

/-- Any `TLS13Scheme` (in `TLS13Core.lean`) instantiated with `sha256LabelExpand` and
`hkdfExtractSHA256` matches `Standards.Rfc9846` Figure 5 + Section 4.5.3 on all 10 secrets. -/
theorem tls13Scheme_deriveKeySchedule_eq_rfc9846
    {G R Aux PK SK Sig : Type} {q : Nat} [AddCommGroup G] [Module (ZMod q) G]
    (S : TLS13Scheme G q R Aux (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) PK SK Sig)
    (encodeDH : G → List Cslib.Crypto.Byte)
    (hEarly : S.earlySecret = hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0))
    (hEmpty : S.emptyHash = sha256EmptyHash)
    (hExtDH : ∀ salt dh, S.extractDH salt dh = hkdfExtractSHA256 salt (encodeDH dh))
    (hExtZ : ∀ salt, S.extractZero salt = hkdfExtractSHA256 salt (List.replicate 32 0))
    (hExp : S.expand = sha256LabelExpand)
    (M : Standards.Rfc9846.MainHandshake)
    (hFitsHs : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .ServerHello))
    (hFitsAp : Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .server_Finished))
    (dh : G) (hDH : (encodeDH dh).length = 32) :
    let H := Standards.Fips180.SHA256.bytes
    let thHs := Standards.Rfc9846.Transcript_Hash H (M.upTo .ServerHello) hFitsHs
    let thAp := Standards.Rfc9846.Transcript_Hash H (M.upTo .server_Finished) hFitsAp
    let early := Standards.Rfc9846.Early_Secret H
    let dEarly := Standards.Rfc9846.Derive_Secret H early (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let hs := Standards.Rfc9846.Handshake_Secret H early (toStdBytes (encodeDH dh))
      (by simp [hDH]; change 64 + 32 < 2 ^ 61; omega)
    let cHTS := Standards.Rfc9846.client_handshake_traffic_secret H M hs hFitsHs
    let sHTS := Standards.Rfc9846.server_handshake_traffic_secret H M hs hFitsHs
    let sFK := Standards.Rfc9846.finished_key H sHTS
    let dHS := Standards.Rfc9846.Derive_Secret H hs (Standards.Rfc9846.label "derived") []
      (Standards.Rfc9846.fits_nil H)
    let ms := Standards.Rfc9846.Main_Secret H hs
    let cATS := Standards.Rfc9846.client_application_traffic_secret_0 H M ms hFitsAp
    let sATS := Standards.Rfc9846.server_application_traffic_secret_0 H M ms hFitsAp
    let ks := S.deriveKeySchedule dh (fromStdBytes thHs.toList) (fromStdBytes thAp.toList)
    (toStdBytes ks.earlySecret, toStdBytes ks.derivedEarly, toStdBytes ks.handshakeSecret,
     toStdBytes ks.clientHandshakeTrafficSecret, toStdBytes ks.serverHandshakeTrafficSecret,
     toStdBytes ks.serverFinishedKey, toStdBytes ks.derivedHandshake,
     toStdBytes ks.masterSecret, toStdBytes ks.clientAppTrafficSecret,
     toStdBytes ks.serverAppTrafficSecret) =
      (early.toList, dEarly.toList, hs.toList, cHTS.toList, sHTS.toList, sFK.toList,
       dHS.toList, ms.toList, cATS.toList, sATS.toList) :=
  tls13Scheme_deriveKeySchedule_eq_rfc9846_generic Standards.Fips180.SHA256.bytes rfl
    sha256Bytes_hashAgrees (macAgrees_hmacSHA256Bytes sha256Bytes_hashAgrees)
    S encodeDH hEarly hEmpty hExtDH hExtZ hExp M hFitsHs hFitsAp dh hDH

/-! ## Section 6: Scope Distinction vs CFRG Concrete Hybrid KEM Profiles (`Profiles.lean`) -/

/-- `HybridCombiner/Concrete/Profiles.lean` implements `draft-irtf-cfrg-concrete-hybrid-kems`
(SHA3-256 C2PRI combiner, 32-byte shared secret, PQ-first for all three profiles) rather than
RFC 10024 (bare concatenation of 64/80-byte shared secrets, ECDHE-first for P-256 and P-384).
Its component key/ciphertext byte lengths coincide with RFC 10024's share lengths, while `nSS`
is `32` rather than `64`/`80`. -/
theorem cfrg_profiles_vs_rfc10024_sizes :
    mlkem768X25519Sizes.nEK =
      Standards.Rfc10024.X25519MLKEM768.ekLength + Standards.Rfc10024.X25519MLKEM768.ECDHE.shareLength ∧
    mlkem768X25519Sizes.nCT =
      Standards.Rfc10024.X25519MLKEM768.cLength + Standards.Rfc10024.X25519MLKEM768.ECDHE.shareLength ∧
    mlkem768X25519Sizes.nSS ≠ 32 + Standards.Rfc10024.X25519MLKEM768.ECDHE.secretLength ∧
    mlkem768P256Sizes.nEK =
      Standards.Rfc10024.SecP256r1MLKEM768.ekLength + Standards.Rfc10024.SecP256r1MLKEM768.ECDHE.shareLength ∧
    mlkem768P256Sizes.nCT =
      Standards.Rfc10024.SecP256r1MLKEM768.cLength + Standards.Rfc10024.SecP256r1MLKEM768.ECDHE.shareLength ∧
    mlkem768P256Sizes.nSS ≠ 32 + Standards.Rfc10024.SecP256r1MLKEM768.ECDHE.secretLength ∧
    mlkem1024P384Sizes.nEK =
      Standards.Rfc10024.SecP384r1MLKEM1024.ekLength + Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength ∧
    mlkem1024P384Sizes.nCT =
      Standards.Rfc10024.SecP384r1MLKEM1024.cLength + Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.shareLength ∧
    mlkem1024P384Sizes.nSS ≠ 32 + Standards.Rfc10024.SecP384r1MLKEM1024.ECDHE.secretLength := by
  have ⟨hs, hss⟩ := p384_lengths
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hs]; decide
  · rw [hs]; decide
  · rw [hss]; decide

/-! ## Section 7: Concrete Boundary Divergence Witnesses and Non-Vacuity Examples -/

/-- **Divergence witness 1 (`DIVERGENT_OURS_WRONG`, RFC 9846 Section 7.1 `opaque label<7..255>`):**
both `TLS13PQHybrid.encodeHkdfLabel` and `ECH.hkdfLabel` accept an empty label `[]`, emitting
length byte `0x06` for `"tls13 "`, violating RFC 9846 Section 7.1 (`7 ≤ ("tls13 " + Label).length`,
i.e., `1 ≤ Label.length`). Consequently `tls13ExpandLabelSHA256` and `tls13DeriveSecretSHA256`
also succeed on `label = []`, whereas `Standards.Rfc9846.Label := Opaque 1 249` excludes it. -/
theorem divergence_witness_empty_hkdfLabel :
    TLS13PQHybrid.encodeHkdfLabel 32 [] [] =
      some [0x00, 0x20, 0x06, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20, 0x00] ∧
    ECH.hkdfLabel [] [] 32 =
      some [0x00, 0x20, 0x06, 0x74, 0x6c, 0x73, 0x31, 0x33, 0x20, 0x00] ∧
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (List.replicate 32 0) [] [] 32).isSome = true ∧
    ¬ (1 ≤ ([] : Standards.Bytes).length) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [TLS13PQHybrid.tls13ExpandLabelSHA256_isSome_iff, Cslib.Crypto.HKDF.ValidHKDFExpandLen]

/-- **Divergence witness 2 (`DIVERGENT_OURS_WRONG`, RFC 9846 Section 4.3.8
`opaque key_exchange<1..2^16-1>`):** `TLS13PQHybrid.encodeKeyShareEntry` accepts an empty
`keyExchange = []`, emitting `[0x11, 0xEC, 0x00, 0x00]`, which violates RFC 9846 Section 4.3.8
and is rejected (`none`) by `Standards.Rfc9846.decode Standards.Rfc9846.KeyShareEntry.read`. -/
theorem divergence_witness_empty_keyShareEntry :
    TLS13PQHybrid.encodeKeyShareEntry .x25519MLKEM768 [] = some [0x11, 0xEC, 0x00, 0x00] ∧
    Standards.Rfc9846.decode Standards.Rfc9846.KeyShareEntry.read [0x11, 0xEC, 0x00, 0x00] = none := by
  decide

/-- **Divergence witness 3 (`DIVERGENT_OURS_WRONG`, RFC 9846 Section 4.2.2 `ClientHello` bounds):**
`ECH.encodeClientHelloBody` accepts odd-length `cipherSuites` (`[0x13]`, violating
`CipherSuite cipher_suites<2..2^16-2>`) and empty `extensions = []` (violating
`Extension extensions<7..2^16-1>`), emitting byte strings rejected (`none`) by
`Standards.Rfc9846.decode Standards.Rfc9846.ClientHello.read`. -/
theorem divergence_witness_ech_clientHelloBody_bounds :
    let badCH : ECH.TLSClientHelloBody :=
      { legacyVersion := [0x03, 0x03]
        random := List.replicate 32 0x01
        legacySessionId := []
        cipherSuites := [0x13]
        legacyCompressionMethods := [0x00]
        extensions := [] }
    (ECH.encodeClientHelloBody badCH).isSome = true ∧
    (ECH.encodeClientHelloBody badCH).bind (fun bs =>
      Standards.Rfc9846.decode Standards.Rfc9846.ClientHello.read (toStdBytes bs)) = none := by
  decide

private theorem hkdfExtract_zero32_ne_nil :
    hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0) ≠
      hkdfExtractSHA256 (List.replicate 32 0) [] := by
  decide +kernel

private theorem tls13HybridKeyScheduleSHA256_earlySecret (g : HybridNamedGroup)
    (psk ssPQ ssTrad thHs thAp : List Cslib.Crypto.Byte)
    (ks : TLS13KeySchedule (List Cslib.Crypto.Byte))
    (h : tls13HybridKeyScheduleSHA256 g psk ssPQ ssTrad thHs thAp = some ks) :
    ks.earlySecret = hkdfExtractSHA256 (List.replicate 32 0)
      (if psk.isEmpty then List.replicate 32 0 else psk) := by
  simp only [tls13HybridKeyScheduleSHA256, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := h
  rw [← hEq]

/-- **Design-difference witness (`DIVERGENT_BOTH_VALID_DESIGN`, empty `psk` sentinel):**
in `tls13HybridKeyScheduleSHA256`, `psk = []` selects the 32-zero-byte non-PSK default
(`Early_Secret H (zero H)`), whereas `Standards.Rfc9846.Early_Secret H []` hashes an explicit
0-byte IKM (which produces a distinct HMAC output from 32 zero bytes). -/
theorem design_diff_witness_empty_psk_sentinel :
    (tls13HybridKeyScheduleSHA256 .x25519MLKEM768 [] (List.replicate 32 0x11)
        (List.replicate 32 0x22) (List.replicate 32 0x33) (List.replicate 32 0x44)).map
        (fun ks => toStdBytes ks.earlySecret) =
      some (Standards.Rfc9846.Early_Secret Standards.Fips180.SHA256.bytes).toList ∧
    (Standards.Rfc9846.Early_Secret Standards.Fips180.SHA256.bytes).toList ≠
      (Standards.Rfc9846.Early_Secret Standards.Fips180.SHA256.bytes [] (by decide)).toList := by
  have h1 := hkdfExtractSHA256_eq_rfc5869 (List.replicate 32 0) (List.replicate 32 0) (by decide)
  have h2 := hkdfExtractSHA256_eq_rfc5869 (List.replicate 32 0) [] (by decide)
  have hzero : toStdBytes (List.replicate 32 (0 : Cslib.Crypto.Byte)) =
      (Standards.Rfc9846.zero Standards.Fips180.SHA256.bytes).toList := by
    simp [Standards.Rfc9846.zero]
  have hEq1 : toStdBytes (hkdfExtractSHA256 (List.replicate 32 0) (List.replicate 32 0)) =
      (Standards.Rfc9846.Early_Secret Standards.Fips180.SHA256.bytes).toList := by
    rw [h1]
    unfold Standards.Rfc9846.Early_Secret
    congr 1
  have hEq2 : toStdBytes (hkdfExtractSHA256 (List.replicate 32 0) []) =
      (Standards.Rfc9846.Early_Secret Standards.Fips180.SHA256.bytes [] (by decide)).toList := by
    rw [h2]
    unfold Standards.Rfc9846.Early_Secret
    congr 1
  refine ⟨?_, ?_⟩
  · have hisSome := (tls13HybridKeyScheduleSHA256_isSome_iff .x25519MLKEM768 []
      (List.replicate 32 0x11) (List.replicate 32 0x22) (List.replicate 32 0x33)
      (List.replicate 32 0x44)).mpr (by decide)
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hisSome
    have hEqEarly := tls13HybridKeyScheduleSHA256_earlySecret _ _ _ _ _ _ ks hks
    simp only [List.isEmpty_nil, ↓reduceIte] at hEqEarly
    rw [hks, Option.map_some, hEqEarly, hEq1]
  · intro heq
    rw [← hEq1, ← hEq2] at heq
    exact hkdfExtract_zero32_ne_nil (toStdBytes_injective heq)

/-- Concrete non-vacuity example for `frameHandshakeMessage_eq_rfc9846`,
`roleCertVerifyInput_eq_rfc9846_covered`, `encodeHkdfLabel_eq_rfc9846`,
`tls13ExpandLabelSHA256_eq_rfc9846`, `encodeKeyShareEntry_eq_rfc9846`, and
`combineSharedSecret_eq_rfc10024_sharedSecret`. -/
example :
    (frameHandshakeMessage .clientHello [0x01, 0x02]).map toStdBytes =
      some (Standards.Rfc9846.Handshake.encode
        ⟨.client_hello, ⟨[0x01, 0x02], by decide⟩⟩) ∧
    toStdBytes (roleCertVerifyInput .server (fromStdBytes (Vector.replicate 32 (0xAA : Standards.Byte)).toList)) =
      Standards.Rfc9846.covered Standards.Fips180.SHA256.bytes .server (Vector.replicate 32 0xAA) ∧
    (TLS13PQHybrid.encodeHkdfLabel 32 (asciiBytes "derived") []).map toStdBytes =
      some (Standards.Rfc9846.HkdfLabel.encode
        (Standards.Rfc9846.hkdfLabel (Standards.Rfc9846.label "derived") Standards.Rfc9846.empty 32)) ∧
    (TLS13PQHybrid.tls13ExpandLabelSHA256 (fromStdBytes (Vector.replicate 32 (0x01 : Standards.Byte)).toList)
        (fromStdBytes (Standards.Rfc9846.label "finished").val) [] 32).map toStdBytes =
      some (Standards.Rfc9846.finished_key Standards.Fips180.SHA256.bytes
        (Vector.replicate 32 0x01)).toList ∧
    (encodeKeyShareEntry .x25519MLKEM768 [0xDE, 0xAD]).map toStdBytes =
      some (Standards.Rfc9846.KeyShareEntry.encode
        ⟨Standards.Rfc10024.X25519MLKEM768.value, ⟨[0xDE, 0xAD], by decide⟩⟩) ∧
    toStdBytes (combineSharedSecret .secP256r1MLKEM768
        (fromStdBytes (Vector.replicate 32 (0x11 : Standards.Byte)).toList)
        (fromStdBytes (Vector.replicate 32 (0x22 : Standards.Byte)).toList)) =
      (Standards.Rfc10024.SecP256r1MLKEM768.sharedSecret
        (Vector.replicate 32 0x11) (Vector.replicate 32 0x22)).toList := by
  refine ⟨frameHandshakeMessage_eq_rfc9846 .clientHello [0x01, 0x02] (by decide),
    roleCertVerifyInput_eq_rfc9846_covered Standards.Fips180.SHA256.bytes .server _,
    encodeHkdfLabel_eq_rfc9846 32 (asciiBytes "derived") [] (by decide) (by decide) (by decide),
    tls13ExpandLabelSHA256_eq_rfc9846 (Vector.replicate 32 0x01)
      (Standards.Rfc9846.label "finished") Standards.Rfc9846.empty 32 (by decide),
    encodeKeyShareEntry_eq_rfc9846 .x25519MLKEM768 [0xDE, 0xAD] (by decide),
    combineSharedSecret_eq_rfc10024_sharedSecret .secP256r1MLKEM768
      (Vector.replicate 32 0x11) (Vector.replicate 32 0x22)⟩

/-- Concrete non-vacuity example for `tls13HybridKeyScheduleSHA256_eq_rfc9846_noPsk`,
`tls13HybridKeyScheduleSHA256_eq_rfc9846_withPsk`, and
`encodeClientKeyShare_eq_rfc10024_clientShare` on concrete `X25519MLKEM768` inputs and a concrete
`MainHandshake`. -/
example :
    let M := mk1RTTMainHandshake [0x01, 0x00, 0x00, 0x01, 0xAA] [0x02, 0x00, 0x00, 0x01, 0xBB]
      [0x08, 0x00, 0x00, 0x00] [0x0B, 0x00, 0x00, 0x00] [0x0F, 0x00, 0x00, 0x00]
      [0x14, 0x00, 0x00, 0x00]
    let ek : Vector Standards.Byte Standards.Rfc10024.X25519MLKEM768.ekLength :=
      Vector.replicate _ 0x05
    let key : Standards.Rfc10024.X25519MLKEM768.ECDHE.Key := Vector.replicate 32 0x07
    Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .ServerHello) ∧
    Standards.Rfc9846.Fits Standards.Fips180.SHA256.bytes (M.upTo .server_Finished) ∧
    toStdBytes (encodeClientKeyShare .x25519MLKEM768
        ⟨fromStdBytes ek.toList,
         fromStdBytes (Standards.Rfc10024.X25519MLKEM768.ECDHE.key_exchange key).toList⟩) =
      (Standards.Rfc10024.X25519MLKEM768.clientShare ek key).toList := by
  refine ⟨by decide, by decide,
    encodeClientKeyShare_eq_rfc10024_clientShare .x25519MLKEM768
      (Vector.replicate _ 0x05) (Vector.replicate 32 0x07)⟩

/-- Concrete non-vacuity example for `rfc9846_clientHelloRead_encodeClientHelloBody` on a valid
RFC 9846 Section 4.2.2 `ClientHello` carrying `TLS_AES_128_GCM_SHA256` and `supported_versions`. -/
example :
    let svExt : ECH.TLSExtension := ⟨43, [0x02, 0x03, 0x04]⟩
    let stdSvExt : Standards.Rfc9846.Extension := ⟨43, ⟨[0x02, 0x03, 0x04], by decide⟩⟩
    let ch : ECH.TLSClientHelloBody :=
      { legacyVersion := [0x03, 0x03]
        random := List.replicate 32 0x01
        legacySessionId := []
        cipherSuites := [0x13, 0x01]
        legacyCompressionMethods := [0x00]
        extensions := [svExt] }
    (ECH.encodeClientHelloBody ch).bind (fun bs =>
      Standards.Rfc9846.decode Standards.Rfc9846.ClientHello.read (toStdBytes bs)) =
      some ⟨0x0303, Vector.mk (toStdBytes ch.random).toArray (by decide),
        ⟨[], by decide⟩, [#v[0x13, 0x01]], ⟨[0x00], by decide⟩, [stdSvExt]⟩ := by
  let stdSvExt : Standards.Rfc9846.Extension := ⟨43, ⟨[0x02, 0x03, 0x04], by decide⟩⟩
  have hExtEnc :
      (ECH.encodeTLSExtension ⟨43, [0x02, 0x03, 0x04]⟩).map toStdBytes =
        some stdSvExt.encode :=
    encodeTLSExtension_eq_rfc9846 ⟨43, [0x02, 0x03, 0x04]⟩ (by decide) (by decide)
  have hExtLen : stdSvExt.encode.length = 7 := by
    have hw : Standards.Rfc9846.width 65535 = 2 := by decide
    simp [stdSvExt, Standards.Rfc9846.Extension.encode, Standards.Rfc9846.Opaque.encode, hw]
  exact rfc9846_clientHelloRead_encodeClientHelloBody
    { legacyVersion := [0x03, 0x03]
      random := List.replicate 32 0x01
      legacySessionId := []
      cipherSuites := [0x13, 0x01]
      legacyCompressionMethods := [0x00]
      extensions := [⟨43, [0x02, 0x03, 0x04]⟩] }
    rfl (by decide) (by decide) (by decide)
    [#v[0x13, 0x01]] (by decide) (by decide)
    [stdSvExt]
    (by simp [List.mapM_cons, List.mapM_nil, hExtEnc])
    (by simp [hExtLen])

end SpecEquiv.Rfc9846Rfc10024TlsHybrid
