/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
public import CslibFrontier.Crypto.Protocols.HPKE.Spec
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat

/-!
# TLS Encrypted Client Hello (ECH, RFC 9849): Specification and Functional Correctness

This module formalizes the canonical byte-level wire formats, compression/padding algorithms,
HPKE Base-mode encapsulation, `accept_confirmation` derivation, and GREASE ECH payload synthesis
of IETF RFC 9849 (*TLS Encrypted Client Hello*, Rescorla, Oku, Sullivan, and Wood, March 2026)
over `List Cslib.Crypto.Byte`, stacking directly on `Cslib.Crypto.Protocols.HPKE`,
`Cslib.Crypto.Protocols.Handshake` (`TLS13Core`), `Cslib.Crypto.HKDF`, and `Cslib.Crypto.SHA2`:

1. **`ECHConfig` and HPKE `info` binding (RFC 9849, Sections 4, 4.2, 6.1, 7.1):**
   `HpkeSymmetricCipherSuite`, `HpkeKeyConfig`, `ECHConfigExtension`, `ECHConfigContents`,
   `ECHConfig`, exact wire encoders/parsers (`encodeECHConfig`, `parseECHConfig`) with round-trip
   and canonical parse characterizations (`parseECHConfigContents_eq_some_iff`,
   `parseECHConfigContents_append_eq_none`, `parseECHConfig_encodeECHConfig`,
   `parseECHConfig_eq_some_iff`, `encodeECHConfig_injective`), and HPKE `info`
   binding `echHpkeInfo cfg = "tls ech" || 0x00 || ECHConfig` (`echHpkeInfo_injective`).
2. **Inner/outer `ClientHello`, padding, outer-extension compression, and `ClientHelloOuterAAD`
   (RFC 9849, Sections 5, 5.1, 5.2, 6.1.1, 6.1.3, 10.12.4, Appendix A):**
   `TLSExtension`, `ECHClientHelloType`, `ECHClientHelloPayload`, `TLSClientHelloBody`,
   the recommended padding scheme (`echTotalPaddingLen`) with exact 32-byte alignment
   (`echPaddedLength_dvd_32`) and SNI-length independence (`echPaddedLength_sni_independent`),
   linear-time `ech_outer_extensions` (`0xfd00`) decompression (`decompressOuterExtensions`) with
   sublist / anti-amplification guarantees (`decompressOuterExtensions_sublist`,
   `decompressOuterExtensions_rejects_ech`), zeroed-payload `ClientHelloOuterAAD` invariance
   (`clientHelloOuterAAD_replace_payload`), and end-to-end Base-mode HPKE seal/open correctness
   (`echOpen_echSeal_correct`, stacking directly on `HPKE.hpke_openBase_sealBase`).
3. **`accept_confirmation` and `hrr_accept_confirmation` (RFC 9849, Sections 6.1.4, 7.2, 7.2.1):**
   exact RFC 8446 Section 7.1 `hkdfLabel` / `hkdfExpandLabel`, 8-byte tail zeroing and overwriting
   of `ServerHello.random` (`zeroServerRandomTail`, `overwriteServerRandomTail`),
   `computeAcceptConfirmation`, `computeHrrAcceptConfirmation`, SHA-256 / HKDF-SHA-256 executable
   instantiations (`computeAcceptConfirmationSHA256`, `computeHrrAcceptConfirmationSHA256`),
   honest verification soundness (`verifyAcceptConfirmation_honest`), and label domain separation
   (`echAcceptConfLabel_ne_hrrLabel`).
4. **GREASE ECH payload synthesis (RFC 9849, Sections 6.2.1 and 10.10.4):**
   `greaseECHExtension` and exact wire-length parity with real ECH extensions
   (`greaseECHExtension_length_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.echVersion`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOuterExtensionsType`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echExportOnlyAeadId`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echInfoPrefix`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echAcceptConfLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHrrAcceptConfLabel`: RFC 9849 constants and labels.
* `Cslib.Crypto.Protocols.Handshake.ECH.HpkeSymmetricCipherSuite`,
  `Cslib.Crypto.Protocols.Handshake.ECH.HpkeKeyConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfigExtension`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfigContents`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHpkeInfo`: RFC 9849 Section 4 configuration wire codec
  and Section 6.1 HPKE `info` binding.
* `Cslib.Crypto.Protocols.Handshake.ECH.TLSExtension`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHClientHelloType`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ECHClientHelloPayload`,
  `Cslib.Crypto.Protocols.Handshake.ECH.TLSClientHelloBody`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echNamePaddingLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echBlockRoundPadLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echTotalPaddingLen`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeEncodedClientHelloInner`,
  `Cslib.Crypto.Protocols.Handshake.ECH.reconstructClientHelloInner`,
  `Cslib.Crypto.Protocols.Handshake.ECH.clientHelloOuterAAD`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echConfigSuiteValid`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echSealClientHello`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOpenClientHello`: RFC 9849 Sections 4–7 ClientHello
  encoding, padding, compression, AAD authentication, configuration/suite validation, and HPKE
  sealing/opening.
* `Cslib.Crypto.Protocols.Handshake.ECH.hkdfLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.hkdfExpandLabel`,
  `Cslib.Crypto.Protocols.Handshake.ECH.zeroServerRandomTail`,
  `Cslib.Crypto.Protocols.Handshake.ECH.overwriteServerRandomTail`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmation`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeHrrAcceptConfirmation`,
  `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmationSHA256`,
  `Cslib.Crypto.Protocols.Handshake.ECH.verifyAcceptConfirmation`: RFC 9849 Sections 6.1.4 and 7.2
  confirmation derivation and verification.
* `Cslib.Crypto.Protocols.Handshake.ECH.greaseECHExtension`: RFC 9849 Section 6.2.1 GREASE ECH
  extension constructor.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfigContents_eq_some_iff`,
  `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfigContents_append_eq_none`,
  `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfig_encodeECHConfig`,
  `Cslib.Crypto.Protocols.Handshake.ECH.parseECHConfig_eq_some_iff`,
  `Cslib.Crypto.Protocols.Handshake.ECH.encodeECHConfig_injective`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echHpkeInfo_injective`: `ECHConfig` canonical wire round
  trip, trailing-bytes rejection, and HPKE `info` binding injectivity.
* `Cslib.Crypto.Protocols.Handshake.ECH.echPaddedLength_dvd_32`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echPaddedLength_sni_independent`: 32-byte alignment and
  SNI-length independence of RFC 9849 Section 6.1.3 padding.
* `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_sublist`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_length_le`,
  `Cslib.Crypto.Protocols.Handshake.ECH.decompressOuterExtensions_rejects_ech`: anti-amplification
  and security invariants of RFC 9849 Appendix A outer-extension decompression.
* `Cslib.Crypto.Protocols.Handshake.ECH.reconstructClientHelloInner_encode`,
  `Cslib.Crypto.Protocols.Handshake.ECH.clientHelloOuterAAD_replace_payload`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echOpen_echSeal_correct`: end-to-end byte-level ECH
  encryption/decryption and inner-ClientHello reconstruction correctness.
* `Cslib.Crypto.Protocols.Handshake.ECH.computeAcceptConfirmation_length`,
  `Cslib.Crypto.Protocols.Handshake.ECH.verifyAcceptConfirmation_honest`,
  `Cslib.Crypto.Protocols.Handshake.ECH.hkdfLabel_injective`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echAcceptConfLabel_ne_hrrLabel`: exact 8-byte confirmation
  length, honest verification soundness, and `HkdfLabel` domain separation.
* `Cslib.Crypto.Protocols.Handshake.ECH.greaseECHExtension_length_eq`: exact wire-length parity
  between real ECH and GREASE ECH outer extensions.

## References

* E. Rescorla, K. Oku, N. Sullivan, and C. A. Wood, *TLS Encrypted Client Hello*, IETF RFC 9849,
  March 2026, Sections 4, 4.2, 5, 5.1, 5.2, 6.1, 6.1.1, 6.1.3, 6.1.4, 6.2.1, 7.1, 7.2, 7.2.1,
  10.10.4, 10.12.4, 11.1, and Appendix A.
* E. Rescorla, *The Transport Layer Security (TLS) Protocol Version 1.3*, IETF RFC 8446, August
  2018, Sections 4.1.2, 4.2, 4.4.1, and 7.1 (locator not verified).
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4–6 and 7.3 (locator not verified).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2--2.3.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.ECH

open Cslib.Crypto
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.OPRF.RFC9497

/-! ### 1. RFC 9849 Constants, Labels, and Framing Helpers -/

/-- RFC 9849 Sections 4 and 11.1 `encrypted_client_hello` extension type and ECH version
(`0xfe0d`). -/
@[expose] def echVersion : ℕ := 0xfe0d

/-- RFC 9849 Sections 5.1 and 11.1 `ech_outer_extensions` extension type (`0xfd00`). -/
@[expose] def echOuterExtensionsType : ℕ := 0xfd00

/-- Export-only HPKE AEAD identifier (`0xffff`, defined in RFC 9180 Section 7.3), excluded from
RFC 9849 Section 4 `HpkeSymmetricCipherSuite` selection for encrypting `ClientHelloInner`. -/
@[expose] def echExportOnlyAeadId : ℕ := 0xffff

/-- RFC 9849 Sections 6.1 and 7.1 HPKE `info` domain-separation prefix `"tls ech" || 0x00`. -/
@[expose] def echInfoPrefix : List Byte :=
  asciiBytes "tls ech" ++ [0x00]

/-- RFC 9849 Section 7.2 `accept_confirmation` label `"ech accept confirmation"`. -/
@[expose] def echAcceptConfLabel : List Byte :=
  asciiBytes "ech accept confirmation"

/-- RFC 9849 Section 7.2.1 `hrr_accept_confirmation` label `"hrr ech accept confirmation"`. -/
@[expose] def echHrrAcceptConfLabel : List Byte :=
  asciiBytes "hrr ech accept confirmation"

/-- RFC 8446 Section 7.1 `HkdfLabel` prefix `"tls13 "`. -/
@[expose] def tls13LabelPrefix : List Byte :=
  asciiBytes "tls13 "

/-- Encode a 1-byte length-prefixed TLS opaque vector `opaque v<0..255>`. -/
@[expose] def frameOpaque1 (bs : List Byte) : Option (List Byte) :=
  if h : bs.length < 256 then some (⟨bs.length, h⟩ :: bs) else none

/-- Parse one 1-byte length-prefixed TLS opaque vector from the front of `stream`. -/
@[expose] def parseOpaque1 : List Byte → Option (List Byte × List Byte)
  | b :: tail =>
      if b.val ≤ tail.length then some (tail.take b.val, tail.drop b.val) else none
  | [] => none

private theorem parseOpaque1_append {bs framed : List Byte}
    (h : frameOpaque1 bs = some framed) (rest : List Byte) :
    parseOpaque1 (framed ++ rest) = some (bs, rest) := by
  simp only [frameOpaque1, Option.dite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, rfl⟩ := h
  simp [parseOpaque1]

private theorem encode_of_parseOpaque1 {stream bs rest : List Byte}
    (h : parseOpaque1 stream = some (bs, rest)) :
    ∃ framed, frameOpaque1 bs = some framed ∧ stream = framed ++ rest := by
  cases stream with
  | nil => cases h
  | cons b tail =>
    simp only [parseOpaque1] at h
    split at h
    · next hle =>
      cases h
      have hlen : (tail.take b.val).length = b.val := List.length_take_of_le hle
      have hlt : (tail.take b.val).length < 256 := by rw [hlen]; exact b.isLt
      refine ⟨b :: tail.take b.val, ?_, ?_⟩
      · simp only [frameOpaque1, hlt, ↓reduceDIte, Option.some.injEq, List.cons.injEq, and_true]
        exact Fin.ext hlen
      · simp only [List.cons_append, List.take_append_drop]
    · cases h

/-- Parse one 2-byte big-endian unsigned integer from the front of `stream`. -/
@[expose] def parseUint16 : List Byte → Option (ℕ × List Byte)
  | b₀ :: b₁ :: tail => some (os2ip [b₀, b₁], tail)
  | _ => none

private theorem parseUint16_append {n : ℕ} {bs : List Byte}
    (h : i2osp 2 n = some bs) (rest : List Byte) :
    parseUint16 (bs ++ rest) = some (n, rest) := by
  match bs, i2osp_length h, h with
  | [b₀, b₁], _, h =>
    simp only [List.cons_append, List.nil_append, parseUint16, os2ip_i2osp h]

private theorem encode_of_parseUint16 {stream rest : List Byte} {n : ℕ}
    (h : parseUint16 stream = some (n, rest)) :
    ∃ bs, i2osp 2 n = some bs ∧ stream = bs ++ rest := by
  match stream with
  | [] | [_] => cases h
  | b₀ :: b₁ :: tail =>
    cases h
    refine ⟨[b₀, b₁], ?_, rfl⟩
    simpa only [List.length_cons, List.length_nil] using i2osp_os2ip [b₀, b₁]

/-- Encode a list of items by concatenating their individual encodings in order. -/
@[expose] def encodeListWith {α : Type*} (enc : α → Option (List Byte)) :
    List α → Option (List Byte)
  | [] => some []
  | x :: xs => do
      let bx ← enc x
      let bxs ← encodeListWith enc xs
      return bx ++ bxs

/-- Repeatedly parse items from `stream` using a strictly-consuming parser until empty. -/
@[expose] def parseListAux {α : Type*} (parseOne : List Byte → Option (α × List Byte)) :
    ℕ → List Byte → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs => do
      let (x, rest) ← parseOne bs
      let xs ← parseListAux parseOne fuel rest
      return x :: xs

private theorem parseListAux_encodeListWith {α : Type*}
    (enc : α → Option (List Byte)) (parseOne : List Byte → Option (α × List Byte))
    (hstep : ∀ x bx rest, enc x = some bx → parseOne (bx ++ rest) = some (x, rest))
    (hpos : ∀ x bx, enc x = some bx → 0 < bx.length)
    {xs : List α} {bs : List Byte} (h : encodeListWith enc xs = some bs)
    {fuel : ℕ} (hfuel : bs.length ≤ fuel) :
    parseListAux parseOne fuel bs = some xs := by
  induction xs generalizing bs fuel with
  | nil =>
    cases h
    cases fuel <;> rfl
  | cons x xs ih =>
    simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨bx, hbx, bxs, hbxs, rfl⟩ := h
    cases bx with
    | nil => exact absurd (hpos x [] hbx) (by decide)
    | cons hd tl =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        have hf : bxs.length ≤ f := by
          simp only [List.length_append, List.length_cons] at hfuel
          omega
        simp only [List.cons_append, parseListAux, Option.bind_eq_bind, Option.pure_def,
          show parseOne (hd :: (tl ++ bxs)) = some (x, bxs) from hstep x (hd :: tl) bxs hbx,
          Option.bind_some, ih hbxs hf]

private theorem encodeListWith_of_parseListAux {α : Type*}
    {enc : α → Option (List Byte)} {parseOne : List Byte → Option (α × List Byte)}
    (hconv : ∀ {stream x rest}, parseOne stream = some (x, rest) →
      ∃ bx, enc x = some bx ∧ stream = bx ++ rest)
    {fuel : ℕ} {bs : List Byte} {xs : List α}
    (h : parseListAux parseOne fuel bs = some xs) :
    encodeListWith enc xs = some bs := by
  induction fuel generalizing bs xs with
  | zero =>
    cases bs with
    | nil => cases h; rfl
    | cons _ _ => cases h
  | succ f ih =>
    cases bs with
    | nil => cases h; rfl
    | cons b tl =>
      simp only [parseListAux, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨⟨x, rest⟩, h1, xs', h2, rfl⟩ := h
      obtain ⟨bx, hbx, hsplit⟩ := hconv h1
      simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def, hbx, ih h2,
        Option.bind_some, hsplit]

private theorem encodeListWith_length_eq {α : Type*} {enc : α → Option (List Byte)} {k : ℕ}
    (hlen : ∀ x bx, enc x = some bx → bx.length = k) {xs : List α} {bs : List Byte}
    (h : encodeListWith enc xs = some bs) : bs.length = k * xs.length := by
  induction xs generalizing bs with
  | nil =>
    cases h
    simp
  | cons x xs ih =>
    simp only [encodeListWith, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨bx, hbx, bxs, hbxs, rfl⟩ := h
    rw [List.length_append, hlen x bx hbx, ih hbxs, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-! ### 2. `ECHConfig`, `ECHConfigContents`, and HPKE `info` Binding (RFC 9849 §4, §6.1) -/

/-- RFC 9849 Section 4 `HpkeSymmetricCipherSuite` pairing a 16-bit `kdf_id` and `aead_id`. -/
structure HpkeSymmetricCipherSuite where
  /-- 16-bit HPKE KDF identifier (`HpkeKdfId`). -/
  kdfId : ℕ
  /-- 16-bit HPKE AEAD identifier (`HpkeAeadId`). -/
  aeadId : ℕ
  deriving DecidableEq, Repr

/-- Serialize `HpkeSymmetricCipherSuite` as `I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`. -/
@[expose] def encodeCipherSuite (cs : HpkeSymmetricCipherSuite) : Option (List Byte) := do
  let k ← i2osp 2 cs.kdfId
  let a ← i2osp 2 cs.aeadId
  return k ++ a

/-- Parse one 4-byte `HpkeSymmetricCipherSuite` from the front of `stream`. -/
@[expose] def parseCipherSuite (stream : List Byte) :
    Option (HpkeSymmetricCipherSuite × List Byte) := do
  let (k, r₁) ← parseUint16 stream
  let (a, r₂) ← parseUint16 r₁
  return (⟨k, a⟩, r₂)

private theorem parseCipherSuite_append {cs : HpkeSymmetricCipherSuite} {bs : List Byte}
    (h : encodeCipherSuite cs = some bs) (rest : List Byte) :
    parseCipherSuite (bs ++ rest) = some (cs, rest) := by
  simp only [encodeCipherSuite, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨k, hk, a, ha, rfl⟩ := h
  simp only [parseCipherSuite, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hk, parseUint16_append ha, Option.bind_some]

private theorem encode_of_parseCipherSuite {stream rest : List Byte} {cs : HpkeSymmetricCipherSuite}
    (h : parseCipherSuite stream = some (cs, rest)) :
    ∃ bs, encodeCipherSuite cs = some bs ∧ stream = bs ++ rest := by
  simp only [parseCipherSuite, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨⟨k, r₁⟩, hk, ⟨a, r₂⟩, ha, heq⟩ := h
  cases heq
  obtain ⟨kb, hkb, rfl⟩ := encode_of_parseUint16 hk
  obtain ⟨ab, hab, rfl⟩ := encode_of_parseUint16 ha
  exact ⟨kb ++ ab, by simp only [encodeCipherSuite, Option.bind_eq_bind, Option.pure_def, hkb, hab,
    Option.bind_some], (List.append_assoc kb ab r₂).symm⟩

private theorem encodeCipherSuite_length {cs : HpkeSymmetricCipherSuite} {bs : List Byte}
    (h : encodeCipherSuite cs = some bs) : bs.length = 4 := by
  simp only [encodeCipherSuite, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨k, hk, a, ha, rfl⟩ := h
  rw [List.length_append, i2osp_length hk, i2osp_length ha]

/-- RFC 9849 Section 4 `HpkeKeyConfig` carrying the client-facing server's HPKE public key,
1-byte `config_id`, 16-bit `kem_id`, and non-empty list of supported symmetric cipher suites. -/
structure HpkeKeyConfig where
  /-- One-byte configuration identifier `config_id`. -/
  configId : Byte
  /-- 16-bit HPKE KEM identifier `kem_id`. -/
  kemId : ℕ
  /-- Serialized HPKE public key (`opaque public_key<1..2^16-1>`). -/
  publicKey : List Byte
  /-- Non-empty list of supported `(kdf_id, aead_id)` pairs (`cipher_suites<4..2^16-4>`). -/
  cipherSuites : List HpkeSymmetricCipherSuite
  deriving DecidableEq, Repr

/-- Serialize `HpkeKeyConfig` per RFC 9849 Section 4, enforcing `1 ≤ publicKey.length < 65536`
and `4 ≤ 4 * cipherSuites.length ≤ 65532`. -/
@[expose] def encodeHpkeKeyConfig (kc : HpkeKeyConfig) : Option (List Byte) := do
  if kc.publicKey.isEmpty || kc.cipherSuites.isEmpty then none
  else
    let kem ← i2osp 2 kc.kemId
    let pk ← Wire.lenPrefixed kc.publicKey
    let csRaw ← encodeListWith encodeCipherSuite kc.cipherSuites
    if 65532 < csRaw.length then none
    else
      let csFramed ← Wire.lenPrefixed csRaw
      return kc.configId :: (kem ++ pk ++ csFramed)

/-- Parse one `HpkeKeyConfig` from the front of `stream`. -/
@[expose] def parseHpkeKeyConfig : List Byte → Option (HpkeKeyConfig × List Byte)
  | cid :: tail => do
      let (kemId, r₁) ← parseUint16 tail
      let (pk, r₂) ← Wire.parseLenPrefixed r₁
      let (csRaw, r₃) ← Wire.parseLenPrefixed r₂
      if pk.isEmpty || csRaw.isEmpty || 65532 < csRaw.length then none
      else
        let suites ← parseListAux parseCipherSuite csRaw.length csRaw
        return (⟨cid, kemId, pk, suites⟩, r₃)
  | [] => none

private theorem parseHpkeKeyConfig_append {kc : HpkeKeyConfig} {bs : List Byte}
    (h : encodeHpkeKeyConfig kc = some bs) (rest : List Byte) :
    parseHpkeKeyConfig (bs ++ rest) = some (kc, rest) := by
  simp only [encodeHpkeKeyConfig, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Bool.or_eq_true, not_or,
    Bool.not_eq_true] at h
  obtain ⟨⟨hpkNe, hcsListNe⟩, kem, hkem, pk, hpk, csRaw, hcsRaw, hcsLe, csFramed, hcsFramed,
    rfl⟩ := h
  have hcsLen : csRaw.length = 4 * kc.cipherSuites.length :=
    encodeListWith_length_eq (fun _ _ => encodeCipherSuite_length) hcsRaw
  have hcsNonEmpty : csRaw.isEmpty = false := by
    simp only [List.isEmpty_eq_false_iff, ne_eq, ← List.length_eq_zero_iff] at hcsListNe ⊢
    omega
  have hparseSuites : parseListAux parseCipherSuite csRaw.length csRaw = some kc.cipherSuites :=
    parseListAux_encodeListWith encodeCipherSuite parseCipherSuite
      (fun _ _ _ hx => parseCipherSuite_append hx _)
      (fun _ _ hx => by rw [encodeCipherSuite_length hx]; decide) hcsRaw le_rfl
  simp only [List.cons_append, List.append_assoc, parseHpkeKeyConfig, Option.bind_eq_bind,
    Option.pure_def, parseUint16_append hkem, Wire.parseLenPrefixed_append hpk,
    Wire.parseLenPrefixed_append hcsFramed, Option.bind_some, hpkNe, hcsNonEmpty, hcsLe,
    Bool.or_self, decide_false, Bool.false_eq_true, ↓reduceIte, hparseSuites]

private theorem encode_of_parseHpkeKeyConfig {stream rest : List Byte} {kc : HpkeKeyConfig}
    (h : parseHpkeKeyConfig stream = some (kc, rest)) :
    ∃ bs, encodeHpkeKeyConfig kc = some bs ∧ stream = bs ++ rest := by
  cases stream with
  | nil => cases h
  | cons cid tail =>
    simp only [parseHpkeKeyConfig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.ite_none_left_eq_some, Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq,
      Option.some.injEq] at h
    obtain ⟨⟨kemId, r₁⟩, hkem, ⟨pk, r₂⟩, hpk, ⟨csRaw, r₃⟩, hcs, ⟨⟨hpkNe, hcsNe⟩, hcsLe⟩,
      suites, hsuites, heq⟩ := h
    cases heq
    obtain ⟨kemB, hkemB, rfl⟩ := encode_of_parseUint16 hkem
    obtain ⟨pkB, hpkB, rfl⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hpk
    obtain ⟨csB, hcsB, rfl⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hcs
    have hcsEnc : encodeListWith encodeCipherSuite suites = some csRaw :=
      encodeListWith_of_parseListAux encode_of_parseCipherSuite hsuites
    have hsuitesNe : suites.isEmpty = false := by
      cases suites with
      | nil =>
        cases hcsEnc
        cases hcsNe
      | cons _ _ => rfl
    refine ⟨cid :: (kemB ++ pkB ++ csB), ?_, ?_⟩
    · simp only [encodeHpkeKeyConfig, hpkNe, hsuitesNe, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hkemB, hpkB, hcsEnc, hcsLe, hcsB,
        Option.bind_some]
    · simp only [List.cons_append, List.append_assoc]

/-- RFC 9849 Sections 4 and 4.2 `ECHConfigExtension` (`uint16 type; opaque data<0..2^16-1>`). -/
structure ECHConfigExtension where
  /-- 16-bit ECH configuration extension type (`ECHConfigExtensionType`). -/
  extType : ℕ
  /-- Opaque extension payload (`data<0..2^16-1>`). -/
  data : List Byte
  deriving DecidableEq, Repr

/-- RFC 9849 Section 4.2 mandatory extension bit: high-order bit of the 16-bit type is set
(`0x8000 ≤ extType`). -/
@[expose] def ECHConfigExtension.isMandatory (e : ECHConfigExtension) : Bool :=
  decide (0x8000 ≤ e.extType)

/-- Unfolding equation for `ECHConfigExtension.isMandatory`. -/
@[simp, scoped grind =] theorem ECHConfigExtension.isMandatory_eq_true_iff
    (e : ECHConfigExtension) : e.isMandatory = true ↔ 0x8000 ≤ e.extType := by
  simp [ECHConfigExtension.isMandatory]

/-- Serialize one `ECHConfigExtension` as `I2OSP(type, 2) || len2(data)`. -/
@[expose] def encodeECHConfigExtension (e : ECHConfigExtension) : Option (List Byte) := do
  let ty ← i2osp 2 e.extType
  let d ← Wire.lenPrefixed e.data
  return ty ++ d

/-- Parse one `ECHConfigExtension` from the front of `stream`. -/
@[expose] def parseECHConfigExtension (stream : List Byte) :
    Option (ECHConfigExtension × List Byte) := do
  let (ty, r₁) ← parseUint16 stream
  let (d, r₂) ← Wire.parseLenPrefixed r₁
  return (⟨ty, d⟩, r₂)

private theorem parseECHConfigExtension_append {e : ECHConfigExtension} {bs : List Byte}
    (h : encodeECHConfigExtension e = some bs) (rest : List Byte) :
    parseECHConfigExtension (bs ++ rest) = some (e, rest) := by
  simp only [encodeECHConfigExtension, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  simp only [parseECHConfigExtension, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hty, Wire.parseLenPrefixed_append hd, Option.bind_some]

private theorem encode_of_parseECHConfigExtension {stream rest : List Byte}
    {e : ECHConfigExtension} (h : parseECHConfigExtension stream = some (e, rest)) :
    ∃ bs, encodeECHConfigExtension e = some bs ∧ stream = bs ++ rest := by
  simp only [parseECHConfigExtension, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨⟨ty, r₁⟩, hty, ⟨d, r₂⟩, hd, heq⟩ := h
  cases heq
  obtain ⟨tyB, htyB, rfl⟩ := encode_of_parseUint16 hty
  obtain ⟨dB, hdB, rfl⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hd
  exact ⟨tyB ++ dB, by simp only [encodeECHConfigExtension, Option.bind_eq_bind, Option.pure_def,
    htyB, hdB, Option.bind_some], (List.append_assoc tyB dB r₂).symm⟩

private theorem encodeECHConfigExtension_length_pos {e : ECHConfigExtension} {bs : List Byte}
    (h : encodeECHConfigExtension e = some bs) : 0 < bs.length := by
  simp only [encodeECHConfigExtension, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ty, hty, _, _, rfl⟩ := h
  rw [List.length_append, i2osp_length hty]
  omega

/-- RFC 9849 Section 4 `ECHConfigContents` body. -/
structure ECHConfigContents where
  /-- HPKE key configuration (`key_config`). -/
  keyConfig : HpkeKeyConfig
  /-- Maximum backend server name length hint used for padding (`maximum_name_length`). -/
  maximumNameLength : Byte
  /-- Client-facing server DNS name (`opaque public_name<1..255>`). -/
  publicName : List Byte
  /-- Configuration extensions (`ECHConfigExtension extensions<0..2^16-1>`). -/
  extensions : List ECHConfigExtension
  deriving DecidableEq, Repr

/-- Serialize `ECHConfigContents` per RFC 9849 Section 4, enforcing `1 ≤ publicName.length ≤ 255`
and `< 65536` serialized extension bytes. -/
@[expose] def encodeECHConfigContents (c : ECHConfigContents) : Option (List Byte) := do
  if c.publicName.isEmpty then none
  else
    let kc ← encodeHpkeKeyConfig c.keyConfig
    let pn ← frameOpaque1 c.publicName
    let extsRaw ← encodeListWith encodeECHConfigExtension c.extensions
    let extsFramed ← Wire.lenPrefixed extsRaw
    return kc ++ [c.maximumNameLength] ++ pn ++ extsFramed

/-- Parse `ECHConfigContents` consuming the entire `stream`. -/
@[expose] def parseECHConfigContents (stream : List Byte) : Option ECHConfigContents := do
  let (kc, r₁) ← parseHpkeKeyConfig stream
  match r₁ with
  | [] => none
  | maxLen :: r₂ =>
    let (pn, r₃) ← parseOpaque1 r₂
    if pn.isEmpty then none
    else
      let (extsRaw, rem) ← Wire.parseLenPrefixed r₃
      if rem.isEmpty then
        let exts ← parseListAux parseECHConfigExtension extsRaw.length extsRaw
        return ⟨kc, maxLen, pn, exts⟩
      else none

/-- `parseECHConfigContents` left-inverts `encodeECHConfigContents`. -/
theorem parseECHConfigContents_encode {c : ECHConfigContents} {bs : List Byte}
    (h : encodeECHConfigContents c = some bs) :
    parseECHConfigContents bs = some c := by
  simp only [encodeECHConfigContents, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Bool.not_eq_true] at h
  obtain ⟨hpnFalse, kc, hkc, pn, hpn, extsRaw, hextsRaw, extsFramed, hextsFramed, rfl⟩ := h
  have hparseExts := parseListAux_encodeListWith encodeECHConfigExtension parseECHConfigExtension
    (fun _ _ _ hx => parseECHConfigExtension_append hx _)
    (fun _ _ hx => encodeECHConfigExtension_length_pos hx) hextsRaw le_rfl
  have h3 := Wire.parseLenPrefixed_append hextsFramed []
  simp only [List.append_nil] at h3
  simp only [List.append_assoc, List.cons_append, List.nil_append, parseECHConfigContents,
    Option.bind_eq_bind, Option.pure_def, parseHpkeKeyConfig_append hkc, parseOpaque1_append hpn,
    h3, Option.bind_some, hpnFalse, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, hparseExts]

/-- Exact canonical characterization of `parseECHConfigContents`: a byte list parses to `c` if and
only if `encodeECHConfigContents c = some bs` (in particular, trailing bytes after `extensions` are
rejected, RFC 9849 Section 4). -/
theorem parseECHConfigContents_eq_some_iff {bs : List Byte} {c : ECHConfigContents} :
    parseECHConfigContents bs = some c ↔ encodeECHConfigContents c = some bs := by
  refine ⟨fun h => ?_, parseECHConfigContents_encode⟩
  simp only [parseECHConfigContents, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff] at h
  obtain ⟨⟨kc, r₁⟩, hkc, htail⟩ := h
  cases r₁ with
  | nil => cases htail
  | cons maxLen r₂ =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Bool.not_eq_true, Option.some.injEq] at htail
    obtain ⟨⟨pn, r₃⟩, hpn, hpnNe, ⟨extsRaw, rem⟩, hextsRaw, hremEmpty, exts, hexts, rfl⟩ := htail
    cases rem with
    | cons _ _ => cases hremEmpty
    | nil =>
      obtain ⟨kcB, hkcB, rfl⟩ := encode_of_parseHpkeKeyConfig hkc
      obtain ⟨pnB, hpnB, rfl⟩ := encode_of_parseOpaque1 hpn
      obtain ⟨extsB, hextsB, rfl⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hextsRaw
      have hextsEnc : encodeListWith encodeECHConfigExtension exts = some extsRaw :=
        encodeListWith_of_parseListAux encode_of_parseECHConfigExtension hexts
      simp only [encodeECHConfigContents, hpnNe, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.pure_def, hkcB, hpnB, hextsEnc, hextsB, Option.bind_some,
        List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- `parseECHConfigContents` rejects any valid serialized `ECHConfigContents` followed by non-empty
trailing bytes `extra` (RFC 9849 Section 4). -/
theorem parseECHConfigContents_append_eq_none {c : ECHConfigContents} {bs extra : List Byte}
    (h : encodeECHConfigContents c = some bs) (hextra : extra ≠ []) :
    parseECHConfigContents (bs ++ extra) = none := by
  simp only [encodeECHConfigContents, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Bool.not_eq_true] at h
  obtain ⟨hpnFalse, kc, hkc, pn, hpn, extsRaw, _, extsFramed, hextsFramed, rfl⟩ := h
  have hremFalse : extra.isEmpty = false := List.isEmpty_eq_false_iff.mpr hextra
  simp only [List.append_assoc, List.cons_append, List.nil_append, parseECHConfigContents,
    Option.bind_eq_bind, Option.pure_def, parseHpkeKeyConfig_append hkc, parseOpaque1_append hpn,
    Wire.parseLenPrefixed_append hextsFramed, Option.bind_some, hpnFalse, hremFalse,
    Bool.false_eq_true, ↓reduceIte]

/-- RFC 9849 Section 4 `ECHConfig` envelope (`version`, `length`, `contents`). -/
structure ECHConfig where
  /-- 16-bit ECH version (`0xfe0d` for RFC 9849). -/
  version : ℕ
  /-- Version-specific configuration contents. -/
  contents : ECHConfigContents
  deriving DecidableEq, Repr

/-- Serialize `ECHConfig` as `I2OSP(version, 2) || len2(encodeECHConfigContents contents)`
(RFC 9849 Section 4). -/
@[expose] def encodeECHConfig (cfg : ECHConfig) : Option (List Byte) := do
  let ver ← i2osp 2 cfg.version
  let body ← encodeECHConfigContents cfg.contents
  let framed ← Wire.lenPrefixed body
  return ver ++ framed

/-- Parse one `ECHConfig` from the front of `stream`, returning `(cfg, rest)`. -/
@[expose] def parseECHConfig (stream : List Byte) : Option (ECHConfig × List Byte) := do
  let (ver, r₁) ← parseUint16 stream
  let (body, r₂) ← Wire.parseLenPrefixed r₁
  let contents ← parseECHConfigContents body
  return (⟨ver, contents⟩, r₂)

/-- Exact prefix-free round trip for `ECHConfig` serialization (RFC 9849 Section 4). -/
theorem parseECHConfig_encodeECHConfig {cfg : ECHConfig} {bs : List Byte}
    (h : encodeECHConfig cfg = some bs) (rest : List Byte) :
    parseECHConfig (bs ++ rest) = some (cfg, rest) := by
  simp only [encodeECHConfig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ver, hver, body, hbody, framed, hframed, rfl⟩ := h
  simp only [parseECHConfig, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hver, Wire.parseLenPrefixed_append hframed,
    parseECHConfigContents_encode hbody, Option.bind_some]

/-- Exact canonical characterization of `parseECHConfig`: a byte stream parses to `(cfg, rest)` if
and only if it factors as `bs ++ rest` with `encodeECHConfig cfg = some bs` (RFC 9849 Section 4). -/
theorem parseECHConfig_eq_some_iff {stream rest : List Byte} {cfg : ECHConfig} :
    parseECHConfig stream = some (cfg, rest) ↔
      ∃ bs, encodeECHConfig cfg = some bs ∧ stream = bs ++ rest := by
  refine ⟨fun h => ?_, fun ⟨_, hbs, hstream⟩ => hstream ▸ parseECHConfig_encodeECHConfig hbs rest⟩
  simp only [parseECHConfig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨⟨ver, r₁⟩, hver, ⟨body, r₂⟩, hbody, contents, hcontents, heq⟩ := h
  cases heq
  obtain ⟨verB, hverB, rfl⟩ := encode_of_parseUint16 hver
  obtain ⟨framed, hframed, rfl⟩ := Wire.parseLenPrefixed_eq_some_iff.mp hbody
  have hcontEnc : encodeECHConfigContents contents = some body :=
    parseECHConfigContents_eq_some_iff.mp hcontents
  exact ⟨verB ++ framed, by simp only [encodeECHConfig, Option.bind_eq_bind, Option.pure_def,
    hverB, hcontEnc, hframed, Option.bind_some], (List.append_assoc verB framed r₂).symm⟩

/-- `encodeECHConfig` is injective on all successfully serialized configurations. -/
theorem encodeECHConfig_injective {c₁ c₂ : ECHConfig} {bs : List Byte}
    (h₁ : encodeECHConfig c₁ = some bs) (h₂ : encodeECHConfig c₂ = some bs) :
    c₁ = c₂ :=
  (Prod.mk.inj (Option.some.inj
    ((parseECHConfig_encodeECHConfig h₁ []).symm.trans (parseECHConfig_encodeECHConfig h₂ [])))).1

/-- RFC 9849 Sections 6.1 and 7.1 HPKE `info` input `"tls ech" || 0x00 || ECHConfig`. -/
@[expose] def echHpkeInfo (cfg : ECHConfig) : Option (List Byte) :=
  (encodeECHConfig cfg).map (echInfoPrefix ++ ·)

/-- Distinct `ECHConfig`s bind to distinct HPKE `info` octet strings. -/
theorem echHpkeInfo_injective {c₁ c₂ : ECHConfig} {info : List Byte}
    (h₁ : echHpkeInfo c₁ = some info) (h₂ : echHpkeInfo c₂ = some info) :
    c₁ = c₂ := by
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  exact encodeECHConfig_injective hb₁ (List.append_cancel_left heq.symm ▸ hb₂)

/-! ### 3. TLS Extensions, `ECHClientHello`, and `TLSClientHelloBody` (RFC 9849 §5) -/

/-- RFC 8446 Section 4.2 TLS extension (`uint16 extension_type; opaque extension_data<0..2^16-1>`).
-/
structure TLSExtension where
  /-- 16-bit TLS `ExtensionType`. -/
  extType : ℕ
  /-- Opaque extension payload bytes (`<0..2^16-1>`). -/
  data : List Byte
  deriving DecidableEq, Repr

/-- Serialize one `TLSExtension` as `I2OSP(extType, 2) || len2(data)`. -/
@[expose] def encodeTLSExtension (e : TLSExtension) : Option (List Byte) := do
  let ty ← i2osp 2 e.extType
  let d ← Wire.lenPrefixed e.data
  return ty ++ d

/-- Parse one `TLSExtension` from the front of `stream`. -/
@[expose] def parseTLSExtension (stream : List Byte) : Option (TLSExtension × List Byte) := do
  let (ty, r₁) ← parseUint16 stream
  let (d, r₂) ← Wire.parseLenPrefixed r₁
  return (⟨ty, d⟩, r₂)

private theorem parseTLSExtension_append {e : TLSExtension} {bs : List Byte}
    (h : encodeTLSExtension e = some bs) (rest : List Byte) :
    parseTLSExtension (bs ++ rest) = some (e, rest) := by
  simp only [encodeTLSExtension, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  simp only [parseTLSExtension, List.append_assoc, Option.bind_eq_bind, Option.pure_def,
    parseUint16_append hty, Wire.parseLenPrefixed_append hd, Option.bind_some]

private theorem encodeTLSExtension_length {e : TLSExtension} {bs : List Byte}
    (h : encodeTLSExtension e = some bs) : bs.length = 4 + e.data.length := by
  simp only [encodeTLSExtension, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ty, hty, d, hd, rfl⟩ := h
  rw [List.length_append, i2osp_length hty, Wire.lenPrefixed_length hd]
  omega

/-- RFC 9849 Section 5 `ECHClientHelloType` (`outer(0)`, `inner(1)`). -/
inductive ECHClientHelloType where
  /-- Outer `ClientHello` carrying encrypted inner payload (`0x00`). -/
  | outer
  /-- Inner `ClientHello` marker with empty body (`0x01`). -/
  | inner
  deriving DecidableEq, Repr

/-- Wire byte of `ECHClientHelloType`. -/
@[expose] def ECHClientHelloType.toByte : ECHClientHelloType → Byte
  | .outer => 0x00
  | .inner => 0x01

/-- RFC 9849 Section 5 `ECHClientHello` extension payload. -/
inductive ECHClientHelloPayload where
  /-- Outer ECH payload carrying chosen suite, `config_id`, `enc`, and encrypted `payload`. -/
  | outer (cipherSuite : HpkeSymmetricCipherSuite) (configId : Byte)
      (enc : List Byte) (payload : List Byte)
  /-- Inner ECH marker (`type = inner`, empty remainder). -/
  | inner
  deriving DecidableEq, Repr

/-- Serialize `ECHClientHelloPayload` per RFC 9849 Section 5 (`payload` must be non-empty for
`outer`). -/
@[expose] def encodeECHClientHello : ECHClientHelloPayload → Option (List Byte)
  | .inner => some [ECHClientHelloType.inner.toByte]
  | .outer cs cid enc payload =>
      if payload.isEmpty then none
      else do
        let csBytes ← encodeCipherSuite cs
        let encFramed ← Wire.lenPrefixed enc
        let payFramed ← Wire.lenPrefixed payload
        return ECHClientHelloType.outer.toByte :: (csBytes ++ [cid] ++ encFramed ++ payFramed)

/-- Parse `ECHClientHelloPayload` consuming the entire extension payload bytes. -/
@[expose] def parseECHClientHello : List Byte → Option ECHClientHelloPayload
  | [0x01] => some .inner
  | 0x00 :: tail => do
      let (cs, r₁) ← parseCipherSuite tail
      match r₁ with
      | [] => none
      | cid :: r₂ =>
        let (enc, r₃) ← Wire.parseLenPrefixed r₂
        let (payload, rem) ← Wire.parseLenPrefixed r₃
        if payload.isEmpty || !rem.isEmpty then none
        else some (.outer cs cid enc payload)
  | _ => none

/-- Exact round trip for `ECHClientHelloPayload` serialization (RFC 9849 Section 5). -/
theorem parseECHClientHello_encode {p : ECHClientHelloPayload} {bs : List Byte}
    (h : encodeECHClientHello p = some bs) :
    parseECHClientHello bs = some p := by
  cases p with
  | inner =>
    cases h
    rfl
  | outer cs cid enc payload =>
    simp only [encodeECHClientHello, Option.ite_none_left_eq_some, Option.bind_eq_bind,
      Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Bool.not_eq_true] at h
    obtain ⟨hpayFalse, csBytes, hcs, encF, hencF, payF, hpayF, rfl⟩ := h
    have h3 := Wire.parseLenPrefixed_append hpayF []
    simp only [List.append_nil] at h3
    simp only [List.append_assoc, List.cons_append, List.nil_append, parseECHClientHello,
      ECHClientHelloType.toByte, Option.bind_eq_bind, parseCipherSuite_append hcs,
      Wire.parseLenPrefixed_append hencF, h3, Option.bind_some, hpayFalse, List.isEmpty_nil,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Wire length of an outer `ECHClientHelloPayload`: `10 + enc.length + payload.length` bytes. -/
theorem encodeECHClientHello_outer_length {cs : HpkeSymmetricCipherSuite} {cid : Byte}
    {enc payload bs : List Byte}
    (h : encodeECHClientHello (.outer cs cid enc payload) = some bs) :
    bs.length = 10 + enc.length + payload.length := by
  simp only [encodeECHClientHello, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, csBytes, hcs, encF, hencF, payF, hpayF, rfl⟩ := h
  simp only [List.length_cons, List.length_append, List.length_nil,
    encodeCipherSuite_length hcs, Wire.lenPrefixed_length hencF, Wire.lenPrefixed_length hpayF]
  omega

/-- RFC 8446 Section 4.1.2 `ClientHello` body (without the 4-byte `Handshake` header), used in
both `EncodedClientHelloInner` (RFC 9849 §5.1) and `ClientHelloOuterAAD` (RFC 9849 §5.2). -/
structure TLSClientHelloBody where
  /-- Two-byte `legacy_version` (must have length 2, typically `[0x03, 0x03]`). -/
  legacyVersion : List Byte
  /-- 32-byte `random` nonce (`ClientHello.random`). -/
  random : List Byte
  /-- `legacy_session_id<0..32>` (zeroed to `[]` inside `EncodedClientHelloInner`). -/
  legacySessionId : List Byte
  /-- Raw `cipher_suites` payload bytes (serialized with 2-byte length prefix). -/
  cipherSuites : List Byte
  /-- Raw `legacy_compression_methods` bytes (serialized with 1-byte length prefix). -/
  legacyCompressionMethods : List Byte
  /-- Ordered list of TLS extensions. -/
  extensions : List TLSExtension
  deriving DecidableEq, Repr

/-- Serialize `TLSClientHelloBody` per RFC 8446 Section 4.1.2 (without the 4-byte `Handshake`
header), enforcing `legacyVersion.length = 2`, `random.length = 32`,
`legacySessionId.length ≤ 32`, `1 ≤ legacyCompressionMethods.length ≤ 255`, and 2-byte length
bounds on `cipherSuites` and `extensions`. -/
@[expose] def encodeClientHelloBody (ch : TLSClientHelloBody) : Option (List Byte) :=
  if ch.legacyVersion.length != 2 || ch.random.length != 32 ||
      32 < ch.legacySessionId.length || ch.cipherSuites.isEmpty ||
      ch.legacyCompressionMethods.isEmpty then none
  else do
    let sid ← frameOpaque1 ch.legacySessionId
    let cs ← Wire.lenPrefixed ch.cipherSuites
    let cm ← frameOpaque1 ch.legacyCompressionMethods
    let extsRaw ← encodeListWith encodeTLSExtension ch.extensions
    let extsFramed ← Wire.lenPrefixed extsRaw
    return ch.legacyVersion ++ ch.random ++ sid ++ cs ++ cm ++ extsFramed

/-- Parse one `TLSClientHelloBody` from the front of `stream`, returning `(ch, trailingBytes)` so
`EncodedClientHelloInner` can inspect trailing zero padding bytes directly (RFC 9849 §5.1). -/
@[expose] def parseClientHelloBodyPrefix (stream : List Byte) :
    Option (TLSClientHelloBody × List Byte) :=
  if stream.length < 34 then none
  else
    let ver := stream.take 2
    let rest0 := stream.drop 2
    let rnd := rest0.take 32
    let rest1 := rest0.drop 32
    do
      let (sid, r₂) ← parseOpaque1 rest1
      if 32 < sid.length then none
      else
        let (cs, r₃) ← Wire.parseLenPrefixed r₂
        if cs.isEmpty then none
        else
          let (cm, r₄) ← parseOpaque1 r₃
          if cm.isEmpty then none
          else
            let (extsRaw, trailing) ← Wire.parseLenPrefixed r₄
            let exts ← parseListAux parseTLSExtension extsRaw.length extsRaw
            return (⟨ver, rnd, sid, cs, cm, exts⟩, trailing)

/-- Exact prefix-free round trip for `TLSClientHelloBody` serialization: parsing
`encodedBody ++ trailing` recovers `(ch, trailing)`. -/
theorem parseClientHelloBodyPrefix_append {ch : TLSClientHelloBody} {bs : List Byte}
    (h : encodeClientHelloBody ch = some bs) (trailing : List Byte) :
    parseClientHelloBodyPrefix (bs ++ trailing) = some (ch, trailing) := by
  simp only [encodeClientHelloBody, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
    decide_eq_true_eq, not_or, not_not, Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hver, hrnd⟩, hsidLe⟩, hcsNe⟩, hcmNe⟩, sid, hsid, cs, hcs, cm, hcm, extsRaw,
    hextsRaw, extsF, hextsF, rfl⟩ := h
  have hparseExts := parseListAux_encodeListWith encodeTLSExtension parseTLSExtension
    (fun _ _ _ hx => parseTLSExtension_append hx _)
    (fun _ _ hx => by rw [encodeTLSExtension_length hx]; omega) hextsRaw le_rfl
  have hlen34 : ¬ ((ch.legacyVersion ++ (ch.random ++ (sid ++ (cs ++ (cm ++
      (extsF ++ trailing)))))).length < 34) := by
    simp only [List.length_append, hver, hrnd]
    omega
  simp only [parseClientHelloBodyPrefix, hlen34, ↓reduceIte, List.append_assoc,
    List.take_left' hver, List.drop_left' hver, List.take_left' hrnd, List.drop_left' hrnd,
    Option.bind_eq_bind, Option.pure_def, parseOpaque1_append hsid,
    Wire.parseLenPrefixed_append hcs, parseOpaque1_append hcm,
    Wire.parseLenPrefixed_append hextsF, Option.bind_some, hsidLe, hcsNe, hcmNe,
    Bool.false_eq_true, hparseExts]

/-- `encodeClientHelloBody` is injective on all successfully serialized `ClientHello` bodies. -/
theorem encodeClientHelloBody_injective {ch₁ ch₂ : TLSClientHelloBody} {bs : List Byte}
    (h₁ : encodeClientHelloBody ch₁ = some bs) (h₂ : encodeClientHelloBody ch₂ = some bs) :
    ch₁ = ch₂ :=
  (Prod.mk.inj (Option.some.inj
    ((parseClientHelloBodyPrefix_append h₁ []).symm.trans
      (parseClientHelloBodyPrefix_append h₂ [])))).1

/-! ### 4. RFC 9849 §6.1.3 Recommended Padding Scheme -/

/-- RFC 9849 Section 6.1.3 step 1–2 SNI-length padding: `max(0, M - D)` when an SNI of length `D`
is present, and `M + 9` when no `server_name` extension is present. -/
@[expose] def echNamePaddingLen (maxNameLen : ℕ) : Option ℕ → ℕ
  | some sniLen => maxNameLen - sniLen
  | none => maxNameLen + 9

/-- Unfolding equation for `echNamePaddingLen` with a present SNI. -/
@[simp, scoped grind =] theorem echNamePaddingLen_some (maxNameLen sniLen : ℕ) :
    echNamePaddingLen maxNameLen (some sniLen) = maxNameLen - sniLen := rfl

/-- Unfolding equation for `echNamePaddingLen` when no SNI is present. -/
@[simp, scoped grind =] theorem echNamePaddingLen_none (maxNameLen : ℕ) :
    echNamePaddingLen maxNameLen none = maxNameLen + 9 := rfl

/-- RFC 9849 Section 6.1.3 final 32-byte block rounding: `N = 31 - ((L - 1) % 32)` for `0 < L`
(and `0` at the degenerate boundary `L = 0`). -/
@[expose] def echBlockRoundPadLen (len : ℕ) : ℕ :=
  if len = 0 then 0 else 31 - ((len - 1) % 32)

/-- Total padding length prescribed by RFC 9849 Section 6.1.3 given `maximum_name_length`,
optional SNI length, and unpadded `EncodedClientHelloInner` byte length. -/
@[expose] def echTotalPaddingLen (maxNameLen : ℕ) (sniLen? : Option ℕ) (unpaddedLen : ℕ) : ℕ :=
  let sniPad := echNamePaddingLen maxNameLen sniLen?
  sniPad + echBlockRoundPadLen (unpaddedLen + sniPad)

/-- **32-byte alignment of RFC 9849 Section 6.1.3 padding:** for any positive unpadded
`EncodedClientHelloInner` length, adding `echTotalPaddingLen` produces an exact multiple of 32
bytes. -/
theorem echPaddedLength_dvd_32 (maxNameLen : ℕ) (sniLen? : Option ℕ) {unpaddedLen : ℕ}
    (hpos : 0 < unpaddedLen) :
    (unpaddedLen + echTotalPaddingLen maxNameLen sniLen? unpaddedLen) % 32 = 0 := by
  simp only [echTotalPaddingLen, echBlockRoundPadLen]
  split_ifs <;> omega

/-- **SNI-length independence of RFC 9849 Section 6.1.3 padding:** two `ClientHelloInner`
messages sharing the same non-SNI byte length `baseLen` and carrying SNIs of lengths
`d₁ ≤ maxNameLen` and `d₂ ≤ maxNameLen` pad to the exact same `EncodedClientHelloInner` length,
hiding SNI length from ciphertext-length observers (RFC 9849, Section 10.11). -/
theorem echPaddedLength_sni_independent (maxNameLen baseLen d₁ d₂ : ℕ)
    (hd₁ : d₁ ≤ maxNameLen) (hd₂ : d₂ ≤ maxNameLen) :
    (baseLen + d₁) + echTotalPaddingLen maxNameLen (some d₁) (baseLen + d₁) =
      (baseLen + d₂) + echTotalPaddingLen maxNameLen (some d₂) (baseLen + d₂) := by
  simp only [echTotalPaddingLen, echNamePaddingLen_some, ← Nat.add_assoc]
  rw [show baseLen + d₁ + (maxNameLen - d₁) = baseLen + maxNameLen by omega,
    show baseLen + d₂ + (maxNameLen - d₂) = baseLen + maxNameLen by omega]

/-! ### 5. Outer-Extension Compression & Appendix A Linear-Time Decompression (RFC 9849 §5.1) -/

/-- Serialize `OuterExtensions<2..254>` (RFC 9849 Section 5.1) as
`uint8 (2 * |types|) || uint16 types[0] || ...`, rejecting empty lists and lists with more than
127 extension types. -/
@[expose] def encodeOuterExtensions (types : List ℕ) : Option (List Byte) :=
  if types.isEmpty || 127 < types.length then none
  else do
    let raw ← encodeListWith (i2osp 2) types
    frameOpaque1 raw

/-- Parse `OuterExtensions<2..254>` payload bytes back to the list of referenced 16-bit
`ExtensionType` values. -/
@[expose] def parseOuterExtensions (payload : List Byte) : Option (List ℕ) := do
  let (raw, rem) ← parseOpaque1 payload
  if !rem.isEmpty || raw.isEmpty || raw.length % 2 ≠ 0 || 254 < raw.length then none
  else parseListAux parseUint16 raw.length raw

/-- Exact round trip for `OuterExtensions` encoding (RFC 9849 Section 5.1). -/
theorem parseOuterExtensions_encode {types : List ℕ} {bs : List Byte}
    (h : encodeOuterExtensions types = some bs) :
    parseOuterExtensions bs = some types := by
  simp only [encodeOuterExtensions, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true,
    not_lt] at h
  obtain ⟨⟨htypesNe, htypesLe⟩, raw, hraw, hframed⟩ := h
  have hrawLen : raw.length = 2 * types.length :=
    encodeListWith_length_eq (fun _ _ => i2osp_length) hraw
  have hparse := parseListAux_encodeListWith (i2osp 2) parseUint16
    (fun _ _ _ hx => parseUint16_append hx _)
    (fun _ _ hx => by rw [i2osp_length hx]; decide) hraw le_rfl
  have hrawNonEmpty : raw.isEmpty = false := by
    simp only [List.isEmpty_eq_false_iff, ne_eq, ← List.length_eq_zero_iff] at htypesNe ⊢
    omega
  have h1 := parseOpaque1_append hframed []
  simp only [List.append_nil] at h1
  simp only [parseOuterExtensions, Option.bind_eq_bind, h1, Option.bind_some, List.isEmpty_nil,
    Bool.not_true, hrawNonEmpty, show ¬ (raw.length % 2 ≠ 0) by omega,
    show ¬ (254 < raw.length) by omega, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hparse]

/-- Linear-time scan matching RFC 9849 Appendix A: advances through `outerExts` monotonically to
locate each requested type in `types`, rejecting `encrypted_client_hello` (`0xfe0d`),
`ech_outer_extensions` (`0xfd00`), missing extensions, duplicates, and out-of-order references in
one pass. -/
@[expose] def decompressOuterExtensions : List TLSExtension → List ℕ → Option (List TLSExtension)
  | _, [] => some []
  | [], _ :: _ => none
  | ext :: tail, ty :: rest =>
      if ty = echVersion ∨ ty = echOuterExtensionsType then none
      else if ext.extType = ty then
        (decompressOuterExtensions tail rest).map (ext :: ·)
      else
        decompressOuterExtensions tail (ty :: rest)

/-- **Anti-amplification sublist invariant (RFC 9849 Section 10.12.4 and Appendix A):** every
decompressed extension list returned by `decompressOuterExtensions` is a strict order-preserving
`List.Sublist` of `outerExts`. -/
theorem decompressOuterExtensions_sublist :
    ∀ (outerExts : List TLSExtension) (types : List ℕ) {expanded : List TLSExtension},
      decompressOuterExtensions outerExts types = some expanded →
      expanded.Sublist outerExts
  | _, [], _, h => by
    simp only [decompressOuterExtensions, Option.some.injEq] at h
    subst h
    exact List.nil_sublist _
  | [], _ :: _, _, h => by cases h
  | ext :: tail, ty :: rest, _, h => by
    obtain ⟨_, h⟩ := Option.ite_none_left_eq_some.mp h
    split at h
    · obtain ⟨sub, hsub, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.Sublist.cons_cons ext (decompressOuterExtensions_sublist tail rest hsub)
    · exact List.Sublist.cons ext (decompressOuterExtensions_sublist tail (ty :: rest) h)

/-- **Anti-amplification length bound (RFC 9849 Section 10.12.4):** decompression can never emit
more extensions than `ClientHelloOuter` contains. -/
theorem decompressOuterExtensions_length_le {outerExts : List TLSExtension} {types : List ℕ}
    {expanded : List TLSExtension}
    (h : decompressOuterExtensions outerExts types = some expanded) :
    expanded.length ≤ outerExts.length :=
  (decompressOuterExtensions_sublist outerExts types h).length_le

/-- Referencing `encrypted_client_hello` (`0xfe0d`) anywhere in `OuterExtensions` is rejected
(RFC 9849 Section 5.1 and Appendix A). -/
theorem decompressOuterExtensions_rejects_ech (outerExts : List TLSExtension) :
    ∀ {types : List ℕ}, echVersion ∈ types →
      decompressOuterExtensions outerExts types = none := by
  induction outerExts with
  | nil => rintro (_ | ⟨_, _⟩) h <;> simp_all [decompressOuterExtensions]
  | cons ext tail ih =>
    rintro (_ | ⟨ty, rest⟩) h
    · cases h
    · simp only [decompressOuterExtensions]
      split_ifs with hbad
      · rfl
      · simp [ih ((List.mem_cons.mp h).resolve_left fun heq => hbad (Or.inl heq.symm))]
      · exact ih h

/-- Expand at most one `ech_outer_extensions` (`0xfd00`) entry inside an inner extension list using
`decompressOuterExtensions`; rejects nested/duplicate `ech_outer_extensions` occurrences. -/
@[expose] def expandInnerExtensions (outerExts : List TLSExtension) :
    List TLSExtension → Option (List TLSExtension)
  | [] => some []
  | ext :: rest =>
      if ext.extType = echOuterExtensionsType then
        if rest.any (fun e => decide (e.extType = echOuterExtensionsType)) then none
        else do
          let types ← parseOuterExtensions ext.data
          let expanded ← decompressOuterExtensions outerExts types
          return expanded ++ rest
      else
        (expandInnerExtensions outerExts rest).map (ext :: ·)

/-- Encode `EncodedClientHelloInner` (RFC 9849 Section 5.1): clears `legacy_session_id` to `[]`,
serializes the `ClientHello` body, and appends `padLen` zero bytes. -/
@[expose] def encodeEncodedClientHelloInner (inner : TLSClientHelloBody) (padLen : ℕ) :
    Option (List Byte) :=
  (encodeClientHelloBody { inner with legacySessionId := [] }).map
    (· ++ List.replicate padLen 0x00)

/-- Reconstruct `ClientHelloInner` from `ClientHelloOuter` and decrypted `EncodedClientHelloInner`
bytes per RFC 9849 Section 5.1: parses the inner `ClientHello` body, verifies all trailing padding
bytes are `0x00`, copies `outer.legacySessionId`, and expands any `ech_outer_extensions` entry. -/
@[expose] def reconstructClientHelloInner (outer : TLSClientHelloBody)
    (encodedInner : List Byte) : Option TLSClientHelloBody := do
  let (ch, padding) ← parseClientHelloBodyPrefix encodedInner
  if !(padding.all (· == 0x00)) then none
  else if !ch.legacySessionId.isEmpty then none
  else
    let exts ← expandInnerExtensions outer.extensions ch.extensions
    return { ch with legacySessionId := outer.legacySessionId, extensions := exts }

private theorem expandInnerExtensions_of_no_outerExt (outerExts : List TLSExtension) :
    ∀ {exts : List TLSExtension}, (∀ e ∈ exts, e.extType ≠ echOuterExtensionsType) →
      expandInnerExtensions outerExts exts = some exts
  | [], _ => rfl
  | ext :: rest, h => by
    have hne : ext.extType ≠ echOuterExtensionsType := h ext (by simp)
    have hrest : ∀ e ∈ rest, e.extType ≠ echOuterExtensionsType := fun e he => h e (by simp [he])
    simp only [expandInnerExtensions, hne, ↓reduceIte,
      expandInnerExtensions_of_no_outerExt outerExts hrest, Option.map_some]

/-- **Exact `EncodedClientHelloInner` reconstruction round trip (RFC 9849 Section 5.1):** for any
uncompressed `ClientHelloInner` sharing `outer.legacySessionId` (with no `ech_outer_extensions`
entry) and any padding length `padLen`, `reconstructClientHelloInner` recovers the exact original
`ClientHelloInner`. -/
theorem reconstructClientHelloInner_encode {outer inner : TLSClientHelloBody} {padLen : ℕ}
    {encoded : List Byte} (hsid : inner.legacySessionId = outer.legacySessionId)
    (hnoComp : ∀ e ∈ inner.extensions, e.extType ≠ echOuterExtensionsType)
    (henc : encodeEncodedClientHelloInner inner padLen = some encoded) :
    reconstructClientHelloInner outer encoded = some inner := by
  obtain ⟨bodyBytes, hbody, rfl⟩ := Option.map_eq_some_iff.mp henc
  simp only [reconstructClientHelloInner, Option.bind_eq_bind, Option.pure_def,
    parseClientHelloBodyPrefix_append hbody, Option.bind_some, List.all_replicate,
    beq_self_eq_true, Bool.not_true, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
    expandInnerExtensions_of_no_outerExt outer.extensions hnoComp]
  cases inner
  simpa using hsid.symm

/-! ### 6. `ClientHelloOuterAAD` and HPKE Base Sealing/Opening (RFC 9849 §5.2, §6.1.1, §7.1) -/

/-- Replace the `payload` field of an outer `encrypted_client_hello` (`0xfe0d`) extension with
`newPayload` (returning `none` if the extension is missing, duplicated, or not of type `outer`). -/
@[expose] def replaceOuterECHPayload (exts : List TLSExtension) (newPayload : List Byte) :
    Option (List TLSExtension) :=
  match exts with
  | [] => none
  | ext :: rest =>
      if ext.extType = echVersion then
        if rest.any (fun e => decide (e.extType = echVersion)) then none
        else do
          match parseECHClientHello ext.data with
          | some (.outer cs cid enc _) =>
              let newData ← encodeECHClientHello (.outer cs cid enc newPayload)
              return { ext with data := newData } :: rest
          | _ => none
      else
        (replaceOuterECHPayload rest newPayload).map (ext :: ·)

/-- Compute `ClientHelloOuterAAD` (RFC 9849 Section 5.2): replaces the `encrypted_client_hello`
outer extension's `payload` with an equal-length string of zero bytes and serializes the resulting
`ClientHello` body (without the 4-byte `Handshake` header). -/
@[expose] def clientHelloOuterAAD (outer : TLSClientHelloBody) : Option (List Byte) := do
  let echExt ← outer.extensions.find? (fun e => decide (e.extType = echVersion))
  match parseECHClientHello echExt.data with
  | some (.outer _ _ _ payload) =>
      let extsZero ← replaceOuterECHPayload outer.extensions (List.replicate payload.length 0x00)
      encodeClientHelloBody { outer with extensions := extsZero }
  | _ => none

private theorem replaceOuterECHPayload_props {exts exts' : List TLSExtension}
    {newPayload : List Byte} (h : replaceOuterECHPayload exts newPayload = some exts') :
    ∃ cs cid enc oldPayload oldData newData,
      exts.find? (fun e => decide (e.extType = echVersion)) = some ⟨echVersion, oldData⟩ ∧
      parseECHClientHello oldData = some (.outer cs cid enc oldPayload) ∧
      encodeECHClientHello (.outer cs cid enc newPayload) = some newData ∧
      exts'.find? (fun e => decide (e.extType = echVersion)) = some ⟨echVersion, newData⟩ ∧
      ∀ p, replaceOuterECHPayload exts' p = replaceOuterECHPayload exts p := by
  induction exts generalizing exts' with
  | nil => cases h
  | cons ext rest ih =>
    simp only [replaceOuterECHPayload] at h
    split at h
    · next heq =>
      simp only [Option.ite_none_left_eq_some] at h
      obtain ⟨hnodup, h⟩ := h
      cases hp : parseECHClientHello ext.data with
      | none => simp [hp] at h
      | some p =>
        cases p with
        | inner => simp [hp] at h
        | outer cs cid enc oldPayload =>
          simp only [hp, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at h
          obtain ⟨newData, hnewData, rfl⟩ := h
          refine ⟨cs, cid, enc, oldPayload, ext.data, newData, ?_, hp,
            hnewData, by simp [heq], fun q => ?_⟩
          · cases ext
            simp_all
          · simp only [replaceOuterECHPayload, heq, ↓reduceIte, hnodup,
              parseECHClientHello_encode hnewData, hp]
    · next hne =>
      obtain ⟨rest', hrest', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨cs, cid, enc, oldPayload, oldData, newData, hf, hp, hn, hf', hrep⟩ := ih hrest'
      exact ⟨cs, cid, enc, oldPayload, oldData, newData, by simp [hne, hf], hp, hn,
        by simp [hne, hf'], fun q => by simp [replaceOuterECHPayload, hne, hrep q]⟩

/-- **RFC 9849 Section 6.1.1 AAD invariance:** replacing the outer ECH `payload` with a ciphertext
`ct` of the exact same byte length preserves `clientHelloOuterAAD` identically (so the client's
zeroed-payload `ClientHelloOuterAAD` matches the server's recomputed `ClientHelloOuterAAD`). -/
theorem clientHelloOuterAAD_replace_payload {outer : TLSClientHelloBody}
    {exts' : List TLSExtension} {ct : List Byte}
    (hrep : replaceOuterECHPayload outer.extensions ct = some exts')
    (hlen : ∀ e, outer.extensions.find? (fun x => decide (x.extType = echVersion)) = some e →
      ∀ cs cid enc p, parseECHClientHello e.data = some (.outer cs cid enc p) →
        ct.length = p.length) :
    clientHelloOuterAAD { outer with extensions := exts' } = clientHelloOuterAAD outer := by
  obtain ⟨cs, cid, enc, oldPayload, oldData, newData, hf, hp, hnewData, hf', hsame⟩ :=
    replaceOuterECHPayload_props hrep
  have hcl : ct.length = oldPayload.length :=
    hlen ⟨echVersion, oldData⟩ hf cs cid enc oldPayload hp
  simp only [clientHelloOuterAAD, Option.bind_eq_bind, hf, hf', Option.bind_some, hp,
    parseECHClientHello_encode hnewData, hcl, hsame]

/-- RFC 9849 Sections 4, 6.1, and 7.1 configuration and cipher-suite consistency check for a
selected `(dhkem, suite, cfg, cs)`: verifies `cfg.version = echVersion`, `kem_id` agreement across
`cfg`, `dhkem`, and `suite`, membership of `cs` in `cfg.contents.keyConfig.cipherSuites`, agreement
`cs = ⟨suite.kdfId, suite.aeadId⟩`, and rejection of export-only AEAD (`0xffff`). -/
@[expose] def echConfigSuiteValid {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (cfg : ECHConfig)
    (cs : HpkeSymmetricCipherSuite) : Bool :=
  (cfg.version == echVersion) &&
  (cfg.contents.keyConfig.kemId == dhkem.kemId) &&
  (suite.kemId == dhkem.kemId) &&
  (cfg.contents.keyConfig.cipherSuites.any fun s => s.kdfId == cs.kdfId && s.aeadId == cs.aeadId) &&
  (cs.kdfId == suite.kdfId) &&
  (cs.aeadId == suite.aeadId) &&
  (cs.aeadId != echExportOnlyAeadId)

/-- **RFC 9849 Sections 4, 4.2, 6.1, and 6.1.1 single-config client ECH encryption:** validates
`echConfigSuiteValid dhkem suite cfg chosenSuite`, rejects any `ECHConfigExtension` with the
mandatory bit set (`ECHConfigExtension.isMandatory`, RFC 9849 Section 4.2), encapsulates
`EncodedClientHelloInner` using HPKE Base mode (`setupBaseS` + `ctx.seal`) under
`info = "tls ech\0" || ECHConfig` and `aad = ClientHelloOuterAAD`, and returns the completed
`ClientHelloOuter` carrying `(enc, ct)`.

Scope note: duplicate `ECHConfigExtension` types (RFC 9849 Section 4.2), `public_name` DNS syntax,
and the inner `0xfe0d` marker in `inner.extensions` are not checked by this function. -/
@[expose] def echSealClientHello {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (cfg : ECHConfig) (chosenSuite : HpkeSymmetricCipherSuite)
    (outerTemplate inner : TLSClientHelloBody) (padLen aeadOverhead : ℕ) (skE : (ZMod q)ˣ) :
    Option TLSClientHelloBody := do
  if !echConfigSuiteValid dhkem suite cfg chosenSuite ||
      cfg.contents.extensions.any ECHConfigExtension.isMandatory then none
  else
    let info ← echHpkeInfo cfg
    let encodedInner ← encodeEncodedClientHelloInner inner padLen
    let (enc, ctx) ← setupBaseS dhkem suite cfg.contents.keyConfig.publicKey info skE
    let placeholderLen := encodedInner.length + aeadOverhead
    if placeholderLen = 0 then none
    else
      let zeroPayload := List.replicate placeholderLen (0x00 : Byte)
      let echPlaceholderData ←
        encodeECHClientHello (.outer chosenSuite cfg.contents.keyConfig.configId enc zeroPayload)
      let outerWithZero : TLSClientHelloBody :=
        { outerTemplate with
          extensions := outerTemplate.extensions ++ [⟨echVersion, echPlaceholderData⟩] }
      let aad ← clientHelloOuterAAD outerWithZero
      let (ct, _) ← ctx.seal suite aad encodedInner
      if ct.length != placeholderLen then none
      else
        let finalExts ← replaceOuterECHPayload outerWithZero.extensions ct
        return { outerWithZero with extensions := finalExts }

/-- **RFC 9849 Sections 4 and 7.1 single-config client-facing server ECH decryption:** parses the
outer `encrypted_client_hello` extension from `ClientHelloOuter`, validates
`echConfigSuiteValid dhkem suite cfg cs` and `cid = cfg.contents.keyConfig.configId`, computes
`ClientHelloOuterAAD`, opens the ciphertext using HPKE Base mode (`openBase`) with
`"tls ech\0" || ECHConfig`, and reconstructs `ClientHelloInner`.

Scope note: duplicate `ECHConfigExtension` types, `public_name` DNS syntax,
`cfg.contents.keyConfig.publicKey == dhkem.pkOfSk skR`, and the inner `0xfe0d` marker are not
checked by this function. -/
@[expose] def echOpenClientHello {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (cfg : ECHConfig) (skR : (ZMod q)ˣ) (outer : TLSClientHelloBody) :
    Option TLSClientHelloBody := do
  let info ← echHpkeInfo cfg
  let echExt ← outer.extensions.find? (fun e => decide (e.extType = echVersion))
  match parseECHClientHello echExt.data with
  | some (.outer cs cid enc ct) =>
      if !echConfigSuiteValid dhkem suite cfg cs ||
          cid != cfg.contents.keyConfig.configId then none
      else
        let aad ← clientHelloOuterAAD outer
        let encodedInner ← openBase dhkem suite enc skR info aad ct
        reconstructClientHelloInner outer encodedInner
  | _ => none

private theorem find_append_ech {exts : List TLSExtension}
    (hno : ∀ e ∈ exts, e.extType ≠ echVersion) (d : List Byte) :
    (exts ++ [(⟨echVersion, d⟩ : TLSExtension)]).find? (fun e => decide (e.extType = echVersion)) =
      some ⟨echVersion, d⟩ := by
  induction exts with
  | nil => simp
  | cons x xs ih =>
    have hx : x.extType ≠ echVersion := hno x (by simp)
    simp [hx, ih (fun e he => hno e (by simp [he]))]

/-- **End-to-end RFC 9849 byte-level ECH correctness:** whenever the HPKE suite has a nonzero
generator, correct AEAD, positive nonce length, and a valid `ECHConfig` whose public key matches
`skR`, any successful `echSealClientHello` is inverted by `echOpenClientHello` to recover the exact
`ClientHelloInner`. -/
theorem echOpen_echSeal_correct {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hnN : 0 < suite.nN)
    (skR skE : (ZMod q)ˣ) (cfg : ECHConfig) (chosenSuite : HpkeSymmetricCipherSuite)
    (outerTemplate inner : TLSClientHelloBody) (padLen aeadOverhead : ℕ)
    (hpk : cfg.contents.keyConfig.publicKey = dhkem.pkOfSk skR)
    (hsid : inner.legacySessionId = outerTemplate.legacySessionId)
    (hnoEch : ∀ e ∈ outerTemplate.extensions, e.extType ≠ echVersion)
    (hnoComp : ∀ e ∈ inner.extensions, e.extType ≠ echOuterExtensionsType)
    {outer : TLSClientHelloBody}
    (hseal : echSealClientHello dhkem suite cfg chosenSuite outerTemplate inner padLen
      aeadOverhead skE = some outer) :
    echOpenClientHello dhkem suite cfg skR outer = some inner := by
  simp only [echSealClientHello, Option.ite_none_left_eq_some, Bool.or_eq_true, Bool.not_eq_true',
    not_or, Bool.not_eq_false, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, bne_iff_ne, ne_eq, not_not] at hseal
  obtain ⟨⟨hvalid, _⟩, info, hinfo, encodedInner, hencInner, ⟨enc, ctx⟩, hsetup, _, echPlData,
    hechPl, aad, haad, ⟨ct, ctx'⟩, hctxSeal, hctLen, finalExts, hrep, rfl⟩ := hseal
  obtain ⟨enc', ct', hsealBase, hopenBase⟩ :=
    hpke_openBase_sealBase dhkem suite hg hAead hnN skR skE info aad encodedInner
  simp only [sealBase, Option.bind_eq_bind, Option.pure_def, ← hpk, hsetup, hctxSeal,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hsealBase
  obtain ⟨rfl, rfl⟩ := hsealBase
  obtain ⟨cs, cid, enc'', oldP, oldD, newD, hf0, hp0, hnewD, hfFinal, hsame⟩ :=
    replaceOuterECHPayload_props hrep
  rw [find_append_ech hnoEch echPlData] at hf0
  cases hf0
  cases (parseECHClientHello_encode hechPl).symm.trans hp0
  have haadEq : clientHelloOuterAAD { outerTemplate with extensions := finalExts } = some aad := by
    rw [← haad]
    simp only [clientHelloOuterAAD, Option.bind_eq_bind, find_append_ech hnoEch echPlData, hfFinal,
      Option.bind_some, parseECHClientHello_encode hechPl, parseECHClientHello_encode hnewD,
      hctLen, List.length_replicate, hsame]
  simp only [echOpenClientHello, Option.bind_eq_bind, hinfo, Option.bind_some, hfFinal,
    parseECHClientHello_encode hnewD, hvalid, Bool.not_true, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, haadEq, hopenBase]
  exact reconstructClientHelloInner_encode hsid hnoComp hencInner

/-! ### 7. `accept_confirmation` and `hrr_accept_confirmation` (RFC 9849 §6.1.4, §7.2) -/

/-- RFC 8446 Section 7.1 `HkdfLabel` encoding:
`I2OSP(length, 2) || len1("tls13 " || label) || len1(context)`. -/
@[expose] def hkdfLabel (label context : List Byte) (length : ℕ) : Option (List Byte) := do
  let lenBytes ← i2osp 2 length
  let fullLabel ← frameOpaque1 (tls13LabelPrefix ++ label)
  let ctx ← frameOpaque1 context
  return lenBytes ++ fullLabel ++ ctx

/-- `hkdfLabel` is jointly injective in `(label, context, length)` on all valid encodings. -/
theorem hkdfLabel_injective {l₁ l₂ c₁ c₂ out : List Byte} {n₁ n₂ : ℕ}
    (h₁ : hkdfLabel l₁ c₁ n₁ = some out) (h₂ : hkdfLabel l₂ c₂ n₂ = some out) :
    l₁ = l₂ ∧ c₁ = c₂ ∧ n₁ = n₂ := by
  simp only [hkdfLabel, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h₁ h₂
  obtain ⟨lb₁, hlb₁, fl₁, hfl₁, ctx₁, hctx₁, rfl⟩ := h₁
  obtain ⟨lb₂, hlb₂, fl₂, hfl₂, ctx₂, hctx₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  have hu := (parseUint16_append hlb₁ (fl₁ ++ ctx₁)).symm.trans
    (heq ▸ parseUint16_append hlb₂ (fl₂ ++ ctx₂))
  obtain ⟨hn, hrest⟩ := Prod.mk.inj (Option.some.inj hu)
  have hf := (parseOpaque1_append hfl₁ ctx₁).symm.trans (hrest ▸ parseOpaque1_append hfl₂ ctx₂)
  obtain ⟨hl, hctxEq⟩ := Prod.mk.inj (Option.some.inj hf)
  have hc := (parseOpaque1_append hctx₁ []).symm.trans (hctxEq ▸ parseOpaque1_append hctx₂ [])
  exact ⟨List.append_cancel_left hl, (Prod.mk.inj (Option.some.inj hc)).1, hn⟩

/-- Domain separation between RFC 9849 Section 7.2 `"ech accept confirmation"` and Section 7.2.1
`"hrr ech accept confirmation"`. -/
theorem echAcceptConfLabel_ne_hrrLabel : echAcceptConfLabel ≠ echHrrAcceptConfLabel := by
  decide

/-- RFC 8446 Section 7.1 `HKDF-Expand-Label(Secret, Label, Context, Length)` parameterized by an
abstract byte-level `expand` function returning `Option (List Byte)`. -/
@[expose] def hkdfExpandLabel (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (secret label context : List Byte) (length : ℕ) : Option (List Byte) :=
  (hkdfLabel label context length).bind fun info => expand secret info length

/-- Zero the last 8 bytes of a 32-byte `ServerHello.random` (RFC 9849 Section 7.2), returning
`none` when `serverRandom.length ≠ 32`. -/
@[expose] def zeroServerRandomTail (serverRandom : List Byte) : Option (List Byte) :=
  if serverRandom.length = 32 then some (serverRandom.take 24 ++ List.replicate 8 0x00)
  else none

/-- Overwrite the last 8 bytes of a 32-byte `ServerHello.random` with an 8-byte confirmation tag
(RFC 9849 Section 7.2), returning `none` if `serverRandom.length ≠ 32` or `conf.length ≠ 8`. -/
@[expose] def overwriteServerRandomTail (serverRandom conf : List Byte) : Option (List Byte) :=
  if serverRandom.length = 32 ∧ conf.length = 8 then some (serverRandom.take 24 ++ conf)
  else none

/-- `zeroServerRandomTail` always returns 32 bytes when it succeeds. -/
theorem zeroServerRandomTail_length {r z : List Byte} (h : zeroServerRandomTail r = some z) :
    z.length = 32 := by
  simp only [zeroServerRandomTail, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hr, rfl⟩ := h
  simp [hr]

/-- `overwriteServerRandomTail` always returns 32 bytes when it succeeds. -/
theorem overwriteServerRandomTail_length {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) : out.length = 32 := by
  simp only [overwriteServerRandomTail, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨hr, hconf⟩, rfl⟩ := h
  simp [hr, hconf]

/-- Zeroing the tail of `overwriteServerRandomTail r conf` recovers `zeroServerRandomTail r`
identically (the core idempotence enabling client verification in RFC 9849 §6.1.4). -/
theorem zeroServerRandomTail_overwrite {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) :
    zeroServerRandomTail out = zeroServerRandomTail r := by
  simp only [overwriteServerRandomTail, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨hr, hconf⟩, rfl⟩ := h
  simp [zeroServerRandomTail, hr, hconf]

/-- Extracting the last 8 bytes of `overwriteServerRandomTail r conf` recovers `conf`. -/
theorem drop_overwriteServerRandomTail {r conf out : List Byte}
    (h : overwriteServerRandomTail r conf = some out) :
    out.drop 24 = conf := by
  simp only [overwriteServerRandomTail, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨hr, _⟩, rfl⟩ := h
  simp [hr]

/-- **RFC 9849 Section 7.2 `accept_confirmation` derivation:**
`HKDF-Expand-Label(HKDF-Extract(0, ClientHelloInner.random), "ech accept confirmation",`
`H(frame(.clientHello, innerCHBody) || frame(.serverHello, zeroedSHBody)), 8)`. -/
@[expose] def computeAcceptConfirmation
    (hash : List Byte → List Byte)
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (hashLen : ℕ) (innerRandom innerCHBody zeroedSHBody : List Byte) : Option (List Byte) := do
  let framedCH ← frameHandshakeMessage .clientHello innerCHBody
  let framedSH ← frameHandshakeMessage .serverHello zeroedSHBody
  let transcriptConf := hash (framedCH ++ framedSH)
  let prk := extract (List.replicate hashLen 0x00) innerRandom
  hkdfExpandLabel expand prk echAcceptConfLabel transcriptConf 8

/-- **RFC 9849 Section 7.2.1 `hrr_accept_confirmation` derivation:**
`HKDF-Expand-Label(HKDF-Extract(0, ClientHelloInner1.random), "hrr ech accept confirmation",`
`transcript_hrr_ech_conf, 8)`. -/
@[expose] def computeHrrAcceptConfirmation
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (hashLen : ℕ) (innerRandom transcriptHrrConf : List Byte) : Option (List Byte) :=
  let prk := extract (List.replicate hashLen 0x00) innerRandom
  hkdfExpandLabel expand prk echHrrAcceptConfLabel transcriptHrrConf 8

/-- Canonical SHA-256 / HKDF-SHA-256 instantiation of RFC 9849 Section 7.2 `accept_confirmation`,
executable directly in the Lean kernel. -/
@[expose] def computeAcceptConfirmationSHA256
    (innerRandom innerCHBody zeroedSHBody : List Byte) : Option (List Byte) :=
  computeAcceptConfirmation SHA2.sha256Bytes HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
    innerRandom innerCHBody zeroedSHBody

/-- Canonical SHA-256 / HKDF-SHA-256 instantiation of RFC 9849 Section 7.2.1
`hrr_accept_confirmation`, executable directly in the Lean kernel. -/
@[expose] def computeHrrAcceptConfirmationSHA256
    (innerRandom transcriptHrrConf : List Byte) : Option (List Byte) :=
  computeHrrAcceptConfirmation HKDF.hkdfExtractSHA256 HKDF.hkdfExpandSHA256 32
    innerRandom transcriptHrrConf

/-- Every successful `computeAcceptConfirmation` output has exact length `8` bytes whenever
`expand` respects requested lengths. -/
theorem computeAcceptConfirmation_length
    {hash : List Byte → List Byte} {extract : List Byte → List Byte → List Byte}
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    (hexpLen : ∀ prk info L out, expand prk info L = some out → out.length = L)
    {hashLen : ℕ} {innerRandom innerCHBody zeroedSHBody conf : List Byte}
    (h : computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      zeroedSHBody = some conf) : conf.length = 8 := by
  simp only [computeAcceptConfirmation, hkdfExpandLabel, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, hconf⟩ := h
  exact hexpLen _ _ 8 _ hconf

/-- **RFC 9849 Section 6.1.4 client verification of `accept_confirmation`:** given `innerRandom`,
`innerCHBody`, a function `withRandom` inserting `ServerHello.random` into the serialized
`ServerHello` body, and the received 32-byte `receivedRandom`, checks that the last 8 bytes equal
`computeAcceptConfirmation` computed over the zeroed-tail `ServerHello`. -/
@[expose] def verifyAcceptConfirmation
    (hash : List Byte → List Byte)
    (extract : List Byte → List Byte → List Byte)
    (expand : List Byte → List Byte → ℕ → Option (List Byte))
    (hashLen : ℕ) (innerRandom innerCHBody : List Byte)
    (withRandom : List Byte → List Byte) (receivedRandom : List Byte) : Bool :=
  match zeroServerRandomTail receivedRandom with
  | none => false
  | some zRand =>
      match computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
          (withRandom zRand) with
      | none => false
      | some expected => decide (receivedRandom.drop 24 = expected)

/-- **Honest `accept_confirmation` verification soundness (RFC 9849 §§6.1.4, 7.2):** whenever a
backend server computes `conf` over the zeroed-tail `ServerHello` and overwrites the last 8 bytes
of `serverRandom` with `conf`, `verifyAcceptConfirmation` returns `true`. -/
theorem verifyAcceptConfirmation_honest
    {hash : List Byte → List Byte} {extract : List Byte → List Byte → List Byte}
    {expand : List Byte → List Byte → ℕ → Option (List Byte)}
    {hashLen : ℕ} {innerRandom innerCHBody : List Byte}
    {withRandom : List Byte → List Byte} {serverRandom zRand conf finalRandom : List Byte}
    (hz : zeroServerRandomTail serverRandom = some zRand)
    (hconf : computeAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      (withRandom zRand) = some conf)
    (hover : overwriteServerRandomTail serverRandom conf = some finalRandom) :
    verifyAcceptConfirmation hash extract expand hashLen innerRandom innerCHBody
      withRandom finalRandom = true := by
  simp only [verifyAcceptConfirmation, zeroServerRandomTail_overwrite hover, hz, hconf,
    drop_overwriteServerRandomTail hover, decide_true]

/-! ### 8. GREASE ECH Payload Synthesis (RFC 9849 §6.2.1, §10.10.4) -/

/-- Construct a GREASE `encrypted_client_hello` (`0xfe0d`) outer extension (RFC 9849 §6.2.1)
carrying a plausible `cipherSuite`, random `configId`, valid KEM `enc`, and random `payload`. -/
@[expose] def greaseECHExtension (cipherSuite : HpkeSymmetricCipherSuite) (configId : Byte)
    (enc randomPayload : List Byte) : Option TLSExtension :=
  (encodeECHClientHello (.outer cipherSuite configId enc randomPayload)).map (⟨echVersion, ·⟩)

/-- **GREASE ECH wire-length parity (RFC 9849 §§6.2.1, 10.10.4):** when `greaseEnc` matches the
real KEM encapsulation length `enc.length` and `greasePayload` has length `realPayload.length`
(`L + C`), the serialized GREASE `encrypted_client_hello` extension has the exact same wire byte
length as a real ECH extension. -/
theorem greaseECHExtension_length_eq
    {cs₁ cs₂ : HpkeSymmetricCipherSuite} {cid₁ cid₂ : Byte}
    {enc₁ enc₂ pay₁ pay₂ bs₁ bs₂ : List Byte} {ext₁ ext₂ : TLSExtension}
    (h₁ : greaseECHExtension cs₁ cid₁ enc₁ pay₁ = some ext₁)
    (h₂ : greaseECHExtension cs₂ cid₂ enc₂ pay₂ = some ext₂)
    (he₁ : encodeTLSExtension ext₁ = some bs₁)
    (he₂ : encodeTLSExtension ext₂ = some bs₂)
    (henc : enc₁.length = enc₂.length) (hpay : pay₁.length = pay₂.length) :
    bs₁.length = bs₂.length := by
  obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨d₂, hd₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [encodeTLSExtension_length he₁, encodeTLSExtension_length he₂,
    encodeECHClientHello_outer_length hd₁, encodeECHClientHello_outer_length hd₂, henc, hpay]

end Cslib.Crypto.Protocols.Handshake.ECH
