/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol

/-!
# Synthetic `Ristretto255` + `SHA-256` OPAQUE Protocol Test Harness

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) test harness invoking canonical definitions from `Envelope` and `Protocol`
(`CslibFrontier.Crypto.Protocols.PAKE.OPAQUE`) over concrete cryptographic primitives
(`Ristretto255`, `SHA-256`, `HKDF-SHA-256`, `HMAC-SHA-256`, `xorBytes`).

## Non-standard harness deviations (not RFC 9807 Appendix C wire vectors)

`CslibFrontierTests.Crypto.OPAQUE` instantiates `OPAQUEParams` over a toy `ZMod 7` group with
linear placeholders. This harness exercises the abstract `OPAQUE.Envelope` and `OPAQUE.Protocol`
machinery ([BourdrezKrawczykLewiWood2025], Sections 4–6) with real `Ristretto255` and
`SHA-256` / `HKDF-SHA-256` / `HMAC-SHA-256` primitives, using RFC 9807 Section 6.4.2.1's literal
`"OPAQUEv1-"` preamble prefix (`serializePreamble`). However, its intermediate and output digests
are **synthetic test-harness outputs rather than RFC 9807 Appendix C wire vectors** due to four
explicit, wire-incompatible harness deviations:

1. **Non-standard `Ristretto255` + `SHA-256` pairing:** RFC 9807 Section 7 and RFC 9497 Section 4
   define `ristretto255-SHA512` (`HKDF-SHA-512` / `HMAC-SHA-512` / `SHA-512`, `Nh = Nm = 64`) and
   `P256-SHA256`; there is no standardized `OPAQUE-Ristretto255-SHA256` ciphersuite.
2. **Synthetic non-oblivious hash-to-scalar `oprfH1` stand-in:**
   `opR255Sha256ScalarMapParams.oprfH1` computes
   `(scalarOfNat (bytesToNatLE (sha256Bytes ("OPRF-H1-" ++ pw)))) • generator` rather than
   RFC 9497 `HashToGroup` (RFC 9380 `expand_message_xmd` + RFC 9496 `from_uniform_bytes`). Because
   discrete-log ratios between outputs are known, this stand-in breaks OPRF obliviousness and is
   strictly for deterministic protocol-machinery testing.
3. **Raw `scalarOfNat` reduction instead of `DeriveKeyPair` / `DeriveDiffieHellmanKeyPair`:**
   `epR255Sha256Harness.deriveClientSk` and `opR255Sha256ScalarMapParams.deriveOprfKey` reduce
   32-byte `HKDF-Expand` outputs via `n % (ell25519 - 1) + 1`, skipping RFC 9497 Section 3.2.1
   `HashToScalar` rejection sampling (`"OPAQUE-DeriveKeyPair"` /
   `"OPAQUE-DeriveDiffieHellmanKeyPair"`).
4. **Synthetic `cid.isEmpty` zero-key abort trigger:** `deriveOprfKey` returns `0` when
   `cid.isEmpty` to exercise the zero-OPRF-key abort branch in `createRegistrationResponse`; RFC
   9807 allows arbitrary byte-string `credential_identifier`s and aborts only on
   `DeriveKeyPairError`.

Every 32-byte digest and 96-byte masked response below was independently cross-checked in Python
`hashlib` / `hmac` and RFC 9496 Ristretto255 arithmetic against this harness specification:

- **Envelope (Section 4):** `createCleartextCredentials` (explicit and default `none` IDs),
  `createEnvelope`, `expectedEnvelopeTag`, `recoverEnvelope` round-trip, and `= none` rejections on
  flipped `envelopeNonce`, `authTag`, `randomizedPwd`, distinct `serverPk`, and swapped IDs.
- **Registration (Section 5):** `createRegistrationRequest` → `createRegistrationResponse` →
  `finalizeRegistrationRequest` matching `idealRegistrationOutput` + zero-element and synthetic
  empty-`credId` aborts.
- **OPAQUE-3DH login & rejections (Section 6):** `generateKE1` → `generateKE2` → `generateKE3` →
  `serverFinish` matching 32-byte `sessionKey`/`exportKey`, wrong-password envelope-HMAC abort,
  tampered `KE2` `serverMac` and `KE3` `clientMac`, tampered `KE2` `maskedResponse` (byte 0 &
  byte 40), mismatched `credId`, and `offlineVerifyRecord` `true`/`false`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9807Opaque

open Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.Ristretto255
open Cslib.Crypto.Protocols.OPRF Cslib.Crypto.Protocols.PAKE.OPAQUE

/-! ### Fixed-length byte strings (`Bytes n`) and `Ristretto255` scalar helpers -/

@[ext] private structure Bytes (n : ℕ) where
  data : List Byte
  length_eq : data.length = n

private instance {n : ℕ} : DecidableEq (Bytes n) :=
  fun a b => decidable_of_iff (a.data = b.data)
    ⟨fun h => Bytes.ext h, fun h => congrArg Bytes.data h⟩

private def b32 (n : ℕ) : List Byte := natToBytesLE 32 n

private def seqBytesRange (start len : ℕ) : List Byte :=
  List.ofFn fun i : Fin len => ⟨(start + i.val) % 256, Nat.mod_lt _ (by decide)⟩

private def mkRangeBytes (start len : ℕ) : Bytes len :=
  ⟨seqBytesRange start len, by simp only [seqBytesRange, List.length_ofFn]⟩

private def flipBit0List (idx : ℕ) (xs : List Byte) : List Byte :=
  xs.mapIdx fun i b =>
    if i = idx then ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ else b

private def flipBit0Bytes {n : ℕ} (idx : ℕ) (x : Bytes n) : Bytes n :=
  ⟨flipBit0List idx x.data, by simp only [flipBit0List, List.length_mapIdx, x.length_eq]⟩

private theorem flipBit0Bytes_data {n : ℕ} (idx : ℕ) (x : Bytes n) :
    (flipBit0Bytes idx x).data = flipBit0List idx x.data := rfl

private theorem xorBytes_zero_right {n : ℕ} {xs : List Byte} (h : xs.length = n) :
    xorBytes xs (List.replicate n 0) = xs := by
  rw [← h, ← xorBytes_self xs]
  exact xorBytes_cancel_left le_rfl

private instance {n : ℕ} : Zero (Bytes n) := ⟨⟨List.replicate n 0, List.length_replicate⟩⟩

private instance {n : ℕ} : Add (Bytes n) :=
  ⟨fun a b => ⟨xorBytes a.data b.data, by rw [xorBytes_length, a.length_eq, b.length_eq, min_self]⟩⟩

private instance {n : ℕ} : Neg (Bytes n) := ⟨id⟩

private instance {n : ℕ} : Sub (Bytes n) := ⟨(· + ·)⟩

private instance {n : ℕ} : AddCommGroup (Bytes n) where
  add_assoc a b c := Bytes.ext (xorBytes_assoc a.data b.data c.data)
  zero_add a := Bytes.ext ((xorBytes_comm _ _).trans (xorBytes_zero_right a.length_eq))
  add_zero a := Bytes.ext (xorBytes_zero_right a.length_eq)
  add_comm a b := Bytes.ext (xorBytes_comm a.data b.data)
  neg_add_cancel a := Bytes.ext (by
    change xorBytes a.data a.data = List.replicate n 0
    rw [xorBytes_self, a.length_eq])
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

private theorem bytes_add_data {n : ℕ} (a b : Bytes n) :
    (a + b).data = xorBytes a.data b.data := rfl

private abbrev OpTranscript := AKETranscript RistrettoPoint (Bytes 32) (Bytes 96) (List Byte)
private abbrev OpKE1Res := KE1Result ell25519 RistrettoPoint (List Byte) (Bytes 32)
private abbrev OpKE2Res := KE2Result RistrettoPoint (Bytes 32) (Bytes 96) (List Byte) (Bytes 32)
private abbrev OpClientOut := ClientFinishOutput (List Byte) (Bytes 32)

private local instance : Fact (Nat.Prime ell25519) := ⟨ell25519_prime⟩

private local instance : DecidableEq RistrettoPoint :=
  fun x y => decidable_of_iff (encode x = encode y)
    ⟨fun h => Option.some.inj ((decode_encode x).symm.trans (h ▸ decode_encode y)),
      congrArg encode⟩

private theorem encode_nat_smul_gen (bits k : ℕ) (hk : k < 2 ^ bits) :
    encode ((k : ZMod ell25519) • generator) =
      natToBytesLE 32 (encodeExtNat (extScalarMulBits bits k extBasePoint)) := by
  rw [Nat.cast_smul_eq_nsmul, generator, ← map_nsmul]
  exact encode_quotientMk_of_represents
    (by simpa only [AddSubgroup.coe_nsmul] using
      extScalarMulBits_represents hk extBasePoint_represents)

private theorem ristretto_ne_zero_of_encode {x : RistrettoPoint} {bs : List Byte}
    (hx : encode x = bs) (hne : bs ≠ List.replicate 32 0) : x ≠ 0 := fun h0 => by
  have hz : encode (0 : RistrettoPoint) = List.replicate 32 0 := by
    rw [(map_zero quotientMk).symm, encode_quotientMk_of_represents extZero_represents]
    decide +kernel
  rw [h0, hz] at hx
  exact hne hx.symm

private def scalarOfNat (n : ℕ) : ℕ := n % (ell25519 - 1) + 1

private theorem natCast_ne_zero_of_mod_ne_zero {k : ℕ} (h : k % ell25519 ≠ 0) :
    ((k : ℕ) : ZMod ell25519) ≠ 0 :=
  fun h0 => h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff k ell25519).mp h0))

private theorem scalarOfNat_cast_ne_zero (n : ℕ) :
    ((scalarOfNat n : ℕ) : ZMod ell25519) ≠ 0 := fun h0 => by
  have hlt : scalarOfNat n < ell25519 := by
    have h2 : 1 < ell25519 := by decide
    have hmod := Nat.mod_lt n (show 0 < ell25519 - 1 by omega)
    unfold scalarOfNat
    omega
  exact absurd (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp h0))
    (not_le.mpr hlt)

private def unitOfBytes (bs : List Byte) : (ZMod ell25519)ˣ :=
  Units.mk0 ((scalarOfNat (bytesToNatLE bs) : ℕ) : ZMod ell25519)
    (scalarOfNat_cast_ne_zero (bytesToNatLE bs))

private def unitOfNat (k : ℕ) (h : k % ell25519 ≠ 0) : (ZMod ell25519)ˣ :=
  Units.mk0 ((k : ℕ) : ZMod ell25519) (natCast_ne_zero_of_mod_ne_zero h)

private theorem unitOfNat_coe (k : ℕ) (h : k % ell25519 ≠ 0) :
    ((unitOfNat k h : (ZMod ell25519)ˣ) : ZMod ell25519) = ((k : ℕ) : ZMod ell25519) := rfl

private theorem smul_smul_gen (a b : ℕ) :
    ((a : ZMod ell25519) • ((b : ZMod ell25519) • generator)) =
      (((a * b % ell25519 : ℕ) : ZMod ell25519) • generator) := by
  rw [smul_smul, ← Nat.cast_mul, ZMod.natCast_mod]

private theorem encode_unitOfNat_smul_gen {bits k : ℕ} {hk : k % ell25519 ≠ 0} {bs : List Byte}
    (hb : k < 2 ^ bits)
    (h : natToBytesLE 32 (encodeExtNat (extScalarMulBits bits k extBasePoint)) = bs) :
    encode (unitOfNat k hk • generator) = bs := by
  rw [Units.smul_def, unitOfNat_coe, encode_nat_smul_gen bits k hb]
  exact h

private theorem encode_prod_smul_gen {bits a b : ℕ} {bs : List Byte}
    (hb : a * b % ell25519 < 2 ^ bits)
    (h : natToBytesLE 32 (encodeExtNat (extScalarMulBits bits (a * b % ell25519) extBasePoint)) =
      bs) :
    encode (((a : ZMod ell25519) • ((b : ZMod ell25519) • generator))) = bs := by
  rw [smul_smul_gen, encode_nat_smul_gen bits _ hb]
  exact h

private theorem encode_prod253_smul_gen {a b : ℕ} {bs : List Byte}
    (h : natToBytesLE 32 (encodeExtNat (extScalarMulBits 253 (a * b % ell25519) extBasePoint)) =
      bs) :
    encode (((a : ZMod ell25519) • ((b : ZMod ell25519) • generator))) = bs :=
  encode_prod_smul_gen (lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253) h

/-! ### Synthetic `Ristretto255` + `SHA-256` OPAQUE test-harness instantiation -/

private def i2osp2 (n : ℕ) : List Byte :=
  [⟨(n / 256) % 256, Nat.mod_lt _ (by decide)⟩, ⟨n % 256, Nat.mod_lt _ (by decide)⟩]

private def lenPrefix2 (bs : List Byte) : List Byte := i2osp2 bs.length ++ bs

private def hkdfExpandSHA256Valid (prk info : List Byte) (len : ℕ)
    (hlen : HKDF.ValidHKDFExpandLen 32 len := by decide) : List Byte :=
  (HKDF.hkdfExpandSHA256 prk info len).get ((HKDF.hkdfExpandSHA256_isSome_iff ..).mpr hlen)

private theorem length_hkdfExpandSHA256Valid (prk info : List Byte) (len : ℕ)
    (hlen : HKDF.ValidHKDFExpandLen 32 len := by decide) :
    (hkdfExpandSHA256Valid prk info len hlen).length = len :=
  HKDF.length_of_hkdfExpandSHA256_eq_some (Option.some_get _).symm

private def hkdfExpandLabel (secret label ctx : List Byte) (len : ℕ)
    (hlen : HKDF.ValidHKDFExpandLen 32 len := by decide) : List Byte :=
  let fl := asciiBytes "OPAQUE-" ++ label
  hkdfExpandSHA256Valid secret (i2osp2 len ++ [⟨fl.length % 256, Nat.mod_lt _ (by decide)⟩] ++
    fl ++ [⟨ctx.length % 256, Nat.mod_lt _ (by decide)⟩] ++ ctx) len hlen

private def encodeMaskedRistretto (pk : RistrettoPoint)
    (env : Envelope (Bytes 32) (Bytes 32)) : Bytes 96 :=
  ⟨encode pk ++ env.envelopeNonce.data ++ env.authTag.data, by
    simp only [List.length_append, length_encode, env.envelopeNonce.length_eq,
      env.authTag.length_eq]⟩

private def decodeMaskedRistretto (m : Bytes 96) :
    Option (RistrettoPoint × Envelope (Bytes 32) (Bytes 32)) :=
  (decode (m.data.take 32)).map fun pk =>
    (pk, ⟨⟨(m.data.drop 32).take 32, by
            simp only [List.length_take, List.length_drop, m.length_eq]
            decide⟩,
          ⟨m.data.drop 64, by simp only [List.length_drop, m.length_eq]⟩⟩)

private theorem decodeMaskedRistretto_encodeMaskedRistretto (pk : RistrettoPoint)
    (env : Envelope (Bytes 32) (Bytes 32)) :
    decodeMaskedRistretto (encodeMaskedRistretto pk env) = some (pk, env) := by
  rcases env with ⟨⟨nData, hnLen⟩, ⟨tData, htLen⟩⟩
  have hpk := length_encode pk
  have htake : (encode pk ++ nData ++ tData).take 32 = encode pk := by
    rw [List.append_assoc, List.take_left' hpk]
  have hmid : ((encode pk ++ nData ++ tData).drop 32).take 32 = nData := by
    rw [List.append_assoc, List.drop_left' hpk, List.take_left' hnLen]
  have htail : (encode pk ++ nData ++ tData).drop 64 = tData :=
    List.drop_left' (by simp only [List.length_append, hpk, hnLen])
  simp only [decodeMaskedRistretto, encodeMaskedRistretto, htake, decode_encode, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, Envelope.mk.injEq, true_and]
  exact ⟨Bytes.ext hmid, Bytes.ext htail⟩

/-- Synthetic `EnvelopeParams` test harness pairing `Ristretto255` with `HKDF-SHA-256` and
`HMAC-SHA-256` (non-standard pairing: RFC 9807 §7 defines `ristretto255-SHA512` and `P256-SHA256`),
and reducing 32-byte `PrivateKey` KDF outputs via raw `scalarOfNat` (`n % (ell25519 - 1) + 1`)
instead of RFC 9497 `DeriveDiffieHellmanKeyPair` (`HashToScalar`). -/
private def epR255Sha256Harness :
    EnvelopeParams ell25519 RistrettoPoint (Bytes 32) (List Byte) (Bytes 32) (List Byte) where
  generator := generator
  encodePk := encode
  deriveMaskingKey rpwd := hkdfExpandSHA256Valid rpwd (asciiBytes "MaskingKey") 32
  deriveAuthKey rpwd nonce := hkdfExpandSHA256Valid rpwd (nonce.data ++ asciiBytes "AuthKey") 32
  deriveExportKey rpwd nonce := hkdfExpandSHA256Valid rpwd (nonce.data ++ asciiBytes "ExportKey") 32
  deriveClientSk rpwd nonce :=
    unitOfBytes (hkdfExpandSHA256Valid rpwd (nonce.data ++ asciiBytes "PrivateKey") 32)
  mac authKey nonce creds :=
    ⟨HMAC.hmacSHA256Bytes authKey (nonce.data ++ encode creds.serverPublicKey ++
      lenPrefix2 creds.serverIdentity ++ lenPrefix2 creds.clientIdentity),
      HMAC.length_hmacSHA256Bytes _ _⟩

/-- Transcript preamble serializer using RFC 9807 Section 6.4.2.1's literal `"OPAQUEv1-"` prefix. -/
private def serializePreamble (t : OpTranscript) : List Byte :=
  asciiBytes "OPAQUEv1-" ++ lenPrefix2 t.context ++ lenPrefix2 t.clientIdentity ++
  encode t.ke1.credentialRequest.blindedMessage ++ t.ke1.authRequest.clientNonce.data ++
  encode t.ke1.authRequest.clientPublicKeyshare ++ lenPrefix2 t.serverIdentity ++
  encode t.credentialResponse.evaluatedMessage ++ t.credentialResponse.maskingNonce.data ++
  t.credentialResponse.maskedResponse.data ++ t.serverNonce.data ++ encode t.serverPublicKeyshare

private def deriveKeysBytes (d1 d2 d3 pre : List Byte) : DerivedAKEKeys (List Byte) :=
  let prk := HKDF.hkdfExtractSHA256 [] (d1 ++ d2 ++ d3)
  let ph := SHA2.sha256Bytes pre
  let hs := hkdfExpandLabel prk (asciiBytes "HandshakeSecret") ph 32
  ⟨hkdfExpandLabel hs (asciiBytes "ServerMAC") [] 32,
    hkdfExpandLabel hs (asciiBytes "ClientMAC") [] 32,
    hkdfExpandLabel prk (asciiBytes "SessionKey") ph 32⟩

/-- Synthetic `OPAQUEParams` test harness for exercising `OPAQUE.Protocol` over `Ristretto255` and
`SHA-256` / `HKDF-SHA-256` / `HMAC-SHA-256`. Not an RFC 9807 Section 7 suite: (a) pairs
`Ristretto255` with `SHA-256`, (b) replaces RFC 9497 `HashToGroup` / RFC 9496 `from_uniform_bytes`
with a non-oblivious hash-to-scalar `• generator` stand-in for `oprfH1`, (c) uses raw `scalarOfNat`
instead of `DeriveKeyPair` / `DeriveDiffieHellmanKeyPair`, and (d) uses a synthetic `cid.isEmpty`
zero-key abort trigger in `deriveOprfKey`. -/
private def opR255Sha256ScalarMapParams :
    OPAQUEParams ell25519 RistrettoPoint (List Byte) (List Byte) (Bytes 32)
      (Bytes 96) (List Byte) (Bytes 32) (List Byte) where
  envelope := epR255Sha256Harness
  oprfH1 pw :=
    ((scalarOfNat (bytesToNatLE (SHA2.sha256Bytes (asciiBytes "OPRF-H1-" ++ pw))) : ℕ) :
      ZMod ell25519) • generator
  oprfH2 pw u :=
    SHA2.sha256Bytes (lenPrefix2 pw ++ lenPrefix2 (encode u) ++ asciiBytes "Finalize")
  deriveOprfKey seed cid := if cid.isEmpty then 0 else ((scalarOfNat (bytesToNatLE
    (hkdfExpandSHA256Valid seed (cid ++ asciiBytes "OprfKey") 32)) : ℕ) : ZMod ell25519)
  stretch := id
  extractRandomizedPwd oprfOut stretched := HKDF.hkdfExtractSHA256 [] (oprfOut ++ stretched)
  deriveMaskingPad mk mn :=
    ⟨hkdfExpandSHA256Valid mk (mn.data ++ asciiBytes "CredentialResponsePad") 96,
      length_hkdfExpandSHA256Valid _ _ 96⟩
  encodeMasked := encodeMaskedRistretto
  decodeMasked := decodeMaskedRistretto
  decodeMasked_encodeMasked := decodeMaskedRistretto_encodeMaskedRistretto
  context := asciiBytes "OPAQUEv1-RFC9807-TestContext"
  deriveKeys dh1 dh2 dh3 t :=
    deriveKeysBytes (encode dh1) (encode dh2) (encode dh3) (serializePreamble t)
  serverMacFn km2 t :=
    ⟨HMAC.hmacSHA256Bytes km2 (SHA2.sha256Bytes (serializePreamble t)),
      HMAC.length_hmacSHA256Bytes _ _⟩
  clientMacFn km3 t sMac :=
    ⟨HMAC.hmacSHA256Bytes km3 (SHA2.sha256Bytes (serializePreamble t ++ sMac.data)),
      HMAC.length_hmacSHA256Bytes _ _⟩

/-! ### Projection equations and reusable envelope/masking/offline helpers -/

private theorem op_envelope_eq :
    opR255Sha256ScalarMapParams.envelope = epR255Sha256Harness := rfl

private theorem ep_mac_data (ak : List Byte) (n : Bytes 32)
    (c : CleartextCredentials RistrettoPoint (List Byte)) :
    (epR255Sha256Harness.mac ak n c).data = HMAC.hmacSHA256Bytes ak (n.data ++
      encode c.serverPublicKey ++ lenPrefix2 c.serverIdentity ++
      lenPrefix2 c.clientIdentity) := rfl

private theorem op_h2_eq (pw : List Byte) (u : RistrettoPoint) :
    opR255Sha256ScalarMapParams.oprfH2 pw u =
      SHA2.sha256Bytes (lenPrefix2 pw ++ lenPrefix2 (encode u) ++ asciiBytes "Finalize") := rfl

private theorem op_pad_data (mk : List Byte) (mn : Bytes 32) :
    (opR255Sha256ScalarMapParams.deriveMaskingPad mk mn).data =
      hkdfExpandSHA256Valid mk (mn.data ++ asciiBytes "CredentialResponsePad") 96 := rfl

private theorem op_deriveKeys_eq (dh1 dh2 dh3 : RistrettoPoint) (t : OpTranscript) :
    opR255Sha256ScalarMapParams.deriveKeys dh1 dh2 dh3 t =
      deriveKeysBytes (encode dh1) (encode dh2) (encode dh3) (serializePreamble t) := rfl

private theorem op_serverMac_data (k : List Byte) (t : OpTranscript) :
    (opR255Sha256ScalarMapParams.serverMacFn k t).data =
      HMAC.hmacSHA256Bytes k (SHA2.sha256Bytes (serializePreamble t)) := rfl

private theorem deriveOprfKey_eq {seed cid : List Byte} {k : ℕ} (hne : cid.isEmpty = false)
    (hk : scalarOfNat (bytesToNatLE
      (hkdfExpandSHA256Valid seed (cid ++ asciiBytes "OprfKey") 32)) = k) :
    opR255Sha256ScalarMapParams.deriveOprfKey seed cid = ((k : ℕ) : ZMod ell25519) := by
  change (if cid.isEmpty then 0 else ((scalarOfNat (bytesToNatLE
    (hkdfExpandSHA256Valid seed (cid ++ asciiBytes "OprfKey") 32)) : ℕ) : ZMod ell25519)) = _
  rw [hne, hk]
  rfl

private theorem oprfH1_eq {pw : List Byte} {k : ℕ}
    (hk : scalarOfNat (bytesToNatLE (SHA2.sha256Bytes (asciiBytes "OPRF-H1-" ++ pw))) = k) :
    opR255Sha256ScalarMapParams.oprfH1 pw = ((k : ℕ) : ZMod ell25519) • generator := by
  change ((scalarOfNat (bytesToNatLE (SHA2.sha256Bytes (asciiBytes "OPRF-H1-" ++ pw))) : ℕ) :
    ZMod ell25519) • generator = _
  rw [hk]

private theorem deriveClientSk_eq {rpwd : List Byte} {n : Bytes 32} {k : ℕ}
    (hk : scalarOfNat (bytesToNatLE
      (hkdfExpandSHA256Valid rpwd (n.data ++ asciiBytes "PrivateKey") 32)) = k) :
    ((epR255Sha256Harness.deriveClientSk rpwd n : (ZMod ell25519)ˣ) : ZMod ell25519) =
      ((k : ℕ) : ZMod ell25519) := by
  change ((scalarOfNat (bytesToNatLE
    (hkdfExpandSHA256Valid rpwd (n.data ++ asciiBytes "PrivateKey") 32)) : ℕ) :
    ZMod ell25519) = _
  rw [hk]

private theorem unmask_data_eq {mk : List Byte} {mn : Bytes 32} {m : Bytes 96}
    {pad mb res : List Byte}
    (hpad : (opR255Sha256ScalarMapParams.deriveMaskingPad mk mn).data = pad)
    (hm : m.data = mb) (hx : xorBytes pad mb = res) :
    (-opR255Sha256ScalarMapParams.deriveMaskingPad mk mn + m).data = res := by
  rw [show -opR255Sha256ScalarMapParams.deriveMaskingPad mk mn =
        opR255Sha256ScalarMapParams.deriveMaskingPad mk mn from rfl,
    bytes_add_data, hpad, hm, hx]

private theorem decodeMasked_eq_some_of_data {m : Bytes 96} {bs : List Byte}
    {pk : RistrettoPoint} (nData tData : List Byte) (hm : m.data = bs)
    (hpk : decode (bs.take 32) = some pk) (hn : (bs.drop 32).take 32 = nData)
    (ht : bs.drop 64 = tData) (hnL : nData.length = 32) (htL : tData.length = 32) :
    opR255Sha256ScalarMapParams.decodeMasked m = some (pk, ⟨⟨nData, hnL⟩, ⟨tData, htL⟩⟩) := by
  rcases m with ⟨d, hd⟩
  simp only at hm
  subst hm
  simp only [opR255Sha256ScalarMapParams, decodeMaskedRistretto, hpk, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, Envelope.mk.injEq, true_and]
  exact ⟨Bytes.ext hn, Bytes.ext ht⟩

private theorem decodeMasked_eq_none_of_odd {m : Bytes 96} {bs : List Byte}
    (hm : m.data = bs) (hodd : bytesToNatLE (bs.take 32) % 2 = 1) :
    opR255Sha256ScalarMapParams.decodeMasked m = none := by
  rcases m with ⟨d, hd⟩
  simp only at hm
  subst hm
  change (decode (d.take 32)).map _ = none
  rw [Option.map_eq_none_iff]
  exact decode_none_of_odd hodd

private theorem recoverEnvelope_none_of_tag_data_ne {rpwd : List Byte} {spk : RistrettoPoint}
    {env : Envelope (Bytes 32) (Bytes 32)} {sId? cId? : Option (List Byte)}
    (hne : env.authTag.data ≠ HMAC.hmacSHA256Bytes
      (epR255Sha256Harness.deriveAuthKey rpwd env.envelopeNonce)
      (env.envelopeNonce.data ++ encode spk ++ lenPrefix2 (sId?.getD (encode spk)) ++
        lenPrefix2 (cId?.getD (encode (epR255Sha256Harness.deriveClientSk rpwd env.envelopeNonce •
          generator))))) :
    recoverEnvelope epR255Sha256Harness rpwd spk env sId? cId? = none :=
  (recoverEnvelope_eq_none_iff ..).mpr fun h => hne (congrArg Bytes.data h)

/-! ### Concrete harness fixtures and Python-verified expected digests -/

private def pwGood : List Byte := asciiBytes "CorrectHorseBatteryStaple"
private def pwWrong : List Byte := asciiBytes "WrongPassword-2"
private def credId : List Byte := asciiBytes "user-alice@example.org"
private def credIdWrong : List Byte := asciiBytes "user-bob-1@example.org"
private def serverId : List Byte := asciiBytes "server.example.org"
private def clientId : List Byte := asciiBytes "alice@example.org"
private def oprfSeed : List Byte := seqBytesRange 0x10 32
private def serverSk : (ZMod ell25519)ˣ := unitOfNat 0x3031 (by decide)
private def rReg : (ZMod ell25519)ˣ := unitOfNat 0x5051 (by decide)
private def rLogin : (ZMod ell25519)ˣ := unitOfNat 0x7071 (by decide)
private def clientEphSk : (ZMod ell25519)ˣ := unitOfNat 0x9091 (by decide)
private def serverEphSk : (ZMod ell25519)ˣ := unitOfNat 0xb0b1 (by decide)
private def serverSetup : ServerSetup ell25519 (List Byte) := ⟨serverSk, oprfSeed⟩
private def serverPk : RistrettoPoint := serverSetup.serverPublicKey generator
private def envNonce : Bytes 32 := mkRangeBytes 0x01 32
private def maskingNonce : Bytes 32 := mkRangeBytes 0x21 32
private def clientNonce : Bytes 32 := mkRangeBytes 0x41 32
private def serverNonce : Bytes 32 := mkRangeBytes 0x61 32

private def regOut : RegistrationOutput RistrettoPoint (Bytes 32) (List Byte) (Bytes 32) :=
  idealRegistrationOutput opR255Sha256ScalarMapParams
    (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId)
    pwGood serverPk (some serverId) (some clientId) envNonce

private def eServerPk := b32 0x170b78dae3a03d1d022f5f2ac7774bdcbc9391864f4148d49af8aa6bdec4b976
private def eOprfUnb := b32 0x458cce735988bb7760a023317905286d987f18b23abb90d00a1cda33a8d46030
private def eOprfOut := b32 0xf25ea2fb747fe6de2f2fbc7ae171dab9013a2b024bc35a4b7d1aa9420a75b96a
private def eRpwd := b32 0xf906bd4bf15ba79d4f7b9630d29526e47a5ee4e51a3605a633ad034af050f4be
private def eMaskKey := b32 0x1a8c85e9c0bdd6d9f6d4bbde2199e717d575d6fb6c1593c300db2995eb876c96
private def eAuthKey := b32 0xad27c8b4d4b88eb3490771bcd90ca7965f713ca9b063a292499190562d8d7b86
private def eExpKey := b32 0x1ed0a1ab2db6aa9a3d3bbfff8f44a8a13b87ded67c9c8371f385b2ec472b9a84
private def eClientPk := b32 0x6abd7cd304c2bc7574704ccdc2974453e2112e89fecfb83fb1c04a646fcf5e42
private def eAuthTag := b32 0xfecc1290ec9db095654e5063ae2d19b79df2eece87cbddf4e75a68cf24c55405
private def eAuthTagDef := b32 0x14d4296de5ce7f7814824029c608d2fd05abde2f758ae65de3252b073013fa29
private def eLoginBl := b32 0x11c3d3137ba382e77187f7a7666d88b711def5076ca6b2587d9da53e714c42bc
private def eLoginEv := b32 0x7375c560c5c5382f1670415b4a87ed77868f7ed1223d546a9915e0ffac937f9c
private def eCliEph := b32 0x76864376945c74d1952a09819760191712ab9dd06358ab566cc3c86be5bd5680
private def eSrvEph := b32 0x77e9809b638107ddc8788941cccca1f1c5a9178f8ccebeb005a4814ef1f78d84

private def ePadGood : List Byte :=
  b32 0xc89bf52c959b4b5bf5d652606a5054e286b8c6ba4fffa3438ff6880aab2375fd ++
  b32 0xf17dfd7e90ddce3b0302297b200a0a2cb0eb2bc39eb4839ac5e3254cbef62957 ++
  b32 0x992fd09e4677135989db3481dbdafc9c0ee2a6c4038e398836eab5d049bbe1d1

private def eMasked : List Byte :=
  b32 0xdf908df6763b7646f7f90d4aad271f3e3a2b573c00beeb97150e226175e7cc8b ++
  b32 0xd162e3638cc6d4221b153f6e3419183da0e425ce92bf8993cde42349baf52b56 ++
  b32 0x67e3c20eaaeaa3ccec9564e275f7e52b9310480a8445e47cd1b0dd1f6d7eb5d4

private def eDh1 := b32 0x7d3d7319912244683d76d13b5008211cc816c1a06efdc491cd19212df8b33f12
private def eDh2 := b32 0x5570e3fc7e3a135b0b98ddc8677018353b57815334787a52e76604298658a992
private def eDh3 := b32 0x24d769fc21c602138dcdf0196f639b9f62e6e80ed03a60b59c9c0a98b9b4a7f8
private def eKm2 := b32 0xe4f482cdfa8cbcc5206df8e0b09bce9defce4f6fd5e74849c96a300f84656f9a
private def eKm3 := b32 0x5a615029c9ef4db3e80fe94682edfa848456ed04d3f006566d411387574919f6
private def eSessKey := b32 0xfd3de062bc08b36423694298ea3a01ee7532e365529a065a7d357f8ab1444c49
private def eSMac := b32 0xae2ea7943618b2e35e68826629b79aed639ab88838d278126a83c34c9d7576ad
private def eCMac := b32 0x92e4600b9745372c61ff43b4fb3c6ec7f607200e767680e1e2ba2bde269b6286
private def eWUnb := b32 0x1774016be8c21f0294aabacd9be037711f7066a45e5891f9f65c7593f6db7b08
private def eWOprf := b32 0x402b669b55c25704ac1883a3f23ecbcc4df7003464ff6c8a84ec1266385bd82a
private def eWRpwd := b32 0xfa526de9ad11799a76c6ffce3adcab75effcd7a3cfff734599b31dc84e537275

private def eWUnmask : List Byte :=
  b32 0x4fe7662087e610bda870859381e6a05603b3d5fce52ab7cfedff493a1bdc4fe8 ++
  b32 0xa1c2b1f1ae0806454cb2595b6222643d24de363d169651a964c64ac3e9cb5b08 ++
  b32 0x0b98aefbf4252e0001f52f0c0efaad0b3f4fa4bc1f74fb7c9c660ee1b87432cd

private def eWCUnb := b32 0x31240bc4466a421acd1324b004fb6fa58535562f64439f5159128f7ffc7c038e
private def eWCRpwd := b32 0x52d3df58ed09b368c9f53033159b282f7796742a4710bfd696d8416f32728427

private def eWCUnmask : List Byte :=
  b32 0x6f4c32ef7bee9783196cd16841babe86f5991f0cc9dd4389f2dd3d5b6fbef14b ++
  b32 0xc0758595cdc311ad14331559e153ddb0f82744c6ddd5e948f55e7984df10cb45 ++
  b32 0x9123bd093b67b1ed0f677c1669665c7a759a3d6fc73ead0e5fa1e4133a7987b7

/-! ### Kernel-verified Ristretto255 point encodings and cached KDF digests -/

private theorem serverPk_encode : encode serverPk = eServerPk := by
  change encode (serverSk • generator) = eServerPk
  exact encode_unitOfNat_smul_gen (bits := 16) (by decide) (by decide +kernel)

private theorem serverPk_ne_zero : serverPk ≠ 0 :=
  ristretto_ne_zero_of_encode serverPk_encode (by decide)

private theorem altServerPk_encode : encode (serverPk + generator) =
    b32 0x71c168f3a88cd46e25f74344dc1e95e03dd1d26c2dd6c34a15ad7bf0a497ef3a := by
  have hadd : serverPk + generator = (((0x3032 : ℕ) : ZMod ell25519) • generator) := by
    change serverSk • generator + generator = _
    rw [Units.smul_def, serverSk, unitOfNat_coe, show (0x3032 : ℕ) = 0x3031 + 1 from rfl,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [hadd, encode_nat_smul_gen 16 _ (by decide)]
  decide +kernel

private theorem oprfKey_val : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId =
    ((0x1387bcc2147e7c56c0df41ced16631abcbf80987bca572c5acac15e6750902b : ℕ) :
      ZMod ell25519) := deriveOprfKey_eq (by decide) (by decide +kernel)

private theorem oprfKey_ne_zero : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId ≠ 0 :=
  oprfKey_val ▸ natCast_ne_zero_of_mod_ne_zero (by decide)

private theorem h1Good_val : opR255Sha256ScalarMapParams.oprfH1 pwGood =
    ((0x9d1112542b169dc9090bc3f41a4b2696c7c21d0f7a8b9b99a454253c826070f : ℕ) : ZMod ell25519) •
      generator := oprfH1_eq (by decide +kernel)

private theorem h1Good_ne_zero : opR255Sha256ScalarMapParams.oprfH1 pwGood ≠ 0 :=
  h1Good_val ▸ smul_ne_zero (natCast_ne_zero_of_mod_ne_zero (by decide)) generator_ne_zero

private theorem oprfUnblinded_encode :
    encode (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
      opR255Sha256ScalarMapParams.oprfH1 pwGood) = eOprfUnb := by
  rw [oprfKey_val, h1Good_val]
  exact encode_prod253_smul_gen (by decide +kernel)

private theorem oprfOut_eq :
    opR255Sha256ScalarMapParams.oprfH2 pwGood
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
        opR255Sha256ScalarMapParams.oprfH1 pwGood) = eOprfOut := by
  rw [op_h2_eq, oprfUnblinded_encode]
  decide +kernel

private theorem rpwd_eq :
    opR255Sha256ScalarMapParams.deriveRandomizedPwd eOprfOut = eRpwd := by decide +kernel

private theorem maskingKey_eq :
    epR255Sha256Harness.deriveMaskingKey eRpwd = eMaskKey := by decide +kernel

private theorem authKey_eq :
    epR255Sha256Harness.deriveAuthKey eRpwd envNonce = eAuthKey := by decide +kernel

private theorem exportKey_eq :
    epR255Sha256Harness.deriveExportKey eRpwd envNonce = eExpKey := by decide +kernel

private theorem padGood_eq :
    (opR255Sha256ScalarMapParams.deriveMaskingPad eMaskKey maskingNonce).data = ePadGood := by
  rw [op_pad_data]
  decide +kernel

private theorem clientSk_val :
    ((epR255Sha256Harness.deriveClientSk eRpwd envNonce : (ZMod ell25519)ˣ) : ZMod ell25519) =
      ((0x7c6bfded9d2792c940de37b5067a574584e2425c9596653dbdfb997be24620f : ℕ) :
        ZMod ell25519) := deriveClientSk_eq (by decide +kernel)

private theorem clientPk_encode :
    encode (epR255Sha256Harness.deriveClientSk eRpwd envNonce • generator) = eClientPk := by
  rw [Units.smul_def, clientSk_val, encode_nat_smul_gen 253 _ (by decide)]
  decide +kernel

private theorem regOut_clientPk_encode : encode regOut.record.clientPublicKey = eClientPk := by
  simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq, createEnvelope_clientPublicKey]
  exact clientPk_encode

private theorem regOut_clientPk_ne_zero : regOut.record.clientPublicKey ≠ 0 :=
  ristretto_ne_zero_of_encode regOut_clientPk_encode (by decide)

private theorem loginBlinded_encode :
    encode (rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood) = eLoginBl := by
  rw [Units.smul_def, rLogin, unitOfNat_coe, h1Good_val]
  exact encode_prod253_smul_gen (by decide +kernel)

private theorem loginEval_encode :
    encode (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
      (rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood)) = eLoginEv := by
  rw [oprfKey_val, Units.smul_def, rLogin, unitOfNat_coe, h1Good_val, smul_smul_gen]
  exact encode_prod253_smul_gen (by decide +kernel)

private theorem clientEphPk_encode : encode (clientEphSk • generator) = eCliEph :=
  encode_unitOfNat_smul_gen (bits := 16) (by decide) (by decide +kernel)

private theorem serverEphPk_encode : encode (serverEphSk • generator) = eSrvEph :=
  encode_unitOfNat_smul_gen (bits := 16) (by decide) (by decide +kernel)

private theorem dh1_encode : encode (serverEphSk • (clientEphSk • generator)) = eDh1 := by
  rw [Units.smul_def, Units.smul_def, serverEphSk, clientEphSk, unitOfNat_coe, unitOfNat_coe]
  exact encode_prod_smul_gen (bits := 32) (by decide) (by decide +kernel)

private theorem dh2_encode : encode (serverSk • (clientEphSk • generator)) = eDh2 := by
  rw [Units.smul_def, Units.smul_def, serverSk, clientEphSk, unitOfNat_coe, unitOfNat_coe]
  exact encode_prod_smul_gen (bits := 32) (by decide) (by decide +kernel)

private theorem dh3_encode :
    encode (serverEphSk • (epR255Sha256Harness.deriveClientSk eRpwd envNonce • generator)) =
      eDh3 := by
  rw [Units.smul_def, Units.smul_def, serverEphSk, unitOfNat_coe, clientSk_val]
  exact encode_prod253_smul_gen (by decide +kernel)

private theorem createEnvelope_authTag_eq :
    (createEnvelope epR255Sha256Harness eRpwd serverPk
      (some serverId) (some clientId) envNonce).envelope.authTag.data = eAuthTag := by
  rw [createEnvelope_authTag, ep_mac_data, authKey_eq]
  simp only [createCleartextCredentials_serverPublicKey, createCleartextCredentials_serverIdentity,
    createCleartextCredentials_clientIdentity, Option.getD_some, serverPk_encode]
  decide +kernel

/-! ### 1. Envelope (RFC 9807 §4 machinery): credentials, `createEnvelope`, `recoverEnvelope` -/

/-- Exact `createCleartextCredentials` (explicit and omitted/default identities), `createEnvelope`,
`expectedEnvelopeTag`, and `recoverEnvelope` round-trip on the synthetic `Ristretto255` +
`HKDF-SHA-256` / `HMAC-SHA-256` harness (`epR255Sha256Harness`, using raw `scalarOfNat` key
derivation rather than RFC 9497 `DeriveDiffieHellmanKeyPair`), verifying exact 32-byte harness keys,
tags, `clientPublicKey`, and `HMAC.hmacSHA256` agreement. -/
theorem rfc9807_envelope_roundtrip_and_credentials :
    let created := createEnvelope epR255Sha256Harness eRpwd serverPk
      (some serverId) (some clientId) envNonce
    let createdDef := createEnvelope epR255Sha256Harness eRpwd serverPk none none envNonce
    let credsExp := createCleartextCredentials encode serverPk created.clientPublicKey
      (some serverId) (some clientId)
    let credsDef := createCleartextCredentials encode serverPk created.clientPublicKey none none
    credsExp.serverIdentity = serverId ∧ credsExp.clientIdentity = clientId ∧
    credsDef.serverIdentity = eServerPk ∧ credsDef.clientIdentity = eClientPk ∧
    created.maskingKey = eMaskKey ∧ created.exportKey = eExpKey ∧
    encode created.clientPublicKey = eClientPk ∧ created.envelope.authTag.data = eAuthTag ∧
    (expectedEnvelopeTag epR255Sha256Harness eRpwd serverPk envNonce
      (some serverId) (some clientId)).data = eAuthTag ∧
    (HMAC.hmacSHA256 (epR255Sha256Harness.deriveAuthKey eRpwd envNonce)
      (envNonce.data ++ eServerPk ++ lenPrefix2 serverId ++ lenPrefix2 clientId)).toList =
      eAuthTag ∧
    createdDef.envelope.authTag.data = eAuthTagDef ∧
    recoverEnvelope epR255Sha256Harness eRpwd serverPk created.envelope
      (some serverId) (some clientId) =
      some ⟨epR255Sha256Harness.deriveClientSk eRpwd envNonce, credsExp, eExpKey⟩ := by
  intro created createdDef credsExp credsDef
  have hmask : created.maskingKey = eMaskKey := by
    dsimp only [created]
    rw [createEnvelope_maskingKey]
    exact maskingKey_eq
  have hexp : created.exportKey = eExpKey := by
    dsimp only [created]
    rw [createEnvelope_exportKey]
    exact exportKey_eq
  have htagDef : createdDef.envelope.authTag.data = eAuthTagDef := by
    dsimp only [createdDef]
    rw [createEnvelope_authTag, ep_mac_data, authKey_eq]
    simp only [createCleartextCredentials_serverPublicKey,
      createCleartextCredentials_serverIdentity, createCleartextCredentials_clientIdentity,
      Option.getD_none, show epR255Sha256Harness.encodePk = encode from rfl,
      show epR255Sha256Harness.generator = generator from rfl, serverPk_encode, clientPk_encode]
    decide +kernel
  have hhmac : (HMAC.hmacSHA256 (epR255Sha256Harness.deriveAuthKey eRpwd envNonce)
      (envNonce.data ++ eServerPk ++ lenPrefix2 serverId ++ lenPrefix2 clientId)).toList =
      eAuthTag := by
    rw [← HMAC.hmacSHA256Bytes_eq_toList, authKey_eq]
    decide +kernel
  have hrec : recoverEnvelope epR255Sha256Harness eRpwd serverPk created.envelope
      (some serverId) (some clientId) =
      some ⟨epR255Sha256Harness.deriveClientSk eRpwd envNonce, credsExp, eExpKey⟩ := by
    rw [recoverEnvelope_createEnvelope]
    exact congrArg some (EnvelopeRecovery.ext rfl rfl hexp)
  exact ⟨rfl, rfl, serverPk_encode, clientPk_encode, hmask, hexp, clientPk_encode,
    createEnvelope_authTag_eq, createEnvelope_authTag_eq, hhmac, htagDef, hrec⟩

/-- Concrete `recoverEnvelope` tamper rejections (`= none`) on `epR255Sha256Harness` (`HMAC-SHA-256`
+ `HKDF-SHA-256`) for 1-bit flipped `envelopeNonce`, 1-bit flipped `authTag`, distinct `serverPk`,
1-bit flipped `randomizedPwd`, and swapped `serverIdentity` / `clientIdentity`. -/
theorem rfc9807_envelope_tamper_rejections :
    let env := (createEnvelope epR255Sha256Harness eRpwd serverPk
      (some serverId) (some clientId) envNonce).envelope
    recoverEnvelope epR255Sha256Harness eRpwd serverPk
      { env with envelopeNonce := flipBit0Bytes 0 envNonce }
      (some serverId) (some clientId) = none ∧
    recoverEnvelope epR255Sha256Harness eRpwd serverPk
      { env with authTag := flipBit0Bytes 0 env.authTag }
      (some serverId) (some clientId) = none ∧
    recoverEnvelope epR255Sha256Harness eRpwd (serverPk + generator) env
      (some serverId) (some clientId) = none ∧
    recoverEnvelope epR255Sha256Harness (flipBit0List 0 eRpwd) serverPk env
      (some serverId) (some clientId) = none ∧
    recoverEnvelope epR255Sha256Harness eRpwd serverPk env
      (some clientId) (some serverId) = none := by
  intro env
  have htag : env.authTag.data = eAuthTag := createEnvelope_authTag_eq
  have hn : env.envelopeNonce = envNonce := by
    dsimp only [env]
    exact createEnvelope_envelopeNonce ..
  refine ⟨recoverEnvelope_none_of_tag_data_ne ?_, recoverEnvelope_none_of_tag_data_ne ?_,
    recoverEnvelope_none_of_tag_data_ne ?_, recoverEnvelope_none_of_tag_data_ne ?_,
    recoverEnvelope_none_of_tag_data_ne ?_⟩
  · simp only [Option.getD_some, flipBit0Bytes_data, htag, serverPk_encode]
    decide +kernel
  · simp only [Option.getD_some, flipBit0Bytes_data, htag, hn, authKey_eq, serverPk_encode]
    decide +kernel
  · simp only [Option.getD_some, htag, hn, authKey_eq, altServerPk_encode]
    decide +kernel
  · simp only [Option.getD_some, htag, hn, serverPk_encode]
    decide +kernel
  · simp only [Option.getD_some, htag, hn, authKey_eq, serverPk_encode]
    decide +kernel

/-! ### 2. Registration (RFC 9807 §5 machinery) and boundary aborts -/

private theorem regOut_maskingKey_eq : regOut.record.maskingKey = eMaskKey := by
  simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq, createEnvelope_maskingKey,
    op_envelope_eq, maskingKey_eq]

private theorem regOut_exportKey_eq : regOut.exportKey = eExpKey := by
  simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq, createEnvelope_exportKey,
    op_envelope_eq, exportKey_eq]

private theorem regOut_authTag_eq : regOut.record.envelope.authTag.data = eAuthTag := by
  simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq]
  exact createEnvelope_authTag_eq

private theorem regOut_envNonce_eq : regOut.record.envelope.envelopeNonce = envNonce := by
  simp only [regOut, idealRegistrationOutput, createEnvelope_envelopeNonce]

/-- Registration flow (`createRegistrationRequest` → `createRegistrationResponse` →
`finalizeRegistrationRequest`) on the synthetic `Ristretto255` + `SHA-256` harness
(`opR255Sha256ScalarMapParams`), agreeing with `idealRegistrationOutput` and matching exact
Python-verified 32-byte harness outputs (`exportKey`, `maskingKey`, `clientPublicKey`, `authTag`),
plus zero-element abort checks and the harness's synthetic empty-`credId` zero-key abort trigger. -/
theorem rfc9807_registration_flow_and_aborts :
    (do
      let req ← createRegistrationRequest opR255Sha256ScalarMapParams pwGood rReg
      let resp ← createRegistrationResponse opR255Sha256ScalarMapParams req serverPk credId oprfSeed
      finalizeRegistrationRequest opR255Sha256ScalarMapParams pwGood rReg resp
        (some serverId) (some clientId) envNonce) = some regOut ∧
    regOut.exportKey = eExpKey ∧ regOut.record.maskingKey = eMaskKey ∧
    encode regOut.record.clientPublicKey = eClientPk ∧
    regOut.record.envelope.authTag.data = eAuthTag ∧
    createRegistrationResponse opR255Sha256ScalarMapParams ⟨generator⟩ 0 credId oprfSeed = none ∧
    createRegistrationResponse opR255Sha256ScalarMapParams ⟨generator⟩ serverPk [] oprfSeed = none ∧
    finalizeRegistrationRequest opR255Sha256ScalarMapParams pwGood rReg ⟨0, serverPk⟩
      (some serverId) (some clientId) envNonce = none :=
  ⟨finalizeRegistration_eq_some opR255Sha256ScalarMapParams pwGood rReg serverPk credId oprfSeed
    (some serverId) (some clientId) envNonce h1Good_ne_zero oprfKey_ne_zero serverPk_ne_zero,
    regOut_exportKey_eq, regOut_maskingKey_eq, regOut_clientPk_encode, regOut_authTag_eq,
    (createRegistrationResponse_eq_none_iff ..).mpr (Or.inr (Or.inl rfl)),
    (createRegistrationResponse_eq_none_iff ..).mpr (Or.inl rfl),
    (finalizeRegistrationRequest_eq_none_iff ..).mpr (Or.inr rfl)⟩

/-! ### 3. OPAQUE-3DH login (RFC 9807 §6 machinery) and key agreement -/

private theorem login_maskedResponse_eq :
    (opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
      opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope).data = eMasked := by
  have hen : (opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope).data =
      encode serverPk ++ regOut.record.envelope.envelopeNonce.data ++
      regOut.record.envelope.authTag.data := rfl
  rw [bytes_add_data, regOut_maskingKey_eq, padGood_eq, hen, serverPk_encode, regOut_envNonce_eq,
    regOut_authTag_eq]
  decide +kernel

private def ePreamble : List Byte := asciiBytes "OPAQUEv1-" ++
  lenPrefix2 opR255Sha256ScalarMapParams.context ++ lenPrefix2 clientId ++ eLoginBl ++
  clientNonce.data ++ eCliEph ++ lenPrefix2 serverId ++ eLoginEv ++ maskingNonce.data ++
  eMasked ++ serverNonce.data ++ eSrvEph

private theorem login_transcript_preamble (t : OpTranscript)
    (hctx : t.context = opR255Sha256ScalarMapParams.context)
    (hcid : t.clientIdentity = clientId)
    (hbl : encode t.ke1.credentialRequest.blindedMessage = eLoginBl)
    (hcn : t.ke1.authRequest.clientNonce = clientNonce)
    (hce : encode t.ke1.authRequest.clientPublicKeyshare = eCliEph)
    (hsid : t.serverIdentity = serverId)
    (hev : encode t.credentialResponse.evaluatedMessage = eLoginEv)
    (hmn : t.credentialResponse.maskingNonce = maskingNonce)
    (hmr : t.credentialResponse.maskedResponse.data = eMasked)
    (hsn : t.serverNonce = serverNonce)
    (hse : encode t.serverPublicKeyshare = eSrvEph) : serializePreamble t = ePreamble := by
  simp only [serializePreamble, ePreamble, hctx, hcid, hbl, hcn, hce, hsid, hev, hmn, hmr, hsn, hse]

private theorem login_deriveKeys_eq {dh1 dh2 dh3 : RistrettoPoint} {t : OpTranscript}
    (h1 : encode dh1 = eDh1) (h2 : encode dh2 = eDh2) (h3 : encode dh3 = eDh3)
    (hp : serializePreamble t = ePreamble) :
    opR255Sha256ScalarMapParams.deriveKeys dh1 dh2 dh3 t = ⟨eKm2, eKm3, eSessKey⟩ := by
  have hBytes : deriveKeysBytes eDh1 eDh2 eDh3 ePreamble = ⟨eKm2, eKm3, eSessKey⟩ := by
    obtain ⟨hk2, hk3, hsk⟩ : let d := deriveKeysBytes eDh1 eDh2 eDh3 ePreamble
        d.km2 = eKm2 ∧ d.km3 = eKm3 ∧ d.sessionKey = eSessKey := by decide +kernel
    exact DerivedAKEKeys.ext hk2 hk3 hsk
  rw [op_deriveKeys_eq, h1, h2, h3, hp]
  exact hBytes

private theorem ke2_guard_not {cid : List Byte}
    (hkey : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid ≠ 0) :
    ¬ (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid = 0 ∨ generator = 0 ∨
      clientEphSk • generator = 0 ∨ regOut.record.clientPublicKey = 0) :=
  not_or.mpr ⟨hkey, not_or.mpr ⟨generator_ne_zero,
    not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr generator_ne_zero, regOut_clientPk_ne_zero⟩⟩⟩

private theorem ke1_ke2_exists {pw cid : List Byte}
    (hpw : opR255Sha256ScalarMapParams.oprfH1 pw ≠ 0)
    (hkey : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid ≠ 0) :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res),
      generateKE1 opR255Sha256ScalarMapParams pw rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record cid oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      ke1Res.state = ⟨pw, rLogin, clientEphSk,
        ⟨⟨rLogin • opR255Sha256ScalarMapParams.oprfH1 pw⟩,
          ⟨clientNonce, clientEphSk • generator⟩⟩⟩ ∧
      ke2Res.ke2.credentialResponse =
        ⟨opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid •
            (rLogin • opR255Sha256ScalarMapParams.oprfH1 pw), maskingNonce,
          opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
            opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope⟩ ∧
      ke2Res.ke2.authResponse.serverNonce = serverNonce ∧
      ke2Res.ke2.authResponse.serverPublicKeyshare = serverEphSk • generator := by
  have hbne : rLogin • opR255Sha256ScalarMapParams.oprfH1 pw ≠ 0 :=
    (smul_ne_zero_iff_ne rLogin).mpr hpw
  obtain ⟨ke1Res, hke1⟩ := Option.isSome_iff_exists.mp
    (show (generateKE1 opR255Sha256ScalarMapParams pw rLogin clientNonce clientEphSk).isSome by
      rw [Option.isSome_iff_ne_none, ne_eq, generateKE1_eq_none_iff]
      exact hpw)
  have hke1Def := hke1
  simp only [generateKE1, RFC9497.blind, ite_eq_right hpw, Option.map_some,
    Option.some.injEq] at hke1Def
  obtain ⟨ke2Res, hke2⟩ := Option.isSome_iff_exists.mp
    (show (generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
      regOut.record cid oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
      serverEphSk).isSome by
      rw [Option.isSome_iff_ne_none, ne_eq, generateKE2_eq_none_iff, ← hke1Def]
      exact not_or.mpr ⟨hkey, not_or.mpr ⟨generator_ne_zero,
        not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr generator_ne_zero,
          not_or.mpr ⟨regOut_clientPk_ne_zero, hbne⟩⟩⟩⟩)
  have hgen : opR255Sha256ScalarMapParams.envelope.generator = generator := rfl
  have hke2Def := hke2
  rw [← hke1Def] at hke2Def
  simp only [generateKE2, hgen, ite_eq_right (ke2_guard_not hkey), RFC9497.blindEvaluate,
    ite_eq_right hbne, Option.map_some, Option.some.injEq] at hke2Def
  refine ⟨ke1Res, ke2Res, hke1, hke2, ?_, ?_, ?_, ?_⟩
  · rw [← hke1Def]
    rfl
  · rw [← hke2Def]
    rfl
  · rw [← hke2Def]
  · rw [← hke2Def]

private theorem oprf_finalize_login {pw cid : List Byte}
    (hpw : opR255Sha256ScalarMapParams.oprfH1 pw ≠ 0)
    (hkey : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid ≠ 0) :
    RFC9497.finalize opR255Sha256ScalarMapParams.oprfH2 pw rLogin
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid •
        (rLogin • opR255Sha256ScalarMapParams.oprfH1 pw)) =
      some (opR255Sha256ScalarMapParams.oprfH2 pw
        (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid •
          opR255Sha256ScalarMapParams.oprfH1 pw)) := by
  have hev := smul_ne_zero hkey ((smul_ne_zero_iff_ne rLogin).mpr hpw)
  rw [RFC9497.finalize, ite_eq_right hev, Units.smul_def rLogin,
    smul_comm (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed cid),
    ← Units.smul_def rLogin, inv_smul_smul]

/-- End-to-end 3-message OPAQUE-3DH login (`generateKE1` → `generateKE2` → `generateKE3` →
`serverFinish`) on the synthetic `Ristretto255` + `SHA-256` harness (`opR255Sha256ScalarMapParams`,
with RFC 9807 Section 6.4.2.1 `"OPAQUEv1-"` preamble prefix; synthetic harness outputs, not RFC
9807 Appendix C wire vectors), verifying exact harness outputs (`maskedResponse`, `serverMac`,
`clientMac`) and bit-for-bit equality of client and server 32-byte `sessionKey` and `exportKey`. -/
theorem rfc9807_opaque3dh_full_login :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res) (clientOut : OpClientOut),
      generateKE1 opR255Sha256ScalarMapParams pwGood rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credId oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some eSessKey ∧
      ke2Res.ke2.credentialResponse.maskedResponse.data = eMasked ∧
      ke2Res.ke2.authResponse.serverMac.data = eSMac ∧
      clientOut.ke3.clientMac.data = eCMac ∧
      clientOut.sessionKey = eSessKey ∧ ke2Res.state.sessionKey = eSessKey ∧
      clientOut.exportKey = eExpKey ∧ clientOut.exportKey = regOut.exportKey := by
  obtain ⟨regOut', ke1Res, ke2Res, clientOut, hreg, hke1, hke2, hke3, hfin, hexpEq⟩ :=
    opaque_honest_key_agreement opR255Sha256ScalarMapParams serverSetup pwGood credId
      (some serverId) (some clientId) rReg rLogin clientEphSk serverEphSk envNonce maskingNonce
      clientNonce serverNonce generator_ne_zero h1Good_ne_zero oprfKey_ne_zero
  obtain rfl : regOut' = regOut := Option.some.inj (hreg.symm.trans (finalizeRegistration_eq_some
    opR255Sha256ScalarMapParams pwGood rReg serverPk credId oprfSeed (some serverId) (some clientId)
    envNonce h1Good_ne_zero oprfKey_ne_zero serverPk_ne_zero))
  have hke1Def := hke1
  simp only [generateKE1, RFC9497.blind, ite_eq_right h1Good_ne_zero, Option.map_some,
    Option.some.injEq] at hke1Def
  have hbne : rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood ≠ 0 :=
    (smul_ne_zero_iff_ne rLogin).mpr h1Good_ne_zero
  have hgen : opR255Sha256ScalarMapParams.envelope.generator = generator := rfl
  have hspk : serverSk • generator = serverPk := rfl
  have hke2Def := hke2
  dsimp only [serverSetup] at hke2Def
  rw [← hke1Def] at hke2Def
  simp only [generateKE2, hgen, hspk, ite_eq_right (ke2_guard_not oprfKey_ne_zero),
    RFC9497.blindEvaluate, ite_eq_right hbne, Option.map_some, Option.some.injEq,
    createCleartextCredentials, Option.getD_some] at hke2Def
  have hdh3 : encode (serverEphSk • regOut.record.clientPublicKey) = eDh3 := by
    simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq, createEnvelope_clientPublicKey]
    exact dh3_encode
  let tGood : OpTranscript := ⟨opR255Sha256ScalarMapParams.context, clientId,
    ⟨⟨rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood⟩, ⟨clientNonce, clientEphSk • generator⟩⟩,
    serverId, ⟨opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
      (rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood), maskingNonce,
      opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
        opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope⟩,
    serverNonce, serverEphSk • generator⟩
  have hpre : serializePreamble tGood = ePreamble :=
    login_transcript_preamble tGood rfl rfl loginBlinded_encode rfl clientEphPk_encode rfl
      loginEval_encode rfl login_maskedResponse_eq rfl serverEphPk_encode
  have hkeys := login_deriveKeys_eq dh1_encode dh2_encode hdh3 hpre
  have hsmacBase : (opR255Sha256ScalarMapParams.serverMacFn eKm2 tGood).data = eSMac := by
    rw [op_serverMac_data, hpre]
    decide +kernel
  have hsk : ke2Res.state.sessionKey = eSessKey := by
    rw [← hke2Def, hkeys]
  have hcmacExp : ke2Res.state.expectedClientMac.data = eCMac := by
    rw [← hke2Def, show ∀ k t s, (opR255Sha256ScalarMapParams.clientMacFn k t s).data =
      HMAC.hmacSHA256Bytes k (SHA2.sha256Bytes (serializePreamble t ++ s.data)) from
        fun _ _ _ => rfl, hkeys, hsmacBase, hpre]
    decide +kernel
  have hfinParts :=
    (serverFinish_eq_some_iff ke2Res.state clientOut.ke3 clientOut.sessionKey).mp hfin
  have hclientSk : clientOut.sessionKey = eSessKey := hfinParts.2.trans hsk
  refine ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3, by rwa [hclientSk] at hfin, ?_, ?_,
    (congrArg Bytes.data hfinParts.1).trans hcmacExp, hclientSk, hsk,
    hexpEq.trans regOut_exportKey_eq, hexpEq⟩
  · rw [← hke2Def]
    exact login_maskedResponse_eq
  · rw [← hke2Def, hkeys]
    exact hsmacBase

/-! ### 4. Adversarial login rejections and `offlineVerifyRecord` checks -/

private theorem h1Wrong_val : opR255Sha256ScalarMapParams.oprfH1 pwWrong =
    ((0x184e84f463bdbbd581f167c91790cd76bd055f61343d44244722b38a4e10e30 : ℕ) : ZMod ell25519) •
      generator := oprfH1_eq (by decide +kernel)

private theorem h1Wrong_ne_zero : opR255Sha256ScalarMapParams.oprfH1 pwWrong ≠ 0 :=
  h1Wrong_val ▸ smul_ne_zero (natCast_ne_zero_of_mod_ne_zero (by decide)) generator_ne_zero

private theorem wrongUnb_encode :
    encode (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
      opR255Sha256ScalarMapParams.oprfH1 pwWrong) = eWUnb := by
  rw [oprfKey_val, h1Wrong_val]
  exact encode_prod253_smul_gen (by decide +kernel)

private theorem wrongOprfOut_eq :
    opR255Sha256ScalarMapParams.oprfH2 pwWrong
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
        opR255Sha256ScalarMapParams.oprfH1 pwWrong) = eWOprf := by
  rw [op_h2_eq, wrongUnb_encode]
  decide +kernel

private theorem wrongRpwd_eq :
    opR255Sha256ScalarMapParams.deriveRandomizedPwd eWOprf = eWRpwd := by decide +kernel

/-- Wrong-password login (`pwWrong = "WrongPassword-2"`) on `opR255Sha256ScalarMapParams` unmasks
`KE2` to a valid nonzero `RistrettoPoint`, enters `recoverEnvelope`, and aborts
(`generateKE3 = none`) via `HMAC-SHA-256` envelope authentication tag failure. -/
theorem rfc9807_wrong_password_aborts_via_envelope_tag :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res),
      generateKE1 opR255Sha256ScalarMapParams pwWrong rLogin clientNonce clientEphSk =
        some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credId oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        ke2Res.ke2 = none := by
  obtain ⟨ke1Res, ke2Res, hke1, hke2, _, _, _, _⟩ :=
    ke1_ke2_exists h1Wrong_ne_zero oprfKey_ne_zero
  refine ⟨ke1Res, ke2Res, hke1, hke2, ?_⟩
  have hunmasked : (-opR255Sha256ScalarMapParams.deriveMaskingPad
      (opR255Sha256ScalarMapParams.envelope.deriveMaskingKey
        (opR255Sha256ScalarMapParams.deriveRandomizedPwd eWOprf))
      maskingNonce +
      (opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
        opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope)).data =
      eWUnmask :=
    unmask_data_eq (by rw [wrongRpwd_eq, op_pad_data]) login_maskedResponse_eq
      (by decide +kernel : xorBytes _ eMasked = eWUnmask)
  obtain ⟨pk', hpk'⟩ := Option.isSome_iff_exists.mp (show (decode (eWUnmask.take 32)).isSome by
    rw [Option.isSome_iff_ne_none, ne_eq, decode_eq_none_iff_isElemField_false (by decide),
      show isElemField (bytesToNatLE (eWUnmask.take 32)) = true by decide +kernel]
    decide)
  have hdec := decodeMasked_eq_some_of_data ((eWUnmask.drop 32).take 32) (eWUnmask.drop 64)
    hunmasked hpk' rfl rfl (by decide) (by decide)
  have hrecNone : recoverEnvelope epR255Sha256Harness eWRpwd pk'
      ⟨⟨(eWUnmask.drop 32).take 32, by decide⟩, ⟨eWUnmask.drop 64, by decide⟩⟩
      (some serverId) (some clientId) = none := by
    refine recoverEnvelope_none_of_tag_data_ne ?_
    simp only [Option.getD_some, encode_of_decode_eq_some hpk']
    decide +kernel
  have hNoColl : WrongPasswordNoCollision opR255Sha256ScalarMapParams serverSetup pwGood pwWrong
      credId (some serverId) (some clientId) envNonce maskingNonce clientNonce serverNonce rLogin
      clientEphSk serverEphSk := by
    intro spk' env' rec hdec' _ hrec'
    dsimp only [serverSetup] at hdec' hrec'
    rw [wrongOprfOut_eq, show opR255Sha256ScalarMapParams.deriveRandomizedPwd eWOprf = eWRpwd
      from wrongRpwd_eq] at hdec' hrec'
    have hpair : (spk', env') = (pk', ⟨⟨(eWUnmask.drop 32).take 32, by decide⟩,
        ⟨eWUnmask.drop 64, by decide⟩⟩) := by
      have hdec'' : opR255Sha256ScalarMapParams.decodeMasked
          (-opR255Sha256ScalarMapParams.deriveMaskingPad
              (opR255Sha256ScalarMapParams.envelope.deriveMaskingKey eWRpwd) maskingNonce +
            (opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
              opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope)) =
          some (spk', env') := hdec'
      exact Option.some.inj (hdec''.symm.trans (by simpa only [wrongRpwd_eq] using hdec))
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact absurd (hrec'.symm.trans hrecNone) (by simp)
  exact generateKE3_wrong_password_aborts_of_noCollision opR255Sha256ScalarMapParams serverSetup
    pwGood pwWrong credId (some serverId) (some clientId) envNonce maskingNonce clientNonce
    serverNonce rLogin clientEphSk serverEphSk hNoColl ke1Res ke2Res hke1 hke2

private theorem good_login_tamper_setup :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res) (clientOut : OpClientOut),
      generateKE1 opR255Sha256ScalarMapParams pwGood rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credId oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some eSessKey ∧
      ke2Res.ke2.credentialResponse.maskedResponse.data = eMasked ∧
      ke2Res.ke2.authResponse.serverMac.data = eSMac ∧
      clientOut.ke3.clientMac.data = eCMac ∧
      ke1Res.state = ⟨pwGood, rLogin, clientEphSk,
        ⟨⟨rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood⟩,
          ⟨clientNonce, clientEphSk • generator⟩⟩⟩ ∧
      ke2Res.ke2.credentialResponse =
        ⟨opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId •
            (rLogin • opR255Sha256ScalarMapParams.oprfH1 pwGood), maskingNonce,
          opR255Sha256ScalarMapParams.deriveMaskingPad regOut.record.maskingKey maskingNonce +
            opR255Sha256ScalarMapParams.encodeMasked serverPk regOut.record.envelope⟩ ∧
      ke2Res.ke2.authResponse.serverNonce = serverNonce ∧
      ke2Res.ke2.authResponse.serverPublicKeyshare = serverEphSk • generator ∧
      RFC9497.finalize opR255Sha256ScalarMapParams.oprfH2 ke1Res.state.password ke1Res.state.blind
        ke2Res.ke2.credentialResponse.evaluatedMessage = some eOprfOut := by
  obtain ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3, hfin, hmasked, hsmac, hcmac, _, _, _, _⟩ :=
    rfc9807_opaque3dh_full_login
  obtain ⟨ke1Res', ke2Res', hke1', hke2', hst', hcr', hsn', hse'⟩ :=
    ke1_ke2_exists h1Good_ne_zero oprfKey_ne_zero
  obtain rfl : ke1Res = ke1Res' := Option.some.inj (hke1.symm.trans hke1')
  obtain rfl : ke2Res = ke2Res' := Option.some.inj (hke2.symm.trans hke2')
  have hoprfGood : RFC9497.finalize opR255Sha256ScalarMapParams.oprfH2 ke1Res.state.password
      ke1Res.state.blind ke2Res.ke2.credentialResponse.evaluatedMessage = some eOprfOut := by
    rw [hst', hcr', oprf_finalize_login h1Good_ne_zero oprfKey_ne_zero, oprfOut_eq]
  exact ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3, hfin, hmasked, hsmac, hcmac, hst', hcr',
    hsn', hse', hoprfGood⟩

/-- Tampered `KE2` `serverMac` in `generateKE3` and tampered `KE3` `clientMac` in `serverFinish`
both abort cleanly (`= none`) on the synthetic `Ristretto255` + `SHA-256` OPAQUE harness. -/
theorem rfc9807_tampered_mac_rejections :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res) (clientOut : OpClientOut),
      generateKE1 opR255Sha256ScalarMapParams pwGood rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credId oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        ke2Res.ke2 = some clientOut ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        { ke2Res.ke2 with
          authResponse := { ke2Res.ke2.authResponse with
            serverMac := flipBit0Bytes 0 ke2Res.ke2.authResponse.serverMac } } = none ∧
      serverFinish ke2Res.state ⟨flipBit0Bytes 0 clientOut.ke3.clientMac⟩ = none := by
  obtain ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3, hfin, _, hsmac, hcmac,
    hst', hcr', hsn', hse', hoprfGood⟩ := good_login_tamper_setup
  refine ⟨ke1Res, ke2Res, clientOut, hke1, hke2, hke3, ?_, ?_⟩
  · have hdecGood : opR255Sha256ScalarMapParams.decodeMasked
        (-opR255Sha256ScalarMapParams.deriveMaskingPad
          (opR255Sha256ScalarMapParams.envelope.deriveMaskingKey
            (opR255Sha256ScalarMapParams.deriveRandomizedPwd eOprfOut))
          ke2Res.ke2.credentialResponse.maskingNonce +
          ke2Res.ke2.credentialResponse.maskedResponse) =
        some (serverPk, regOut.record.envelope) := by
      rw [show opR255Sha256ScalarMapParams.envelope.deriveMaskingKey
          (opR255Sha256ScalarMapParams.deriveRandomizedPwd eOprfOut) = regOut.record.maskingKey by
          simp only [regOut, idealRegistrationOutput, oprfOut_eq, createEnvelope_maskingKey],
        hcr', neg_add_cancel_left, opR255Sha256ScalarMapParams.decodeMasked_encodeMasked]
    have hrecGood : recoverEnvelope opR255Sha256ScalarMapParams.envelope
        (opR255Sha256ScalarMapParams.deriveRandomizedPwd eOprfOut) serverPk regOut.record.envelope
        (some serverId) (some clientId) =
        some ⟨epR255Sha256Harness.deriveClientSk eRpwd envNonce,
          createCleartextCredentials encode serverPk
            (epR255Sha256Harness.deriveClientSk eRpwd envNonce • generator)
            (some serverId) (some clientId),
          epR255Sha256Harness.deriveExportKey eRpwd envNonce⟩ := by
      simp only [regOut, idealRegistrationOutput, oprfOut_eq, rpwd_eq,
        recoverEnvelope_createEnvelope]
      rfl
    refine generateKE3_wrong_serverMac opR255Sha256ScalarMapParams ke1Res.state (some clientId)
      (some serverId) _ eOprfOut serverPk regOut.record.envelope _ hoprfGood hdecGood hrecGood ?_
    intro t keys hEq
    have hpre : serializePreamble t = ePreamble := by
      simp only [serializePreamble, ePreamble, t, hst', hcr', hsn', hse',
        createCleartextCredentials_clientIdentity, createCleartextCredentials_serverIdentity,
        Option.getD_some, loginBlinded_encode, clientEphPk_encode, loginEval_encode,
        login_maskedResponse_eq, serverEphPk_encode]
    have hkeys : keys = ⟨eKm2, eKm3, eSessKey⟩ := login_deriveKeys_eq
      (by simpa only [hst', hse', smul_comm clientEphSk serverEphSk] using dh1_encode)
      (by simpa only [hst', show serverPk = serverSk • generator from rfl,
        smul_comm clientEphSk serverSk] using dh2_encode)
      (by simpa only [hse', smul_comm _ serverEphSk] using dh3_encode) hpre
    have hd := congrArg Bytes.data hEq
    change (flipBit0Bytes 0 ke2Res.ke2.authResponse.serverMac).data = _ at hd
    rw [flipBit0Bytes_data, hsmac, op_serverMac_data, hkeys, hpre] at hd
    exact absurd hd (by decide +kernel)
  · rw [serverFinish_eq_none_iff]
    have hfinParts := (serverFinish_eq_some_iff ke2Res.state clientOut.ke3 eSessKey).mp hfin
    intro h
    have hd := congrArg Bytes.data (h.trans hfinParts.1.symm)
    change (flipBit0Bytes 0 clientOut.ke3.clientMac).data = clientOut.ke3.clientMac.data at hd
    rw [flipBit0Bytes_data, hcmac] at hd
    exact absurd hd (by decide +kernel)

/-- Tampered `KE2` `maskedResponse` at byte 0 (failing `Ristretto255.decode`) and at byte 40
(decoding cleanly but failing `recoverEnvelope` HMAC verification) both abort cleanly (`= none`)
on the synthetic `Ristretto255` + `SHA-256` OPAQUE harness. -/
theorem rfc9807_tampered_maskedResponse_rejections :
    ∃ (ke1Res : OpKE1Res) (ke2Res : OpKE2Res),
      generateKE1 opR255Sha256ScalarMapParams pwGood rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credId oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2Res ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        { ke2Res.ke2 with
          credentialResponse := { ke2Res.ke2.credentialResponse with
            maskedResponse := flipBit0Bytes 0 ke2Res.ke2.credentialResponse.maskedResponse } } =
        none ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        { ke2Res.ke2 with
          credentialResponse := { ke2Res.ke2.credentialResponse with
            maskedResponse := flipBit0Bytes 40 ke2Res.ke2.credentialResponse.maskedResponse } } =
        none := by
  obtain ⟨ke1Res, ke2Res, _, hke1, hke2, _, _, hmasked, _, _, _, hcr', _, hse', hoprfGood⟩ :=
    good_login_tamper_setup
  have hServerEphNe : ke2Res.ke2.authResponse.serverPublicKeyshare ≠ 0 :=
    hse' ▸ (smul_ne_zero_iff_ne serverEphSk).mpr generator_ne_zero
  have hpadGood' : (opR255Sha256ScalarMapParams.deriveMaskingPad
      (opR255Sha256ScalarMapParams.envelope.deriveMaskingKey
        (opR255Sha256ScalarMapParams.deriveRandomizedPwd eOprfOut))
      ke2Res.ke2.credentialResponse.maskingNonce).data = ePadGood := by
    rw [rpwd_eq, op_envelope_eq, maskingKey_eq, hcr', padGood_eq]
  refine ⟨ke1Res, ke2Res, hke1, hke2, ?_, ?_⟩
  · simp only [generateKE3, ite_eq_right hServerEphNe, hoprfGood, Option.bind_eq_bind,
      Option.bind_some]
    rw [decodeMasked_eq_none_of_odd
      (unmask_data_eq hpadGood' (by rw [flipBit0Bytes_data, hmasked])
        (by decide +kernel : xorBytes ePadGood (flipBit0List 0 eMasked) =
          flipBit0List 0 eServerPk ++ envNonce.data ++ eAuthTag))
      (by decide +kernel)]
    rfl
  · have hdec40 := decodeMasked_eq_some_of_data (flipBit0List 8 envNonce.data) eAuthTag
      (unmask_data_eq hpadGood' (by rw [flipBit0Bytes_data, hmasked])
        (by decide +kernel : xorBytes ePadGood (flipBit0List 40 eMasked) =
          eServerPk ++ flipBit0List 8 envNonce.data ++ eAuthTag))
      (by
        rw [show (eServerPk ++ flipBit0List 8 envNonce.data ++ eAuthTag).take 32 = encode serverPk
          by
            rw [serverPk_encode]
            decide +kernel,
          decode_encode])
      (by decide +kernel) (by decide +kernel)
      (by simp only [flipBit0List, List.length_mapIdx, envNonce.length_eq]) (by decide)
    refine generateKE3_of_recoverEnvelope_none opR255Sha256ScalarMapParams ke1Res.state
      (some clientId) (some serverId) _ eOprfOut serverPk _ hoprfGood hdec40 ?_
    rw [op_envelope_eq, rpwd_eq]
    refine recoverEnvelope_none_of_tag_data_ne ?_
    simp only [Option.getD_some, serverPk_encode]
    decide +kernel

/-- Mismatched `credential_identifier` (`"user-bob-1@example.org"`) aborts in `generateKE3` on
`opR255Sha256ScalarMapParams`, and `offlineVerifyRecord` returns `true` for registered `pwGood`
and `false` for `pwWrong`. -/
theorem rfc9807_wrong_credId_and_offline_verify :
    (∃ (ke1Res : OpKE1Res) (ke2WrongCred : OpKE2Res),
      generateKE1 opR255Sha256ScalarMapParams pwGood rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 opR255Sha256ScalarMapParams (some serverId) serverSetup.serverPrivateKey
        regOut.record credIdWrong oprfSeed ke1Res.ke1 (some clientId) maskingNonce serverNonce
        serverEphSk = some ke2WrongCred ∧
      generateKE3 opR255Sha256ScalarMapParams ke1Res.state (some clientId) (some serverId)
        ke2WrongCred.ke2 = none) ∧
    offlineVerifyRecord opR255Sha256ScalarMapParams
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId) serverPk regOut.record
      (some serverId) (some clientId) pwGood = true ∧
    offlineVerifyRecord opR255Sha256ScalarMapParams
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId) serverPk regOut.record
      (some serverId) (some clientId) pwWrong = false := by
  have hokeyW : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credIdWrong =
      ((0xd1a2cf217eef0d84f075907848dc67cf5701523b75cac483b50bbd3c725a936 : ℕ) :
        ZMod ell25519) := deriveOprfKey_eq (by decide) (by decide +kernel)
  have hokeyWNe : opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credIdWrong ≠ 0 :=
    hokeyW ▸ natCast_ne_zero_of_mod_ne_zero (by decide)
  obtain ⟨ke1W, ke2W, hke1W, hke2W, hstW, hcrW, _, hseW⟩ :=
    ke1_ke2_exists h1Good_ne_zero hokeyWNe
  refine ⟨⟨ke1W, ke2W, hke1W, hke2W, ?_⟩, ?_, ?_⟩
  · have hwcUnbEnc : encode (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credIdWrong •
        opR255Sha256ScalarMapParams.oprfH1 pwGood) = eWCUnb := by
      rw [hokeyW, h1Good_val]
      exact encode_prod253_smul_gen (by decide +kernel)
    have hoprfWC : RFC9497.finalize opR255Sha256ScalarMapParams.oprfH2 ke1W.state.password
        ke1W.state.blind ke2W.ke2.credentialResponse.evaluatedMessage =
        some (opR255Sha256ScalarMapParams.oprfH2 pwGood
          (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credIdWrong •
            opR255Sha256ScalarMapParams.oprfH1 pwGood)) := by
      rw [hstW, hcrW, oprf_finalize_login h1Good_ne_zero hokeyWNe]
    have hwcRpwd : opR255Sha256ScalarMapParams.deriveRandomizedPwd
        (opR255Sha256ScalarMapParams.oprfH2 pwGood
          (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credIdWrong •
            opR255Sha256ScalarMapParams.oprfH1 pwGood)) = eWCRpwd := by
      rw [OPAQUEParams.deriveRandomizedPwd, op_h2_eq, hwcUnbEnc]
      decide +kernel
    have hEphWNe : ke2W.ke2.authResponse.serverPublicKeyshare ≠ 0 :=
      hseW ▸ (smul_ne_zero_iff_ne serverEphSk).mpr generator_ne_zero
    simp only [generateKE3, ite_eq_right hEphWNe, hoprfWC, Option.bind_eq_bind, Option.bind_some,
      hwcRpwd]
    have hmW : (-opR255Sha256ScalarMapParams.deriveMaskingPad
        (opR255Sha256ScalarMapParams.envelope.deriveMaskingKey eWCRpwd)
        ke2W.ke2.credentialResponse.maskingNonce +
        ke2W.ke2.credentialResponse.maskedResponse).data = eWCUnmask :=
      unmask_data_eq (by rw [op_pad_data, hcrW])
        (by
          rw [hcrW]
          exact login_maskedResponse_eq)
        (by decide +kernel : xorBytes _ eMasked = eWCUnmask)
    rw [decodeMasked_eq_none_of_odd hmW (by decide +kernel)]
    rfl
  · rw [regOut]
    exact offlineVerifyRecord_honest_eq_true opR255Sha256ScalarMapParams
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId) pwGood serverPk
      (some serverId) (some clientId) envNonce h1Good_ne_zero
  · rw [regOut]
    refine offlineVerifyRecord_eq_false_of_expectedTag_ne opR255Sha256ScalarMapParams
      (opR255Sha256ScalarMapParams.deriveOprfKey oprfSeed credId) pwGood pwWrong serverPk
      (some serverId) (some clientId) envNonce ?_
    intro h
    have hd := congrArg Bytes.data h
    have hgood : (expectedEnvelopeTag epR255Sha256Harness eRpwd serverPk envNonce
        (some serverId) (some clientId)).data = eAuthTag := createEnvelope_authTag_eq
    rw [wrongOprfOut_eq, wrongRpwd_eq, oprfOut_eq, rpwd_eq, op_envelope_eq, hgood,
      expectedEnvelopeTag, ep_mac_data] at hd
    simp only [createCleartextCredentials_serverPublicKey,
      createCleartextCredentials_serverIdentity, createCleartextCredentials_clientIdentity,
      Option.getD_some, serverPk_encode] at hd
    exact absurd hd (by decide +kernel)

end CslibFrontierTests.Crypto.Vectors.RFC9807Opaque
