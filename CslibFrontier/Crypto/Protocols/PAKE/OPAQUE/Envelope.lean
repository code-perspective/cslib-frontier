/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs

/-!
# OPAQUE Salted Authenticated Envelope and Key Recovery (RFC 9807, Section 4)

This module formalizes the client credential storage, `CleartextCredentials`, and salted
authenticated `Envelope` key-recovery layer of the OPAQUE asymmetric PAKE protocol
([BourdrezKrawczykLewiWood2025], Section 4; background in [JareckiKrawczykXu2018], locator not
verified) over an additive prime-order `ZMod q`-module `G`:

* **`CleartextCredentials` and `createCleartextCredentials`** (RFC 9807, Section 4): binds the
  server's static public key together with optional application-layer `serverIdentity` and
  `clientIdentity`, defaulting omitted identities to the encoded public keys.
* **`Envelope`, `createEnvelope`, and `recoverEnvelope`** (RFC 9807, Sections 4.1.1–4.1.3):
  derives `(maskingKey, authKey, exportKey, clientSk, clientPk)` from `(randomizedPwd, nonce)` and
  authenticates `(nonce, cleartextCredentials)` with `authTag = mac authKey nonce creds`.
* **Round-trip and exact authentication-abort boundaries**: proves exact recovery
  (`recoverEnvelope_createEnvelope`) and exact abort/success characterizations
  (`recoverEnvelope_eq_none_iff`, `recoverEnvelope_eq_some_iff`) via pointwise tag comparison
  against `expectedEnvelopeTag`, without assuming global MAC injectivity.

## Scope

This module abstracts RFC 9807, Section 4 over an arbitrary additive `ZMod q`-module `G` and
typed `EnvelopeParams` rather than concrete HKDF/HMAC instantiations and TLS-syntax byte framing:
* Concrete `HKDF-Expand` labels (`"MaskingKey"`, `"AuthKey"`, `"ExportKey"`, `"PrivateKey"`) and
  `HMAC` over serialized `concat(nonce, cleartext_credentials)` are represented by abstract fields
  `deriveMaskingKey`, `deriveAuthKey`, `deriveExportKey`, `deriveClientSk`, and `mac`.
* `deriveClientSk : Key → Nonce → (ZMod q)ˣ` returns a nonzero scalar directly, abstracting out
  `DeriveKeyPairError` in RFC 9807, Section 4.1.2.
* `recoverEnvelope_eq_none_iff` and `recoverEnvelope_eq_some_iff` characterize authentication
  abort and success via pointwise tag comparison against `expectedEnvelopeTag`, avoiding global
  `Function.Injective` premises on `mac` (which are unsatisfiable for any compressing MAC).
  Computational MAC unforgeability and random-key-robust MAC proofs (RFC 9807, Section 10.6)
  remain open (`#18437`).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.CleartextCredentials`: authenticated server public key and
  resolved client/server identities.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.Envelope`: salted authenticated credential envelope
  `(envelopeNonce, authTag)`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.EnvelopeParams`: group generator, key-derivation, and MAC
  interface for RFC 9807, Section 4.1.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.EnvelopeCreation`: outputs of `createEnvelope` (`Store`).
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.EnvelopeRecovery`: outputs of `recoverEnvelope` (`Recover`).
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.createCleartextCredentials`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.createEnvelope`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.expectedEnvelopeTag`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope`: RFC 9807, Section 4 envelope operations.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_createEnvelope`: exact round-trip recovery
  of an honestly created envelope.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.recoverEnvelope_eq_some_iff`: exact abort and success
  characterizations of `recoverEnvelope`.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Section 4 ("Client Credential Storage and Key Recovery",
  Sections 4.1.1–4.1.3) and Section 10.6 ("Random-Key Robust MACs").
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

/-! ### Envelope structures and cryptographic parameters (RFC 9807, Section 4) -/

/-- Authenticated cleartext credentials bound inside an OPAQUE envelope
([BourdrezKrawczykLewiWood2025], Section 4). -/
@[ext] structure CleartextCredentials (G Id : Type) where
  /-- Server's static AKE public key. -/
  serverPublicKey : G
  /-- Resolved server identity (defaults to encoded `serverPublicKey` when omitted). -/
  serverIdentity : Id
  /-- Resolved client identity (defaults to encoded `clientPublicKey` when omitted). -/
  clientIdentity : Id
  deriving DecidableEq, Repr

/-- Salted authenticated credential envelope stored on the server during registration
([BourdrezKrawczykLewiWood2025], Section 4.1.1). -/
@[ext] structure Envelope (Nonce Tag : Type) where
  /-- Randomly sampled per-envelope nonce `envelope_nonce`. -/
  envelopeNonce : Nonce
  /-- MAC authentication tag `auth_tag` covering `envelopeNonce` and `CleartextCredentials`. -/
  authTag : Tag
  deriving DecidableEq, Repr

/-- Cryptographic component interface for OPAQUE envelope creation and key recovery
([BourdrezKrawczykLewiWood2025], Sections 4 and 4.1.2–4.1.3) over an additive `ZMod q`-module `G`.
-/
structure EnvelopeParams (q : ℕ) (G Nonce Key Tag Id : Type)
    [AddCommGroup G] [Module (ZMod q) G] where
  /-- Base generator `g` of the prime-order AKE group `G`. -/
  generator : G
  /-- Deterministic encoding of a group public key into the identity type `Id`, used as the default
  when `serverIdentity` or `clientIdentity` is omitted (`CreateCleartextCredentials`, Section 4). -/
  encodePk : G → Id
  /-- `Expand(randomized_password, "MaskingKey", Nh)` (Section 4.1.2). -/
  deriveMaskingKey : Key → Key
  /-- `Expand(randomized_password, concat(envelope_nonce, "AuthKey"), Nh)` (Sections 4.1.2–4.1.3).
  -/
  deriveAuthKey : Key → Nonce → Key
  /-- `Expand(randomized_password, concat(envelope_nonce, "ExportKey"), Nh)`
  (Sections 4.1.2–4.1.3). -/
  deriveExportKey : Key → Nonce → Key
  /-- Client AKE private key scalar derived from `(randomized_password, envelope_nonce)` via
  `Expand(..., "PrivateKey")` and `DeriveDiffieHellmanKeyPair` (Sections 4.1.2–4.1.3). -/
  deriveClientSk : Key → Nonce → (ZMod q)ˣ
  /-- Envelope authentication tag `MAC(auth_key, concat(envelope_nonce, cleartext_credentials))`
  (Sections 4.1.2–4.1.3 and 10.6). -/
  mac : Key → Nonce → CleartextCredentials G Id → Tag

/-- Outputs of `createEnvelope` (`Store`, [BourdrezKrawczykLewiWood2025], Section 4.1.2). -/
@[ext] structure EnvelopeCreation (G Nonce Key Tag : Type) where
  /-- Authenticated credential envelope `(envelopeNonce, authTag)`. -/
  envelope : Envelope Nonce Tag
  /-- Client's static AKE public key `clientSk • generator`. -/
  clientPublicKey : G
  /-- Per-user masking key used by the server to hide `(serverPk, envelope)` during login. -/
  maskingKey : Key
  /-- Application export key derived solely on the client. -/
  exportKey : Key
  deriving DecidableEq, Repr

/-- Outputs of successful `recoverEnvelope` (`Recover`, [BourdrezKrawczykLewiWood2025],
Section 4.1.3). -/
@[ext] structure EnvelopeRecovery (q : ℕ) (G Id Key : Type) where
  /-- Recovered client static AKE private key scalar. -/
  clientPrivateKey : (ZMod q)ˣ
  /-- Authenticated `CleartextCredentials` binding `serverPublicKey` and both identities. -/
  cleartextCredentials : CleartextCredentials G Id
  /-- Recovered application export key matching registration. -/
  exportKey : Key
  deriving DecidableEq

section Cleartext

variable {G Id : Type}

/-- `CreateCleartextCredentials` ([BourdrezKrawczykLewiWood2025], Section 4): resolves optional
server and client identities, defaulting absent entries to `encodePk serverPk` and
`encodePk clientPk`. -/
@[expose] def createCleartextCredentials (encodePk : G → Id) (serverPk clientPk : G)
    (serverId? clientId? : Option Id) : CleartextCredentials G Id :=
  { serverPublicKey := serverPk
    serverIdentity := serverId?.getD (encodePk serverPk)
    clientIdentity := clientId?.getD (encodePk clientPk) }

/-- `serverPublicKey` projection of `createCleartextCredentials`. -/
@[simp, scoped grind =] theorem createCleartextCredentials_serverPublicKey (encodePk : G → Id)
    (serverPk clientPk : G) (serverId? clientId? : Option Id) :
    (createCleartextCredentials encodePk serverPk clientPk serverId? clientId?).serverPublicKey =
      serverPk := rfl

/-- `serverIdentity` projection of `createCleartextCredentials`. -/
@[simp, scoped grind =] theorem createCleartextCredentials_serverIdentity (encodePk : G → Id)
    (serverPk clientPk : G) (serverId? clientId? : Option Id) :
    (createCleartextCredentials encodePk serverPk clientPk serverId? clientId?).serverIdentity =
      serverId?.getD (encodePk serverPk) := rfl

/-- `clientIdentity` projection of `createCleartextCredentials`. -/
@[simp, scoped grind =] theorem createCleartextCredentials_clientIdentity (encodePk : G → Id)
    (serverPk clientPk : G) (serverId? clientId? : Option Id) :
    (createCleartextCredentials encodePk serverPk clientPk serverId? clientId?).clientIdentity =
      clientId?.getD (encodePk clientPk) := rfl

end Cleartext

section Operations

variable {q : ℕ} {G Nonce Key Tag Id : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Envelope creation (`Store`, [BourdrezKrawczykLewiWood2025], Section 4.1.2): derives
`(maskingKey, authKey, exportKey, clientSk, clientPk)` from `(randomizedPwd, nonce)` and
authenticates `(nonce, cleartextCredentials)` with `ep.mac`. -/
@[expose] def createEnvelope (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key)
    (serverPk : G) (serverId? clientId? : Option Id) (nonce : Nonce) :
    EnvelopeCreation G Nonce Key Tag :=
  let maskingKey := ep.deriveMaskingKey randomizedPwd
  let authKey := ep.deriveAuthKey randomizedPwd nonce
  let exportKey := ep.deriveExportKey randomizedPwd nonce
  let clientSk := ep.deriveClientSk randomizedPwd nonce
  let clientPk := clientSk • ep.generator
  let creds := createCleartextCredentials ep.encodePk serverPk clientPk serverId? clientId?
  let authTag := ep.mac authKey nonce creds
  { envelope := { envelopeNonce := nonce, authTag := authTag }
    clientPublicKey := clientPk
    maskingKey := maskingKey
    exportKey := exportKey }

/-- The nonce stored in `createEnvelope` equals `nonce`. -/
@[simp, scoped grind =] theorem createEnvelope_envelopeNonce
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).envelope.envelopeNonce =
      nonce := rfl

/-- The authentication tag stored in `createEnvelope` equals `ep.mac authKey nonce creds`. -/
@[simp, scoped grind =] theorem createEnvelope_authTag
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).envelope.authTag =
      ep.mac (ep.deriveAuthKey randomizedPwd nonce) nonce
        (createCleartextCredentials ep.encodePk serverPk
          (ep.deriveClientSk randomizedPwd nonce • ep.generator) serverId? clientId?) := rfl

/-- The client public key returned by `createEnvelope` is `deriveClientSk • generator`. -/
@[simp, scoped grind =] theorem createEnvelope_clientPublicKey
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).clientPublicKey =
      ep.deriveClientSk randomizedPwd nonce • ep.generator := rfl

/-- The masking key returned by `createEnvelope` is `deriveMaskingKey randomizedPwd`. -/
@[simp, scoped grind =] theorem createEnvelope_maskingKey
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).maskingKey =
      ep.deriveMaskingKey randomizedPwd := rfl

/-- The export key returned by `createEnvelope` is `deriveExportKey randomizedPwd nonce`. -/
@[simp, scoped grind =] theorem createEnvelope_exportKey
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).exportKey =
      ep.deriveExportKey randomizedPwd nonce := rfl

/-- Expected MAC tag recomputed by `recoverEnvelope` for a candidate `(randomizedPwd, serverPk,
env, serverId?, clientId?)`. -/
@[expose] def expectedEnvelopeTag (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key)
    (serverPk : G) (nonce : Nonce) (serverId? clientId? : Option Id) : Tag :=
  ep.mac (ep.deriveAuthKey randomizedPwd nonce) nonce
    (createCleartextCredentials ep.encodePk serverPk
      (ep.deriveClientSk randomizedPwd nonce • ep.generator) serverId? clientId?)

/-- Envelope recovery (`Recover`, [BourdrezKrawczykLewiWood2025], Section 4.1.3): re-derives the
client keypair and `exportKey` from `(randomizedPwd, env.envelopeNonce)` and verifies `env.authTag`,
returning `none` (`EnvelopeRecoveryError`) on tag mismatch. -/
@[expose] def recoverEnvelope [DecidableEq Tag] (ep : EnvelopeParams q G Nonce Key Tag Id)
    (randomizedPwd : Key) (serverPk : G) (env : Envelope Nonce Tag)
    (serverId? clientId? : Option Id) : Option (EnvelopeRecovery q G Id Key) :=
  let clientSk := ep.deriveClientSk randomizedPwd env.envelopeNonce
  let clientPk := clientSk • ep.generator
  let creds := createCleartextCredentials ep.encodePk serverPk clientPk serverId? clientId?
  let expectedTag := expectedEnvelopeTag ep randomizedPwd serverPk env.envelopeNonce
    serverId? clientId?
  if env.authTag = expectedTag then
    some {
      clientPrivateKey := clientSk
      cleartextCredentials := creds
      exportKey := ep.deriveExportKey randomizedPwd env.envelopeNonce
    }
  else
    none

/-- **Exact envelope round-trip ([BourdrezKrawczykLewiWood2025], Sections 4.1.2–4.1.3):**
recovering an honestly created envelope under the same `(randomizedPwd, serverPk, serverId?,
clientId?)` succeeds and returns the exact client private key, cleartext credentials, and export
key. -/
@[simp, scoped grind =] theorem recoverEnvelope_createEnvelope [DecidableEq Tag]
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (serverId? clientId? : Option Id) (nonce : Nonce) :
    recoverEnvelope ep randomizedPwd serverPk
        (createEnvelope ep randomizedPwd serverPk serverId? clientId? nonce).envelope
        serverId? clientId? =
      some {
        clientPrivateKey := ep.deriveClientSk randomizedPwd nonce
        cleartextCredentials := createCleartextCredentials ep.encodePk serverPk
          (ep.deriveClientSk randomizedPwd nonce • ep.generator) serverId? clientId?
        exportKey := ep.deriveExportKey randomizedPwd nonce
      } := by
  simp only [recoverEnvelope, createEnvelope, expectedEnvelopeTag, ↓reduceIte]

/-- **Exact authentication-abort characterization:** `recoverEnvelope` aborts with `none` if and
only if `env.authTag` disagrees with `expectedEnvelopeTag`. -/
@[simp, scoped grind =] theorem recoverEnvelope_eq_none_iff [DecidableEq Tag]
    (ep : EnvelopeParams q G Nonce Key Tag Id) (randomizedPwd : Key) (serverPk : G)
    (env : Envelope Nonce Tag) (serverId? clientId? : Option Id) :
    recoverEnvelope ep randomizedPwd serverPk env serverId? clientId? = none ↔
      env.authTag ≠ expectedEnvelopeTag ep randomizedPwd serverPk env.envelopeNonce
        serverId? clientId? := by
  simp only [recoverEnvelope, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- Exact success characterization of `recoverEnvelope`. -/
theorem recoverEnvelope_eq_some_iff [DecidableEq Tag] (ep : EnvelopeParams q G Nonce Key Tag Id)
    (randomizedPwd : Key) (serverPk : G) (env : Envelope Nonce Tag)
    (serverId? clientId? : Option Id) (rec : EnvelopeRecovery q G Id Key) :
    recoverEnvelope ep randomizedPwd serverPk env serverId? clientId? = some rec ↔
      env.authTag = expectedEnvelopeTag ep randomizedPwd serverPk env.envelopeNonce
          serverId? clientId? ∧
        rec = {
          clientPrivateKey := ep.deriveClientSk randomizedPwd env.envelopeNonce
          cleartextCredentials := createCleartextCredentials ep.encodePk serverPk
            (ep.deriveClientSk randomizedPwd env.envelopeNonce • ep.generator) serverId? clientId?
          exportKey := ep.deriveExportKey randomizedPwd env.envelopeNonce
        } := by
  simp only [recoverEnvelope]
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

end Operations

end Cslib.Crypto.Protocols.PAKE.OPAQUE
