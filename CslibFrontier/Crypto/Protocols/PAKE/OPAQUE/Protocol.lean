/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Envelope

/-!
# OPAQUE Registration and OPAQUE-3DH Protocol Over RFC 9497 OPRF (RFC 9807, Sections 5–6)

This module formalizes the registration protocol (Section 5) and online OPAQUE-3DH authenticated
key exchange with explicit key confirmation (Section 6) of IRTF RFC 9807
([BourdrezKrawczykLewiWood2025]; background in [JareckiKrawczykXu2018], locator not verified)
over an additive prime-order `ZMod q`-module `G`, directly consuming the merged RFC 9497 `OPRF`
(`mode = 0x00`) operations `RFC9497.blind`, `RFC9497.blindEvaluate`, `RFC9497.finalize`, and
`RFC9497.evaluate` (`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`):

* **Registration (`createRegistrationRequest`, `createRegistrationResponse`,
  `finalizeRegistrationRequest`, RFC 9807, Section 5):** executes RFC 9497 `OPRF` with per-user key
  `oprfKey = deriveOprfKey oprfSeed credId`, stretches the output to `randomizedPwd`, and runs
  `createEnvelope` to produce `(RegistrationRecord, exportKey)`.
* **OPAQUE-3DH AKE (`generateKE1`, `generateKE2`, `generateKE3`, `serverFinish`, RFC 9807,
  Section 6):** runs concurrent RFC 9497 `OPRF` credential retrieval with response masking
  (`pad + encodeMasked serverPk env`) and 3DH Diffie–Hellman `(x_s • X_c, sk_s • X_c, x_s • pk_c)`
  with explicit server and client MAC key confirmation (`serverMac`, `clientMac`).
* **End-to-end correctness and abort boundaries:** proves exact registration correctness
  (`finalizeRegistration_eq_some`) and end-to-end honest-run session-key and export-key agreement
  (`opaque_honest_key_agreement`) directly invoking `RFC9497.finalize_blindEvaluate_eq_evaluate`,
  together with exact abort characterizations for zero OPRF/DH elements, tampered envelopes, wrong
  `serverMac`, wrong `clientMac`, and a deterministic single-execution non-collision wrong-password
  abort step (`generateKE3_wrong_password_aborts_of_noCollision`).

## Scope

This module models the RFC 9807 Sections 5–6 protocol over an abstract prime-order `ZMod q`-module
`G` and `OPAQUEParams` bundle with the following material deviations from the wire-level RFC:
* Concrete cryptographic primitives (HKDF-Extract/Expand, HMAC, Argon2id/scrypt `Stretch`, and
  `Hash`) and TLS-syntax wire serialization (`Preamble`, `CredResponse`, `KE1`/`KE2`/`KE3`) are
  abstracted as typed fields and functions on `OPAQUEParams`.
* `EnvelopeParams.deriveClientSk` outputs a unit `(ZMod q)ˣ` directly (abstracting the nonzero
  scalar check / `DeriveKeyPairError` in RFC 9807 Section 4.1.1), while `deriveOprfKey` returns
  `0 : ZMod q` to signal `DeriveKeyPairError` (rejected by `createRegistrationResponse` and
  `generateKE2`).
* Response masking is modeled in an abstract `AddCommGroup Mask` (`pad + encodeMasked serverPk env`
  and `-pad + maskedResponse`), generalizing RFC 9807's bytewise XOR (where `-pad = pad`).
* Server static public keys are derived as `serverPk = serverPrivateKey • g` in `G`.
* Wrong-password abort (`generateKE3_wrong_password_aborts_of_noCollision`) and offline-verification
  rejection (`offlineVerifyRecord_eq_false_of_expectedTag_ne`)
  are deterministic single-execution non-collision steps (constraining only the concrete unmasked
  tuple or `expectedEnvelopeTag` values evaluated in that execution, never global injectivity).
  Computational / random-oracle-model KDF-PRF and MAC-unforgeability abort proofs for RFC 9807
  remain open (`#18437`).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.ServerSetup`: server static AKE private key and OPRF seed.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.RegistrationRequest`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.RegistrationResponse`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.RegistrationRecord`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.RegistrationOutput`: RFC 9807, Section 5 registration types.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.CredentialRequest`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.AuthRequest`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.KE1`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.CredentialResponse`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.AuthResponse`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.KE2`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.KE3`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.AKETranscript`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.DerivedAKEKeys`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ClientLoginState`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ServerLoginState`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.KE1Result`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.KE2Result`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ClientFinishOutput`: RFC 9807, Section 6 AKE types.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEParams`: complete OPAQUE-3DH parameter bundle.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.createRegistrationRequest`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.createRegistrationResponse`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.finalizeRegistrationRequest`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE1`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE2`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.authClientFinalize`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.serverFinish`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineVerifyRecord`: protocol transitions and offline
  record verification predicate.

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.WrongPasswordNoCollision`: pointwise single-execution
  non-collision precondition for wrong-password `generateKE3` abort.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.finalizeRegistration_eq_some`: exact registration
  correctness directly consuming `RFC9497.finalize_blindEvaluate_eq_evaluate`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_honest_key_agreement`: end-to-end honest-run
  session-key and export-key agreement across registration and OPAQUE-3DH login.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.createRegistrationRequest_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.createRegistrationResponse_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.finalizeRegistrationRequest_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE1_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE2_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_zero_evaluatedMessage`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_zero_serverKeyshare`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_of_recoverEnvelope_none`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_wrong_serverMac`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.serverFinish_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3_wrong_password_aborts_of_noCollision`: exact abort
  characterizations for tampered/invalid messages and deterministic single-execution non-collision
  wrong-password abort step.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineVerifyRecord_honest_eq_true`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineVerifyRecord_honest_eq_true_iff`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineVerifyRecord_eq_false_of_expectedTag_ne`: offline
  verification correctness, exact tag-equality characterization, and pointwise tag-inequality
  rejection.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Sections 5 ("Registration"), 6 ("Online Authenticated Key
  Exchange"), and 10.7 ("Input Validation").
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

open Cslib.Crypto.Protocols.OPRF

/-! ### Server setup, registration messages, and AKE messages (RFC 9807, Sections 3.1, 5.1, 6.1) -/

/-- Long-term server setup secrets ([BourdrezKrawczykLewiWood2025], Section 3.1): static AKE
private key scalar `serverPrivateKey` and cross-user `oprfSeed` used to derive distinct per-user
OPRF keys from `credential_identifier`. -/
@[ext] structure ServerSetup (q : ℕ) (Key : Type) where
  /-- Server's static AKE private key scalar `server_private_key`. -/
  serverPrivateKey : (ZMod q)ˣ
  /-- Server-side OPRF key-derivation seed `oprf_seed`. -/
  oprfSeed : Key
  deriving DecidableEq

/-- Server static AKE public key `serverPrivateKey • g` corresponding to `setup`. -/
@[expose] def ServerSetup.serverPublicKey {q : ℕ} {G Key : Type}
    [AddCommGroup G] [Module (ZMod q) G] (setup : ServerSetup q Key) (g : G) : G :=
  setup.serverPrivateKey • g

/-- Client registration request `RegistrationRequest` ([BourdrezKrawczykLewiWood2025],
Section 5.1). -/
@[ext] structure RegistrationRequest (G : Type) where
  /-- Blinded OPRF group element `blinded_message`. -/
  blindedMessage : G
  deriving DecidableEq, Repr

/-- Server registration response `RegistrationResponse` ([BourdrezKrawczykLewiWood2025],
Section 5.1). -/
@[ext] structure RegistrationResponse (G : Type) where
  /-- Server-evaluated OPRF group element `evaluated_message`. -/
  evaluatedMessage : G
  /-- Server static AKE public key `server_public_key`. -/
  serverPublicKey : G
  deriving DecidableEq, Repr

/-- Per-user registration record `RegistrationRecord` persisted on the server
([BourdrezKrawczykLewiWood2025], Section 5.1). -/
@[ext] structure RegistrationRecord (G Nonce Key Tag : Type) where
  /-- Client static AKE public key `client_public_key`. -/
  clientPublicKey : G
  /-- Per-user masking key `masking_key` for credential-response encryption. -/
  maskingKey : Key
  /-- Salted authenticated credential `Envelope`. -/
  envelope : Envelope Nonce Tag
  deriving DecidableEq, Repr

/-- Outputs of `finalizeRegistrationRequest` ([BourdrezKrawczykLewiWood2025], Section 5.2.3). -/
@[ext] structure RegistrationOutput (G Nonce Key Tag : Type) where
  /-- Registration record sent to the server for storage. -/
  record : RegistrationRecord G Nonce Key Tag
  /-- Client-side application export key. -/
  exportKey : Key
  deriving DecidableEq, Repr

/-- Online credential retrieval request `CredentialRequest` ([BourdrezKrawczykLewiWood2025],
Section 6.3.1). -/
@[ext] structure CredentialRequest (G : Type) where
  /-- Blinded OPRF group element `blinded_message`. -/
  blindedMessage : G
  deriving DecidableEq, Repr

/-- Client 3DH authentication request `AuthRequest` ([BourdrezKrawczykLewiWood2025], Section 6.1).
-/
@[ext] structure AuthRequest (G Nonce : Type) where
  /-- Fresh client ephemeral nonce `client_nonce`. -/
  clientNonce : Nonce
  /-- Client ephemeral DH public keyshare `x_c • g`. -/
  clientPublicKeyshare : G
  deriving DecidableEq, Repr

/-- First online AKE message `KE1` ([BourdrezKrawczykLewiWood2025], Section 6.1). -/
@[ext] structure KE1 (G Nonce : Type) where
  /-- OPRF credential retrieval request. -/
  credentialRequest : CredentialRequest G
  /-- 3DH authentication request. -/
  authRequest : AuthRequest G Nonce
  deriving DecidableEq, Repr

/-- Online credential retrieval response `CredentialResponse` ([BourdrezKrawczykLewiWood2025],
Section 6.3.1). -/
@[ext] structure CredentialResponse (G Nonce Mask : Type) where
  /-- Server-evaluated OPRF group element `evaluated_message`. -/
  evaluatedMessage : G
  /-- Fresh nonce `masking_nonce` used to derive `credential_response_pad`. -/
  maskingNonce : Nonce
  /-- Masked `(server_public_key, envelope)` ciphertext `masked_response`. -/
  maskedResponse : Mask
  deriving DecidableEq, Repr

/-- Server 3DH authentication response `AuthResponse` ([BourdrezKrawczykLewiWood2025], Section 6.1).
-/
@[ext] structure AuthResponse (G Nonce Tag : Type) where
  /-- Fresh server ephemeral nonce `server_nonce`. -/
  serverNonce : Nonce
  /-- Server ephemeral DH public keyshare `x_s • g`. -/
  serverPublicKeyshare : G
  /-- Explicit server key-confirmation MAC `server_mac`. -/
  serverMac : Tag
  deriving DecidableEq, Repr

/-- Second online AKE message `KE2` ([BourdrezKrawczykLewiWood2025], Section 6.1). -/
@[ext] structure KE2 (G Nonce Mask Tag : Type) where
  /-- OPRF and masked-envelope credential response. -/
  credentialResponse : CredentialResponse G Nonce Mask
  /-- 3DH authentication response carrying `server_mac`. -/
  authResponse : AuthResponse G Nonce Tag
  deriving DecidableEq, Repr

/-- Third online AKE message `KE3` ([BourdrezKrawczykLewiWood2025], Section 6.1). -/
@[ext] structure KE3 (Tag : Type) where
  /-- Explicit client key-confirmation MAC `client_mac`. -/
  clientMac : Tag
  deriving DecidableEq, Repr

/-- Structured 3DH handshake transcript `Preamble` ([BourdrezKrawczykLewiWood2025],
Section 6.4.2.1). -/
@[ext] structure AKETranscript (G Nonce Mask Id : Type) where
  /-- Shared application context string `context`. -/
  context : Id
  /-- Resolved client identity `client_identity`. -/
  clientIdentity : Id
  /-- Full client first message `KE1`. -/
  ke1 : KE1 G Nonce
  /-- Resolved server identity `server_identity`. -/
  serverIdentity : Id
  /-- Server's `CredentialResponse` from `KE2`. -/
  credentialResponse : CredentialResponse G Nonce Mask
  /-- Server's fresh ephemeral nonce `server_nonce`. -/
  serverNonce : Nonce
  /-- Server's ephemeral DH public keyshare `server_public_keyshare`. -/
  serverPublicKeyshare : G
  deriving DecidableEq, Repr

/-- Output triple of `DeriveKeys` ([BourdrezKrawczykLewiWood2025], Section 6.4.2.2). -/
@[ext] structure DerivedAKEKeys (Key : Type) where
  /-- Server MAC key `Km2`. -/
  km2 : Key
  /-- Client MAC key `Km3`. -/
  km3 : Key
  /-- Shared AKE session key `session_key`. -/
  sessionKey : Key
  deriving DecidableEq, Repr

/-- Ephemeral client login state `ClientState` ([BourdrezKrawczykLewiWood2025], Sections 6 and 6.4).
-/
@[ext] structure ClientLoginState (q : ℕ) (G PW Nonce : Type) where
  /-- Client password entered for this login attempt. -/
  password : PW
  /-- OPRF blinding unit scalar `blind`. -/
  blind : (ZMod q)ˣ
  /-- Client ephemeral 3DH private scalar `x_c`. -/
  clientEphemeralSk : (ZMod q)ˣ
  /-- Transmitted `KE1` message retained for transcript binding. -/
  ke1 : KE1 G Nonce
  deriving DecidableEq

/-- Ephemeral server login state `ServerState` ([BourdrezKrawczykLewiWood2025], Sections 6 and 6.4).
-/
@[ext] structure ServerLoginState (Key Tag : Type) where
  /-- Expected client key-confirmation tag `expected_client_mac`. -/
  expectedClientMac : Tag
  /-- Pending shared session key `session_key`, released only after `KE3` verification. -/
  sessionKey : Key
  deriving DecidableEq, Repr

/-- Combined output of `generateKE1`: message `ke1` and ephemeral `ClientLoginState`. -/
@[ext] structure KE1Result (q : ℕ) (G PW Nonce : Type) where
  /-- First AKE message sent to the server. -/
  ke1 : KE1 G Nonce
  /-- Ephemeral client state retained until `generateKE3`. -/
  state : ClientLoginState q G PW Nonce
  deriving DecidableEq

/-- Combined output of `generateKE2`: message `ke2` and ephemeral `ServerLoginState`. -/
@[ext] structure KE2Result (G Nonce Mask Key Tag : Type) where
  /-- Second AKE message sent to the client. -/
  ke2 : KE2 G Nonce Mask Tag
  /-- Ephemeral server state retained until `serverFinish`. -/
  state : ServerLoginState Key Tag
  deriving DecidableEq, Repr

/-- Combined output of successful `generateKE3` ([BourdrezKrawczykLewiWood2025], Section 6.2.3). -/
@[ext] structure ClientFinishOutput (Key Tag : Type) where
  /-- Third AKE message `KE3` carrying `client_mac`. -/
  ke3 : KE3 Tag
  /-- Confirmed shared session key `session_key`. -/
  sessionKey : Key
  /-- Recovered client export key `export_key`. -/
  exportKey : Key
  deriving DecidableEq, Repr

/-! ### Complete OPAQUE-3DH parameter bundle -/

/-- Cryptographic configuration bundle for OPAQUE-3DH ([BourdrezKrawczykLewiWood2025], Sections 2,
4, 5, 6, and 7) over an additive prime-order `ZMod q`-module `G` and additive masking group `Mask`
(where `+` models byte/bitstring XOR; in characteristic-2 bitstrings `-pad = pad`). -/
structure OPAQUEParams (q : ℕ) (G PW CredId Nonce Mask Key Tag Id : Type)
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] where
  /-- Envelope key-derivation, generator, and MAC parameters (RFC 9807, Section 4). -/
  envelope : EnvelopeParams q G Nonce Key Tag Id
  /-- RFC 9497 OPRF hash-to-group map `H1 : PW → G` ([DavidsonFazHernandezSullivanWood2023],
  locator not verified). -/
  oprfH1 : PW → G
  /-- RFC 9497 OPRF finalization hash `H2 : PW → G → Key` ([DavidsonFazHernandezSullivanWood2023],
  locator not verified). -/
  oprfH2 : PW → G → Key
  /-- Per-user OPRF key derivation from `(oprfSeed, credentialIdentifier)` (RFC 9807, Sections
  5.2.2 and 6.3.2.2; returns `0` on `DeriveKeyPairError`). -/
  deriveOprfKey : Key → CredId → ZMod q
  /-- Key-stretching function `Stretch` (RFC 9807, Section 2.3). -/
  stretch : Key → Key
  /-- Randomized password extraction `Extract("", concat(oprf_output, stretched))` (RFC 9807,
  Sections 5.2.3 and 6.3.2.3). -/
  extractRandomizedPwd : Key → Key → Key
  /-- Masking pad derivation `Expand(masking_key, concat(masking_nonce, "CredentialResponsePad"))`
  (RFC 9807, Sections 6.3.2.2–6.3.2.3). -/
  deriveMaskingPad : Key → Nonce → Mask
  /-- Canonical serialization of `(server_public_key, envelope)` into the masking group `Mask`. -/
  encodeMasked : G → Envelope Nonce Tag → Mask
  /-- Validating decoder inverting `encodeMasked`. -/
  decodeMasked : Mask → Option (G × Envelope Nonce Tag)
  /-- Every serialized `(server_public_key, envelope)` decodes back identically. -/
  decodeMasked_encodeMasked : ∀ pk env, decodeMasked (encodeMasked pk env) = some (pk, env)
  /-- Shared application context bound into `AKETranscript` (RFC 9807, Sections 6.4.2.1 and 7). -/
  context : Id
  /-- 3DH key schedule `DeriveKeys(concat(dh1, dh2, dh3), preamble)` returning `(Km2, Km3,
  sessionKey)` (RFC 9807, Section 6.4.2.2). -/
  deriveKeys : G → G → G → AKETranscript G Nonce Mask Id → DerivedAKEKeys Key
  /-- Server key-confirmation MAC `MAC(Km2, Hash(preamble))` (RFC 9807, Sections 6.4.3–6.4.4). -/
  serverMacFn : Key → AKETranscript G Nonce Mask Id → Tag
  /-- Client key-confirmation MAC `MAC(Km3, Hash(concat(preamble, server_mac)))` (RFC 9807,
  Sections 6.4.3–6.4.4). -/
  clientMacFn : Key → AKETranscript G Nonce Mask Id → Tag → Tag

attribute [simp, scoped grind =] OPAQUEParams.decodeMasked_encodeMasked

section Protocol

variable {q : ℕ} {G PW CredId Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-- Randomized password derivation `Extract("", concat(oprfOut, Stretch(oprfOut)))`
([BourdrezKrawczykLewiWood2025], Sections 5.2.3 and 6.3.2.3). -/
@[expose] def OPAQUEParams.deriveRandomizedPwd
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (oprfOut : Key) : Key :=
  p.extractRandomizedPwd oprfOut (p.stretch oprfOut)

/-! ### Registration protocol (RFC 9807, Section 5) -/

/-- `CreateRegistrationRequest` ([BourdrezKrawczykLewiWood2025], Section 5.2.1): directly invokes
`RFC9497.blind` on `pw` with unit scalar `r`. -/
@[expose] def createRegistrationRequest [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ) :
    Option (RegistrationRequest G) :=
  (RFC9497.blind p.oprfH1 pw r).map RegistrationRequest.mk

/-- `CreateRegistrationResponse` ([BourdrezKrawczykLewiWood2025], Section 5.2.2): derives the
per-user `oprfKey = deriveOprfKey oprfSeed credId`, rejects `oprfKey = 0` (`DeriveKeyPairError`)
or `serverPk = 0` (Section 10.7), and directly invokes `RFC9497.blindEvaluate`. -/
@[expose] def createRegistrationResponse [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (req : RegistrationRequest G)
    (serverPk : G) (credId : CredId) (oprfSeed : Key) : Option (RegistrationResponse G) :=
  let oprfKey := p.deriveOprfKey oprfSeed credId
  if oprfKey = 0 ∨ serverPk = 0 then
    none
  else
    (RFC9497.blindEvaluate oprfKey req.blindedMessage).map fun ev =>
      { evaluatedMessage := ev, serverPublicKey := serverPk }

/-- `FinalizeRegistrationRequest` ([BourdrezKrawczykLewiWood2025], Section 5.2.3): rejects
`resp.serverPublicKey = 0` (Section 10.7), directly invokes `RFC9497.finalize`, stretches the OPRF
output to `randomizedPwd`, and runs `createEnvelope` with nonce `envNonce`. -/
@[expose] def finalizeRegistrationRequest [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ)
    (resp : RegistrationResponse G) (serverId? clientId? : Option Id) (envNonce : Nonce) :
    Option (RegistrationOutput G Nonce Key Tag) :=
  if resp.serverPublicKey = 0 then
    none
  else
    (RFC9497.finalize p.oprfH2 pw r resp.evaluatedMessage).map fun oprfOut =>
      let created := createEnvelope p.envelope (p.deriveRandomizedPwd oprfOut)
        resp.serverPublicKey serverId? clientId? envNonce
      { record := {
          clientPublicKey := created.clientPublicKey
          maskingKey := created.maskingKey
          envelope := created.envelope
        }
        exportKey := created.exportKey }

/-- `createRegistrationRequest` aborts with `none` if and only if `p.oprfH1 pw = 0`. -/
@[simp, scoped grind =] theorem createRegistrationRequest_eq_none_iff [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ) :
    createRegistrationRequest p pw r = none ↔ p.oprfH1 pw = 0 := by
  simp only [createRegistrationRequest, Option.map_eq_none_iff, RFC9497.blind_eq_none_iff]

/-- `createRegistrationResponse` aborts with `none` iff the derived OPRF key is `0`, `serverPk = 0`,
or `req.blindedMessage = 0`. -/
@[simp, scoped grind =] theorem createRegistrationResponse_eq_none_iff [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (req : RegistrationRequest G)
    (serverPk : G) (credId : CredId) (oprfSeed : Key) :
    createRegistrationResponse p req serverPk credId oprfSeed = none ↔
      p.deriveOprfKey oprfSeed credId = 0 ∨ serverPk = 0 ∨ req.blindedMessage = 0 := by
  simp only [createRegistrationResponse]
  split_ifs with h
  · simp only [true_iff]
    tauto
  · simp only [Option.map_eq_none_iff, RFC9497.blindEvaluate_eq_none_iff]
    tauto

/-- `finalizeRegistrationRequest` aborts with `none` iff `resp.serverPublicKey = 0` or
`resp.evaluatedMessage = 0`. -/
@[simp, scoped grind =] theorem finalizeRegistrationRequest_eq_none_iff [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ)
    (resp : RegistrationResponse G) (serverId? clientId? : Option Id) (envNonce : Nonce) :
    finalizeRegistrationRequest p pw r resp serverId? clientId? envNonce = none ↔
      resp.serverPublicKey = 0 ∨ resp.evaluatedMessage = 0 := by
  simp only [finalizeRegistrationRequest]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Expected deterministic registration output computed from the direct RFC 9497 `evaluate`
output. -/
@[expose] def idealRegistrationOutput (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (oprfKey : ZMod q) (pw : PW) (serverPk : G) (serverId? clientId? : Option Id)
    (envNonce : Nonce) : RegistrationOutput G Nonce Key Tag :=
  let oprfOut := p.oprfH2 pw (oprfKey • p.oprfH1 pw)
  let created := createEnvelope p.envelope (p.deriveRandomizedPwd oprfOut) serverPk
    serverId? clientId? envNonce
  { record := {
      clientPublicKey := created.clientPublicKey
      maskingKey := created.maskingKey
      envelope := created.envelope
    }
    exportKey := created.exportKey }

/-- **Exact OPAQUE registration correctness ([BourdrezKrawczykLewiWood2025], Section 5):**
directly consuming `RFC9497.finalize_blindEvaluate_eq_evaluate`, an honest registration execution
with nonzero `oprfKey`, nonzero `serverPk`, and `p.oprfH1 pw ≠ 0` succeeds with
`some (idealRegistrationOutput ...)`, independent of the client's blinding factor `r`. -/
theorem finalizeRegistration_eq_some [Fact q.Prime] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ)
    (serverPk : G) (credId : CredId) (oprfSeed : Key) (serverId? clientId? : Option Id)
    (envNonce : Nonce) (hpw : p.oprfH1 pw ≠ 0) (hkey : p.deriveOprfKey oprfSeed credId ≠ 0)
    (hpk : serverPk ≠ 0) :
    (do
      let req ← createRegistrationRequest p pw r
      let resp ← createRegistrationResponse p req serverPk credId oprfSeed
      finalizeRegistrationRequest p pw r resp serverId? clientId? envNonce) =
      some (idealRegistrationOutput p (p.deriveOprfKey oprfSeed credId) pw serverPk
        serverId? clientId? envNonce) := by
  have hoprf := RFC9497.finalize_blindEvaluate_eq_evaluate p.oprfH1 p.oprfH2 hkey pw r
  have hdo :
      (do
        let req ← createRegistrationRequest p pw r
        let resp ← createRegistrationResponse p req serverPk credId oprfSeed
        finalizeRegistrationRequest p pw r resp serverId? clientId? envNonce) =
      (do
        let blinded ← RFC9497.blind p.oprfH1 pw r
        let evaluated ← RFC9497.blindEvaluate (p.deriveOprfKey oprfSeed credId) blinded
        RFC9497.finalize p.oprfH2 pw r evaluated).map fun oprfOut =>
        let created := createEnvelope p.envelope (p.deriveRandomizedPwd oprfOut) serverPk
          serverId? clientId? envNonce
        { record := ⟨created.clientPublicKey, created.maskingKey, created.envelope⟩
          exportKey := created.exportKey } := by
    simp only [createRegistrationRequest, createRegistrationResponse, finalizeRegistrationRequest,
      hkey, hpk, or_self, ↓reduceIte, Option.bind_eq_bind]
    cases RFC9497.blind p.oprfH1 pw r with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      cases RFC9497.blindEvaluate (p.deriveOprfKey oprfSeed credId) b with
      | none => rfl
      | some ev =>
        simp only [Option.map_some, Option.bind_some, hpk, ↓reduceIte]
  rw [hdo, hoprf]
  simp only [RFC9497.evaluate, ite_eq_right hpw, Option.map_some, idealRegistrationOutput]

/-! ### Online OPAQUE-3DH authenticated key exchange (RFC 9807, Section 6) -/

/-- `GenerateKE1` ([BourdrezKrawczykLewiWood2025], Sections 6.2.1, 6.3.2.1, and 6.4.3): blinds
`pw` via `RFC9497.blind` and generates the client ephemeral DH share `clientEphSk • g`. -/
@[expose] def generateKE1 [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ)
    (clientNonce : Nonce) (clientEphSk : (ZMod q)ˣ) : Option (KE1Result q G PW Nonce) :=
  (RFC9497.blind p.oprfH1 pw r).map fun blinded =>
    let ke1 : KE1 G Nonce := {
      credentialRequest := ⟨blinded⟩
      authRequest := {
        clientNonce := clientNonce
        clientPublicKeyshare := clientEphSk • p.envelope.generator
      }
    }
    { ke1 := ke1
      state := {
        password := pw
        blind := r
        clientEphemeralSk := clientEphSk
        ke1 := ke1
      } }

/-- `GenerateKE2` ([BourdrezKrawczykLewiWood2025], Sections 6.2.2, 6.3.2.2, and 6.4.4): validates
inputs (Section 10.7), calls `RFC9497.blindEvaluate`, masks `(serverPk, record.envelope)`, computes
the 3DH shared secrets `(x_s • X_c, sk_s • X_c, x_s • pk_c)`, derives `(Km2, Km3, sessionKey)`, and
computes `serverMac` and `expectedClientMac`. -/
@[expose] def generateKE2 [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (serverId? : Option Id)
    (serverSk : (ZMod q)ˣ) (record : RegistrationRecord G Nonce Key Tag) (credId : CredId)
    (oprfSeed : Key) (ke1 : KE1 G Nonce) (clientId? : Option Id)
    (maskingNonce serverNonce : Nonce) (serverEphSk : (ZMod q)ˣ) :
    Option (KE2Result G Nonce Mask Key Tag) :=
  let oprfKey := p.deriveOprfKey oprfSeed credId
  if oprfKey = 0 ∨ p.envelope.generator = 0 ∨
      ke1.authRequest.clientPublicKeyshare = 0 ∨ record.clientPublicKey = 0 then
    none
  else
    (RFC9497.blindEvaluate oprfKey ke1.credentialRequest.blindedMessage).map fun evaluated =>
      let serverPk := serverSk • p.envelope.generator
      let pad := p.deriveMaskingPad record.maskingKey maskingNonce
      let maskedResponse := pad + p.encodeMasked serverPk record.envelope
      let credResp : CredentialResponse G Nonce Mask := {
        evaluatedMessage := evaluated
        maskingNonce := maskingNonce
        maskedResponse := maskedResponse
      }
      let creds := createCleartextCredentials p.envelope.encodePk serverPk
        record.clientPublicKey serverId? clientId?
      let serverEphPk := serverEphSk • p.envelope.generator
      let transcript : AKETranscript G Nonce Mask Id := {
        context := p.context
        clientIdentity := creds.clientIdentity
        ke1 := ke1
        serverIdentity := creds.serverIdentity
        credentialResponse := credResp
        serverNonce := serverNonce
        serverPublicKeyshare := serverEphPk
      }
      let dh1 := serverEphSk • ke1.authRequest.clientPublicKeyshare
      let dh2 := serverSk • ke1.authRequest.clientPublicKeyshare
      let dh3 := serverEphSk • record.clientPublicKey
      let keys := p.deriveKeys dh1 dh2 dh3 transcript
      let serverMac := p.serverMacFn keys.km2 transcript
      let expectedClientMac := p.clientMacFn keys.km3 transcript serverMac
      { ke2 := {
          credentialResponse := credResp
          authResponse := {
            serverNonce := serverNonce
            serverPublicKeyshare := serverEphPk
            serverMac := serverMac
          }
        }
        state := {
          expectedClientMac := expectedClientMac
          sessionKey := keys.sessionKey
        } }

/-- `AuthClientFinalize` ([BourdrezKrawczykLewiWood2025], Section 6.4.3): given a recovered
credential bundle `rec` and `serverPk`, computes the matching 3DH shared secrets `(x_c • X_s,
x_c • pk_s, sk_c • X_s)`, derives `(Km2, Km3, sessionKey)`, verifies `ke2.authResponse.serverMac`
(aborting with `none` on mismatch), and outputs `(KE3, sessionKey, exportKey)`. -/
@[expose] def authClientFinalize [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (ke2 : KE2 G Nonce Mask Tag) (serverPk : G) (rec : EnvelopeRecovery q G Id Key) :
    Option (ClientFinishOutput Key Tag) :=
  let dh1 := st.clientEphemeralSk • ke2.authResponse.serverPublicKeyshare
  let dh2 := st.clientEphemeralSk • serverPk
  let dh3 := rec.clientPrivateKey • ke2.authResponse.serverPublicKeyshare
  let transcript : AKETranscript G Nonce Mask Id := {
    context := p.context
    clientIdentity := rec.cleartextCredentials.clientIdentity
    ke1 := st.ke1
    serverIdentity := rec.cleartextCredentials.serverIdentity
    credentialResponse := ke2.credentialResponse
    serverNonce := ke2.authResponse.serverNonce
    serverPublicKeyshare := ke2.authResponse.serverPublicKeyshare
  }
  let keys := p.deriveKeys dh1 dh2 dh3 transcript
  let expectedServerMac := p.serverMacFn keys.km2 transcript
  if ke2.authResponse.serverMac = expectedServerMac then
    some {
      ke3 := ⟨p.clientMacFn keys.km3 transcript expectedServerMac⟩
      sessionKey := keys.sessionKey
      exportKey := rec.exportKey
    }
  else
    none

/-- `GenerateKE3` ([BourdrezKrawczykLewiWood2025], Sections 6.2.3, 6.3.2.3, and 6.4.3): validates
`serverPublicKeyshare ≠ 0`, calls `RFC9497.finalize`, unmasks `(serverPk, env)`, authenticates
`env` via `recoverEnvelope`, and delegates 3DH key derivation and `serverMac` verification to
`authClientFinalize`. -/
@[expose] def generateKE3 [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag) :
    Option (ClientFinishOutput Key Tag) :=
  if ke2.authResponse.serverPublicKeyshare = 0 then
    none
  else do
    let oprfOut ← RFC9497.finalize p.oprfH2 st.password st.blind
      ke2.credentialResponse.evaluatedMessage
    let rpwd := p.deriveRandomizedPwd oprfOut
    let maskingKey := p.envelope.deriveMaskingKey rpwd
    let pad := p.deriveMaskingPad maskingKey ke2.credentialResponse.maskingNonce
    let unmasked ← p.decodeMasked (-pad + ke2.credentialResponse.maskedResponse)
    if unmasked.1 = 0 then
      none
    else do
      let rec ← recoverEnvelope p.envelope rpwd unmasked.1 unmasked.2 serverId? clientId?
      authClientFinalize p st ke2 unmasked.1 rec

/-- `ServerFinish` ([BourdrezKrawczykLewiWood2025], Sections 6.2.4 and 6.4.4): verifies
`ke3.clientMac = st.expectedClientMac` and returns `some st.sessionKey`, aborting with `none`
(`ClientAuthenticationError`) on mismatch. -/
@[expose] def serverFinish [DecidableEq Tag] (st : ServerLoginState Key Tag) (ke3 : KE3 Tag) :
    Option Key :=
  if ke3.clientMac = st.expectedClientMac then some st.sessionKey else none

/-! ### Exact abort characterizations -/

/-- `generateKE1` aborts with `none` if and only if `p.oprfH1 pw = 0`. -/
@[simp, scoped grind =] theorem generateKE1_eq_none_iff [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) (r : (ZMod q)ˣ)
    (clientNonce : Nonce) (clientEphSk : (ZMod q)ˣ) :
    generateKE1 p pw r clientNonce clientEphSk = none ↔ p.oprfH1 pw = 0 := by
  simp only [generateKE1, Option.map_eq_none_iff, RFC9497.blind_eq_none_iff]

/-- `generateKE2` aborts with `none` iff the derived OPRF key, generator, client ephemeral share,
client static public key, or blinded OPRF message is `0`. -/
@[simp, scoped grind =] theorem generateKE2_eq_none_iff [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (serverId? : Option Id)
    (serverSk : (ZMod q)ˣ) (record : RegistrationRecord G Nonce Key Tag) (credId : CredId)
    (oprfSeed : Key) (ke1 : KE1 G Nonce) (clientId? : Option Id)
    (maskingNonce serverNonce : Nonce) (serverEphSk : (ZMod q)ˣ) :
    generateKE2 p serverId? serverSk record credId oprfSeed ke1 clientId?
        maskingNonce serverNonce serverEphSk = none ↔
      p.deriveOprfKey oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
        ke1.authRequest.clientPublicKeyshare = 0 ∨ record.clientPublicKey = 0 ∨
        ke1.credentialRequest.blindedMessage = 0 := by
  simp only [generateKE2]
  split_ifs with h
  · simp only [true_iff]
    tauto
  · simp only [Option.map_eq_none_iff, RFC9497.blindEvaluate_eq_none_iff]
    tauto

/-- `generateKE3` aborts when `ke2.credentialResponse.evaluatedMessage = 0` (invalid OPRF
evaluation). -/
theorem generateKE3_zero_evaluatedMessage [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag)
    (heval : ke2.credentialResponse.evaluatedMessage = 0) :
    generateKE3 p st clientId? serverId? ke2 = none := by
  simp only [generateKE3, heval]
  split_ifs
  · rfl
  · simp [RFC9497.finalize]

/-- `generateKE3` aborts when `ke2.authResponse.serverPublicKeyshare = 0`. -/
theorem generateKE3_zero_serverKeyshare [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag)
    (hpk : ke2.authResponse.serverPublicKeyshare = 0) :
    generateKE3 p st clientId? serverId? ke2 = none := by
  simp only [generateKE3, hpk, ↓reduceIte]

/-- `generateKE3` aborts whenever envelope recovery returns `none` (e.g., tampered `authTag`,
substituted `serverPk`, modified `envelopeNonce`, or wrong password). -/
theorem generateKE3_of_recoverEnvelope_none [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag)
    (oprfOut : Key) (serverPk : G) (env : Envelope Nonce Tag)
    (hoprf : RFC9497.finalize p.oprfH2 st.password st.blind
      ke2.credentialResponse.evaluatedMessage = some oprfOut)
    (hdec : p.decodeMasked (-p.deriveMaskingPad
      (p.envelope.deriveMaskingKey (p.deriveRandomizedPwd oprfOut))
      ke2.credentialResponse.maskingNonce + ke2.credentialResponse.maskedResponse) =
      some (serverPk, env))
    (hrec : recoverEnvelope p.envelope (p.deriveRandomizedPwd oprfOut) serverPk env
      serverId? clientId? = none) :
    generateKE3 p st clientId? serverId? ke2 = none := by
  simp only [generateKE3]
  split_ifs
  · rfl
  · simp only [hoprf, Option.bind_eq_bind, Option.bind_some, hdec]
    split_ifs
    · rfl
    · simp [hrec]

/-- `generateKE3` aborts when `ke2.authResponse.serverMac` disagrees with the recomputed server
MAC. -/
theorem generateKE3_wrong_serverMac [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (st : ClientLoginState q G PW Nonce)
    (clientId? serverId? : Option Id) (ke2 : KE2 G Nonce Mask Tag)
    (oprfOut : Key) (serverPk : G) (env : Envelope Nonce Tag)
    (rec : EnvelopeRecovery q G Id Key)
    (hoprf : RFC9497.finalize p.oprfH2 st.password st.blind
      ke2.credentialResponse.evaluatedMessage = some oprfOut)
    (hdec : p.decodeMasked (-p.deriveMaskingPad
      (p.envelope.deriveMaskingKey (p.deriveRandomizedPwd oprfOut))
      ke2.credentialResponse.maskingNonce + ke2.credentialResponse.maskedResponse) =
      some (serverPk, env))
    (hrec : recoverEnvelope p.envelope (p.deriveRandomizedPwd oprfOut) serverPk env
      serverId? clientId? = some rec)
    (hmac :
      let transcript : AKETranscript G Nonce Mask Id := {
        context := p.context
        clientIdentity := rec.cleartextCredentials.clientIdentity
        ke1 := st.ke1
        serverIdentity := rec.cleartextCredentials.serverIdentity
        credentialResponse := ke2.credentialResponse
        serverNonce := ke2.authResponse.serverNonce
        serverPublicKeyshare := ke2.authResponse.serverPublicKeyshare
      }
      let keys := p.deriveKeys
        (st.clientEphemeralSk • ke2.authResponse.serverPublicKeyshare)
        (st.clientEphemeralSk • serverPk)
        (rec.clientPrivateKey • ke2.authResponse.serverPublicKeyshare)
        transcript
      ke2.authResponse.serverMac ≠ p.serverMacFn keys.km2 transcript) :
    generateKE3 p st clientId? serverId? ke2 = none := by
  simp only [generateKE3]
  split_ifs
  · rfl
  · simp only [hoprf, Option.bind_eq_bind, Option.bind_some, hdec]
    split_ifs
    · rfl
    · simp only [hrec, Option.bind_some, authClientFinalize]
      rw [ite_eq_right hmac]

/-- `serverFinish` aborts with `none` if and only if `ke3.clientMac ≠ st.expectedClientMac`. -/
@[simp, scoped grind =] theorem serverFinish_eq_none_iff [DecidableEq Tag]
    (st : ServerLoginState Key Tag) (ke3 : KE3 Tag) :
    serverFinish st ke3 = none ↔ ke3.clientMac ≠ st.expectedClientMac := by
  simp only [serverFinish, ite_eq_right_iff, reduceCtorEq, imp_false]

/-- `serverFinish` succeeds with `some k` iff `ke3.clientMac = st.expectedClientMac` and
`k = st.sessionKey`. -/
theorem serverFinish_eq_some_iff [DecidableEq Tag] (st : ServerLoginState Key Tag) (ke3 : KE3 Tag)
    (k : Key) :
    serverFinish st ke3 = some k ↔ ke3.clientMac = st.expectedClientMac ∧ k = st.sessionKey := by
  simp only [serverFinish]
  split_ifs with h <;> simp [h, eq_comm]

/-! ### End-to-end honest-run key agreement and export-key agreement (RFC 9807, Sections 5–6) -/

/-- Exact evaluation of `generateKE3` on an honest `generateKE2` response produced from the
client's registered `RegistrationRecord`. -/
private theorem generateKE3_honest_eq_some [Fact q.Prime] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce : Nonce)
    (rLogin clientEphSk serverEphSk : (ZMod q)ˣ)
    (hg : p.envelope.generator ≠ 0) (hpw : p.oprfH1 pw ≠ 0)
    (hkey : p.deriveOprfKey setup.oprfSeed credId ≠ 0) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∃ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag)
      (clientOut : ClientFinishOutput Key Tag),
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res ∧
      generateKE3 p ke1Res.state clientId? serverId? ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some clientOut.sessionKey ∧
      clientOut.exportKey = regOut.exportKey := by
  intro regOut
  have hbne : rLogin • p.oprfH1 pw ≠ 0 := (smul_ne_zero_iff_ne rLogin).mpr hpw
  have hServerPkNe : setup.serverPrivateKey • p.envelope.generator ≠ 0 :=
    (smul_ne_zero_iff_ne setup.serverPrivateKey).mpr hg
  have hServerEphNe : serverEphSk • p.envelope.generator ≠ 0 :=
    (smul_ne_zero_iff_ne serverEphSk).mpr hg
  have hoprfDo := RFC9497.finalize_blindEvaluate_eq_evaluate p.oprfH1 p.oprfH2 hkey pw rLogin
  simp only [RFC9497.blind, RFC9497.blindEvaluate, RFC9497.evaluate, ite_eq_right hpw,
    ite_eq_right hbne, Option.bind_eq_bind, Option.bind_some] at hoprfDo
  let ke1Res : KE1Result q G PW Nonce := {
    ke1 := ⟨⟨rLogin • p.oprfH1 pw⟩, ⟨clientNonce, clientEphSk • p.envelope.generator⟩⟩
    state := ⟨pw, rLogin, clientEphSk,
      ⟨⟨rLogin • p.oprfH1 pw⟩, ⟨clientNonce, clientEphSk • p.envelope.generator⟩⟩⟩ }
  have hke1 : generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res := by
    simp only [generateKE1, RFC9497.blind, ite_eq_right hpw, Option.map_some, ke1Res]
  have hguard2 : ¬ (p.deriveOprfKey setup.oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
      clientEphSk • p.envelope.generator = 0 ∨ regOut.record.clientPublicKey = 0) :=
    not_or.mpr ⟨hkey, not_or.mpr ⟨hg, not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr hg,
      (smul_ne_zero_iff_ne _).mpr hg⟩⟩⟩
  have hke2Some : (generateKE2 p serverId? setup.serverPrivateKey regOut.record credId
      setup.oprfSeed ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, generateKE2_eq_none_iff]
    exact not_or.mpr ⟨hkey, not_or.mpr ⟨hg, not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr hg,
      not_or.mpr ⟨(smul_ne_zero_iff_ne _).mpr hg, hbne⟩⟩⟩⟩
  obtain ⟨ke2Res, hke2⟩ := Option.isSome_iff_exists.mp hke2Some
  have hke2Def := hke2
  simp only [generateKE2, ite_eq_right hguard2, ke1Res, RFC9497.blindEvaluate, ite_eq_right hbne,
    Option.map_some, Option.some.injEq] at hke2Def
  refine ⟨ke1Res, ke2Res, ⟨⟨ke2Res.state.expectedClientMac⟩, ke2Res.state.sessionKey,
    regOut.exportKey⟩, hke1, hke2, ?_, by simp [serverFinish], rfl⟩
  rw [← hke2Def]
  simp only [generateKE3, authClientFinalize, ke1Res, ite_eq_right hServerEphNe, hoprfDo,
    Option.bind_eq_bind, Option.bind_some, regOut, idealRegistrationOutput,
    ServerSetup.serverPublicKey, createEnvelope_maskingKey, neg_add_cancel_left,
    p.decodeMasked_encodeMasked, ite_eq_right hServerPkNe, recoverEnvelope_createEnvelope,
    createEnvelope_clientPublicKey, createEnvelope_exportKey,
    smul_comm clientEphSk serverEphSk, smul_comm clientEphSk setup.serverPrivateKey,
    smul_comm _ serverEphSk, ↓reduceIte]

/-- **End-to-end honest-run key agreement and export-key agreement for OPAQUE-3DH
([BourdrezKrawczykLewiWood2025], Sections 5 and 6):** directly consuming
`RFC9497.finalize_blindEvaluate_eq_evaluate`, an honest registration followed by an honest 3-message
OPAQUE-3DH login with matching password `pw` succeeds at every step, establishes identical
`sessionKey` on client and server, and recovers the exact registration `exportKey` on the client. -/
theorem opaque_honest_key_agreement [Fact q.Prime] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (rReg rLogin clientEphSk serverEphSk : (ZMod q)ˣ)
    (envNonce maskingNonce clientNonce serverNonce : Nonce)
    (hg : p.envelope.generator ≠ 0) (hpw : p.oprfH1 pw ≠ 0)
    (hkey : p.deriveOprfKey setup.oprfSeed credId ≠ 0) :
    ∃ (regOut : RegistrationOutput G Nonce Key Tag)
      (ke1Res : KE1Result q G PW Nonce)
      (ke2Res : KE2Result G Nonce Mask Key Tag)
      (clientOut : ClientFinishOutput Key Tag),
      (do
        let req ← createRegistrationRequest p pw rReg
        let resp ← createRegistrationResponse p req (setup.serverPublicKey p.envelope.generator)
          credId setup.oprfSeed
        finalizeRegistrationRequest p pw rReg resp serverId? clientId? envNonce) = some regOut ∧
      generateKE1 p pw rLogin clientNonce clientEphSk = some ke1Res ∧
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res ∧
      generateKE3 p ke1Res.state clientId? serverId? ke2Res.ke2 = some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some clientOut.sessionKey ∧
      clientOut.exportKey = regOut.exportKey := by
  have hServerPkNe : setup.serverPrivateKey • p.envelope.generator ≠ 0 :=
    (smul_ne_zero_iff_ne setup.serverPrivateKey).mpr hg
  have hreg := finalizeRegistration_eq_some p pw rReg (setup.serverPublicKey p.envelope.generator)
    credId setup.oprfSeed serverId? clientId? envNonce hpw hkey hServerPkNe
  obtain ⟨ke1Res, ke2Res, clientOut, h1, h2, h3, h4, hexp⟩ :=
    generateKE3_honest_eq_some p setup pw credId serverId? clientId? envNonce maskingNonce
      clientNonce serverNonce rLogin clientEphSk serverEphSk hg hpw hkey
  exact ⟨_, ke1Res, ke2Res, clientOut, hreg, h1, h2, h3, h4, hexp⟩

/-! ### Deterministic wrong-password non-collision abort step & offline record verification -/

/-- Pointwise single-execution non-collision precondition for a login with `pw'` against an honest
registration record for `pw`.

This predicate constrains **only** the concrete unmasked `(serverPk', env')` and recovered `rec`
actually reached by `generateKE3` in this single execution (if `decodeMasked` returns `none`,
`serverPk' = 0`, or `recoverEnvelope` returns `none`, the condition holds automatically):
1. `deriveClientSk` does not collide between `(rpwd', env'.envelopeNonce)` and `(rpwd, envNonce)`;
2. when the resulting third 3DH group elements `dh3'` and `dh3` differ, `deriveKeys` yields
   distinct server MAC keys `km2' ≠ km2`;
3. when `km2' ≠ km2`, `serverMacFn` yields distinct tags on the client and server transcripts.

Unlike global injectivity on `deriveClientSk`, `deriveKeys`, or `serverMacFn` (unsatisfiable by
pigeonhole on fixed-output-length KDFs and MACs), this single-execution condition is satisfiable on
every compressing transcript-dependent RFC 9807 suite. Computational/ROM wrong-password abort
bounds remain open (`#18437`). -/
@[expose] def WrongPasswordNoCollision [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw pw' : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce : Nonce)
    (rLogin clientEphSk serverEphSk : (ZMod q)ˣ) : Prop :=
  let oprfKey := p.deriveOprfKey setup.oprfSeed credId
  let serverPk := setup.serverPublicKey p.envelope.generator
  let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
  let rpwd := p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw))
  let rpwd' := p.deriveRandomizedPwd (p.oprfH2 pw' (oprfKey • p.oprfH1 pw'))
  let maskedResp :=
    p.deriveMaskingPad regOut.record.maskingKey maskingNonce +
      p.encodeMasked serverPk regOut.record.envelope
  let pad' := p.deriveMaskingPad (p.envelope.deriveMaskingKey rpwd') maskingNonce
  ∀ serverPk' env' rec,
    p.decodeMasked (-pad' + maskedResp) = some (serverPk', env') →
    serverPk' ≠ 0 →
    recoverEnvelope p.envelope rpwd' serverPk' env' serverId? clientId? = some rec →
    let ke1 : KE1 G Nonce :=
      ⟨⟨rLogin • p.oprfH1 pw'⟩, ⟨clientNonce, clientEphSk • p.envelope.generator⟩⟩
    let credResp : CredentialResponse G Nonce Mask :=
      ⟨oprfKey • (rLogin • p.oprfH1 pw'), maskingNonce, maskedResp⟩
    let serverEphPk := serverEphSk • p.envelope.generator
    let credsServer := createCleartextCredentials p.envelope.encodePk serverPk
      regOut.record.clientPublicKey serverId? clientId?
    let tServer : AKETranscript G Nonce Mask Id :=
      ⟨p.context, credsServer.clientIdentity, ke1, credsServer.serverIdentity,
        credResp, serverNonce, serverEphPk⟩
    let tClient : AKETranscript G Nonce Mask Id :=
      ⟨p.context, rec.cleartextCredentials.clientIdentity, ke1,
        rec.cleartextCredentials.serverIdentity, credResp, serverNonce, serverEphPk⟩
    let dh1 := serverEphSk • (clientEphSk • p.envelope.generator)
    let dh2Server := setup.serverPrivateKey • (clientEphSk • p.envelope.generator)
    let dh2Client := clientEphSk • serverPk'
    let dh3Server := serverEphSk • regOut.record.clientPublicKey
    let dh3Client := rec.clientPrivateKey • serverEphPk
    let km2Server := (p.deriveKeys dh1 dh2Server dh3Server tServer).km2
    let km2Client := (p.deriveKeys dh1 dh2Client dh3Client tClient).km2
    p.envelope.deriveClientSk rpwd' env'.envelopeNonce ≠
      p.envelope.deriveClientSk rpwd envNonce ∧
    (dh3Client ≠ dh3Server → km2Client ≠ km2Server) ∧
    (km2Client ≠ km2Server → p.serverMacFn km2Client tClient ≠ p.serverMacFn km2Server tServer)

/-- **Deterministic single-execution non-collision abort step for `generateKE3` (a step toward
[BourdrezKrawczykLewiWood2025], Sections 4.1.3, 6.2.3, and 6.4.3, not a computational/ROM
wrong-password security proof):** if a client runs login with `pw'` against a `KE2` generated for
an honestly registered password `pw` and the concrete execution satisfies
`WrongPasswordNoCollision` (no collision on the single unmasked static key, `km2`, or `serverMac`
if unmasking and envelope recovery both succeed), then `generateKE3` aborts with `none`.
Equivalently, any successful `generateKE3` on `pw'` extracts a concrete static-key, `km2`, or
`serverMac` collision on that execution. Full computational/ROM KDF-PRF and MAC-unforgeability
abort security remains open (`#18437`). -/
theorem generateKE3_wrong_password_aborts_of_noCollision [Fact q.Prime] [DecidableEq G]
    [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (setup : ServerSetup q Key)
    (pw pw' : PW) (credId : CredId) (serverId? clientId? : Option Id)
    (envNonce maskingNonce clientNonce serverNonce : Nonce)
    (rLogin clientEphSk serverEphSk : (ZMod q)ˣ)
    (hNoColl : WrongPasswordNoCollision p setup pw pw' credId serverId? clientId?
      envNonce maskingNonce clientNonce serverNonce rLogin clientEphSk serverEphSk) :
    let regOut := idealRegistrationOutput p (p.deriveOprfKey setup.oprfSeed credId) pw
      (setup.serverPublicKey p.envelope.generator) serverId? clientId? envNonce
    ∀ (ke1Res : KE1Result q G PW Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 p pw' rLogin clientNonce clientEphSk = some ke1Res →
      generateKE2 p serverId? setup.serverPrivateKey regOut.record credId setup.oprfSeed
        ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk = some ke2Res →
      generateKE3 p ke1Res.state clientId? serverId? ke2Res.ke2 = none := by
  intro regOut ke1Res ke2Res h1 h2
  have hpw' : p.oprfH1 pw' ≠ 0 := fun h0 => by
    have hnone := (generateKE1_eq_none_iff p pw' rLogin clientNonce clientEphSk).mpr h0
    exact Option.some_ne_none ke1Res (h1.symm.trans hnone)
  have hnot2 : ¬ (p.deriveOprfKey setup.oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
      ke1Res.ke1.authRequest.clientPublicKeyshare = 0 ∨ regOut.record.clientPublicKey = 0 ∨
      ke1Res.ke1.credentialRequest.blindedMessage = 0) := fun h0 => by
    have hnone := (generateKE2_eq_none_iff p serverId? setup.serverPrivateKey regOut.record credId
      setup.oprfSeed ke1Res.ke1 clientId? maskingNonce serverNonce serverEphSk).mpr h0
    exact Option.some_ne_none ke2Res (h2.symm.trans hnone)
  simp only [not_or] at hnot2
  obtain ⟨hkey, hg, _, _, _⟩ := hnot2
  have hbne : rLogin • p.oprfH1 pw' ≠ 0 := (smul_ne_zero_iff_ne rLogin).mpr hpw'
  have hguard2 : ¬ (p.deriveOprfKey setup.oprfSeed credId = 0 ∨ p.envelope.generator = 0 ∨
      clientEphSk • p.envelope.generator = 0 ∨ regOut.record.clientPublicKey = 0) :=
    not_or.mpr ⟨hkey, not_or.mpr ⟨hg, not_or.mpr ⟨(smul_ne_zero_iff_ne clientEphSk).mpr hg,
      (smul_ne_zero_iff_ne _).mpr hg⟩⟩⟩
  simp only [generateKE1, RFC9497.blind, ite_eq_right hpw', Option.map_some,
    Option.some.injEq] at h1
  subst h1
  simp only [generateKE2, ite_eq_right hguard2, RFC9497.blindEvaluate, ite_eq_right hbne,
    Option.map_some, Option.some.injEq] at h2
  subst h2
  have hoprfDo := RFC9497.finalize_blindEvaluate_eq_evaluate p.oprfH1 p.oprfH2 hkey pw' rLogin
  simp only [RFC9497.blind, RFC9497.blindEvaluate, RFC9497.evaluate, ite_eq_right hpw',
    ite_eq_right hbne, Option.bind_eq_bind, Option.bind_some] at hoprfDo
  simp only [generateKE3, ite_eq_right ((smul_ne_zero_iff_ne serverEphSk).mpr hg), hoprfDo,
    Option.bind_eq_bind, Option.bind_some]
  cases hdec : p.decodeMasked _ with
  | none => rfl
  | some unmasked =>
    simp only [Option.bind_some]
    split_ifs with hzero
    · rfl
    · cases hrec : recoverEnvelope p.envelope _ unmasked.1 unmasked.2 serverId? clientId? with
      | none => rfl
      | some rec =>
        simp only [Option.bind_some, authClientFinalize]
        obtain ⟨hSkNe, hKm2, hSMac⟩ := hNoColl unmasked.1 unmasked.2 rec hdec hzero hrec
        have hrecSk : rec.clientPrivateKey =
            p.envelope.deriveClientSk
              (p.deriveRandomizedPwd
                (p.oprfH2 pw' (p.deriveOprfKey setup.oprfSeed credId • p.oprfH1 pw')))
              unmasked.2.envelopeNonce :=
          congrArg EnvelopeRecovery.clientPrivateKey
            ((recoverEnvelope_eq_some_iff ..).mp hrec).2
        have hdh3 : rec.clientPrivateKey • (serverEphSk • p.envelope.generator) ≠
            serverEphSk • regOut.record.clientPublicKey := by
          intro heq
          rw [smul_comm rec.clientPrivateKey serverEphSk] at heq
          have hpk : rec.clientPrivateKey • p.envelope.generator =
              regOut.record.clientPublicKey := by
            simpa only [inv_smul_smul] using congrArg (serverEphSk⁻¹ • ·) heq
          exact hSkNe (hrecSk ▸ Units.ext (smul_left_injective (ZMod q) hg hpk))
        rw [smul_comm clientEphSk serverEphSk]
        exact ite_eq_right (hSMac (hKm2 hdh3)).symm

/-- Offline verification check against a compromised `RegistrationRecord` using a known per-user
OPRF key `oprfKey`: evaluates RFC 9497 `evaluate`, derives `randomizedPwd`, and checks
`recoverEnvelope`, returning `true` iff envelope authentication succeeds. -/
@[expose] def offlineVerifyRecord [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (oprfKey : ZMod q) (serverPk : G)
    (record : RegistrationRecord G Nonce Key Tag) (serverId? clientId? : Option Id)
    (pwGuess : PW) : Bool :=
  match RFC9497.evaluate p.oprfH1 p.oprfH2 oprfKey pwGuess with
  | none => false
  | some oprfOut =>
    (recoverEnvelope p.envelope (p.deriveRandomizedPwd oprfOut) serverPk record.envelope
      serverId? clientId?).isSome

/-- `offlineVerifyRecord` accepts the registered password `pw` whenever `p.oprfH1 pw ≠ 0`. -/
@[simp, scoped grind =] theorem offlineVerifyRecord_honest_eq_true [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (oprfKey : ZMod q) (pw : PW)
    (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (hpw : p.oprfH1 pw ≠ 0) :
    offlineVerifyRecord p oprfKey serverPk
        (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
        serverId? clientId? pw = true := by
  simp only [offlineVerifyRecord, RFC9497.evaluate, ite_eq_right hpw, idealRegistrationOutput,
    recoverEnvelope_createEnvelope, Option.isSome_some]

/-- **Exact characterization of `offlineVerifyRecord` on an honest registration record:** without
assuming global MAC injectivity, `offlineVerifyRecord` accepts `pwGuess` if and only if
`p.oprfH1 pwGuess ≠ 0` and `pwGuess` produces the same `expectedEnvelopeTag` as `pw`. -/
theorem offlineVerifyRecord_honest_eq_true_iff [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (oprfKey : ZMod q) (pw pwGuess : PW)
    (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce) :
    offlineVerifyRecord p oprfKey serverPk
        (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
        serverId? clientId? pwGuess = true ↔
      p.oprfH1 pwGuess ≠ 0 ∧
        expectedEnvelopeTag p.envelope
            (p.deriveRandomizedPwd (p.oprfH2 pwGuess (oprfKey • p.oprfH1 pwGuess)))
            serverPk envNonce serverId? clientId? =
          expectedEnvelopeTag p.envelope
            (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
            serverPk envNonce serverId? clientId? := by
  by_cases hg : p.oprfH1 pwGuess = 0
  · simp [offlineVerifyRecord, RFC9497.evaluate, hg]
  · rw [offlineVerifyRecord, RFC9497.evaluate, ite_eq_right hg]
    simp only [idealRegistrationOutput, Option.isSome_iff_ne_none, ne_eq,
      recoverEnvelope_eq_none_iff, createEnvelope_envelopeNonce, createEnvelope_authTag, not_not,
      hg, not_false_eq_true, true_and]
    exact eq_comm

/-- `offlineVerifyRecord` returns `false` on any candidate password `pwGuess` whose
`expectedEnvelopeTag` differs from the registered password `pw`'s tag (without requiring global MAC
injectivity or `p.oprfH1 pw ≠ 0`). -/
theorem offlineVerifyRecord_eq_false_of_expectedTag_ne [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (oprfKey : ZMod q) (pw pwGuess : PW)
    (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (htag :
      expectedEnvelopeTag p.envelope
          (p.deriveRandomizedPwd (p.oprfH2 pwGuess (oprfKey • p.oprfH1 pwGuess)))
          serverPk envNonce serverId? clientId? ≠
        expectedEnvelopeTag p.envelope
          (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
          serverPk envNonce serverId? clientId?) :
    offlineVerifyRecord p oprfKey serverPk
        (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
        serverId? clientId? pwGuess = false :=
  Bool.eq_false_iff.mpr fun h =>
    htag ((offlineVerifyRecord_honest_eq_true_iff ..).mp h).2

end Protocol

end Cslib.Crypto.Protocols.PAKE.OPAQUE
