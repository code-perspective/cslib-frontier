/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseXX
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Pattern

/-!
# Algebraic Noise SymmetricState and Parametric Handshake Pattern Compiler

Formalizes the Noise Protocol Framework `CipherState`/`SymmetricState` algebra (`mixHash`,
`mixKey`, `mixKeyAndHash`, `encryptAndHashStatic`, `decryptAndHashStatic`, `encryptAndHashPayload`,
`decryptAndHashPayload`, `split`) and parametric `HandshakePattern` compiler generalizing
`CslibFrontier.Crypto.Protocols.Handshake.NoiseXX` to arbitrary validated Noise patterns
including `XX`, `IK`, `NK`, and WireGuard `IKpsk2` (T. Perrin, *The Noise Protocol Framework*,
Revision 34, July 2018, Sections 5, 7, and 9, locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.CompilerSymmetricState`: Noise `SymmetricState`
  extending `NoiseSymmetricState` with `cipherKey : Option K` and AEAD nonce counter `nonce : ℕ`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme`: fixed-parameter algebraic
  primitive suite over an additive `ZMod q`-module `G`, supporting `hkdf2`, `hkdf3` (for
  `MixKeyAndHash`), `splitOp`, and nonce-indexed AEAD ciphers; lifts any `NoiseXXScheme` via
  `NoiseCompilerScheme.ofNoiseXXScheme`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.WireToken`, `CompiledMessage`,
  `CompiledSession`, `PartyKeyState`, `HandshakeKeyBundle`, `HandshakeDHInputs`: typed wire
  transcripts, local party key slots, and DH-input views.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.runPattern`: interactive
  two-party Noise pattern compiler executing pre-messages and alternating `writeMessage` /
  `readMessage` flights with AEAD decryption checks.

## Main results

* `NoiseCompilerScheme.decryptAndHashStatic_encryptAndHashStatic` and
  `NoiseCompilerScheme.decryptAndHashPayload_encryptAndHashPayload`: exact AEAD `EncryptAndHash` /
  `DecryptAndHash` round-trip laws.
* `NoiseCompilerScheme.runPattern_noiseXX_eq_noiseXXScheme`: exact equality linking the
  parametric compiler on `noisePatternXX` back to `NoiseXXScheme.honestExec` in
  `CslibFrontier.Crypto.Protocols.Handshake.NoiseXX`.

## References

* T. Perrin, *The Noise Protocol Framework*, Revision 34, July 2018, Sections 5, 7, and 9
  (locator not verified).
* B. Dowling, P. Rösler, J. Schwenk, *Flexible Authenticated and Confidential Channel
  Establishment (fACCE): Analyzing the Noise Protocol Framework*, PKC 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake

/-! ### 1. SymmetricState, scheme specification, and wire messages -/

/-- Extended Noise `SymmetricState` pairing the core `(ck, h)` state (`NoiseSymmetricState`) with
the `CipherState` key (`Option K`) and AEAD nonce counter (`ℕ`). -/
structure CompilerSymmetricState (K D : Type) where
  /-- Core chaining key `ck` and running handshake hash `h` (reusing `NoiseSymmetricState`). -/
  core : NoiseSymmetricState K D
  /-- Current symmetric AEAD key `k` (`none` before the first `MixKey` or `MixKeyAndHash`). -/
  cipherKey : Option K
  /-- Nonce counter `n`, reset to `0` on `InitializeKey` and incremented after each encryption. -/
  nonce : ℕ
  deriving DecidableEq

/-- Fixed-parameter algebraic Noise primitive suite supporting arbitrary `HandshakePattern`s
(including PSK patterns via `hkdf3`). -/
structure NoiseCompilerScheme (G : Type) (q : ℕ) (K D PSK CTStatic CTEmpty : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Initial chaining key `ck₀ = H(protocol_name)`. -/
  initChainingKey : K
  /-- Initial handshake hash `h₀ = H(ck₀ || prologue)`. -/
  initHash : D
  /-- Transcript hash chaining step `H(h || data)`. -/
  mixHashOp : D → List Byte → D
  /-- Two-output HKDF chaining step `HKDF(ck, input) = (ck', temp_k)` for DH and PSK-mode `e`. -/
  hkdf2 : K → G → K × K
  /-- Three-output HKDF chaining step `HKDF(ck, psk) = (ck', temp_h, temp_k)` for
  `MixKeyAndHash` (Noise Rev 34 §5.2). -/
  hkdf3 : K → PSK → K × D × K
  /-- Final transport-key derivation `Split(ck) = (k₁, k₂)`. -/
  splitOp : K → K × K
  /-- AEAD encrypting a static public key `s ∈ G` with AD `h` and `ℕ` nonce counter. -/
  aeadStatic : NonceCipher K G D CTStatic ℕ
  /-- AEAD authenticating an empty handshake payload with AD `h` and `ℕ` nonce counter. -/
  aeadEmpty : NonceCipher K Unit D CTEmpty ℕ
  /-- Wire serializer for group elements. -/
  encodeGroup : G → List Byte
  /-- Wire serializer for digest values `temp_h` mixed by `MixKeyAndHash`. -/
  encodeDigest : D → List Byte
  /-- Wire serializer for encrypted static public keys. -/
  encodeCTStatic : CTStatic → List Byte
  /-- Wire serializer for encrypted empty payloads. -/
  encodeCTEmpty : CTEmpty → List Byte
  /-- Whether unkeyed empty payloads execute `MixHash([])` (`true` for Noise Rev 34 §5.3; `false`
  matches `NoiseXXScheme` in `NoiseXX.lean`). -/
  hashEmptyPlainPayload : Bool := true

/-- Lift any `NoiseXXScheme` (with dummy `Unit` PSK) into a `NoiseCompilerScheme` matching
`NoiseXXScheme`'s exact empty-payload hashing convention (`hashEmptyPlainPayload := false`). -/
@[expose] def NoiseCompilerScheme.ofNoiseXXScheme {G K D CTStatic CTEmpty : Type} {q : ℕ}
    (S : NoiseXXScheme G q K D CTStatic CTEmpty) :
    NoiseCompilerScheme G q K D Unit CTStatic CTEmpty where
  g := S.g
  initChainingKey := S.initChainingKey
  initHash := S.initHash
  mixHashOp := S.mixHashOp
  hkdf2 := S.hkdf2
  hkdf3 ck _ := (ck, S.initHash, ck)
  splitOp := S.splitOp
  aeadStatic := S.aeadStatic
  aeadEmpty := S.aeadEmpty
  encodeGroup := S.encodeGroup
  encodeDigest _ := []
  encodeCTStatic := S.encodeCTStatic
  encodeCTEmpty := S.encodeCTEmpty
  hashEmptyPlainPayload := false

/-- Single wire element transmitted inside a compiled Noise handshake flight. -/
inductive WireToken (G CTStatic : Type) where
  /-- Plaintext ephemeral public key `e`. -/
  | ephemeral (pk : G)
  /-- Unencrypted static public key `s` (when `cipherKey = none`). -/
  | staticPlain (pk : G)
  /-- AEAD-encrypted static public key `s` (when `cipherKey = some k`). -/
  | staticCipher (ct : CTStatic)
  deriving DecidableEq, Repr

/-- One compiled Noise handshake message on the wire: ordered key tokens plus optional encrypted
empty payload (`none` when unkeyed, `some ct` when keyed). -/
structure CompiledMessage (G CTStatic CTEmpty : Type) where
  /-- Wire key elements emitted in token order. -/
  wireTokens : List (WireToken G CTStatic)
  /-- Encrypted empty payload when the cipher state is keyed, or `none` when unkeyed. -/
  payload : Option CTEmpty
  deriving DecidableEq, Repr

/-- Completed session output of a parametric Noise handshake execution. -/
structure CompiledSession (G K D : Type) where
  /-- Learned remote static public key, if any. -/
  peerStatic : Option G
  /-- Learned remote ephemeral public key, if any. -/
  peerEphemeral : Option G
  /-- Final chaining key `ck` prior to `Split`. -/
  chainingKey : K
  /-- Final handshake transcript hash `h`. -/
  handshakeHash : D
  /-- Split transport key pair `(k₁, k₂)`. -/
  transportKeys : K × K
  deriving DecidableEq, Repr

/-- Local key slots maintained by one party during a parametric Noise handshake. -/
structure PartyKeyState (G : Type) (q : ℕ) where
  /-- Local static private scalar `s`. -/
  sPriv : ZMod q
  /-- Local ephemeral private scalar `e`. -/
  ePriv : ZMod q
  /-- Known remote static public key `rs`, if established by pre-message or flight. -/
  rsPub : Option G
  /-- Known remote ephemeral public key `re`, if established by pre-message or flight. -/
  rePub : Option G
  deriving DecidableEq

/-- Full private key bundle for an honest parametric Noise handshake run. -/
structure HandshakeKeyBundle (q : ℕ) (PSK : Type) where
  /-- Initiator static private scalar `s_i`. -/
  sI : ZMod q
  /-- Responder static private scalar `s_r`. -/
  sR : ZMod q
  /-- Initiator ephemeral private scalar `e_i`. -/
  eI : ZMod q
  /-- Responder ephemeral private scalar `e_r`. -/
  eR : ZMod q
  /-- Pre-shared symmetric key `psk`. -/
  psk : PSK
  deriving DecidableEq

/-- Public-key and precomputed DH/PSK input bundle for schedule-driven compilation and
reductions. -/
structure HandshakeDHInputs (G PSK : Type) where
  /-- Initiator static public key `S_i`. -/
  sIPub : G
  /-- Responder static public key `S_r`. -/
  sRPub : G
  /-- Initiator ephemeral public key `E_i`. -/
  eIPub : G
  /-- Responder ephemeral public key `E_r`. -/
  eRPub : G
  /-- Ephemeral-ephemeral shared point `ee`. -/
  dhEE : G
  /-- Initiator-ephemeral / responder-static shared point `es`. -/
  dhES : G
  /-- Initiator-static / responder-ephemeral shared point `se`. -/
  dhSE : G
  /-- Static-static shared point `ss`. -/
  dhSS : G
  /-- Pre-shared symmetric key `psk`. -/
  psk : PSK
  deriving DecidableEq, Repr

/-- Construct honest `HandshakeDHInputs` from scalars `(sI, sR, eI, eR)` and `psk`. -/
@[expose] def HandshakeDHInputs.ofScalars {G PSK : Type} {q : ℕ} [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (keys : HandshakeKeyBundle q PSK) :
    HandshakeDHInputs G PSK where
  sIPub := keys.sI • g
  sRPub := keys.sR • g
  eIPub := keys.eI • g
  eRPub := keys.eR • g
  dhEE := (keys.eI * keys.eR) • g
  dhES := (keys.eI * keys.sR) • g
  dhSE := (keys.sI * keys.eR) • g
  dhSS := (keys.sI * keys.sR) • g
  psk := keys.psk

/-- Extract the group-element input corresponding to a non-PSK `MixEvent`. -/
@[expose] def HandshakeDHInputs.mixGroupInput {G PSK : Type} (inp : HandshakeDHInputs G PSK) :
    MixEvent → G
  | .dhEE => inp.dhEE
  | .dhES => inp.dhES
  | .dhSE => inp.dhSE
  | .dhSS => inp.dhSS
  | .ephemInit => inp.eIPub
  | .ephemResp => inp.eRPub
  | .psk => inp.dhEE

/-- Outcome of running the interactive two-party parametric Noise compiler on a pattern `p`. -/
structure CompiledRunOutcome (G K D CTStatic CTEmpty : Type) where
  /-- Initiator completed session (`none` if any read/decryption check failed). -/
  initSession : Option (CompiledSession G K D)
  /-- Responder completed session (`none` if any read/decryption check failed). -/
  respSession : Option (CompiledSession G K D)
  /-- Wire transcript produced by the completed flights. -/
  transcript : List (CompiledMessage G CTStatic CTEmpty)
  deriving DecidableEq, Repr

/-! ### 2. Algebraic `SymmetricState` operations and round-trip API -/

namespace NoiseCompilerScheme

section AlgebraicOps

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Initial symmetric state before pre-messages: `ck₀`, `h₀`, no cipher key, nonce `0`. -/
@[expose] def initState : CompilerSymmetricState K D :=
  ⟨⟨S.initChainingKey, S.initHash⟩, none, 0⟩

/-- `MixHash(data)`: update `h ← H(h || data)`, preserving `ck`, `cipherKey`, and `nonce`. -/
@[expose] def mixHash (st : CompilerSymmetricState K D) (data : List Byte) :
    CompilerSymmetricState K D :=
  ⟨⟨st.core.chainingKey, S.mixHashOp st.core.handshakeHash data⟩, st.cipherKey, st.nonce⟩

/-- `MixKey(input)`: compute `(ck', temp_k) = hkdf2 ck input`, set `ck ← ck'`,
`cipherKey ← some temp_k`, and reset `nonce ← 0`. -/
@[expose] def mixKey (st : CompilerSymmetricState K D) (x : G) : CompilerSymmetricState K D :=
  let (ck', tempK) := S.hkdf2 st.core.chainingKey x
  ⟨⟨ck', st.core.handshakeHash⟩, some tempK, 0⟩

/-- `MixKeyAndHash(psk)` (Noise Rev 34 §5.2): compute `(ck', temp_h, temp_k) = hkdf3 ck psk`,
update `ck ← ck'`, `h ← H(h || encodeDigest temp_h)`, `cipherKey ← some temp_k`, `nonce ← 0`. -/
@[expose] def mixKeyAndHash (st : CompilerSymmetricState K D) (psk : PSK) :
    CompilerSymmetricState K D :=
  let (ck', tempH, tempK) := S.hkdf3 st.core.chainingKey psk
  ⟨⟨ck', S.mixHashOp st.core.handshakeHash (S.encodeDigest tempH)⟩, some tempK, 0⟩

/-- `EncryptAndHash` for a static public key `sPub : G`: encrypts via `aeadStatic` and increments
`nonce` when `cipherKey = some k`, or sends plaintext when `cipherKey = none`; always mixes the
transmitted wire bytes into `h`. -/
@[expose] def encryptAndHashStatic (st : CompilerSymmetricState K D) (sPub : G) :
    WireToken G CTStatic × CompilerSymmetricState K D :=
  match st.cipherKey with
  | none =>
    (.staticPlain sPub, S.mixHash st (S.encodeGroup sPub))
  | some k =>
    let ct := S.aeadStatic.encrypt k sPub st.core.handshakeHash st.nonce
    let st' : CompilerSymmetricState K D :=
      ⟨⟨st.core.chainingKey, S.mixHashOp st.core.handshakeHash (S.encodeCTStatic ct)⟩,
        some k, st.nonce + 1⟩
    (.staticCipher ct, st')

/-- `DecryptAndHash` for a static public key wire token: inverse of `encryptAndHashStatic`. -/
@[expose] def decryptAndHashStatic (st : CompilerSymmetricState K D)
    (wt : WireToken G CTStatic) : Option (G × CompilerSymmetricState K D) :=
  match st.cipherKey, wt with
  | none, .staticPlain sPub =>
    some (sPub, S.mixHash st (S.encodeGroup sPub))
  | some k, .staticCipher ct =>
    match S.aeadStatic.decrypt k ct st.core.handshakeHash st.nonce with
    | none => none
    | some sPub =>
      let st' : CompilerSymmetricState K D :=
        ⟨⟨st.core.chainingKey, S.mixHashOp st.core.handshakeHash (S.encodeCTStatic ct)⟩,
          some k, st.nonce + 1⟩
      some (sPub, st')
  | _, _ => none

/-- `EncryptAndHash` for an empty flight payload: authenticates `()` with `aeadEmpty` when keyed,
or emits `none` (optionally calling `MixHash([])` per `S.hashEmptyPlainPayload`) when unkeyed. -/
@[expose] def encryptAndHashPayload (st : CompilerSymmetricState K D) :
    Option CTEmpty × CompilerSymmetricState K D :=
  match st.cipherKey with
  | none =>
    let st' := if S.hashEmptyPlainPayload then S.mixHash st [] else st
    (none, st')
  | some k =>
    let ct := S.aeadEmpty.encrypt k () st.core.handshakeHash st.nonce
    let st' : CompilerSymmetricState K D :=
      ⟨⟨st.core.chainingKey, S.mixHashOp st.core.handshakeHash (S.encodeCTEmpty ct)⟩,
        some k, st.nonce + 1⟩
    (some ct, st')

/-- `DecryptAndHash` for an empty flight payload: inverse of `encryptAndHashPayload`. -/
@[expose] def decryptAndHashPayload (st : CompilerSymmetricState K D)
    (payload : Option CTEmpty) : Option (CompilerSymmetricState K D) :=
  match st.cipherKey, payload with
  | none, none =>
    some (if S.hashEmptyPlainPayload then S.mixHash st [] else st)
  | some k, some ct =>
    match S.aeadEmpty.decrypt k ct st.core.handshakeHash st.nonce with
    | none => none
    | some () =>
      some ⟨⟨st.core.chainingKey, S.mixHashOp st.core.handshakeHash (S.encodeCTEmpty ct)⟩,
        some k, st.nonce + 1⟩
  | _, _ => none

/-- `Split()`: derive transport keys `(k₁, k₂) = splitOp ck`. -/
@[expose] def split (st : CompilerSymmetricState K D) : K × K :=
  S.splitOp st.core.chainingKey

/-- `mixHash` preserves the chaining key. -/
@[simp, scoped grind =] theorem mixHash_chainingKey (st : CompilerSymmetricState K D)
    (data : List Byte) : (S.mixHash st data).core.chainingKey = st.core.chainingKey := rfl

/-- `mixHash` preserves `cipherKey`. -/
@[simp, scoped grind =] theorem mixHash_cipherKey (st : CompilerSymmetricState K D)
    (data : List Byte) : (S.mixHash st data).cipherKey = st.cipherKey := rfl

/-- `mixHash` preserves `nonce`. -/
@[simp, scoped grind =] theorem mixHash_nonce (st : CompilerSymmetricState K D)
    (data : List Byte) : (S.mixHash st data).nonce = st.nonce := rfl

/-- `mixKey` preserves the handshake hash. -/
@[simp, scoped grind =] theorem mixKey_handshakeHash (st : CompilerSymmetricState K D) (x : G) :
    (S.mixKey st x).core.handshakeHash = st.core.handshakeHash := rfl

/-- `mixKey` resets `nonce` to `0`. -/
@[simp, scoped grind =] theorem mixKey_nonce (st : CompilerSymmetricState K D) (x : G) :
    (S.mixKey st x).nonce = 0 := rfl

/-- `mixKeyAndHash` resets `nonce` to `0`. -/
@[simp, scoped grind =] theorem mixKeyAndHash_nonce (st : CompilerSymmetricState K D) (psk : PSK) :
    (S.mixKeyAndHash st psk).nonce = 0 := rfl

/-- `encryptAndHashStatic` preserves the chaining key. -/
@[simp, scoped grind =] theorem encryptAndHashStatic_chainingKey
    (st : CompilerSymmetricState K D) (sPub : G) :
    (S.encryptAndHashStatic st sPub).2.core.chainingKey = st.core.chainingKey := by
  cases hk : st.cipherKey <;> simp [encryptAndHashStatic, hk]

/-- `encryptAndHashPayload` preserves the chaining key. -/
@[simp, scoped grind =] theorem encryptAndHashPayload_chainingKey
    (st : CompilerSymmetricState K D) :
    (S.encryptAndHashPayload st).2.core.chainingKey = st.core.chainingKey := by
  cases hk : st.cipherKey <;> cases hp : S.hashEmptyPlainPayload <;>
    simp [encryptAndHashPayload, hk, hp]

/-- Round-trip law for `encryptAndHashStatic` / `decryptAndHashStatic` under `aeadStatic.Correct`.
-/
@[simp, scoped grind =] theorem decryptAndHashStatic_encryptAndHashStatic
    (hS : S.aeadStatic.Correct) (st : CompilerSymmetricState K D) (sPub : G) :
    S.decryptAndHashStatic st (S.encryptAndHashStatic st sPub).1 =
      some (sPub, (S.encryptAndHashStatic st sPub).2) := by
  cases hk : st.cipherKey <;> simp [encryptAndHashStatic, decryptAndHashStatic, hk, hS _ _ _ _]

/-- Round-trip law for `encryptAndHashPayload` / `decryptAndHashPayload` under `aeadEmpty.Correct`.
-/
@[simp, scoped grind =] theorem decryptAndHashPayload_encryptAndHashPayload
    (hE : S.aeadEmpty.Correct) (st : CompilerSymmetricState K D) :
    S.decryptAndHashPayload st (S.encryptAndHashPayload st).1 =
      some (S.encryptAndHashPayload st).2 := by
  cases hk : st.cipherKey <;> simp [encryptAndHashPayload, decryptAndHashPayload, hk, hE _ _ _ _]

/-- Apply a single `MixEvent` directly from `HandshakeDHInputs`. -/
@[expose] def applyMixEvent (inp : HandshakeDHInputs G PSK) (ev : MixEvent)
    (st : CompilerSymmetricState K D) : CompilerSymmetricState K D :=
  match ev with
  | .psk => S.mixKeyAndHash st inp.psk
  | _ => S.mixKey st (inp.mixGroupInput ev)

/-- Apply a triple override `(ck', tempH, tempK)` at a `MixEvent` (`tempH` is mixed only for
`.psk`, matching `mixKeyAndHash` vs `mixKey`). -/
@[expose] def applyOverride (ev : MixEvent) (st : CompilerSymmetricState K D)
    (out : K × D × K) : CompilerSymmetricState K D :=
  let (ck', tempH, tempK) := out
  match ev with
  | .psk =>
    ⟨⟨ck', S.mixHashOp st.core.handshakeHash (S.encodeDigest tempH)⟩, some tempK, 0⟩
  | _ =>
    ⟨⟨ck', st.core.handshakeHash⟩, some tempK, 0⟩

/-- Real triple output `(ck', tempH, tempK)` produced by `S` at a `MixEvent` from chaining key `ck`
(with dummy `initHash` for non-PSK events). -/
@[expose] def realMixTriple (inp : HandshakeDHInputs G PSK) (ev : MixEvent) (ck : K) :
    K × D × K :=
  match ev with
  | .psk => S.hkdf3 ck inp.psk
  | _ =>
    let (ck', tempK) := S.hkdf2 ck (inp.mixGroupInput ev)
    (ck', S.initHash, tempK)

/-- Applying `applyOverride` to `realMixTriple` reproduces `applyMixEvent` identically. -/
@[simp, scoped grind =] theorem applyOverride_realMixTriple (inp : HandshakeDHInputs G PSK)
    (ev : MixEvent) (st : CompilerSymmetricState K D) :
    S.applyOverride ev st (S.realMixTriple inp ev st.core.chainingKey) =
      S.applyMixEvent inp ev st := by
  cases ev <;> rfl

/-- Applying `applyOverride` to `(ck', th', k')` yields `chainingKey = ck'`. -/
@[simp, scoped grind =] theorem applyOverride_chainingKey (ev : MixEvent)
    (st : CompilerSymmetricState K D) (out : K × D × K) :
    (S.applyOverride ev st out).core.chainingKey = out.1 := by
  cases ev <;> rfl

/-- Applying `applyOverride` ignores `st.core.chainingKey`. -/
theorem applyOverride_congr_sym (ev : MixEvent) {st₁ st₂ : CompilerSymmetricState K D}
    (hh : st₁.core.handshakeHash = st₂.core.handshakeHash) (out : K × D × K) :
    S.applyOverride ev st₁ out = S.applyOverride ev st₂ out := by
  cases ev <;> simp only [applyOverride, hh]

/-- Process one pre-message token into the initial symmetric state (Noise Rev 34 §§5.3, 9.2):
`MixHash(pk)`, followed by `MixKey(ePub)` on `.e` whenever `isPSK = true`. -/
@[expose] def mixPreToken (isPSK : Bool) (ePub sPub : G) (st : CompilerSymmetricState K D) :
    PreMessageToken → CompilerSymmetricState K D
  | .e =>
    let st₁ := S.mixHash st (S.encodeGroup ePub)
    if isPSK then S.mixKey st₁ ePub else st₁
  | .s => S.mixHash st (S.encodeGroup sPub)

/-- Initialize `SymmetricState` by mixing initiator then responder pre-messages
(Noise Rev 34 §§5.3, 9.2). -/
@[expose] def initPreMessagesState (p : HandshakePattern) (inp : HandshakeDHInputs G PSK) :
    CompilerSymmetricState K D :=
  let st₁ := p.initPreMessages.foldl (S.mixPreToken p.isPSK inp.eIPub inp.sIPub) S.initState
  p.respPreMessages.foldl (S.mixPreToken p.isPSK inp.eRPub inp.sRPub) st₁

end AlgebraicOps

/-! ### 3. Interactive two-party Noise pattern compiler (`runPattern`) -/

section InteractiveCompiler

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Sender-side compilation of one `NoiseToken`, emitting wire tokens (if any) and updating the
sender's `CompilerSymmetricState`. -/
@[expose] def writeToken (isPSK : Bool) (sender : HandshakeRole) (psk : PSK)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D) :
    NoiseToken → Option (List (WireToken G CTStatic) × CompilerSymmetricState K D)
  | .e =>
    let ePub := ks.ePriv • S.g
    let st₁ := S.mixHash st (S.encodeGroup ePub)
    let st₂ := if isPSK then S.mixKey st₁ ePub else st₁
    some ([.ephemeral ePub], st₂)
  | .s =>
    let (wt, st') := S.encryptAndHashStatic st (ks.sPriv • S.g)
    some ([wt], st')
  | .ee => ks.rePub.map fun re => ([], S.mixKey st (ks.ePriv • re))
  | .es =>
    match sender with
    | .initiator => ks.rsPub.map fun rs => ([], S.mixKey st (ks.ePriv • rs))
    | .responder => ks.rePub.map fun re => ([], S.mixKey st (ks.sPriv • re))
  | .se =>
    match sender with
    | .initiator => ks.rePub.map fun re => ([], S.mixKey st (ks.sPriv • re))
    | .responder => ks.rsPub.map fun rs => ([], S.mixKey st (ks.ePriv • rs))
  | .ss => ks.rsPub.map fun rs => ([], S.mixKey st (ks.sPriv • rs))
  | .psk => some ([], S.mixKeyAndHash st psk)

/-- Receiver-side processing of one `NoiseToken`, consuming wire elements in token order, updating
remote key slots and `CompilerSymmetricState`, and returning `none` on wire or AEAD failure. -/
@[expose] def readToken (isPSK : Bool) (sender : HandshakeRole) (psk : PSK)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D)
    (wire : List (WireToken G CTStatic)) :
    NoiseToken → Option (List (WireToken G CTStatic) × PartyKeyState G q ×
      CompilerSymmetricState K D)
  | .e =>
    match wire with
    | .ephemeral re :: rest =>
      let st₁ := S.mixHash st (S.encodeGroup re)
      let st₂ := if isPSK then S.mixKey st₁ re else st₁
      some (rest, { ks with rePub := some re }, st₂)
    | _ => none
  | .s =>
    match wire with
    | wt :: rest =>
      (S.decryptAndHashStatic st wt).map fun (rs, st') =>
        (rest, { ks with rsPub := some rs }, st')
    | [] => none
  | .ee => ks.rePub.map fun re => (wire, ks, S.mixKey st (ks.ePriv • re))
  | .es =>
    match sender with
    | .initiator => ks.rePub.map fun re => (wire, ks, S.mixKey st (ks.sPriv • re))
    | .responder => ks.rsPub.map fun rs => (wire, ks, S.mixKey st (ks.ePriv • rs))
  | .se =>
    match sender with
    | .initiator => ks.rsPub.map fun rs => (wire, ks, S.mixKey st (ks.ePriv • rs))
    | .responder => ks.rePub.map fun re => (wire, ks, S.mixKey st (ks.sPriv • re))
  | .ss => ks.rsPub.map fun rs => (wire, ks, S.mixKey st (ks.sPriv • rs))
  | .psk => some (wire, ks, S.mixKeyAndHash st psk)

/-- Sender-side token-list fold for a single flight. -/
@[expose] def writeTokens (isPSK : Bool) (sender : HandshakeRole) (psk : PSK)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D) :
    List NoiseToken → Option (List (WireToken G CTStatic) × CompilerSymmetricState K D)
  | [] => some ([], st)
  | t :: ts =>
    (S.writeToken isPSK sender psk ks st t).bind fun (w₁, st₁) =>
      (writeTokens isPSK sender psk ks st₁ ts).map fun (w₂, st₂) =>
        (w₁ ++ w₂, st₂)

/-- Receiver-side token-list fold for a single flight. -/
@[expose] def readTokens (isPSK : Bool) (sender : HandshakeRole) (psk : PSK)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D)
    (wire : List (WireToken G CTStatic)) :
    List NoiseToken → Option (List (WireToken G CTStatic) × PartyKeyState G q ×
      CompilerSymmetricState K D)
  | [] => some (wire, ks, st)
  | t :: ts =>
    (S.readToken isPSK sender psk ks st wire t).bind fun (wire₁, ks₁, st₁) =>
      readTokens isPSK sender psk ks₁ st₁ wire₁ ts

/-- Compile and emit one complete handshake message `m` (tokens followed by empty payload). -/
@[expose] def writeMessage (isPSK : Bool) (psk : PSK) (m : MessagePattern)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D) :
    Option (CompiledMessage G CTStatic CTEmpty × CompilerSymmetricState K D) :=
  (S.writeTokens isPSK m.sender psk ks st m.tokens).map fun (wire, st₁) =>
    let (pl, st₂) := S.encryptAndHashPayload st₁
    (⟨wire, pl⟩, st₂)

/-- Process and authenticate one complete handshake message `m` (exact wire consumption plus empty
payload verification). -/
@[expose] def readMessage (isPSK : Bool) (psk : PSK) (m : MessagePattern)
    (ks : PartyKeyState G q) (st : CompilerSymmetricState K D)
    (msg : CompiledMessage G CTStatic CTEmpty) :
    Option (PartyKeyState G q × CompilerSymmetricState K D) :=
  (S.readTokens isPSK m.sender psk ks st msg.wireTokens m.tokens).bind fun (rem, ks₁, st₁) =>
    if rem.isEmpty then
      (S.decryptAndHashPayload st₁ msg.payload).map fun st₂ => (ks₁, st₂)
    else
      none

/-- Execute a list of alternating handshake messages between initiator and responder. -/
@[expose] def runMessages (isPSK : Bool) (psk : PSK) :
    List MessagePattern → PartyKeyState G q → CompilerSymmetricState K D →
    PartyKeyState G q → CompilerSymmetricState K D →
    Option (List (CompiledMessage G CTStatic CTEmpty) ×
      PartyKeyState G q × CompilerSymmetricState K D ×
      PartyKeyState G q × CompilerSymmetricState K D)
  | [], ksI, stI, ksR, stR => some ([], ksI, stI, ksR, stR)
  | m :: ms, ksI, stI, ksR, stR =>
    match m.sender with
    | .initiator =>
      (S.writeMessage isPSK psk m ksI stI).bind fun (msg, stI') =>
        (S.readMessage isPSK psk m ksR stR msg).bind fun (ksR', stR') =>
          (runMessages isPSK psk ms ksI stI' ksR' stR').map
            fun (tr, ksIf, stIf, ksRf, stRf) =>
              (msg :: tr, ksIf, stIf, ksRf, stRf)
    | .responder =>
      (S.writeMessage isPSK psk m ksR stR).bind fun (msg, stR') =>
        (S.readMessage isPSK psk m ksI stI msg).bind fun (ksI', stI') =>
          (runMessages isPSK psk ms ksI' stI' ksR stR').map
            fun (tr, ksIf, stIf, ksRf, stRf) =>
              (msg :: tr, ksIf, stIf, ksRf, stRf)

/-- Full interactive execution of any `HandshakePattern` `p` on honest key bundle `keys`. -/
@[expose] def runPattern (p : HandshakePattern) (keys : HandshakeKeyBundle q PSK) :
    CompiledRunOutcome G K D CTStatic CTEmpty :=
  let inp := HandshakeDHInputs.ofScalars S.g keys
  let st₀ := S.initPreMessagesState p inp
  let ksI₀ : PartyKeyState G q :=
    ⟨keys.sI, keys.eI,
      if p.respPreMessages.contains .s then some inp.sRPub else none,
      if p.respPreMessages.contains .e then some inp.eRPub else none⟩
  let ksR₀ : PartyKeyState G q :=
    ⟨keys.sR, keys.eR,
      if p.initPreMessages.contains .s then some inp.sIPub else none,
      if p.initPreMessages.contains .e then some inp.eIPub else none⟩
  match S.runMessages p.isPSK keys.psk p.messages ksI₀ st₀ ksR₀ st₀ with
  | none => ⟨none, none, []⟩
  | some (tr, ksIf, stIf, ksRf, stRf) =>
    ⟨some ⟨ksIf.rsPub, ksIf.rePub, stIf.core.chainingKey, stIf.core.handshakeHash, S.split stIf⟩,
     some ⟨ksRf.rsPub, ksRf.rePub, stRf.core.chainingKey, stRf.core.handshakeHash, S.split stRf⟩,
     tr⟩

/-- **Exact linkage to `NoiseXXScheme` (`runPattern_noiseXX_eq_noiseXXScheme`)**: executing the
parametric compiler on `NoiseCompilerScheme.ofNoiseXXScheme S` and `noisePatternXX` derives the
exact same initiator/responder peer static keys, final handshake hash, and split transport keys as
`NoiseXXScheme.honestExec` in `CslibFrontier.Crypto.Protocols.Handshake.NoiseXX`. -/
theorem runPattern_noiseXX_eq_noiseXXScheme {G K D CTStatic CTEmpty : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (S : NoiseXXScheme G q K D CTStatic CTEmpty)
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI sR eI eR : ZMod q) :
    let comp := (NoiseCompilerScheme.ofNoiseXXScheme S).runPattern noisePatternXX
      ⟨sI, sR, eI, eR, ()⟩
    let orig := S.honestExec sI sR eI eR
    ∃ cI cR oI oR,
      comp.initSession = some cI ∧
      comp.respSession = some cR ∧
      orig.initSession = some oI ∧
      orig.respSession = some oR ∧
      cI.peerStatic = some oI.peerStatic ∧
      cR.peerStatic = some oR.peerStatic ∧
      cI.handshakeHash = oI.handshakeHash ∧
      cI.transportKeys = oI.transportKeys := by
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  dsimp only [NonceCipher.Correct] at hS hE
  simp [runPattern, NoiseCompilerScheme.ofNoiseXXScheme, noisePatternXX,
    initPreMessagesState, initState, runMessages, writeMessage, readMessage, writeTokens,
    readTokens, writeToken, readToken, encryptAndHashStatic, decryptAndHashStatic,
    encryptAndHashPayload, decryptAndHashPayload, mixHash, mixKey, split,
    NoiseXXScheme.honestExec, NoiseXXScheme.init1, NoiseXXScheme.resp1, NoiseXXScheme.init2,
    NoiseXXScheme.resp2, NoiseXXScheme.mixHash, NoiseXXScheme.mixKey, NoiseXXScheme.split,
    NoiseXXScheme.initState, HandshakeDHInputs.ofScalars, hcomm eI eR, hcomm eI sR, hcomm eR sI,
    hS, hE]

end InteractiveCompiler

end NoiseCompilerScheme

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
