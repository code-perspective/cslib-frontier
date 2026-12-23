/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Parametric Noise Protocol Handshake Patterns and Security Profiles

Syntax, key-availability validation, key-mixing schedules, and structural security-grade predicates
for the Noise Protocol Framework (T. Perrin, *The Noise Protocol Framework*, Revision 34, July 2018,
Sections 7 and 9, locator not verified; WireGuard `Noise_IKpsk2`, J. Donenfeld, NDSS 2017, locator
not verified).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseToken`: the seven Noise message tokens
  (`e`, `s`, `ee`, `es`, `se`, `ss`, `psk`).
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.PreMessageToken`, `HandshakeRole`,
  `MessagePattern`, `HandshakePattern`: pattern representation covering pre-messages, alternating
  message token lists, and PSK mode (`isPSK`).
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.MixEvent`: ordered key-mixing events (`dhEE`,
  `dhES`, `dhSE`, `dhSS`, `psk`, plus PSK-mode ephemeral mixing `ephemInit`, `ephemResp`).
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.noisePatternXX`, `noisePatternIK`,
  `noisePatternNK`, `noisePatternIKpsk2`, `noisePatternIKNoEE`: canonical `XX`, `IK`, `NK`,
  WireGuard `IKpsk2`, and ablated `IK` (omitting `ee`) handshake patterns.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.KeyAvailability`,
  `HandshakePattern.validHandshake`: executable key-availability and PSK-consistency validator.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseSecurityProfile`,
  `HandshakePattern.securityProfile`: decidable coarse post-handshake / transport-key structural
  security summary (returning `none` on invalid patterns) covering forward secrecy,
  initiator/responder authentication, initiator/responder KCI key secrecy, secret-keyed static-key
  encryption, and post-PSK transport-key confidentiality.

## Main results

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.HandshakePattern.hasToken_eq_true_iff`:
  equivalence between `hasToken` and membership in `allTokens`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.validHandshake_canonical`: kernel-checked
  validity of `XX`, `IK`, `NK`, `IKpsk2`, and `IKNoEE`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.securityProfile_XX`, `securityProfile_IK`,
  `securityProfile_NK`, `securityProfile_IKpsk2`, `securityProfile_IKNoEE`: exact security-grade
  characterizations for the canonical and ablated patterns.

## References

* T. Perrin, *The Noise Protocol Framework*, Revision 34, July 2018, Sections 7 and 9
  (locator not verified).
* B. Dowling, P. Rösler, J. Schwenk, *Flexible Authenticated and Confidential Channel
  Establishment (fACCE): Analyzing the Noise Protocol Framework*, PKC 2019 (locator not verified).
* J. A. Donenfeld, *WireGuard: Next Generation Kernel Network Tunnel*, NDSS 2017
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler

/-- Atomic token appearing inside a Noise handshake message pattern (Noise Rev 34 §7.1, §9.2). -/
inductive NoiseToken where
  /-- Transmit or read an ephemeral public key (`MixHash(e)`, and `MixKey(e)` in PSK mode). -/
  | e
  /-- Transmit or read a static public key (`EncryptAndHash` if keyed, else plaintext `MixHash`). -/
  | s
  /-- Ephemeral-ephemeral Diffie–Hellman (`MixKey(DH(e_i, e_r))`). -/
  | ee
  /-- Initiator-ephemeral / responder-static Diffie–Hellman (`MixKey(DH(e_i, s_r))`). -/
  | es
  /-- Initiator-static / responder-ephemeral Diffie–Hellman (`MixKey(DH(s_i, e_r))`). -/
  | se
  /-- Static-static Diffie–Hellman (`MixKey(DH(s_i, s_r))`). -/
  | ss
  /-- Pre-shared symmetric key mixing (`MixKeyAndHash(psk)`). -/
  | psk
  deriving DecidableEq, Repr

/-- Token appearing in a Noise pre-message pattern (Noise Rev 34 §7.1: `e` or `s` only). -/
inductive PreMessageToken where
  /-- Pre-shared ephemeral public key mixed into the initial handshake hash (and into the
  chaining key via `MixKey(e)` in PSK mode per Noise Rev 34 §9.2). -/
  | e
  /-- Pre-known static public key mixed into the initial handshake hash. -/
  | s
  deriving DecidableEq, Repr

/-- Party role in a Noise handshake. -/
inductive HandshakeRole where
  /-- The party sending message 1. -/
  | initiator
  /-- The party responding to message 1. -/
  | responder
  deriving DecidableEq, Repr

/-- One message pattern in a Noise handshake: its sender role and ordered token list. -/
structure MessagePattern where
  /-- Party sending this handshake flight. -/
  sender : HandshakeRole
  /-- Ordered list of Noise tokens processed in this flight. -/
  tokens : List NoiseToken
  deriving DecidableEq, Repr

/-- Complete parametric Noise handshake pattern specification (Noise Rev 34 §§7, 9). -/
structure HandshakePattern where
  /-- Human-readable Noise pattern identifier (e.g., `"XX"`, `"IK"`, `"NK"`, `"IKpsk2"`). -/
  name : String
  /-- Pre-message tokens attributed to the initiator before message 1. -/
  initPreMessages : List PreMessageToken
  /-- Pre-message tokens attributed to the responder before message 1. -/
  respPreMessages : List PreMessageToken
  /-- Ordered sequence of handshake message patterns. -/
  messages : List MessagePattern
  /-- Whether PSK mode is active (enables `MixKey(e)` on `e` tokens per Noise Rev 34 §9.2). -/
  isPSK : Bool
  deriving DecidableEq, Repr

/-- Key-mixing event triggered during a Noise handshake pattern execution. -/
inductive MixEvent where
  /-- `MixKey(DH(e_i, e_r))`. -/
  | dhEE
  /-- `MixKey(DH(e_i, s_r))`. -/
  | dhES
  /-- `MixKey(DH(s_i, e_r))`. -/
  | dhSE
  /-- `MixKey(DH(s_i, s_r))`. -/
  | dhSS
  /-- `MixKeyAndHash(psk)`. -/
  | psk
  /-- `MixKey(Encode(E_i))` in PSK mode (Noise Rev 34 §9.2). -/
  | ephemInit
  /-- `MixKey(Encode(E_r))` in PSK mode (Noise Rev 34 §9.2). -/
  | ephemResp
  deriving DecidableEq, Repr

namespace NoiseToken

/-- Map a single `NoiseToken` (under PSK flag and sender role) to the `MixEvent` it triggers,
if any. -/
@[expose] def toMixEvent (isPSK : Bool) (sender : HandshakeRole) : NoiseToken → Option MixEvent
  | .e =>
    if isPSK then
      some (match sender with | .initiator => .ephemInit | .responder => .ephemResp)
    else
      none
  | .s => none
  | .ee => some .dhEE
  | .es => some .dhES
  | .se => some .dhSE
  | .ss => some .dhSS
  | .psk => some .psk

/-- `toMixEvent` maps `.ee` to `some .dhEE`. -/
@[simp, scoped grind =] theorem toMixEvent_ee (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .ee = some .dhEE := rfl

/-- `toMixEvent` maps `.es` to `some .dhES`. -/
@[simp, scoped grind =] theorem toMixEvent_es (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .es = some .dhES := rfl

/-- `toMixEvent` maps `.se` to `some .dhSE`. -/
@[simp, scoped grind =] theorem toMixEvent_se (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .se = some .dhSE := rfl

/-- `toMixEvent` maps `.ss` to `some .dhSS`. -/
@[simp, scoped grind =] theorem toMixEvent_ss (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .ss = some .dhSS := rfl

/-- `toMixEvent` maps `.psk` to `some .psk`. -/
@[simp, scoped grind =] theorem toMixEvent_psk (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .psk = some .psk := rfl

/-- `toMixEvent` maps `.s` to `none`. -/
@[simp, scoped grind =] theorem toMixEvent_s (isPSK : Bool) (sender : HandshakeRole) :
    toMixEvent isPSK sender .s = none := rfl

end NoiseToken

/-- Tracking state for static key-availability validation and static-key encryption checks across
a `HandshakePattern`. -/
structure KeyAvailability where
  /-- Initiator ephemeral key `e_i` is known to both parties. -/
  initHasE : Bool
  /-- Responder ephemeral key `e_r` is known to both parties. -/
  respHasE : Bool
  /-- Initiator static public key `s_i` is known to both parties. -/
  initHasS : Bool
  /-- Responder static public key `s_r` is known to both parties. -/
  respHasS : Bool
  /-- Symmetric `CipherState` has been keyed by at least one `MixKey` or `MixKeyAndHash`
  (including PSK-mode `MixKey(e)` on plaintext ephemeral public keys). -/
  keyed : Bool
  /-- Symmetric `CipherState` has mixed at least one secret input (`ee`, `es`, `se`, `ss`, or
  `psk`), excluding PSK-mode `MixKey(e)` on plaintext ephemeral public keys. -/
  secretKeyed : Bool
  /-- Initiator's static key `s_i` was transmitted while `secretKeyed = true` (after at least one
  DH or `psk` mixing step, not merely PSK-mode `MixKey(e)` and not as a pre-message). -/
  initStaticEncrypted : Bool
  /-- Responder's static key `s_r` was transmitted while `secretKeyed = true` (after at least one
  DH or `psk` mixing step, not merely PSK-mode `MixKey(e)` and not as a pre-message). -/
  respStaticEncrypted : Bool
  deriving DecidableEq, Repr

/-- Coarse post-handshake / transport-key structural security summary of a valid
`HandshakePattern` (inspired by Noise Rev 34 §§7.7-7.8; these flat booleans summarize
post-handshake transport-key properties and secret-keyed static-key hiding rather than full
Noise Rev 34 §7.7 per-message payload authentication 0-2 and confidentiality 0-5 grades). -/
structure NoiseSecurityProfile where
  /-- Ephemeral-ephemeral DH (`ee`) protects transport keys under static-key compromise. -/
  forwardSecrecy : Bool
  /-- Initiator static key participates in at least one DH (`se` or `ss`). -/
  initAuth : Bool
  /-- Responder static key participates in at least one DH (`es` or `ss`). -/
  respAuth : Bool
  /-- `es` protects initiator's transport keys against initiator static-key compromise (KCI). -/
  initKCIResistant : Bool
  /-- `se` protects responder's transport keys against responder static-key compromise (KCI). -/
  respKCIResistant : Bool
  /-- Initiator's static public key is encrypted under a secret-keyed cipher key (after at least
  one DH or `psk` mixing step, not merely PSK-mode `MixKey(e)`). -/
  initStaticEncrypted : Bool
  /-- Responder's static public key is encrypted under a secret-keyed cipher key (after at least
  one DH or `psk` mixing step, not merely PSK-mode `MixKey(e)`). -/
  respStaticEncrypted : Bool
  /-- Pre-shared key (`psk`) protects post-PSK / transport keys independently of all DH shares
  (does not protect earlier pre-PSK flights such as flight-1 `s_i` in `IKpsk2`). -/
  pskPostQuantum : Bool
  deriving DecidableEq, Repr

namespace HandshakePattern

/-- Flat list of all message tokens executed across all flights of `p`. -/
@[expose] def allTokens (p : HandshakePattern) : List NoiseToken :=
  p.messages.flatMap MessagePattern.tokens

/-- Whether token `t` appears in any message of `p`. -/
@[expose] def hasToken (p : HandshakePattern) (t : NoiseToken) : Bool :=
  p.allTokens.contains t

/-- Ordered list of all message-phase `MixEvent` key-mixing steps executed during `p`
(pre-message PSK-mode `MixKey(e)` steps execute during `initPreMessagesState` prior to flight 1,
before any DH or `psk` anchor). -/
@[expose] def mixSchedule (p : HandshakePattern) : List MixEvent :=
  p.messages.flatMap fun m => m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)

/-- Membership in `allTokens` equals `hasToken = true`. -/
@[simp, scoped grind =] theorem hasToken_eq_true_iff (p : HandshakePattern) (t : NoiseToken) :
    p.hasToken t = true ↔ t ∈ p.allTokens := by
  simp only [hasToken, List.contains_eq_mem, decide_eq_true_eq]

/-- Initial key availability after processing pre-messages (Noise Rev 34 §9.2: in PSK mode,
pre-message `e` tokens call `MixKey(e)`, setting `keyed := true` while leaving `secretKeyed :=
false` because pre-message `e` is a plaintext public key). -/
@[expose] def initAvailability (p : HandshakePattern) : KeyAvailability where
  initHasE := p.initPreMessages.contains .e
  respHasE := p.respPreMessages.contains .e
  initHasS := p.initPreMessages.contains .s
  respHasS := p.respPreMessages.contains .s
  keyed := p.isPSK && (p.initPreMessages.contains .e || p.respPreMessages.contains .e)
  secretKeyed := false
  initStaticEncrypted := false
  respStaticEncrypted := false

/-- Advance key-availability tracking across a single message token, returning `none` if a
prerequisite key is absent or a key token is duplicated. -/
@[expose] def stepTokenAvailability (isPSK : Bool) (sender : HandshakeRole)
    (av : KeyAvailability) : NoiseToken → Option KeyAvailability
  | .e =>
    match sender with
    | .initiator =>
      if av.initHasE then none
      else some { av with initHasE := true, keyed := av.keyed || isPSK }
    | .responder =>
      if av.respHasE then none
      else some { av with respHasE := true, keyed := av.keyed || isPSK }
  | .s =>
    match sender with
    | .initiator =>
      if av.initHasS then none
      else some { av with initHasS := true, initStaticEncrypted := av.secretKeyed }
    | .responder =>
      if av.respHasS then none
      else some { av with respHasS := true, respStaticEncrypted := av.secretKeyed }
  | .ee =>
    if av.initHasE && av.respHasE then some { av with keyed := true, secretKeyed := true } else none
  | .es =>
    if av.initHasE && av.respHasS then some { av with keyed := true, secretKeyed := true } else none
  | .se =>
    if av.initHasS && av.respHasE then some { av with keyed := true, secretKeyed := true } else none
  | .ss =>
    if av.initHasS && av.respHasS then some { av with keyed := true, secretKeyed := true } else none
  | .psk =>
    if isPSK then some { av with keyed := true, secretKeyed := true } else none

/-- Fold key-availability tracking across one message's token list. -/
@[expose] def stepMessageAvailability (isPSK : Bool) (m : MessagePattern)
    (av : KeyAvailability) : Option KeyAvailability :=
  m.tokens.foldlM (stepTokenAvailability isPSK m.sender) av

/-- Fold key-availability tracking across every message of `p`, returning `none` on any
key-availability violation. -/
@[expose] def finalAvailability (p : HandshakePattern) : Option KeyAvailability :=
  p.messages.foldlM (fun av m => stepMessageAvailability p.isPSK m av) p.initAvailability

/-- Check that every message in `msgs` contains at most one `e` token and at most one `s` token,
matching Noise's single-flight wire layout. -/
@[expose] def messageWireWellFormed (m : MessagePattern) : Bool :=
  m.tokens.count .e ≤ 1 && m.tokens.count .s ≤ 1

/-- Check that `p` is a valid Noise handshake pattern: non-empty messages, PSK flag consistent with
`.psk` token presence, every flight has at most one `e` and one `s`, no duplicate key-mixing
events, and all DH tokens satisfy key-availability prerequisites. -/
@[expose] def validHandshake (p : HandshakePattern) : Bool :=
  !p.messages.isEmpty &&
  (p.isPSK == p.hasToken .psk) &&
  p.messages.all messageWireWellFormed &&
  p.mixSchedule.Nodup &&
  p.finalAvailability.isSome

/-- Coarse structural security summary computed directly from a `HandshakePattern`, returning
`none` whenever `p.validHandshake = false`. -/
@[expose] def securityProfile (p : HandshakePattern) : Option NoiseSecurityProfile :=
  if !p.validHandshake then none
  else
    p.finalAvailability.map fun av =>
      { forwardSecrecy := p.hasToken .ee
        initAuth := p.hasToken .se || p.hasToken .ss
        respAuth := p.hasToken .es || p.hasToken .ss
        initKCIResistant := p.hasToken .es
        respKCIResistant := p.hasToken .se
        initStaticEncrypted := av.initStaticEncrypted
        respStaticEncrypted := av.respStaticEncrypted
        pskPostQuantum := p.hasToken .psk }

end HandshakePattern

/-! ### Canonical Noise Handshake Patterns (`XX`, `IK`, `NK`, `IKpsk2`, and ablated `IKNoEE`) -/

/-- Canonical `Noise_XX` 3-message mutual-authentication pattern (Noise Rev 34 §7.5):
`-> e`, `<- e, ee, s, es`, `-> s, se`. -/
@[expose] def noisePatternXX : HandshakePattern where
  name := "XX"
  initPreMessages := []
  respPreMessages := []
  messages :=
    [ ⟨.initiator, [.e]⟩,
      ⟨.responder, [.e, .ee, .s, .es]⟩,
      ⟨.initiator, [.s, .se]⟩ ]
  isPSK := false

/-- Canonical `Noise_IK` 2-message pattern with known responder static key (Noise Rev 34 §7.5):
`<- s; ...; -> e, es, s, ss; <- e, ee, se`. -/
@[expose] def noisePatternIK : HandshakePattern where
  name := "IK"
  initPreMessages := []
  respPreMessages := [.s]
  messages :=
    [ ⟨.initiator, [.e, .es, .s, .ss]⟩,
      ⟨.responder, [.e, .ee, .se]⟩ ]
  isPSK := false

/-- Canonical `Noise_NK` 2-message server-only authentication pattern (Noise Rev 34 §7.5):
`<- s; ...; -> e, es; <- e, ee`. -/
@[expose] def noisePatternNK : HandshakePattern where
  name := "NK"
  initPreMessages := []
  respPreMessages := [.s]
  messages :=
    [ ⟨.initiator, [.e, .es]⟩,
      ⟨.responder, [.e, .ee]⟩ ]
  isPSK := false

/-- Canonical `Noise_IKpsk2` WireGuard handshake pattern (Noise Rev 34 §9.4; Donenfeld 2017):
`<- s; ...; -> e, es, s, ss; <- e, ee, se, psk` with PSK mode enabled. -/
@[expose] def noisePatternIKpsk2 : HandshakePattern where
  name := "IKpsk2"
  initPreMessages := []
  respPreMessages := [.s]
  messages :=
    [ ⟨.initiator, [.e, .es, .s, .ss]⟩,
      ⟨.responder, [.e, .ee, .se, .psk]⟩ ]
  isPSK := true

/-- Ablated `Noise_IK` pattern omitting the `ee` token (`<- s; ...; -> e, es, s, ss; <- e, se`),
used as the minimal defensive counterexample proving that removing `ee` destroys forward secrecy. -/
@[expose] def noisePatternIKNoEE : HandshakePattern where
  name := "IK-noEE"
  initPreMessages := []
  respPreMessages := [.s]
  messages :=
    [ ⟨.initiator, [.e, .es, .s, .ss]⟩,
      ⟨.responder, [.e, .se]⟩ ]
  isPSK := false

/-- All four canonical patterns and the ablated `IKNoEE` pattern satisfy `validHandshake`. -/
theorem validHandshake_canonical :
    noisePatternXX.validHandshake = true ∧
    noisePatternIK.validHandshake = true ∧
    noisePatternNK.validHandshake = true ∧
    noisePatternIKpsk2.validHandshake = true ∧
    noisePatternIKNoEE.validHandshake = true := by
  decide

/-- Exact key-mixing schedule of `Noise_XX`. -/
@[simp, scoped grind =] theorem mixSchedule_XX :
    noisePatternXX.mixSchedule = [.dhEE, .dhES, .dhSE] := rfl

/-- Exact key-mixing schedule of `Noise_IK`. -/
@[simp, scoped grind =] theorem mixSchedule_IK :
    noisePatternIK.mixSchedule = [.dhES, .dhSS, .dhEE, .dhSE] := rfl

/-- Exact key-mixing schedule of `Noise_NK`. -/
@[simp, scoped grind =] theorem mixSchedule_NK :
    noisePatternNK.mixSchedule = [.dhES, .dhEE] := rfl

/-- Exact key-mixing schedule of WireGuard `Noise_IKpsk2`. -/
@[simp, scoped grind =] theorem mixSchedule_IKpsk2 :
    noisePatternIKpsk2.mixSchedule =
      [.ephemInit, .dhES, .dhSS, .ephemResp, .dhEE, .dhSE, .psk] := rfl

/-- Exact key-mixing schedule of ablated `Noise_IKNoEE`. -/
@[simp, scoped grind =] theorem mixSchedule_IKNoEE :
    noisePatternIKNoEE.mixSchedule = [.dhES, .dhSS, .dhSE] := rfl

/-- Exact security profile of `Noise_XX`: mutual auth, FS, both KCI resistances, both static keys
encrypted under secret-derived keys, no PSK. -/
theorem securityProfile_XX :
    noisePatternXX.securityProfile =
      some ⟨true, true, true, true, true, true, true, false⟩ := rfl

/-- Exact security profile of `Noise_IK`: mutual auth, FS, both KCI key-secrecy resistances,
initiator static key encrypted under a secret-derived key, responder static key pre-known,
no PSK. -/
theorem securityProfile_IK :
    noisePatternIK.securityProfile =
      some ⟨true, true, true, true, true, true, false, false⟩ := rfl

/-- Exact security profile of `Noise_NK`: responder-only auth, FS, initiator KCI key-secrecy only,
no initiator auth or responder KCI resistance, no PSK. -/
theorem securityProfile_NK :
    noisePatternNK.securityProfile =
      some ⟨true, false, true, true, false, false, false, false⟩ := rfl

/-- Exact security profile of WireGuard `Noise_IKpsk2`: mutual auth, FS, both KCI resistances,
initiator static key encrypted under a secret-derived key, plus post-PSK transport-key
confidentiality. -/
theorem securityProfile_IKpsk2 :
    noisePatternIKpsk2.securityProfile =
      some ⟨true, true, true, true, true, true, false, true⟩ := rfl

/-- Exact security profile of ablated `Noise_IKNoEE`: loses forward secrecy (`false`). -/
theorem securityProfile_IKNoEE :
    noisePatternIKNoEE.securityProfile =
      some ⟨false, true, true, true, true, true, false, false⟩ := rfl

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
