/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Pull-Based UC Wrapper for RFC 9807 OPAQUE-3DH and `fapake` Interface Bridge

This module wraps the RFC 9807 OPAQUE-3DH protocol (`CslibFrontier.Crypto.Protocols.PAKE.OPAQUE`)
in a call-bounded, pull-based, static-corruption UC protocol `opaqueUCProtocol` sharing the exact
two-party interface `(Fin 2, APAKEInput, APAKEOutput Key)` of `fapake`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE`):

* Server files (`OPAQUEUCFileRecord`) store **only** cryptographic OPAQUE registration material
  (`RegistrationRecord`, per-user `oprfKey`, and `compromised` flag — never the plaintext password).
* Online message delivery (`deliverKE1`, `deliverKE2`, `deliverKE3`) executes the real RFC 9807
  transitions (`generateKE2`, `generateKE3`, `serverFinish`) and outputs the **actual**
  cryptographically derived OPAQUE-3DH `sessionKey` (or `APAKEOutput.abort` on verification
  failure).
* Each server session processes at most one `KE1` (`deliverKE1` latches `ke2`/`serverState` or
  `abort` write-once), and each party session latches its final outcome (`some (.key k)` or
  `some .abort`) write-once on its single online verification message (`deliverKE2` for client `1`,
  `deliverKE3` for server `0`), preventing replay or second online trials against the same session.

## Scope

This is an original pull-based UC protocol wrapper for RFC 9807 OPAQUE-3DH sharing `fapake`'s
`(Fin 2, APAKEInput, APAKEOutput Key)` party port. Randomness schedules (OPRF blinds, nonces, and
3DH ephemeral private scalars) are supplied deterministically by `OPAQUEUCConfig`, and the state
projection `OPAQUEUCState.toAPAKEState pwOf` takes an external ghost password map `pwOf` used only
in state-coupling theorems (never stored in server state or read by protocol transitions):
* `opaqueUC_mismatch_aborts_matches_fapake_of_noCollision` is a deterministic single-execution
  non-collision step (`WrongPasswordNoCollision`), not a computational/ROM wrong-password security
  proof.
* `opaqueUC_unrestricted_net_preserves_uncompromised` and
  `opaqueUC_compromise_isolation_matches_fapake` prove state-flag gating of `stealRecord` and
  `offlineCheck` only (not password secrecy from online `KE1`/`KE2`/`KE3` wire transcripts).
* Under static server corruption (`0 ∈ C`), `storePwdFile` from honest client `1` currently runs
  `runRegistration` non-interactively with the fixed `cfg.setup` without exposing corrupt-server
  setup secrets or interactive `RegistrationResponse` choice; generalizing corrupt-server
  registration and proving full computational UC emulation of `fapake` in the random-oracle model
  remain open (`#18437`).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCConfig`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCFileRecord`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCSessionRecord`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCState`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCState.toAPAKEState`: protocol configuration, runtime
  state, and ghost projection to `APAKEState Key`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCStolenRecord`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCNetQ`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.OPAQUEUCNetR`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnInput`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnNet`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCProtocol`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueNoCompromiseInput`: pull-based UC protocol machine
  sharing `fapake`'s `(Fin 2, APAKEInput, APAKEOutput Key)` party port.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCProtocol_isBounded`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCProtocol_polyBounded`: constant `Polynomial.C 0`
  call budget matching `fapake_polyBounded`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnInput_storePwdFile_reject_of_oprfH1_zero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUCOnInput_toAPAKEState`: clean rejection of invalid
  `oprfH1 pw = 0` registrations and exact party-port commutation with `fapakeOnInput`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_honest_key_agreement`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_mismatch_aborts_matches_fapake_of_noCollision`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_tampered_ke2_aborts`: real-key honest registered
  key agreement (paired with `fapake_honest_registered_key_agreement`'s matching-key output shape),
  deterministic single-execution non-collision wrong-password abort step, and tampered-`KE2` abort.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_unrestricted_net_preserves_uncompromised`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_compromise_isolation_matches_fapake`: pre-compromise
  state-flag gating of `stealRecord`/`offlineCheck` and cross-user isolation bridged to `fapake`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_session_outcome_writeOnce`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_deliverKE1_writeOnce`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_deliverKE2_writeOnce`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaqueUC_deliverKE3_writeOnce`: cryptographic write-once /
  single-online-attempt session terminalization (`deliverKE1`, `deliverKE2`, `deliverKE3`) linked
  to `fapake`'s write-once completion.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Sections 5–6.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities and
  protocol interfaces.
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_upsertAssoc lookup_map_pair
  map_pair_upsertAssoc)

/-! ### UC protocol configuration, state, and ghost `APAKEState` projection -/

/-- Configuration bundle for the pull-based UC OPAQUE wrapper `opaqueUCProtocol`. OPRF blinds
(`regBlind`, `loginBlind`), nonces (`regEnvNonce`, `clientNonce`, `maskingNonce`, `serverNonce`),
and 3DH ephemeral private scalars (`clientEphSk`, `serverEphSk`) are modeled as deterministic
per-user and per-session schedule functions. -/
structure OPAQUEUCConfig (q : ℕ) (G Nonce Mask Key Tag Id : Type)
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] where
  /-- Underlying RFC 9807 OPAQUE-3DH protocol parameters over `List Bool` passwords and
  `APAKEUserId` account identifiers. -/
  params : OPAQUEParams q G (List Bool) APAKEUserId Nonce Mask Key Tag Id
  /-- Long-term server setup (`serverPrivateKey`, `oprfSeed`). -/
  setup : ServerSetup q Key
  /-- Optional application-layer server identity. -/
  serverId? : Option Id := none
  /-- Optional application-layer client identity selector. -/
  clientIdOf : APAKEUserId → Option Id := fun _ => none
  /-- Deterministic per-user registration OPRF blinding factor. -/
  regBlind : APAKEUserId → (ZMod q)ˣ
  /-- Deterministic per-user registration envelope nonce. -/
  regEnvNonce : APAKEUserId → Nonce
  /-- Deterministic per-session client login OPRF blinding factor. -/
  loginBlind : PAKESessionId → (ZMod q)ˣ
  /-- Deterministic per-session client ephemeral nonce. -/
  clientNonce : PAKESessionId → Nonce
  /-- Deterministic per-session client ephemeral 3DH private scalar. -/
  clientEphSk : PAKESessionId → (ZMod q)ˣ
  /-- Deterministic per-session server masking nonce. -/
  maskingNonce : PAKESessionId → Nonce
  /-- Deterministic per-session server ephemeral nonce. -/
  serverNonce : PAKESessionId → Nonce
  /-- Deterministic per-session server ephemeral 3DH private scalar. -/
  serverEphSk : PAKESessionId → (ZMod q)ˣ

/-- Server-side stored user record inside `OPAQUEUCState`: stores **only** cryptographic OPAQUE
registration data (`record`, per-user `oprfKey`, and `compromised` flag — never the plaintext
password). -/
structure OPAQUEUCFileRecord (q : ℕ) (G Nonce Key Tag : Type) : Type where
  /-- Resulting RFC 9807 `RegistrationRecord` produced by `finalizeRegistrationRequest`. -/
  record : RegistrationRecord G Nonce Key Tag
  /-- Per-user derived OPRF key `deriveOprfKey oprfSeed uid`. -/
  oprfKey : ZMod q
  /-- Whether this user's stored record has been compromised. -/
  compromised : Bool := false
  deriving DecidableEq

/-- Per-`(party, sid)` OPAQUE-3DH session record inside `OPAQUEUCState`. -/
structure OPAQUEUCSessionRecord (q : ℕ) (G Nonce Mask Key Tag : Type) : Type where
  /-- Target user identifier for this session. -/
  uid : APAKEUserId
  /-- Client's login password (`some pw` on client `1`, `none` on server `0`). -/
  password : Option (List Bool)
  /-- Client's ephemeral OPAQUE login state from `generateKE1`. -/
  clientState : Option (ClientLoginState q G (List Bool) Nonce) := none
  /-- Client's transmitted `KE1` message. -/
  ke1 : Option (KE1 G Nonce) := none
  /-- Server's ephemeral OPAQUE login state from `generateKE2`. -/
  serverState : Option (ServerLoginState Key Tag) := none
  /-- Server's transmitted `KE2` message. -/
  ke2 : Option (KE2 G Nonce Mask Tag) := none
  /-- Client's transmitted `KE3` message. -/
  ke3 : Option (KE3 Tag) := none
  /-- Final delivered outcome once authentication completes or aborts (write-once). -/
  outcome : Option (APAKEOutput Key) := none
  deriving DecidableEq

/-- Private runtime state of `opaqueUCProtocol`. -/
structure OPAQUEUCState (q : ℕ) (G Nonce Mask Key Tag : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Insertion-ordered per-user cryptographic file table updated in place via `upsertAssoc`. -/
  files : List (APAKEUserId × OPAQUEUCFileRecord q G Nonce Key Tag) := []
  /-- Insertion-ordered per-`(party, sid)` session table updated in place via `upsertAssoc`. -/
  sessions : List (PAKESessionKey × OPAQUEUCSessionRecord q G Nonce Mask Key Tag) := []
  deriving DecidableEq

section StateAPI

variable {q : ℕ} {G Nonce Mask Key Tag : Type}

/-- Whether party `p` is statically corrupted in `s`. -/
@[expose] def OPAQUEUCState.isCorrupt (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) :
    Bool :=
  if p = 0 then s.serverCorrupt else s.clientCorrupt

/-- Look up the stored OPAQUE file record for `uid`. -/
@[expose] def OPAQUEUCState.getFile (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (uid : APAKEUserId) : Option (OPAQUEUCFileRecord q G Nonce Key Tag) :=
  s.files.lookup uid

/-- Update the stored OPAQUE file record for `uid` in place via `upsertAssoc`. -/
@[expose] def OPAQUEUCState.setFile (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (uid : APAKEUserId) (file : OPAQUEUCFileRecord q G Nonce Key Tag) :
    OPAQUEUCState q G Nonce Mask Key Tag :=
  { s with files := upsertAssoc uid file s.files }

/-- Look up the OPAQUE session record of `(p, sid)`. -/
@[expose] def OPAQUEUCState.getSession (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (p : Fin 2) (sid : PAKESessionId) : Option (OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :=
  s.sessions.lookup { party := p, sid := sid }

/-- Update the OPAQUE session record of `(p, sid)` in place via `upsertAssoc`. -/
@[expose] def OPAQUEUCState.setSession (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (p : Fin 2) (sid : PAKESessionId) (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    OPAQUEUCState q G Nonce Mask Key Tag :=
  { s with sessions := upsertAssoc { party := p, sid := sid } r s.sessions }

/-- Project an `OPAQUEUCFileRecord` onto an `APAKEFileRecord` given an external ghost password
`pw` (never stored in runtime state). -/
@[expose] def OPAQUEUCFileRecord.toAPAKEFile (pw : List Bool)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) : APAKEFileRecord :=
  { password := pw, compromised := f.compromised }

/-- Project an `OPAQUEUCSessionRecord` onto an `APAKESessionRecord`. -/
@[expose] def OPAQUEUCSessionRecord.toAPAKESession
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) : APAKESessionRecord Key :=
  { uid := r.uid, password := r.password, status := .fresh, outcome := r.outcome }

/-- Network-visible metadata snapshot of registered user files (never passwords or records). -/
@[expose] def OPAQUEUCState.fileViews (s : OPAQUEUCState q G Nonce Mask Key Tag) :
    List (APAKEUserId × Bool) :=
  s.files.map fun e => (e.1, e.2.compromised)

/-- Network-visible metadata snapshot of active sessions (never passwords or keys). -/
@[expose] def OPAQUEUCState.sessionViews (s : OPAQUEUCState q G Nonce Mask Key Tag) :
    List (PAKESessionKey × APAKESessionView) :=
  s.sessions.map fun e => (e.1, e.2.toAPAKESession.toView)

/-- Network-visible metadata view of `(p, sid)` in `s`. -/
@[expose] def OPAQUEUCState.getView (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2)
    (sid : PAKESessionId) : Option APAKESessionView :=
  (s.getSession p sid).map fun r => r.toAPAKESession.toView

/-- Ghost projection from `OPAQUEUCState` to `fapake`'s `APAKEState Key`, parameterized by an
external ghost password assignment `pwOf : APAKEUserId → List Bool` (never stored in runtime state
and never read by `opaqueUCOnInput` or `opaqueUCOnNet`). -/
@[expose] def OPAQUEUCState.toAPAKEState (pwOf : APAKEUserId → List Bool)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) : APAKEState Key :=
  { secParam := s.secParam
    serverCorrupt := s.serverCorrupt
    clientCorrupt := s.clientCorrupt
    files := s.files.map fun e => (e.1, e.2.toAPAKEFile (pwOf e.1))
    sessions := s.sessions.map fun e => (e.1, e.2.toAPAKESession) }

/-- `setFile` lookup law. -/
@[simp, scoped grind =] theorem OPAQUEUCState.getFile_setFile
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (uid uid' : APAKEUserId)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) :
    (s.setFile uid f).getFile uid' = if uid' = uid then some f else s.getFile uid' :=
  lookup_upsertAssoc uid uid' f s.files

/-- `setSession` preserves file lookups. -/
@[simp, scoped grind =] theorem OPAQUEUCState.getFile_setSession
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) (uid : APAKEUserId) :
    (s.setSession p sid r).getFile uid = s.getFile uid := rfl

/-- `setFile` preserves session lookups. -/
@[simp, scoped grind =] theorem OPAQUEUCState.getSession_setFile
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (uid : APAKEUserId)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) (p : Fin 2) (sid : PAKESessionId) :
    (s.setFile uid f).getSession p sid = s.getSession p sid := rfl

/-- `setSession` lookup law. -/
@[simp, scoped grind =] theorem OPAQUEUCState.getSession_setSession
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p p' : Fin 2) (sid sid' : PAKESessionId)
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    (s.setSession p sid r).getSession p' sid' =
      if p' = p ∧ sid' = sid then some r else s.getSession p' sid' := by
  simp only [OPAQUEUCState.getSession, OPAQUEUCState.setSession, lookup_upsertAssoc]
  by_cases h : p' = p ∧ sid' = sid
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
  · have hne : ({ party := p', sid := sid' } : PAKESessionKey) ≠ { party := p, sid := sid } := by
      intro heq
      exact h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩
    simp only [hne, h, ↓reduceIte]

/-- `setFile` preserves `serverCorrupt`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setFile_serverCorrupt
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (uid : APAKEUserId)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) :
    (s.setFile uid f).serverCorrupt = s.serverCorrupt := rfl

/-- `setFile` preserves `clientCorrupt`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setFile_clientCorrupt
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (uid : APAKEUserId)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) :
    (s.setFile uid f).clientCorrupt = s.clientCorrupt := rfl

/-- `setSession` preserves `serverCorrupt`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setSession_serverCorrupt
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    (s.setSession p sid r).serverCorrupt = s.serverCorrupt := rfl

/-- `setSession` preserves `clientCorrupt`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setSession_clientCorrupt
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    (s.setSession p sid r).clientCorrupt = s.clientCorrupt := rfl

/-- `setFile` preserves `secParam`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setFile_secParam
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (uid : APAKEUserId)
    (f : OPAQUEUCFileRecord q G Nonce Key Tag) :
    (s.setFile uid f).secParam = s.secParam := rfl

/-- `setSession` preserves `secParam`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.setSession_secParam
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    (s.setSession p sid r).secParam = s.secParam := rfl

/-- `toAPAKEState` preserves `isCorrupt`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.toAPAKEState_isCorrupt
    (pwOf : APAKEUserId → List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) :
    (s.toAPAKEState pwOf).isCorrupt p = s.isCorrupt p := rfl

/-- `toAPAKEState` commutes with `getFile`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.toAPAKEState_getFile
    (pwOf : APAKEUserId → List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (uid : APAKEUserId) :
    (s.toAPAKEState pwOf).getFile uid =
      (s.getFile uid).map (OPAQUEUCFileRecord.toAPAKEFile (pwOf uid)) :=
  lookup_map_pair (fun u (f : OPAQUEUCFileRecord q G Nonce Key Tag) => f.toAPAKEFile (pwOf u))
    s.files uid

/-- `toAPAKEState` commutes with `getRecord`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.toAPAKEState_getRecord
    (pwOf : APAKEUserId → List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2)
    (sid : PAKESessionId) :
    (s.toAPAKEState pwOf).getRecord p sid =
      (s.getSession p sid).map OPAQUEUCSessionRecord.toAPAKESession :=
  List.lookup_map_snd s.sessions OPAQUEUCSessionRecord.toAPAKESession { party := p, sid := sid }

/-- `toAPAKEState` commutes with `setFile`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.toAPAKEState_setFile
    (pwOf : APAKEUserId → List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (uid : APAKEUserId) (f : OPAQUEUCFileRecord q G Nonce Key Tag) :
    (s.setFile uid f).toAPAKEState pwOf =
      (s.toAPAKEState pwOf).setFile uid (f.toAPAKEFile (pwOf uid)) := by
  simp only [OPAQUEUCState.toAPAKEState, OPAQUEUCState.setFile, APAKEState.setFile]
  congr 1
  exact map_pair_upsertAssoc
    (fun u (r : OPAQUEUCFileRecord q G Nonce Key Tag) => r.toAPAKEFile (pwOf u)) uid f s.files

/-- `toAPAKEState` commutes with `setSession`. -/
@[simp, scoped grind =] theorem OPAQUEUCState.toAPAKEState_setSession
    (pwOf : APAKEUserId → List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2)
    (sid : PAKESessionId) (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag) :
    (s.setSession p sid r).toAPAKEState pwOf =
      (s.toAPAKEState pwOf).setRecord p sid r.toAPAKESession := by
  simp only [OPAQUEUCState.toAPAKEState, OPAQUEUCState.setSession, APAKEState.setRecord,
    map_upsertAssoc]

end StateAPI

/-! ### Network queries, replies, and real-key protocol transitions -/

/-- Network-port queries of `opaqueUCProtocol`. -/
inductive OPAQUEUCNetQ (G Nonce Mask Tag : Type) : Type
  /-- Read metadata snapshot of registered files. -/
  | listFiles
  /-- Read metadata snapshot of active sessions. -/
  | listSessions
  /-- Inspect compromise status of `uid` (never password or record). -/
  | readFile (uid : APAKEUserId)
  /-- Inspect metadata view of `(p, sid)` (never password or key). -/
  | readSession (sid : PAKESessionId) (p : Fin 2)
  /-- Read the client's pending `KE1` wire message on session `sid`. -/
  | readKE1 (sid : PAKESessionId)
  /-- Deliver `KE1` (defaulting to the honest client's message when `none`) to server `0`, running
  `generateKE2`. -/
  | deliverKE1 (sid : PAKESessionId) (ke1? : Option (KE1 G Nonce))
  /-- Read the server's pending `KE2` wire message on session `sid`. -/
  | readKE2 (sid : PAKESessionId)
  /-- Deliver `KE2` (defaulting to the honest server's message when `none`) to client `1`, running
  `generateKE3` and latching the real 3DH `sessionKey` or `abort` write-once. -/
  | deliverKE2 (sid : PAKESessionId) (ke2? : Option (KE2 G Nonce Mask Tag))
  /-- Read the client's pending `KE3` wire message on session `sid`. -/
  | readKE3 (sid : PAKESessionId)
  /-- Deliver `KE3` (defaulting to the honest client's message when `none`) to server `0`, running
  `serverFinish` and latching the real 3DH `sessionKey` or `abort` write-once. -/
  | deliverKE3 (sid : PAKESessionId) (ke3? : Option (KE3 Tag))
  /-- Steal `uid`'s stored `RegistrationRecord` and per-user `oprfKey`: marks the file compromised
  and returns its record material when `s.serverCorrupt = true`, reads an already-compromised file
  when `file.compromised = true`, and returns `none` otherwise. -/
  | stealRecord (uid : APAKEUserId)
  /-- Run offline `offlineVerifyRecord` against `uid`'s compromised record. -/
  | offlineCheck (uid : APAKEUserId) (pwGuess : List Bool)
  /-- Explicitly abort an uncompleted session `(p, sid)` (write-once). -/
  | abortSession (sid : PAKESessionId) (p : Fin 2)
  deriving DecidableEq

/-- Per-user server-side credential material returned by `stealRecord`: both the stored
`RegistrationRecord` and the per-user derived `oprfKey` required for local `offlineVerifyRecord`. -/
@[ext] structure OPAQUEUCStolenRecord (q : ℕ) (G Nonce Key Tag : Type) : Type where
  /-- Stored RFC 9807 `RegistrationRecord` (`clientPublicKey`, `maskingKey`, `envelope`). -/
  record : RegistrationRecord G Nonce Key Tag
  /-- Per-user derived OPRF key `deriveOprfKey oprfSeed uid`. -/
  oprfKey : ZMod q
  deriving DecidableEq

/-- Network-port replies of `opaqueUCProtocol`. -/
inductive OPAQUEUCNetR (q : ℕ) (G Nonce Mask Key Tag : Type) : Type
  /-- Metadata snapshot of registered files. -/
  | fileList (files : List (APAKEUserId × Bool))
  /-- Metadata snapshot of active sessions. -/
  | sessionList (views : List (PAKESessionKey × APAKESessionView))
  /-- Compromise status of a user file (`none` if unregistered). -/
  | fileStatus (compromised : Option Bool)
  /-- Metadata view of a session (`none` if absent). -/
  | sessionView (view : Option APAKESessionView)
  /-- Wire `KE1` message (`none` if not yet generated). -/
  | ke1Msg (msg : Option (KE1 G Nonce))
  /-- Wire `KE2` message (`none` if not yet generated). -/
  | ke2Msg (msg : Option (KE2 G Nonce Mask Tag))
  /-- Wire `KE3` message (`none` if not yet generated). -/
  | ke3Msg (msg : Option (KE3 Tag))
  /-- Stolen registration record and per-user OPRF key (`none` if unregistered or neither
  server-corrupted nor compromised). -/
  | stolenRecord (rec : Option (OPAQUEUCStolenRecord q G Nonce Key Tag))
  /-- Boolean result of `offlineCheck`. -/
  | checkResult (matched : Bool)
  /-- Post-step session view after delivery or abort. -/
  | delivered (view : Option APAKESessionView)
  deriving DecidableEq

section Transitions

variable {q : ℕ} {G Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-- RFC 9807 registration helper executed by `storePwdFile`. -/
@[expose] def runRegistration [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (uid : APAKEUserId) (pw : List Bool) :
    Option (RegistrationOutput G Nonce Key Tag) := do
  let req ← createRegistrationRequest cfg.params pw (cfg.regBlind uid)
  let resp ← createRegistrationResponse cfg.params req
    (cfg.setup.serverPublicKey cfg.params.envelope.generator) uid cfg.setup.oprfSeed
  finalizeRegistrationRequest cfg.params pw (cfg.regBlind uid) resp
    cfg.serverId? (cfg.clientIdOf uid) (cfg.regEnvNonce uid)

/-- Party-port transition of `opaqueUCProtocol` (exact `APAKEInput` / `APAKEOutput Key` interface):
`storePwdFile` runs RFC 9807 registration via RFC 9497 `OPRF` and stores **only** the cryptographic
`RegistrationRecord` and per-user `oprfKey` (rejecting registration cleanly when `runRegistration`
returns `none`, e.g. `oprfH1 pw = 0`); `clientSession` computes `KE1` via `generateKE1`;
`compromiseFile`, `serverSession`, and `poll` match `fapakeOnInput`. -/
@[expose] def opaqueUCOnInput [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (i : Fin 2) (x : APAKEInput)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) :
    Option (APAKEOutput Key) × OPAQUEUCState q G Nonce Mask Key Tag :=
  if s.isCorrupt i then (none, s)
  else match x with
    | .storePwdFile uid pw =>
      match s.getFile uid with
      | none =>
        match runRegistration cfg uid pw with
        | some regOut =>
          (none, s.setFile uid {
            record := regOut.record
            oprfKey := cfg.params.deriveOprfKey cfg.setup.oprfSeed uid
            compromised := s.serverCorrupt
          })
        | none => (none, s)
      | some _ => (none, s)
    | .compromiseFile uid =>
      if i = 0 then
        match s.getFile uid with
        | some file => (none, s.setFile uid { file with compromised := true })
        | none => (none, s)
      else (none, s)
    | .serverSession sid uid =>
      if i = 0 then
        match s.getFile uid, s.getSession 0 sid with
        | some _, none => (none, s.setSession 0 sid { uid := uid, password := none })
        | _, _ => (none, s)
      else (none, s)
    | .clientSession sid uid pw =>
      if i = 1 then
        match s.getSession 1 sid with
        | none =>
          let ke1Res? := generateKE1 cfg.params pw (cfg.loginBlind sid)
            (cfg.clientNonce sid) (cfg.clientEphSk sid)
          (none, s.setSession 1 sid {
            uid := uid
            password := some pw
            clientState := ke1Res?.map KE1Result.state
            ke1 := ke1Res?.map KE1Result.ke1
          })
        | some _ => (none, s)
      else (none, s)
    | .poll sid => ((s.getSession i sid).bind OPAQUEUCSessionRecord.outcome, s)

/-- Write-once cryptographic message-delivery step shared by `deliverKE2` (client `1`) and
`deliverKE3` (server `0`): if `(p, sid)` has already latched an outcome (`rec.outcome.isSome`),
returns `s` unchanged; otherwise runs the party's real OPAQUE verification (`generateKE3` or
`serverFinish`) and permanently latches `some (.key (keyOf out))` on success or `some .abort` on
failure or missing state/message. -/
@[expose] def deliverSessionStep {St Msg Out : Type}
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    (getSt : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option St) (msg? : Option Msg)
    (verify : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → St → Msg → Option Out)
    (keyOf : Out → Key)
    (ke3Of : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option Out → Option (KE3 Tag)) :
    OPAQUEUCNetR q G Nonce Mask Key Tag × OPAQUEUCState q G Nonce Mask Key Tag :=
  match s.getSession p sid with
  | none => (.delivered none, s)
  | some rec =>
    if rec.outcome.isSome then (.delivered (some rec.toAPAKESession.toView), s)
    else match getSt rec, msg? with
      | some st, some msg =>
        match verify rec st msg with
        | none =>
          let rec' := { rec with ke3 := ke3Of rec none, outcome := some .abort }
          (.delivered (some rec'.toAPAKESession.toView), s.setSession p sid rec')
        | some out =>
          let rec' := { rec with
            ke3 := ke3Of rec (some out)
            outcome := some (.key (keyOf out)) }
          (.delivered (some rec'.toAPAKESession.toView), s.setSession p sid rec')
      | _, _ =>
        let rec' := { rec with ke3 := ke3Of rec none, outcome := some .abort }
        (.delivered (some rec'.toAPAKESession.toView), s.setSession p sid rec')

/-- Network-port transition of `opaqueUCProtocol`, running `generateKE2`, `generateKE3`,
`serverFinish`, and `offlineVerifyRecord` on the pull-based message buffers using the actual
cryptographically derived OPAQUE-3DH session keys. -/
@[expose] def opaqueUCOnNet [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (qNet : OPAQUEUCNetQ G Nonce Mask Tag)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) :
    OPAQUEUCNetR q G Nonce Mask Key Tag × OPAQUEUCState q G Nonce Mask Key Tag :=
  match qNet with
  | .listFiles => (.fileList s.fileViews, s)
  | .listSessions => (.sessionList s.sessionViews, s)
  | .readFile uid => (.fileStatus ((s.getFile uid).map OPAQUEUCFileRecord.compromised), s)
  | .readSession sid p => (.sessionView (s.getView p sid), s)
  | .readKE1 sid => (.ke1Msg ((s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke1), s)
  | .deliverKE1 sid ke1? =>
    match s.getSession 0 sid with
    | some srec =>
      if srec.outcome.isSome || srec.ke2.isSome then (.ke2Msg srec.ke2, s)
      else
        match ke1?.orElse (fun () => (s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke1),
            s.getFile srec.uid with
        | some ke1, some file =>
          match generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey file.record
              srec.uid cfg.setup.oprfSeed ke1 (cfg.clientIdOf srec.uid)
              (cfg.maskingNonce sid) (cfg.serverNonce sid) (cfg.serverEphSk sid) with
          | some res =>
            let srec' := { srec with serverState := some res.state, ke2 := some res.ke2 }
            (.ke2Msg (some res.ke2), s.setSession 0 sid srec')
          | none =>
            let srec' := { srec with outcome := some .abort }
            (.ke2Msg none, s.setSession 0 sid srec')
        | _, _ => (.ke2Msg none, s)
    | none => (.ke2Msg none, s)
  | .readKE2 sid => (.ke2Msg ((s.getSession 0 sid).bind OPAQUEUCSessionRecord.ke2), s)
  | .deliverKE2 sid ke2? =>
    deliverSessionStep s 1 sid OPAQUEUCSessionRecord.clientState
      (ke2?.orElse fun () => (s.getSession 0 sid).bind OPAQUEUCSessionRecord.ke2)
      (fun crec cst ke2 => generateKE3 cfg.params cst (cfg.clientIdOf crec.uid) cfg.serverId? ke2)
      ClientFinishOutput.sessionKey
      (fun _ out? => out?.map ClientFinishOutput.ke3)
  | .readKE3 sid => (.ke3Msg ((s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke3), s)
  | .deliverKE3 sid ke3? =>
    deliverSessionStep s 0 sid OPAQUEUCSessionRecord.serverState
      (ke3?.orElse fun () => (s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke3)
      (fun _ sst ke3 => serverFinish sst ke3) id (fun srec _ => srec.ke3)
  | .stealRecord uid =>
    match s.getFile uid with
    | some file =>
      if s.serverCorrupt then
        (.stolenRecord (some ⟨file.record, file.oprfKey⟩),
          s.setFile uid { file with compromised := true })
      else if file.compromised then
        (.stolenRecord (some ⟨file.record, file.oprfKey⟩), s)
      else
        (.stolenRecord none, s)
    | none => (.stolenRecord none, s)
  | .offlineCheck uid pwGuess =>
    (.checkResult <| match s.getFile uid with
      | some file =>
        if file.compromised then
          offlineVerifyRecord cfg.params file.oprfKey
            (cfg.setup.serverPublicKey cfg.params.envelope.generator) file.record
            cfg.serverId? (cfg.clientIdOf uid) pwGuess
        else false
      | none => false, s)
  | .abortSession sid p =>
    match s.getSession p sid with
    | some rec =>
      if rec.outcome.isNone then
        let rec' := { rec with outcome := some .abort }
        (.delivered (some rec'.toAPAKESession.toView), s.setSession p sid rec')
      else (.delivered (some rec.toAPAKESession.toView), s)
    | none => (.delivered none, s)

/-- Pull-based two-party UC protocol wrapper `opaqueUCProtocol` sharing `fapake`'s exact party
interface `(Fin 2, APAKEInput, APAKEOutput Key)`. -/
@[expose] def opaqueUCProtocol [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) :
    UC.Protocol 2 APAKEInput (APAKEOutput Key)
      (OPAQUEUCNetQ G Nonce Mask Tag) (OPAQUEUCNetR q G Nonce Mask Key Tag) :=
  fun κ C => {
    State := OPAQUEUCState q G Nonce Mask Key Tag
    init := pure {
      secParam := κ
      serverCorrupt := decide ((0 : Fin 2) ∈ C)
      clientCorrupt := decide ((1 : Fin 2) ∈ C)
    }
    handle
      | .inl (i, x) => fun s => ProbOracleComp.sample (pure (opaqueUCOnInput cfg i x s))
      | .inr qNet => fun s => ProbOracleComp.sample (pure (opaqueUCOnNet cfg qNet s))
  }

/-- Program calling the routed party and network interface of `opaqueUCProtocol`. -/
abbrev OPAQUEUCProg (q : ℕ) (G Nonce Mask Key Tag α : Type) : Type :=
  ProbOracleComp
    (protocolSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (OPAQUEUCNetQ G Nonce Mask Tag))
      (RoutedNetR (APAKEOutput Key) (OPAQUEUCNetR q G Nonce Mask Key Tag))) α

/-- Query predicate excluding environment-authorized `compromiseFile uid` inputs on server port `0`,
while admitting all other party inputs and all unrestricted `OPAQUEUCNetQ` queries (including
`stealRecord` and `offlineCheck`). -/
@[expose] def opaqueNoCompromiseInput (uid : APAKEUserId) :
    (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (OPAQUEUCNetQ G Nonce Mask Tag) → Prop
  | .inl (0, .compromiseFile u) => u ≠ uid
  | .inr (.inl (0, .compromiseFile u)) => u ≠ uid
  | _ => True

/-! ### Call budgets (`opaqueUCProtocol_polyBounded`) -/

/-- `opaqueUCProtocol cfg` makes `0` internal oracle/sampling calls per activation under the
deterministic schedule `cfg`. -/
theorem opaqueUCProtocol_isBounded [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (C : Finset (Fin 2)) :
    (opaqueUCProtocol cfg κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qNet
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-- **Constant polynomial call budget for `opaqueUCProtocol` (matching `fapake_polyBounded`):**
`opaqueUCProtocol cfg` satisfies `PolyBounded (Polynomial.C 0)`. -/
theorem opaqueUCProtocol_polyBounded [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) :
    (opaqueUCProtocol cfg).PolyBounded (Polynomial.C 0) := fun κ C => by
  rw [Polynomial.eval_C]
  exact opaqueUCProtocol_isBounded cfg κ C

/-! ### Registration validation & ghost party-port commutation with `fapakeOnInput` -/

/-- When `cfg.params.oprfH1 pw = 0`, `storePwdFile uid pw` rejects registration cleanly and leaves
the state unchanged (never inserting a partial or broken file record). -/
theorem opaqueUCOnInput_storePwdFile_reject_of_oprfH1_zero [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (i : Fin 2) (uid : APAKEUserId)
    (pw : List Bool) (s : OPAQUEUCState q G Nonce Mask Key Tag) (h0 : cfg.params.oprfH1 pw = 0) :
    opaqueUCOnInput cfg i (.storePwdFile uid pw) s = (none, s) := by
  have hnone : runRegistration cfg uid pw = none := by
    simp [runRegistration, (createRegistrationRequest_eq_none_iff ..).mpr h0]
  dsimp only [opaqueUCOnInput]
  split_ifs
  · rfl
  · cases s.getFile uid <;> simp [hnone]

/-- **Ghost party-port commutation:** for any external ghost password map `pwOf`, every party input
`(i, x)` to `opaqueUCOnInput` commutes with `fapakeOnInput` under `toAPAKEState pwOf` (with the
registration validity precondition that a fresh `storePwdFile uid pw` succeeds and agrees with
`pwOf uid`). -/
theorem opaqueUCOnInput_toAPAKEState [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (pwOf : APAKEUserId → List Bool)
    (i : Fin 2) (x : APAKEInput) (s : OPAQUEUCState q G Nonce Mask Key Tag)
    (hreg : ∀ uid pw, x = .storePwdFile uid pw → s.isCorrupt i = false → s.getFile uid = none →
      pwOf uid = pw ∧ (runRegistration cfg uid pw).isSome) :
    (opaqueUCOnInput cfg i x s).1 = (fapakeOnInput i x (s.toAPAKEState pwOf)).1 ∧
    (opaqueUCOnInput cfg i x s).2.toAPAKEState pwOf =
      (fapakeOnInput i x (s.toAPAKEState pwOf)).2 := by
  dsimp only [opaqueUCOnInput, fapakeOnInput]
  rw [OPAQUEUCState.toAPAKEState_isCorrupt]
  cases hcor : s.isCorrupt i with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | storePwdFile uid pw =>
      cases hf : s.getFile uid with
      | none =>
        obtain ⟨hpw, hsome⟩ := hreg uid pw rfl hcor hf
        obtain ⟨regOut, hrun⟩ := Option.isSome_iff_exists.mp hsome
        simp only [hrun, OPAQUEUCState.toAPAKEState_getFile, hf, Option.map_none,
          OPAQUEUCState.toAPAKEState_setFile, OPAQUEUCFileRecord.toAPAKEFile, hpw]
        exact ⟨trivial, rfl⟩
      | some _ => simp [OPAQUEUCState.toAPAKEState_getFile, hf]
    | compromiseFile uid =>
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        cases hf : s.getFile uid with
        | none => simp [OPAQUEUCState.toAPAKEState_getFile, hf]
        | some f =>
          simp only [OPAQUEUCState.toAPAKEState_getFile, hf, Option.map_some,
            OPAQUEUCState.toAPAKEState_setFile, OPAQUEUCFileRecord.toAPAKEFile, and_self]
      · simp [hi]
    | serverSession sid uid =>
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        cases hf : s.getFile uid <;> cases hr : s.getSession 0 sid <;>
          simp [OPAQUEUCState.toAPAKEState_getFile, OPAQUEUCState.toAPAKEState_getRecord,
            hf, hr, OPAQUEUCSessionRecord.toAPAKESession]
      · simp [hi]
    | clientSession sid uid pw =>
      by_cases hi : i = 1
      · simp only [hi, ↓reduceIte]
        cases hr : s.getSession 1 sid with
        | none =>
          simp only [OPAQUEUCState.toAPAKEState_getRecord, hr, Option.map_none,
            OPAQUEUCState.toAPAKEState_setSession, OPAQUEUCSessionRecord.toAPAKESession, and_self]
        | some _ => simp [OPAQUEUCState.toAPAKEState_getRecord, hr]
      · simp [hi]
    | poll sid =>
      cases hr : s.getSession i sid <;>
        simp [OPAQUEUCState.toAPAKEState_getRecord, hr, OPAQUEUCSessionRecord.toAPAKESession]

/-! ### Real-key honest agreement and mismatch/tampering abort bridges to `fapake` -/

private theorem opaqueUC_setup_state [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (uid : APAKEUserId)
    (sid : PAKESessionId) (pw pwClient : List Bool)
    {regOut : RegistrationOutput G Nonce Key Tag}
    (hreg : runRegistration cfg uid pw = some regOut)
    (s₃ : OPAQUEUCState q G Nonce Mask Key Tag)
    (hs₃ : s₃ =
      (opaqueUCOnInput cfg 1 (.clientSession sid uid pwClient)
        (opaqueUCOnInput cfg 0 (.serverSession sid uid)
          (opaqueUCOnInput cfg 0 (.storePwdFile uid pw)
            { secParam := κ, serverCorrupt := false, clientCorrupt := false }).2).2).2) :
    s₃.getFile uid = some {
      record := regOut.record,
      oprfKey := cfg.params.deriveOprfKey cfg.setup.oprfSeed uid, compromised := false } ∧
    s₃.getSession 0 sid = some { uid := uid, password := none } ∧
    s₃.getSession 1 sid = some {
      uid := uid, password := some pwClient,
      clientState := (generateKE1 cfg.params pwClient (cfg.loginBlind sid) (cfg.clientNonce sid)
        (cfg.clientEphSk sid)).map KE1Result.state,
      ke1 := (generateKE1 cfg.params pwClient (cfg.loginBlind sid) (cfg.clientNonce sid)
        (cfg.clientEphSk sid)).map KE1Result.ke1 } ∧
    s₃.serverCorrupt = false ∧ s₃.clientCorrupt = false ∧ s₃.secParam = κ := by
  subst hs₃
  let s₀ : OPAQUEUCState q G Nonce Mask Key Tag :=
    { secParam := κ, serverCorrupt := false, clientCorrupt := false }
  have hs₀File : s₀.getFile uid = none := rfl
  have hs₀S0 : s₀.getSession 0 sid = none := rfl
  have hs₀S1 : s₀.getSession 1 sid = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1,
      OPAQUEUCState.setFile_serverCorrupt, OPAQUEUCState.setFile_clientCorrupt,
      OPAQUEUCState.setSession_clientCorrupt,
      OPAQUEUCState.getFile_setSession, OPAQUEUCState.getFile_setFile,
      OPAQUEUCState.getSession_setFile, OPAQUEUCState.getSession_setSession,
      s₀, hreg, show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte, Bool.false_eq_true]
  · simp [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1, s₀, hreg]
  · simp [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1, s₀, hreg]
  · simp [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1, s₀, hreg]
  · simp [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1, s₀, hreg]
  · simp [opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₀File, hs₀S0, hs₀S1, s₀, hreg]

/-- **Honest registered key agreement for `opaqueUCProtocol` (real OPAQUE-3DH session key):**
executing honest registration (`storePwdFile`), honest session setup (`serverSession`,
`clientSession`), and the 3-message OPAQUE-3DH exchange (`deliverKE1` → `deliverKE2` →
`deliverKE3`) deterministically delivers the exact matching 3DH session key
`(some (.key clientOut.sessionKey), some (.key clientOut.sessionKey))` from
`opaque_honest_key_agreement` (together with `clientOut.exportKey = regOut.exportKey`). On the
same party interface, `fapake_honest_registered_key_agreement` produces matching key pairs
`(sampleKey κ).eval.map (fun k => (some (.key k), some (.key k)))` for any `sampleKey` and ghost
password map `pwOf` with `pwOf uid = pw`. -/
theorem opaqueUC_honest_key_agreement [Fact q.Prime] [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (uid : APAKEUserId)
    (sid : PAKESessionId) (pw : List Bool) (pwOf : APAKEUserId → List Bool) (hpwOf : pwOf uid = pw)
    (sampleKey : ℕ → ProbComp Key) (chosen₁ chosen₂ : Option Key)
    (hg : cfg.params.envelope.generator ≠ 0) (hpw : cfg.params.oprfH1 pw ≠ 0)
    (hkey : cfg.params.deriveOprfKey cfg.setup.oprfSeed uid ≠ 0) :
    let s₀ : OPAQUEUCState q G Nonce Mask Key Tag :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfg 0 (.storePwdFile uid pw) s₀).2
    let s₂ := (opaqueUCOnInput cfg 0 (.serverSession sid uid) s₁).2
    let s₃ := (opaqueUCOnInput cfg 1 (.clientSession sid uid pw) s₂).2
    let s₄ := (opaqueUCOnNet cfg (.deliverKE1 sid none) s₃).2
    let s₅ := (opaqueUCOnNet cfg (.deliverKE2 sid none) s₄).2
    let s₆ := (opaqueUCOnNet cfg (.deliverKE3 sid none) s₅).2
    ∃ (regOut : RegistrationOutput G Nonce Key Tag)
      (ke1Res : KE1Result q G (List Bool) Nonce)
      (ke2Res : KE2Result G Nonce Mask Key Tag)
      (clientOut : ClientFinishOutput Key Tag),
      runRegistration cfg uid pw = some regOut ∧
      generateKE1 cfg.params pw (cfg.loginBlind sid) (cfg.clientNonce sid)
        (cfg.clientEphSk sid) = some ke1Res ∧
      generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey regOut.record uid
        cfg.setup.oprfSeed ke1Res.ke1 (cfg.clientIdOf uid) (cfg.maskingNonce sid)
        (cfg.serverNonce sid) (cfg.serverEphSk sid) = some ke2Res ∧
      generateKE3 cfg.params ke1Res.state (cfg.clientIdOf uid) cfg.serverId? ke2Res.ke2 =
        some clientOut ∧
      serverFinish ke2Res.state clientOut.ke3 = some clientOut.sessionKey ∧
      clientOut.exportKey = regOut.exportKey ∧
      (opaqueUCOnInput cfg 0 (.poll sid) s₆).1 = some (.key clientOut.sessionKey) ∧
      (opaqueUCOnInput cfg 1 (.poll sid) s₆).1 = some (.key clientOut.sessionKey) ∧
      (do
        let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid 0 chosen₁) (s₃.toAPAKEState pwOf)
        let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid 1 chosen₂) f₁
        return ((fapakeOnInput 0 (.poll sid) f₂).1,
          (fapakeOnInput 1 (.poll sid) f₂).1)).eval =
        (do
          let k ← sampleKey κ
          return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  intro s₀ s₁ s₂ s₃ s₄ s₅ s₆
  obtain ⟨regOut, ke1Res, ke2Res, clientOut, hreg, hke1, hke2, hke3, hfin, hexp⟩ :=
    opaque_honest_key_agreement cfg.params cfg.setup pw uid cfg.serverId? (cfg.clientIdOf uid)
      (cfg.regBlind uid) (cfg.loginBlind sid) (cfg.clientEphSk sid) (cfg.serverEphSk sid)
      (cfg.regEnvNonce uid) (cfg.maskingNonce sid) (cfg.clientNonce sid) (cfg.serverNonce sid)
      hg hpw hkey
  obtain ⟨hs₃File, hs₃S0, hs₃S1, hs₃Cor0, hs₃Cor1, hs₃Sec⟩ :=
    opaqueUC_setup_state cfg κ uid sid pw pw hreg s₃ rfl
  rw [hke1, Option.map_some, Option.map_some] at hs₃S1
  have hsec : (s₃.toAPAKEState pwOf).secParam = κ := hs₃Sec
  have hfapake := fapake_honest_registered_key_agreement sampleKey (s₃.toAPAKEState pwOf) sid uid
    pw (compromised := false) 0 hs₃Cor0 hs₃Cor1
    (by simp [OPAQUEUCState.toAPAKEState_getFile, hs₃File, OPAQUEUCFileRecord.toAPAKEFile, hpwOf])
    (by simp [OPAQUEUCState.toAPAKEState_getRecord, hs₃S0, OPAQUEUCSessionRecord.toAPAKESession])
    (by simp [OPAQUEUCState.toAPAKEState_getRecord, hs₃S1, OPAQUEUCSessionRecord.toAPAKESession])
    chosen₁ chosen₂
  simp only [partner_zero, hsec] at hfapake
  refine ⟨regOut, ke1Res, ke2Res, clientOut, hreg, hke1, hke2, hke3, hfin, hexp, ?_, ?_, hfapake⟩
  · simp [s₆, s₅, s₄, opaqueUCOnNet, deliverSessionStep, hs₃S0, hs₃S1, hs₃File, hke2, hke3, hfin,
      opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₃Cor0]
  · simp [s₆, s₅, s₄, opaqueUCOnNet, deliverSessionStep, hs₃S0, hs₃S1, hs₃File, hke2, hke3, hfin,
      opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₃Cor1, show (1 : Fin 2) ≠ 0 by decide]

private theorem opaqueUC_mismatch_ke1_ke2 [Fact q.Prime] [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (uid : APAKEUserId) (sid : PAKESessionId)
    (pw pwClient : List Bool) (hg : cfg.params.envelope.generator ≠ 0)
    (hpw' : cfg.params.oprfH1 pwClient ≠ 0)
    (hkey : cfg.params.deriveOprfKey cfg.setup.oprfSeed uid ≠ 0) :
    let idealRec := (idealRegistrationOutput cfg.params
      (cfg.params.deriveOprfKey cfg.setup.oprfSeed uid) pw
      (cfg.setup.serverPublicKey cfg.params.envelope.generator) cfg.serverId?
      (cfg.clientIdOf uid) (cfg.regEnvNonce uid)).record
    ∃ (ke1Res : KE1Result q G (List Bool) Nonce) (ke2Res : KE2Result G Nonce Mask Key Tag),
      generateKE1 cfg.params pwClient (cfg.loginBlind sid) (cfg.clientNonce sid)
        (cfg.clientEphSk sid) = some ke1Res ∧
      generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey idealRec uid
        cfg.setup.oprfSeed ke1Res.ke1 (cfg.clientIdOf uid) (cfg.maskingNonce sid)
        (cfg.serverNonce sid) (cfg.serverEphSk sid) = some ke2Res := by
  intro idealRec
  have hke1Some : (generateKE1 cfg.params pwClient (cfg.loginBlind sid) (cfg.clientNonce sid)
      (cfg.clientEphSk sid)).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, generateKE1_eq_none_iff]
    exact hpw'
  obtain ⟨ke1Res, hke1⟩ := Option.isSome_iff_exists.mp hke1Some
  have hke1Def := hke1
  simp only [generateKE1, OPRF.RFC9497.blind, ite_eq_right hpw', Option.map_some,
    Option.some.injEq] at hke1Def
  have hke2Some : (generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey idealRec uid
      cfg.setup.oprfSeed ke1Res.ke1 (cfg.clientIdOf uid) (cfg.maskingNonce sid)
      (cfg.serverNonce sid) (cfg.serverEphSk sid)).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, generateKE2_eq_none_iff, ← hke1Def]
    exact not_or.mpr ⟨hkey, not_or.mpr ⟨hg, not_or.mpr ⟨(smul_ne_zero_iff_ne _).mpr hg,
      not_or.mpr ⟨(smul_ne_zero_iff_ne _).mpr hg, (smul_ne_zero_iff_ne _).mpr hpw'⟩⟩⟩⟩
  obtain ⟨ke2Res, hke2⟩ := Option.isSome_iff_exists.mp hke2Some
  exact ⟨ke1Res, ke2Res, hke1, hke2⟩

/-- **Deterministic single-execution non-collision wrong-password abort step bridged to `fapake`
(a deterministic step toward wrong-password abort emulation, not a computational/ROM security
proof):** when the client runs login with `pwClient` against a registered password `pw` and the
single concrete execution satisfies `WrongPasswordNoCollision` (which entails `pwClient ≠ pw` when
`generator ≠ 0` and constrains only the actual unmasked tuple reached by `generateKE3`, rather than
global injectivity), the pull-based OPAQUE-3DH exchange
(`deliverKE1` → `deliverKE2` → `deliverKE3`) deterministically delivers
`(some .abort, some .abort)`, matching `fapake_honest_mismatch_aborts` identically for every
`sampleKey` and every ghost password map `pwOf` with `pwOf uid = pw`. Full computational/ROM
wrong-password security remains open (`#18437`). -/
theorem opaqueUC_mismatch_aborts_matches_fapake_of_noCollision [Fact q.Prime] [DecidableEq G]
    [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (uid : APAKEUserId)
    (sid : PAKESessionId) (pw pwClient : List Bool) (pwOf : APAKEUserId → List Bool)
    (hpwOf : pwOf uid = pw) (sampleKey : ℕ → ProbComp Key) (chosen₁ chosen₂ : Option Key)
    (hg : cfg.params.envelope.generator ≠ 0) (hpw : cfg.params.oprfH1 pw ≠ 0)
    (hkey : cfg.params.deriveOprfKey cfg.setup.oprfSeed uid ≠ 0)
    (hNoColl : WrongPasswordNoCollision cfg.params cfg.setup pw pwClient uid cfg.serverId?
      (cfg.clientIdOf uid) (cfg.regEnvNonce uid) (cfg.maskingNonce sid) (cfg.clientNonce sid)
      (cfg.serverNonce sid) (cfg.loginBlind sid) (cfg.clientEphSk sid) (cfg.serverEphSk sid)) :
    let s₀ : OPAQUEUCState q G Nonce Mask Key Tag :=
      { secParam := κ, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (opaqueUCOnInput cfg 0 (.storePwdFile uid pw) s₀).2
    let s₂ := (opaqueUCOnInput cfg 0 (.serverSession sid uid) s₁).2
    let s₃ := (opaqueUCOnInput cfg 1 (.clientSession sid uid pwClient) s₂).2
    let s₄ := (opaqueUCOnNet cfg (.deliverKE1 sid none) s₃).2
    let s₅ := (opaqueUCOnNet cfg (.deliverKE2 sid none) s₄).2
    let s₆ := (opaqueUCOnNet cfg (.deliverKE3 sid none) s₅).2
    ((opaqueUCOnInput cfg 0 (.poll sid) s₆).1, (opaqueUCOnInput cfg 1 (.poll sid) s₆).1) =
      (some .abort, some .abort) ∧
    PMF.pure ((opaqueUCOnInput cfg 0 (.poll sid) s₆).1, (opaqueUCOnInput cfg 1 (.poll sid) s₆).1) =
      (do
        let (_, f₁) ← fapakeOnBackdoor sampleKey (.newKey sid 0 chosen₁) (s₃.toAPAKEState pwOf)
        let (_, f₂) ← fapakeOnBackdoor sampleKey (.newKey sid 1 chosen₂) f₁
        return ((fapakeOnInput 0 (.poll sid) f₂).1,
          (fapakeOnInput 1 (.poll sid) f₂).1)).eval := by
  intro s₀ s₁ s₂ s₃ s₄ s₅ s₆
  have hreg := finalizeRegistration_eq_some cfg.params pw (cfg.regBlind uid)
    (cfg.setup.serverPublicKey cfg.params.envelope.generator) uid cfg.setup.oprfSeed
    cfg.serverId? (cfg.clientIdOf uid) (cfg.regEnvNonce uid) hpw hkey
    ((smul_ne_zero_iff_ne _).mpr hg)
  obtain ⟨hs₃File, hs₃S0, hs₃S1, hs₃Cor0, hs₃Cor1, _⟩ :=
    opaqueUC_setup_state cfg κ uid sid pw pwClient hreg s₃ rfl
  have habort :
      ((opaqueUCOnInput cfg 0 (.poll sid) s₆).1, (opaqueUCOnInput cfg 1 (.poll sid) s₆).1) =
        (some .abort, some .abort) := by
    by_cases hpw' : cfg.params.oprfH1 pwClient = 0
    · rw [(generateKE1_eq_none_iff ..).mpr hpw', Option.map_none, Option.map_none] at hs₃S1
      simp [s₆, s₅, s₄, opaqueUCOnNet, deliverSessionStep, hs₃S0, hs₃S1, opaqueUCOnInput,
        OPAQUEUCState.isCorrupt, hs₃Cor0, hs₃Cor1,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
    · obtain ⟨ke1Res, ke2Res, hke1, hke2⟩ :=
        opaqueUC_mismatch_ke1_ke2 cfg uid sid pw pwClient hg hpw' hkey
      have hke3None := generateKE3_wrong_password_aborts_of_noCollision cfg.params cfg.setup pw
        pwClient uid cfg.serverId? (cfg.clientIdOf uid) (cfg.regEnvNonce uid) (cfg.maskingNonce sid)
        (cfg.clientNonce sid) (cfg.serverNonce sid) (cfg.loginBlind sid) (cfg.clientEphSk sid)
        (cfg.serverEphSk sid) hNoColl ke1Res ke2Res hke1 hke2
      rw [hke1, Option.map_some, Option.map_some] at hs₃S1
      simp [s₆, s₅, s₄, opaqueUCOnNet, deliverSessionStep, hs₃S0, hs₃S1, hs₃File, hke2, hke3None,
        opaqueUCOnInput, OPAQUEUCState.isCorrupt, hs₃Cor0, hs₃Cor1,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
  have hne : pwClient ≠ pw := by
    rintro rfl
    let oprfKey := cfg.params.deriveOprfKey cfg.setup.oprfSeed uid
    let serverPk := cfg.setup.serverPublicKey cfg.params.envelope.generator
    let regOut := idealRegistrationOutput cfg.params oprfKey pwClient serverPk cfg.serverId?
      (cfg.clientIdOf uid) (cfg.regEnvNonce uid)
    let rpwd := cfg.params.deriveRandomizedPwd
      (cfg.params.oprfH2 pwClient (oprfKey • cfg.params.oprfH1 pwClient))
    have hdec : cfg.params.decodeMasked
        (-cfg.params.deriveMaskingPad (cfg.params.envelope.deriveMaskingKey rpwd)
            (cfg.maskingNonce sid) +
          (cfg.params.deriveMaskingPad regOut.record.maskingKey (cfg.maskingNonce sid) +
            cfg.params.encodeMasked serverPk regOut.record.envelope)) =
        some (serverPk, regOut.record.envelope) := by
      simp only [regOut, idealRegistrationOutput, createEnvelope_maskingKey, neg_add_cancel_left,
        OPAQUEParams.decodeMasked_encodeMasked, rpwd]
    have hrec := recoverEnvelope_createEnvelope cfg.params.envelope rpwd serverPk cfg.serverId?
      (cfg.clientIdOf uid) (cfg.regEnvNonce uid)
    have hsk := (hNoColl serverPk regOut.record.envelope _ hdec
      ((smul_ne_zero_iff_ne _).mpr hg) hrec).1
    simp only [regOut, idealRegistrationOutput, createEnvelope_envelopeNonce] at hsk
    exact hsk rfl
  have hfapake := fapake_honest_mismatch_aborts sampleKey (s₃.toAPAKEState pwOf) sid uid
    (compromised := false) hne 0 hs₃Cor0 hs₃Cor1
    (by simp [OPAQUEUCState.toAPAKEState_getFile, hs₃File, OPAQUEUCFileRecord.toAPAKEFile, hpwOf])
    (by simp [OPAQUEUCState.toAPAKEState_getRecord, hs₃S0, OPAQUEUCSessionRecord.toAPAKESession])
    (by simp [OPAQUEUCState.toAPAKEState_getRecord, hs₃S1, OPAQUEUCSessionRecord.toAPAKESession])
    chosen₁ chosen₂
  simp only [partner_zero] at hfapake
  exact ⟨habort, by rw [habort, hfapake]⟩

/-- **Tampered `KE2` abort in `opaqueUCProtocol`:** delivering any tampered `KE2` on which
`generateKE3` aborts (such as a substituted server public key, a corrupted envelope authentication
tag, or a corrupted `serverMac`) causes the client session to deliver `some APAKEOutput.abort` on
`poll sid`. -/
theorem opaqueUC_tampered_ke2_aborts [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (sid : PAKESessionId)
    (crec : OPAQUEUCSessionRecord q G Nonce Mask Key Tag)
    (cst : ClientLoginState q G (List Bool) Nonce) (tamperedKE2 : KE2 G Nonce Mask Tag)
    (hcor : s.clientCorrupt = false) (hrec : s.getSession 1 sid = some crec)
    (hout : crec.outcome = none) (hcst : crec.clientState = some cst)
    (hfail : generateKE3 cfg.params cst (cfg.clientIdOf crec.uid) cfg.serverId? tamperedKE2 =
      none) :
    (opaqueUCOnInput cfg 1 (.poll sid)
      (opaqueUCOnNet cfg (.deliverKE2 sid (some tamperedKE2)) s).2).1 =
    some APAKEOutput.abort := by
  simp [opaqueUCOnNet, deliverSessionStep, hrec, hout, hcst, hfail, opaqueUCOnInput,
    OPAQUEUCState.isCorrupt, hcor]

/-! ### Pre-compromise, cross-user isolation, and write-once session terminalization -/

private structure OPAQUEUCInvClosure (allowCompromise : APAKEUserId → Prop)
    (P : OPAQUEUCState q G Nonce Mask Key Tag → Prop) : Prop where
  storeFile : ∀ s u f, f.compromised = s.serverCorrupt → P s → P (s.setFile u f)
  compromiseFile : ∀ s u (f : OPAQUEUCFileRecord q G Nonce Key Tag),
    allowCompromise u → P s → P (s.setFile u { f with compromised := true })
  stealFile : ∀ s u (f : OPAQUEUCFileRecord q G Nonce Key Tag),
    s.serverCorrupt = true → P s → P (s.setFile u { f with compromised := true })
  updateSession : ∀ s p sid (r : OPAQUEUCSessionRecord q G Nonce Mask Key Tag),
    (s.getSession p sid = none ∨
      ∃ r₀, s.getSession p sid = some r₀ ∧ r₀.outcome = none ∧
        (r₀.ke2 = none ∨ (r.ke2 = r₀.ke2 ∧ r.serverState = r₀.serverState))) →
    P s → P (s.setSession p sid r)

private theorem opaqueUCOnInput_inv [DecidableEq G]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id)
    {allowCompromise : APAKEUserId → Prop}
    {P : OPAQUEUCState q G Nonce Mask Key Tag → Prop}
    (hP : OPAQUEUCInvClosure allowCompromise P)
    (i : Fin 2) (x : APAKEInput) (hx : ∀ u, i = 0 → x = .compromiseFile u → allowCompromise u)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (hs : P s) :
    P (opaqueUCOnInput cfg i x s).2 := by
  dsimp only [opaqueUCOnInput]
  cases s.isCorrupt i with
  | true => simpa using hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | poll _ => exact hs
    | storePwdFile uid pw =>
      dsimp only
      cases s.getFile uid with
      | none =>
        cases runRegistration cfg uid pw with
        | none => exact hs
        | some _ => exact hP.storeFile s uid _ rfl hs
      | some _ => exact hs
    | compromiseFile uid =>
      dsimp only
      split_ifs with hi
      · cases s.getFile uid with
        | none => exact hs
        | some f => exact hP.compromiseFile s uid f (hx uid hi rfl) hs
      · exact hs
    | serverSession sid uid =>
      dsimp only
      split_ifs
      · cases s.getFile uid with
        | none => exact hs
        | some _ =>
          cases hrec : s.getSession 0 sid with
          | none => exact hP.updateSession s 0 sid _ (Or.inl hrec) hs
          | some _ => exact hs
      · exact hs
    | clientSession sid uid pw =>
      dsimp only
      split_ifs
      · cases hrec : s.getSession 1 sid with
        | none => exact hP.updateSession s 1 sid _ (Or.inl hrec) hs
        | some _ => exact hs
      · exact hs

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] in
private theorem opaqueUCInv_deliver_step {St Msg Out : Type}
    {allowCompromise : APAKEUserId → Prop}
    {P : OPAQUEUCState q G Nonce Mask Key Tag → Prop}
    (hP : OPAQUEUCInvClosure allowCompromise P)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId) (hs : P s)
    (getSt : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option St) (msg? : Option Msg)
    (verify : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → St → Msg → Option Out)
    (keyOf : Out → Key)
    (ke3Of : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option Out → Option (KE3 Tag)) :
    P (deliverSessionStep s p sid getSt msg? verify keyOf ke3Of).2 := by
  dsimp only [deliverSessionStep]
  cases hrec : s.getSession p sid with
  | none => exact hs
  | some rec =>
    dsimp only
    cases hout : rec.outcome with
    | some _ => simp [hs]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hup (ke3' : Option (KE3 Tag)) (out' : Option (APAKEOutput Key)) :
          P (s.setSession p sid { rec with ke3 := ke3', outcome := out' }) :=
        hP.updateSession s p sid _ (Or.inr ⟨rec, hrec, hout, Or.inr ⟨rfl, rfl⟩⟩) hs
      cases hst : getSt rec with
      | none => exact hup _ _
      | some st =>
        cases hmsg : msg? with
        | none => exact hup _ _
        | some msg =>
          cases hver : verify rec st msg <;> simp only [hver] <;> exact hup _ _

private theorem opaqueUCOnNet_inv [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id)
    {allowCompromise : APAKEUserId → Prop}
    {P : OPAQUEUCState q G Nonce Mask Key Tag → Prop}
    (hP : OPAQUEUCInvClosure allowCompromise P)
    (qNet : OPAQUEUCNetQ G Nonce Mask Tag)
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (hs : P s) :
    P (opaqueUCOnNet cfg qNet s).2 := by
  cases qNet with
  | listFiles | listSessions | readFile _ | readSession _ _ | readKE1 _ | readKE2 _ | readKE3 _
  | offlineCheck _ _ => exact hs
  | deliverKE1 sid ke1? =>
    dsimp only [opaqueUCOnNet]
    cases hrec : s.getSession 0 sid with
    | none => exact hs
    | some srec =>
      dsimp only
      cases hout : srec.outcome with
      | some _ => simp [hs]
      | none =>
        cases hke2 : srec.ke2 with
        | some _ => simp [hs]
        | none =>
          simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases hke1 : ke1?.orElse
              (fun () => (s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke1) with
          | none => exact hs
          | some ke1 =>
            cases hfile : s.getFile srec.uid with
            | none => exact hs
            | some file =>
              cases hgen : generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey
                  file.record srec.uid cfg.setup.oprfSeed ke1 (cfg.clientIdOf srec.uid)
                  (cfg.maskingNonce sid) (cfg.serverNonce sid) (cfg.serverEphSk sid) <;>
                simp only [hgen] <;>
                exact hP.updateSession s 0 sid _ (Or.inr ⟨srec, hrec, hout, Or.inl hke2⟩) hs
  | deliverKE2 sid ke2? =>
    exact opaqueUCInv_deliver_step hP s 1 sid hs OPAQUEUCSessionRecord.clientState
      (ke2?.orElse fun () => (s.getSession 0 sid).bind OPAQUEUCSessionRecord.ke2)
      (fun crec cst ke2 => generateKE3 cfg.params cst (cfg.clientIdOf crec.uid) cfg.serverId? ke2)
      ClientFinishOutput.sessionKey (fun _ out? => out?.map ClientFinishOutput.ke3)
  | deliverKE3 sid ke3? =>
    exact opaqueUCInv_deliver_step hP s 0 sid hs OPAQUEUCSessionRecord.serverState
      (ke3?.orElse fun () => (s.getSession 1 sid).bind OPAQUEUCSessionRecord.ke3)
      (fun _ sst ke3 => serverFinish sst ke3) id (fun srec _ => srec.ke3)
  | stealRecord uid =>
    dsimp only [opaqueUCOnNet]
    cases s.getFile uid with
    | none => exact hs
    | some f =>
      cases hcor : s.serverCorrupt with
      | true =>
        simp only [↓reduceIte]
        exact hP.stealFile s uid f hcor hs
      | false =>
        by_cases hc : f.compromised <;> simp [hc, hs]
  | abortSession sid p =>
    dsimp only [opaqueUCOnNet]
    cases hrec : s.getSession p sid with
    | none => exact hs
    | some rec =>
      dsimp only
      cases hout : rec.outcome with
      | some _ => simp [hs]
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        exact hP.updateSession s p sid _ (Or.inr ⟨rec, hrec, hout, Or.inr ⟨rfl, rfl⟩⟩) hs

private theorem opaqueUC_runFrom_inv [DecidableEq G] [DecidableEq Tag] {α : Type}
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (C : Finset (Fin 2))
    (allowCompromise : APAKEUserId → Prop)
    (Q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (OPAQUEUCNetQ G Nonce Mask Tag) → Prop)
    (hQ : ∀ i x u, (Q (.inl (i, x)) ∨ Q (.inr (.inl (i, x)))) → i = 0 →
      x = .compromiseFile u → allowCompromise u)
    {P : OPAQUEUCState q G Nonce Mask Key Tag → Prop}
    (hP : OPAQUEUCInvClosure allowCompromise P)
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag} (hs₀ : P s₀)
    {a : α} {s' : OPAQUEUCState q G Nonce Mask Key Tag}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog s₀)).support) :
    P s' := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C (opaqueUCProtocol cfg κ C)) Q
    (fun s₁ s₂ => P s₁ → P s₂) (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1))
    prog hprog s₀ hx ?_ hs₀
  intro qStep s₁ y hq hy hs₁
  rcases qStep with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | qNet⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      exact hy ▸ hs₁
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      exact Machine.mem_support_closeEval_pure.mp hy ▸
        opaqueUCOnInput_inv cfg hP i inp (fun u hi0 hx => hQ i inp u (Or.inl hq) hi0 hx) s₁ hs₁
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact Machine.mem_support_closeEval_pure.mp hr ▸
        opaqueUCOnInput_inv cfg hP i inp (fun u hi0 hx => hQ i inp u (Or.inr hq) hi0 hx) s₁ hs₁
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.mem_support_pure_iff] at hy
      exact hy ▸ hs₁
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, rfl⟩
    exact Machine.mem_support_closeEval_pure.mp hr ▸ opaqueUCOnNet_inv cfg hP qNet s₁ hs₁

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] in
private theorem opaqueUC_uncompromised_closure (pwOf : APAKEUserId → List Bool)
    (uid : APAKEUserId) :
    OPAQUEUCInvClosure (fun u => u ≠ uid)
      (fun s : OPAQUEUCState q G Nonce Mask Key Tag =>
        s.serverCorrupt = false ∧ (s.toAPAKEState pwOf).IsUncompromised uid) where
  storeFile s u f hcomp := fun ⟨hnc, hu⟩ => ⟨hnc, fun file hfile => by
    rw [OPAQUEUCState.toAPAKEState_setFile, APAKEState.getFile_setFile] at hfile
    split_ifs at hfile
    · exact Option.some.inj hfile ▸ hcomp.trans hnc
    · exact hu file hfile⟩
  compromiseFile s u f hne := fun ⟨hnc, hu⟩ => ⟨hnc, fun file hfile => by
    simp only [OPAQUEUCState.toAPAKEState_setFile, APAKEState.getFile_setFile,
      hne.symm, ↓reduceIte] at hfile
    exact hu file hfile⟩
  stealFile _ _ _ hcor := fun ⟨hnc, _⟩ => absurd hcor (by simp [hnc])
  updateSession _ _ _ _ _ := fun ⟨hnc, hu⟩ => ⟨hnc, hu⟩

private theorem opaqueUC_reject_of_uncompromised [DecidableEq G] [DecidableEq Tag]
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (pwOf : APAKEUserId → List Bool)
    {s : OPAQUEUCState q G Nonce Mask Key Tag} {uid : APAKEUserId}
    (hnc : s.serverCorrupt = false) (hu : (s.toAPAKEState pwOf).IsUncompromised uid)
    (pwGuess : List Bool) :
    opaqueUCOnNet cfg (.stealRecord uid) s = (.stolenRecord none, s) ∧
    opaqueUCOnNet cfg (.offlineCheck uid pwGuess) s = (.checkResult false, s) := by
  cases hf : s.getFile uid with
  | none => simp [opaqueUCOnNet, hf]
  | some file =>
    have hcomp : file.compromised = false :=
      hu (file.toAPAKEFile (pwOf uid)) (by simp [OPAQUEUCState.toAPAKEState_getFile, hf])
    simp [opaqueUCOnNet, hf, hnc, hcomp]

/-- **Unrestricted network pre-compromise flag-gating for `opaqueUCProtocol`:** on an honest server
(`s₀.serverCorrupt = false`) with `(s₀.toAPAKEState pwOf).IsUncompromised uid`, every unrestricted
network program `prog` preserves `s'.serverCorrupt = false` and
`(s'.toAPAKEState pwOf).IsUncompromised uid` (so
`fapake_unrestricted_backdoor_preserves_uncompromised` applies directly on `s'.toAPAKEState pwOf`)
and gates `stealRecord` and `offlineCheck` off (returning `none` and `false` respectively). This
proves state-flag gating of `stealRecord` and `offlineCheck` only, not password secrecy from
online `KE1`/`KE2`/`KE3` wire transcripts (`#18437`). -/
theorem opaqueUC_unrestricted_net_preserves_uncompromised [DecidableEq G] [DecidableEq Tag]
    {α : Type} (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id)
    (pwOf : APAKEUserId → List Bool) (uid : APAKEUserId)
    (prog : ProbOracleComp
      (netSpec (OPAQUEUCNetQ G Nonce Mask Tag) (OPAQUEUCNetR q G Nonce Mask Key Tag)) α)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag}
    (hnc₀ : s₀.serverCorrupt = false) (hu₀ : (s₀.toAPAKEState pwOf).IsUncompromised uid)
    {a : α} {s' : OPAQUEUCState q G Nonce Mask Key Tag}
    (hx : (a, s') ∈ (ProbOracleComp.runWith
      (fun qNet s => PMF.pure (opaqueUCOnNet cfg qNet s)) prog s₀).support)
    (pwGuess : List Bool) :
    s'.serverCorrupt = false ∧ (s'.toAPAKEState pwOf).IsUncompromised uid ∧
    opaqueUCOnNet cfg (.stealRecord uid) s' = (.stolenRecord none, s') ∧
    opaqueUCOnNet cfg (.offlineCheck uid pwGuess) s' = (.checkResult false, s') := by
  have hinv : s'.serverCorrupt = false ∧ (s'.toAPAKEState pwOf).IsUncompromised uid := by
    induction prog using ProbOracleComp.induction generalizing s₀ with
    | pure r =>
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      exact hx.2 ▸ ⟨hnc₀, hu₀⟩
    | sample_bind n cont ih =>
      rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨i, _, hi⟩
      exact ih i hnc₀ hu₀ hi
    | query_bind qNet cont ih =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨r, s₁⟩, hstep, hcont⟩
      rw [PMF.mem_support_pure_iff] at hstep
      obtain ⟨hnc₁, hu₁⟩ := hstep ▸ opaqueUCOnNet_inv cfg
        (opaqueUC_uncompromised_closure pwOf uid) qNet s₀ ⟨hnc₀, hu₀⟩
      exact ih r hnc₁ hu₁ hcont
  obtain ⟨hsteal, hoff⟩ := opaqueUC_reject_of_uncompromised cfg pwOf hinv.1 hinv.2 pwGuess
  exact ⟨hinv.1, hinv.2, hsteal, hoff⟩

/-- **Cross-user compromise flag-gating isolation bridged to `fapake`:** on an honest server
(`s₀.serverCorrupt = false`), environment-driven breach `compromiseFile uid₁` for `uid₁ ≠ uid₂`
commutes with `toAPAKEState pwOf`, preserves `uid₂`'s uncompromised flag across every routed
execution of `opaqueUCProtocol` satisfying `opaqueNoCompromiseInput uid₂` (with unrestricted
network queries), gates `stealRecord uid₂` and `offlineCheck uid₂ pwGuess` off, and matches
`fapake_compromise_isolation sampleKey` on `s₀.toAPAKEState pwOf`. This proves state-flag gating of
`stealRecord` and `offlineCheck` only, not password secrecy from online `KE1`/`KE2`/`KE3` wire
transcripts (`#18437`). -/
theorem opaqueUC_compromise_isolation_matches_fapake [DecidableEq G] [DecidableEq Tag]
    {α β : Type} (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id)
    (pwOf : APAKEUserId → List Bool) (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2))
    {uid₁ uid₂ : APAKEUserId} (hne : uid₁ ≠ uid₂)
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (opaqueNoCompromiseInput uid₂))
      prog)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag}
    (hnc₀ : s₀.serverCorrupt = false) (hu₀ : (s₀.toAPAKEState pwOf).IsUncompromised uid₂)
    {a : α} {s₂ : OPAQUEUCState q G Nonce Mask Key Tag}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog
        (opaqueUCOnInput cfg 0 (.compromiseFile uid₁) s₀).2)).support)
    (fprog : APAKEProg Key β)
    (hfprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uid₂)) fprog)
    {b : β} {f₂ : APAKEState Key}
    (hfx : (b, f₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom fprog
        ((opaqueUCOnInput cfg 0 (.compromiseFile uid₁) s₀).2.toAPAKEState pwOf))).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s₂.serverCorrupt = false ∧ (s₂.toAPAKEState pwOf).IsUncompromised uid₂ ∧
    opaqueUCOnNet cfg (.stealRecord uid₂) s₂ = (.stolenRecord none, s₂) ∧
    opaqueUCOnNet cfg (.offlineCheck uid₂ pwGuess) s₂ = (.checkResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid₂ pwGuess) f₂ =
      pure (.testResult false, f₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid₂) f₂ = pure (.testResult false, f₂) := by
  have hQ : ∀ (i : Fin 2) (x : APAKEInput) u,
      (opaqueNoCompromiseInput (G := G) (Nonce := Nonce) (Mask := Mask) (Tag := Tag) uid₂
          (.inl (i, x)) ∨
        opaqueNoCompromiseInput (G := G) (Nonce := Nonce) (Mask := Mask) (Tag := Tag) uid₂
          (.inr (.inl (i, x)))) →
      i = 0 → x = .compromiseFile u → u ≠ uid₂ := by
    rintro _ _ u (hq | hq) rfl rfl <;> exact hq
  obtain ⟨hnc₁, hu₁⟩ := opaqueUCOnInput_inv cfg (opaqueUC_uncompromised_closure pwOf uid₂) 0
    (.compromiseFile uid₁) (fun _ _ hu => APAKEInput.compromiseFile.inj hu ▸ hne) s₀ ⟨hnc₀, hu₀⟩
  obtain ⟨hnc₂, hu₂⟩ := opaqueUC_runFrom_inv cfg κ C (fun u => u ≠ uid₂)
    (opaqueNoCompromiseInput uid₂) hQ (opaqueUC_uncompromised_closure pwOf uid₂) prog hprog
    ⟨hnc₁, hu₁⟩ hx
  obtain ⟨hsteal, hoff⟩ := opaqueUC_reject_of_uncompromised cfg pwOf hnc₂ hu₂ pwGuess
  have hcomm := (opaqueUCOnInput_toAPAKEState cfg pwOf 0 (.compromiseFile uid₁) s₀
    (fun _ _ h => nomatch h)).2
  rw [hcomm] at hfx
  obtain ⟨_, _, hfoff, hfimp⟩ := fapake_compromise_isolation sampleKey κ C hne fprog hfprog
    hnc₀ hu₀ hfx pwGuess sid
  exact ⟨hnc₂, hu₂, hsteal, hoff, hfoff, hfimp⟩

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] in
private theorem opaqueUC_outcome_latched_closure (p : Fin 2) (sid : PAKESessionId)
    (out : APAKEOutput Key) :
    OPAQUEUCInvClosure (fun _ => True)
      (fun s : OPAQUEUCState q G Nonce Mask Key Tag =>
        ∃ rec, s.getSession p sid = some rec ∧ rec.outcome = some out) where
  storeFile _ _ _ _ h := h
  compromiseFile _ _ _ _ h := h
  stealFile _ _ _ _ h := h
  updateSession s p' sid' r hcond := fun ⟨rec, hrec, hout⟩ => by
    by_cases h : p = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      rcases hcond with hnone | ⟨r₀, hr₀, hnone0, _⟩
      · exact absurd (hnone.symm.trans hrec) (by simp)
      · have heq : r₀ = rec := Option.some.inj (hr₀.symm.trans hrec)
        exact absurd (heq ▸ hnone0) (by simp [hout])
    · exact ⟨rec, by simp only [OPAQUEUCState.getSession_setSession, h, ↓reduceIte, hrec], hout⟩

/-- **Write-once session outcome persistence linked to `fapake`:** once `(p, sid)` has latched an
outcome `some out` in `s₁`, that outcome stays permanently latched across every subsequent routed
execution of `opaqueUCProtocol` (arbitrary interleaved party inputs and network deliveries). In any
reachable state `s₂`:
* `(p, sid)` retains `outcome = some out`;
* `abortSession sid p` is a state-preserving no-op;
* on the ghost `fapake` projection `f := s₂.toAPAKEState pwOf`, `testPwd` rejects every online
  guess (`false`) and `newKey` is a state-preserving no-op (matching `fapake`'s write-once
  completion semantics). -/
theorem opaqueUC_session_outcome_writeOnce [DecidableEq G] [DecidableEq Tag] {α : Type}
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (pwOf : APAKEUserId → List Bool)
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2))
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    {s₁ : OPAQUEUCState q G Nonce Mask Key Tag} (p : Fin 2) (sid : PAKESessionId)
    {rec₁ : OPAQUEUCSessionRecord q G Nonce Mask Key Tag} {out : APAKEOutput Key}
    (hrec₁ : s₁.getSession p sid = some rec₁) (hout₁ : rec₁.outcome = some out)
    {a : α} {s₂ : OPAQUEUCState q G Nonce Mask Key Tag}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog s₁)).support)
    (pwGuess : List Bool) (chosen : Option Key) :
    (∃ rec₂, s₂.getSession p sid = some rec₂ ∧ rec₂.outcome = some out) ∧
    (opaqueUCOnNet cfg (.abortSession sid p) s₂).2 = s₂ ∧
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) (s₂.toAPAKEState pwOf) =
      pure (.testResult false, s₂.toAPAKEState pwOf) ∧
    fapakeOnBackdoor sampleKey (.newKey sid p chosen) (s₂.toAPAKEState pwOf) =
      pure (.keyDelivered ((s₂.toAPAKEState pwOf).getView p sid), s₂.toAPAKEState pwOf) := by
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hout₂⟩ := opaqueUC_runFrom_inv cfg κ C (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (opaqueUC_outcome_latched_closure p sid out) prog hprogAll
    ⟨rec₁, hrec₁, hout₁⟩ h₂
  refine ⟨⟨rec₂, hrec₂, hout₂⟩, ?_, ?_, ?_⟩
  · simp [opaqueUCOnNet, hrec₂, hout₂]
  · simp [fapakeOnBackdoor, OPAQUEUCState.toAPAKEState_getRecord, hrec₂,
      OPAQUEUCSessionRecord.toAPAKESession, hout₂]
  · simp [fapakeOnBackdoor, APAKEState.getView, OPAQUEUCState.toAPAKEState_getRecord, hrec₂,
      OPAQUEUCSessionRecord.toAPAKESession, hout₂]

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] in
private theorem deliverSessionStep_latches {St Msg Out : Type}
    (s : OPAQUEUCState q G Nonce Mask Key Tag) (p : Fin 2) (sid : PAKESessionId)
    {rec₀ : OPAQUEUCSessionRecord q G Nonce Mask Key Tag} (hrec₀ : s.getSession p sid = some rec₀)
    (getSt : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option St) (msg? : Option Msg)
    (verify : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → St → Msg → Option Out)
    (keyOf : Out → Key)
    (ke3Of : OPAQUEUCSessionRecord q G Nonce Mask Key Tag → Option Out → Option (KE3 Tag)) :
    ∃ out rec₁,
      (deliverSessionStep s p sid getSt msg? verify keyOf ke3Of).2.getSession p sid = some rec₁ ∧
      rec₁.outcome = some out := by
  dsimp only [deliverSessionStep]
  rw [hrec₀]
  dsimp only
  cases hout : rec₀.outcome with
  | some out => exact ⟨out, rec₀, by simp [hrec₀], hout⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases hst : getSt rec₀ with
    | none => exact ⟨.abort, { rec₀ with ke3 := ke3Of rec₀ none, outcome := some .abort },
        by simp, rfl⟩
    | some st =>
      cases hmsg : msg? with
      | none => exact ⟨.abort, { rec₀ with ke3 := ke3Of rec₀ none, outcome := some .abort },
          by simp, rfl⟩
      | some msg =>
        cases hver : verify rec₀ st msg with
        | none =>
          exact ⟨.abort, { rec₀ with ke3 := ke3Of rec₀ none, outcome := some .abort },
            by simp [hver], rfl⟩
        | some out =>
          exact ⟨.key (keyOf out),
            { rec₀ with ke3 := ke3Of rec₀ (some out), outcome := some (.key (keyOf out)) },
            by simp [hver], rfl⟩

omit [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask] in
private theorem opaqueUC_deliverKE1_latched_closure (sid : PAKESessionId)
    (targetKe2 : Option (KE2 G Nonce Mask Tag)) :
    OPAQUEUCInvClosure (fun _ => True)
      (fun s : OPAQUEUCState q G Nonce Mask Key Tag =>
        ∃ rec, s.getSession 0 sid = some rec ∧
          (rec.outcome.isSome ∨ rec.ke2.isSome) ∧ rec.ke2 = targetKe2) where
  storeFile _ _ _ _ h := h
  compromiseFile _ _ _ _ h := h
  stealFile _ _ _ _ h := h
  updateSession s p' sid' r hcond := fun ⟨rec, hrec, hlat, hke2⟩ => by
    by_cases h : (0 : Fin 2) = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      rcases hcond with hnone | ⟨r₀, hr₀, hout0, hke20⟩
      · exact absurd (hnone.symm.trans hrec) (by simp)
      · have heq : r₀ = rec := Option.some.inj (hr₀.symm.trans hrec)
        subst heq
        rcases hlat with houtSome | hke2Some
        · simp [hout0] at houtSome
        · rcases hke20 with hke2None | ⟨hrKe2, _⟩
          · simp [hke2None] at hke2Some
          · exact ⟨r, by simp, Or.inr (hrKe2 ▸ hke2Some), hrKe2.trans hke2⟩
    · exact ⟨rec, by simp only [OPAQUEUCState.getSession_setSession, h, ↓reduceIte, hrec],
        hlat, hke2⟩

/-- **Single-attempt write-once processing for server `deliverKE1`:** once an active server
session `(0, sid)` processes its first `deliverKE1` with an available `KE1` message and registered
user file (latching either `ke2`/`serverState` on `generateKE2` success or `outcome = some .abort`
on failure), that server session never evaluates `generateKE2` again across any subsequent routed
execution of `opaqueUCProtocol`: every later `deliverKE1 sid ke1?₂` returns the exact same reply
and leaves the state unchanged. -/
theorem opaqueUC_deliverKE1_writeOnce [DecidableEq G] [DecidableEq Tag] {α : Type}
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (κ : ℕ) (C : Finset (Fin 2))
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag} (sid : PAKESessionId)
    {rec₀ : OPAQUEUCSessionRecord q G Nonce Mask Key Tag}
    (hrec₀ : s₀.getSession 0 sid = some rec₀)
    (ke1?₁ ke1?₂ : Option (KE1 G Nonce))
    (hke1 : (ke1?₁.orElse fun () =>
      (s₀.getSession 1 sid).bind OPAQUEUCSessionRecord.ke1).isSome)
    (hfile : (s₀.getFile rec₀.uid).isSome)
    {a : α} {s₂ : OPAQUEUCState q G Nonce Mask Key Tag}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog
        (opaqueUCOnNet cfg (.deliverKE1 sid ke1?₁) s₀).2)).support) :
    ∃ rec₂,
      s₂.getSession 0 sid = some rec₂ ∧
      (rec₂.outcome.isSome ∨ rec₂.ke2.isSome) ∧
      opaqueUCOnNet cfg (.deliverKE1 sid ke1?₂) s₂ =
        ((opaqueUCOnNet cfg (.deliverKE1 sid ke1?₁) s₀).1, s₂) := by
  obtain ⟨ke1, hke1Eq⟩ := Option.isSome_iff_exists.mp hke1
  obtain ⟨file, hfileEq⟩ := Option.isSome_iff_exists.mp hfile
  have hlat₁ : ∃ targetKe2 rec₁,
      (opaqueUCOnNet cfg (.deliverKE1 sid ke1?₁) s₀).1 = .ke2Msg targetKe2 ∧
      (opaqueUCOnNet cfg (.deliverKE1 sid ke1?₁) s₀).2.getSession 0 sid = some rec₁ ∧
      (rec₁.outcome.isSome ∨ rec₁.ke2.isSome) ∧ rec₁.ke2 = targetKe2 := by
    dsimp only [opaqueUCOnNet]
    rw [hrec₀]
    dsimp only
    cases hout : rec₀.outcome with
    | some out =>
      exact ⟨rec₀.ke2, rec₀, by simp, by simp [hrec₀], Or.inl (by simp [hout]), rfl⟩
    | none =>
      cases hke2 : rec₀.ke2 with
      | some k2 =>
        exact ⟨some k2, rec₀, by simp, by simp [hrec₀], Or.inr (by simp [hke2]), hke2⟩
      | none =>
        simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hke1Eq, hfileEq]
        cases hgen : generateKE2 cfg.params cfg.serverId? cfg.setup.serverPrivateKey file.record
            rec₀.uid cfg.setup.oprfSeed ke1 (cfg.clientIdOf rec₀.uid) (cfg.maskingNonce sid)
            (cfg.serverNonce sid) (cfg.serverEphSk sid) with
        | none =>
          exact ⟨none, { rec₀ with outcome := some .abort }, rfl, by simp [hke2], Or.inl rfl, hke2⟩
        | some res =>
          exact ⟨some res.ke2, { rec₀ with serverState := some res.state, ke2 := some res.ke2 },
            rfl, by simp [hout], Or.inr rfl, rfl⟩
  obtain ⟨targetKe2, rec₁, hrep₁, hrec₁, hlatRec₁, hke2Rec₁⟩ := hlat₁
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hlat₂, hke2₂⟩ := opaqueUC_runFrom_inv cfg κ C (fun _ => True)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (opaqueUC_deliverKE1_latched_closure sid targetKe2) prog hprogAll
    ⟨rec₁, hrec₁, hlatRec₁, hke2Rec₁⟩ h₂
  refine ⟨rec₂, hrec₂, hlat₂, ?_⟩
  rw [hrep₁]
  rcases hlat₂ with h | h
  · simp only [opaqueUCOnNet, hrec₂, h, Bool.true_or, ↓reduceIte, hke2₂]
  · simp only [opaqueUCOnNet, hrec₂, h, Bool.or_true, ↓reduceIte]
    rw [hke2₂]

/-- **Single-online-attempt terminalization for client `deliverKE2`:** a single `deliverKE2`
delivery to any active client session `(1, sid)` permanently latches a final outcome `some out`
(either the real 3DH `sessionKey` or `abort`); across every subsequent routed execution of
`opaqueUCProtocol`, every later `deliverKE2` on `sid` is a state-preserving no-op and cannot
re-test or overwrite the session. -/
theorem opaqueUC_deliverKE2_writeOnce [DecidableEq G] [DecidableEq Tag] {α : Type}
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (pwOf : APAKEUserId → List Bool)
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2))
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag} (sid : PAKESessionId)
    {rec₀ : OPAQUEUCSessionRecord q G Nonce Mask Key Tag}
    (hrec₀ : s₀.getSession 1 sid = some rec₀)
    (ke2?₁ ke2?₂ : Option (KE2 G Nonce Mask Tag))
    {a : α} {s₂ : OPAQUEUCState q G Nonce Mask Key Tag}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog
        (opaqueUCOnNet cfg (.deliverKE2 sid ke2?₁) s₀).2)).support)
    (pwGuess : List Bool) (chosen : Option Key) :
    ∃ out rec₂,
      s₂.getSession 1 sid = some rec₂ ∧ rec₂.outcome = some out ∧
      (opaqueUCOnNet cfg (.deliverKE2 sid ke2?₂) s₂).2 = s₂ ∧
      fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess) (s₂.toAPAKEState pwOf) =
        pure (.testResult false, s₂.toAPAKEState pwOf) ∧
      fapakeOnBackdoor sampleKey (.newKey sid 1 chosen) (s₂.toAPAKEState pwOf) =
        pure (.keyDelivered ((s₂.toAPAKEState pwOf).getView 1 sid), s₂.toAPAKEState pwOf) := by
  obtain ⟨out, rec₁, hrec₁, hout₁⟩ := deliverSessionStep_latches s₀ 1 sid hrec₀
    OPAQUEUCSessionRecord.clientState
    (ke2?₁.orElse fun () => (s₀.getSession 0 sid).bind OPAQUEUCSessionRecord.ke2)
    (fun crec cst ke2 => generateKE3 cfg.params cst (cfg.clientIdOf crec.uid) cfg.serverId? ke2)
    ClientFinishOutput.sessionKey (fun _ out? => out?.map ClientFinishOutput.ke3)
  obtain ⟨⟨rec₂, hrec₂, hout₂⟩, _, htest, hnew⟩ := opaqueUC_session_outcome_writeOnce cfg pwOf
    sampleKey κ C prog 1 sid hrec₁ hout₁ h₂ pwGuess chosen
  exact ⟨out, rec₂, hrec₂, hout₂, by simp [opaqueUCOnNet, deliverSessionStep, hrec₂, hout₂],
    htest, hnew⟩

/-- **Single-online-attempt terminalization for server `deliverKE3`:** a single `deliverKE3`
delivery to any active server session `(0, sid)` permanently latches a final outcome `some out`
(either the real 3DH `sessionKey` or `abort`); across every subsequent routed execution of
`opaqueUCProtocol`, every later `deliverKE1` or `deliverKE3` on `sid` is a state-preserving no-op
and cannot re-test or overwrite the session. -/
theorem opaqueUC_deliverKE3_writeOnce [DecidableEq G] [DecidableEq Tag] {α : Type}
    (cfg : OPAQUEUCConfig q G Nonce Mask Key Tag Id) (pwOf : APAKEUserId → List Bool)
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2))
    (prog : OPAQUEUCProg q G Nonce Mask Key Tag α)
    {s₀ : OPAQUEUCState q G Nonce Mask Key Tag} (sid : PAKESessionId)
    {rec₀ : OPAQUEUCSessionRecord q G Nonce Mask Key Tag}
    (hrec₀ : s₀.getSession 0 sid = some rec₀)
    (ke3?₁ ke3?₂ : Option (KE3 Tag)) (ke1? : Option (KE1 G Nonce))
    {a : α} {s₂ : OPAQUEUCState q G Nonce Mask Key Tag}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C (opaqueUCProtocol cfg κ C)).runFrom prog
        (opaqueUCOnNet cfg (.deliverKE3 sid ke3?₁) s₀).2)).support)
    (pwGuess : List Bool) (chosen : Option Key) :
    ∃ out rec₂,
      s₂.getSession 0 sid = some rec₂ ∧ rec₂.outcome = some out ∧
      (opaqueUCOnNet cfg (.deliverKE3 sid ke3?₂) s₂).2 = s₂ ∧
      (opaqueUCOnNet cfg (.deliverKE1 sid ke1?) s₂).2 = s₂ ∧
      fapakeOnBackdoor sampleKey (.testPwd sid 0 pwGuess) (s₂.toAPAKEState pwOf) =
        pure (.testResult false, s₂.toAPAKEState pwOf) ∧
      fapakeOnBackdoor sampleKey (.newKey sid 0 chosen) (s₂.toAPAKEState pwOf) =
        pure (.keyDelivered ((s₂.toAPAKEState pwOf).getView 0 sid), s₂.toAPAKEState pwOf) := by
  obtain ⟨out, rec₁, hrec₁, hout₁⟩ := deliverSessionStep_latches s₀ 0 sid hrec₀
    OPAQUEUCSessionRecord.serverState
    (ke3?₁.orElse fun () => (s₀.getSession 1 sid).bind OPAQUEUCSessionRecord.ke3)
    (fun _ sst ke3 => serverFinish sst ke3) id (fun srec _ => srec.ke3)
  obtain ⟨⟨rec₂, hrec₂, hout₂⟩, _, htest, hnew⟩ := opaqueUC_session_outcome_writeOnce cfg pwOf
    sampleKey κ C prog 0 sid hrec₁ hout₁ h₂ pwGuess chosen
  exact ⟨out, rec₂, hrec₂, hout₂, by simp [opaqueUCOnNet, deliverSessionStep, hrec₂, hout₂],
    by simp [opaqueUCOnNet, hrec₂, hout₂], htest, hnew⟩

end Transitions

end Cslib.Crypto.Protocols.PAKE.OPAQUE
