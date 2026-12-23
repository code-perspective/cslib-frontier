/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle.Simulation
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Native word forgers in the typed random-oracle signature world

A native word forger is an oracle machine with two channels: channel `false` signs a word and
channel `true` hashes a word. Every hash payload is retained as a distinct query, and digest replies
use the supplied injective encoding. Signing randomness remains in the shared world, separate from
the forger's private coins. The existing total pair decoder handles arbitrary native output,
including words that are not canonical pair encodings.

`wordEufCmaGame` and `wordSufCmaGame` are the EUF-CMA and SUF-CMA games of such a forger against a
scheme whose keys, messages, signatures and hash points are words. The forger gets the public key
and signs and hashes adaptively. EUF-CMA requires a verified final message that was never signed;
SUF-CMA requires a verified final message-signature pair that was never returned by signing.
Signing, hashing and the final verification share one lazily sampled random oracle. `EUFCMA` and
`SUFCMA` are the corresponding asymptotic notions against uniform oracle-PPT forgers.

The saved-coin adapter returns the empty pair without calls on oversized public keys, and truncates
every supplied tape at the original input-dependent machine clock. Its sampling budget depends only
on the security parameter.
These are bridges between existing models, not a Schnorr security reduction.
The scheme's signer and shared oracle remain the existing typed world; this module does not
certify their native realization or the complete forking reduction.

## Main definitions

* `Cslib.Crypto.Protocols.ROMSignature.wordQuery`: exact Boolean channel routing.
* `Cslib.Crypto.Protocols.ROMSignature.routeWordProgram`: retain private sampling while routing.
* `Cslib.Crypto.Protocols.ROMSignature.wordLoggedHandler`: combined signing-log and lazy
  random-oracle word-channel handler.
* `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame`: the EUF-CMA game of a native word forger.
* `Cslib.Crypto.Protocols.ROMSignature.wordSufCmaGame`: the SUF-CMA game of a native word forger.
* `Cslib.Crypto.Protocols.ROMSignature.EUFCMA`: EUF-CMA security in the random-oracle model
  against uniform oracle-PPT word forgers.
* `Cslib.Crypto.Protocols.ROMSignature.SUFCMA`: SUF-CMA security in the random-oracle model
  against uniform oracle-PPT word forgers.
* `Cslib.Crypto.Protocols.ROMSignature.savedCoinForger`: the existing explicit-coin forger model.
* `Cslib.Crypto.Protocols.ROMSignature.encReplayInput`: the encoding of a saved-coin replay's
  input.
* `Cslib.Crypto.Protocols.ROMSignature.RawWordSpec`: the raw channel calls of a native forger.
* `Cslib.Crypto.Protocols.ROMSignature.savedRawWordReplay`: guarded, truncated saved-coin replay
  returning the machine's raw output word.

## Main results

* `Cslib.Crypto.Protocols.ROMSignature.runWith_runLogged_routeWordProgram`: running
  `runLoggedForger (routeWordProgram digestEncoding prog)` in `forgerWorldImpl` agrees with running
  `prog` directly under `wordLoggedHandler`.
* `Cslib.Crypto.Protocols.ROMSignature.isOraclePPTOn_savedRawWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.isOraclePPTOn_savedWordReplay`: native efficiency of the
  full guarded, truncated (and decoded) replay input.
* `Cslib.Crypto.Protocols.ROMSignature.savedRawWordReplay_eq_interpret`,
  `Cslib.Crypto.Protocols.ROMSignature.savedWordReplay_eq_interpret`: every guarded replay is the
  raw-call replay, interpreted by its channel calls.
* `Cslib.Crypto.Protocols.ROMSignature.interpret_sumHandler_savedRawWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.interpret_sumHandler_savedWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.runWith_savedWordReplay`: interpreting or running a native
  guarded replay drops the unused private-sampling branch and runs the raw-call replay directly.
* `Cslib.Crypto.Protocols.ROMSignature.isQueryBounded_savedRawWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.length_of_mem_support_savedRawWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.isQueryBounded_savedWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.callBounded_savedCoinForger`: every key and tape obey the
  parameter-only call and output-length budgets, and the signing and hash budgets.
* `Cslib.Crypto.Protocols.ROMSignature.exists_savedRawWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.exists_savedCoinForger`: a polynomial length bound on the
  supported public keys and an actual oracle-PPT forger give a joint-state-preserving saved-coin
  replay adapter (for arbitrary `Decoder`-equipped output types and for pairs).
* `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_eq_handler_bind`,
  `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_eq_eufCmaGame_of_runWith`,
  `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_eq_eufCmaGame_savedWordReplay`,
  `Cslib.Crypto.Protocols.ROMSignature.exists_eufCmaGame_savedCoinForger`,
  `Cslib.Crypto.Protocols.ROMSignature.exists_sufCmaGame_savedCoinForger`: handler-bind unfolding
  and equality of each native word game and its explicit-coin typed game.
* `Cslib.Crypto.Protocols.ROMSignature.capRawWord`,
  `Cslib.Crypto.Protocols.ROMSignature.isQueryBounded_capRawWord`,
  `Cslib.Crypto.Protocols.ROMSignature.interpret_sumHandler_runCoins`,
  `Cslib.Crypto.Protocols.ROMSignature.concreteCoinForger`,
  `Cslib.Crypto.Protocols.ROMSignature.callBounded_concreteCoinForger`,
  `Cslib.Crypto.Protocols.ROMSignature.wordEufCmaGame_eq_concreteCoinForger`: query-capped explicit
  coin adapter for fixed-clock raw oracle machines.

## References

Original adapters for the existing native oracle-PPT and typed ROM signature models.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ROMSignature

open Probability OracleComp
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

variable {Digest α : Type}

/-- Route the signing channel and hash channel without decoding or identifying hash payloads. -/
def wordQuery (digestEncoding : Digest ↪ List Bool) :
    Bool → List Bool → OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
      (List Bool)
  | false, word =>
    OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest) (.inl word)
  | true, word => digestEncoding <$>
    OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) Digest) (.inr word)

/-- Route a native word program into the existing typed signature world, retaining its private
random sampling. Digest encodings affect replies only; all request words remain distinct. -/
def routeWordProgram (digestEncoding : Digest ↪ List Bool)
    (program : FunctionOracleComp Bool α) :
    ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest) α :=
  interpret (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
    (fun request => liftOracleForger (wordQuery digestEncoding request.1 request.2))) program

/-- Routing retains the joint output and state of any typed handler. -/
theorem run_interpret_routeWordProgram (digestEncoding : Digest ↪ List Bool)
    (program : FunctionOracleComp Bool α) {Store : Type}
    (handler : (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) Digest q)) (s : Store) :
    ProbOracleComp.runWith handler (routeWordProgram digestEncoding program) s =
      ProbOracleComp.runWith
        (fun request => interpret handler (wordQuery digestEncoding request.1 request.2))
        program s := by
  have hlift
      (p : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest) (List Bool)) :
      liftOracleForger p = OracleComp.liftRight p :=
    (OracleComp.substitute_eq_interpret _ p).symm
  simp only [routeWordProgram, hlift, runWith_norm]
  refine congrArg (ProbOracleComp.runWith · program s) ?_
  funext _ state
  exact OracleComp.runWith_eq_run_interpret handler _ state

/-- Word-channel handler combining the signing oracle (recording every `(message, signature)` pair)
on channel `false` and the lazy random oracle (encoded via `digestEncoding`) on channel `true`. -/
noncomputable def wordLoggedHandler {SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest) (sk : SK) :
    Bool × List Bool →
      StateT (List (List Bool × List Bool) × List (List Bool × Digest)) PMF (List Bool)
  | (false, msg), (pairs, cache) => do
      let (sig, cache') ← forgerWorldImpl scheme sk (.inl msg) cache
      return (sig, ((msg, sig) :: pairs, cache'))
  | (true, q), (pairs, cache) => do
      let (d, cache') ← oracle Digest q cache
      return (digestEncoding d, (pairs, cache'))

/-- Running `runLoggedForger (routeWordProgram digestEncoding prog)` in `forgerWorldImpl` agrees
with running `prog` directly under `wordLoggedHandler`. -/
theorem runWith_runLogged_routeWordProgram {SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest) (sk : SK)
    (prog : FunctionOracleComp Bool α) :
    ProbOracleComp.runWith (forgerWorldImpl scheme sk)
      (runLoggedForger (routeWordProgram digestEncoding prog)) [] =
      (ProbOracleComp.runWith (wordLoggedHandler digestEncoding scheme sk) prog ([], [])).map
        fun (a, pairs, cache) => ((a, pairs), cache) := by
  simp only [runLoggedForger, ProbOracleComp.runWith_run_interpret]
  have hrew : ProbOracleComp.runWith
      (fun (q : List Bool ⊕ List Bool) (st : List (List Bool × List Bool) ×
          List (List Bool × Digest)) =>
        (ProbOracleComp.runWith (forgerWorldImpl scheme sk)
          (logSigning q st.1) st.2).map fun ((a, p'), c') => (a, (p', c')))
      (routeWordProgram digestEncoding prog) ([], []) =
      ProbOracleComp.runWith (wordLoggedHandler digestEncoding scheme sk) prog ([], []) := by
    rw [run_interpret_routeWordProgram]
    refine congrArg (ProbOracleComp.runWith · prog ([], [])) ?_
    funext ⟨op, word⟩ ⟨pairs, cache⟩
    cases op with
    | false =>
      simp only [wordLoggedHandler, wordQuery, logSigning, forgerWorldImpl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        OracleComp.interpret_query, pmf_norm, StateT.run]
    | true =>
      dsimp only [wordLoggedHandler, wordQuery, logSigning, forgerWorldImpl]
      rw [map_eq_bind_pure_comp]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        runWith_norm, Function.comp_def]
      simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, pmf_norm]
  rw [← hrew]
  rfl

/-- Native replay and typed routing commute as programs, before choosing any oracle world. -/
theorem routeWordProgram_runCoins {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (coins input : List Bool) :
    routeWordProgram digestEncoding
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) =
    liftOracleForger (machine.runCoins (wordQuery digestEncoding) coins input) := by
  simp only [routeWordProgram, liftOracleForger, interpret_runCoins,
    ProbOracleComp.query, interpret_query, sumHandler]

/-! ### EUF-CMA and SUF-CMA games of native word forgers -/

/-- **The EUF-CMA game of a native word forger** in the random-oracle model, for a scheme whose
public keys, messages, signatures and hash points are words. The forger receives the public key,
signs words on channel `false` and hashes words on channel `true`, with digests encoded by
`digestEncoding`, and finally outputs a message and a signature. Signing, hashing and the final
verification share one lazily sampled random oracle. The forger wins when the signature verifies
and the message was never asked to be signed; repeated signing requests are allowed. This is
`eufCmaGame` for a forger given as a native program with private randomness
(`exists_eufCmaGame_savedCoinForger`). -/
noncomputable def wordEufCmaGame {SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  worldGame scheme (fun pk => routeWordProgram digestEncoding (forger pk))
    (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)

/-- **The SUF-CMA game of a native word forger** in the random-oracle model. It has the same
execution and shared random oracle as `wordEufCmaGame`, but the candidate wins exactly when it
verifies and its complete `(message, signature)` pair was never returned by the signing oracle.
Thus a different valid signature on a previously signed message can win, while exact replay
cannot. This is the native-program form of the existing typed `sufCmaGame`. -/
noncomputable def wordSufCmaGame {SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  worldGame scheme (fun pk => routeWordProgram digestEncoding (forger pk))
    (fun verified msig pairs => verified && !pairs.contains msig)

/-- **Existential unforgeability under adaptive chosen-message attack in the random-oracle
model** (EUF-CMA) of a family of word-interface schemes: every uniform oracle-PPT word forger, run
on the unary security parameter and the public key, wins `wordEufCmaGame` with negligible
probability. The digest type, its encoding and the scheme may depend on the security parameter.
This is the random oracle version of [BonehShoup2023], Attack Game 13.1 and Definition 13.2
(pp. 529–530), formed as in Section 8.10.2 (p. 328) and used for full domain hash in Section 13.3
(p. 535): the challenger and the forger share one random function from words to `Digest n`,
sampled lazily, and every word is a message. Neither `ROMSignature.Scheme` nor `digestEncoding`
carries an efficiency or correctness requirement, where Definition 13.1 (pp. 528–529) asks for
efficient algorithms whose signatures verify. -/
def EUFCMA {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)) :
    Prop :=
  Game.Indistinguishable
    (fun forger n => wordEufCmaGame (digestEncoding n) (scheme n) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- **Strong existential unforgeability under adaptive chosen-message attack in the random-oracle
model** (SUF-CMA) of a family of word-interface schemes. The fresh-pair condition and negligible
success requirement are [BonehShoup2023, Attack Game 13.2 and Definition 13.3, p. 530]; this
definition specializes them to the shared classical random function described in
[BonehShoup2023, Section 8.10.2, pp. 327–329], implemented here by one lazy oracle state. Every
uniform oracle-PPT word forger wins
`wordSufCmaGame` with negligible probability. The digest type, its encoding and the scheme may
depend on the security parameter. Only the forger carries an efficiency requirement:
neither `ROMSignature.Scheme` nor `digestEncoding` certifies efficient key generation, signing,
verification or digest encoding, so this is an unforgeability property of a supplied scheme family
rather than a complete efficient-scheme package. Unlike [BonehShoup2023, Definition 13.1,
pp. 528–529], it also does not bundle correctness or finite message and signature spaces: public
keys, messages, signatures and query points are arbitrary-length words. Callers must establish
correctness and nonvacuity separately. In particular, an always-rejecting scheme can satisfy this
predicate vacuously. This is not a QROM notion. -/
def SUFCMA {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)) :
    Prop :=
  Game.Indistinguishable
    (fun forger n => wordSufCmaGame (digestEncoding n) (scheme n) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

section EUFCMA

variable {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
  {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
  {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}

/-- EUF-CMA security gives negligible forgery probability for every oracle-PPT word forger. -/
theorem EUFCMA.negligible (h : EUFCMA digestEncoding scheme)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Negligible fun n =>
      Game.succProbability (wordEufCmaGame (digestEncoding n) (scheme n) (forger n)) :=
  Game.Indistinguishable.negligible_succProbability h forger hforger

/-- Establish EUF-CMA security by bounding every oracle-PPT word forger's success probability. -/
theorem EUFCMA.of_negligible
    (h : ∀ forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool),
      IsOraclePPT (encProd encBits encBits) forger →
      Negligible fun n =>
        Game.succProbability (wordEufCmaGame (digestEncoding n) (scheme n) (forger n))) :
    EUFCMA digestEncoding scheme :=
  Game.Indistinguishable.of_negligible_succProbability h

end EUFCMA

section SUFCMA

variable {Digest : ℕ → Type} [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] {SK : Type}
  {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
  {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}

/-- SUF-CMA security gives negligible fresh-pair forgery probability for every oracle-PPT word
forger. -/
theorem SUFCMA.negligible (h : SUFCMA digestEncoding scheme)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Negligible fun n =>
      Game.succProbability (wordSufCmaGame (digestEncoding n) (scheme n) (forger n)) :=
  Game.Indistinguishable.negligible_succProbability h forger hforger

/-- Establish SUF-CMA security by bounding every oracle-PPT word forger's success probability. -/
theorem SUFCMA.of_negligible
    (h : ∀ forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool),
      IsOraclePPT (encProd encBits encBits) forger →
      Negligible fun n =>
        Game.succProbability (wordSufCmaGame (digestEncoding n) (scheme n) (forger n))) :
    SUFCMA digestEncoding scheme :=
  Game.Indistinguishable.of_negligible_succProbability h

end SUFCMA

/-- A native word forger wins EUF-CMA with probability at most its SUF-CMA probability. Both
games use the identical key law, forger execution, signing transcript, and shared random-oracle
cache; only the final freshness test changes. -/
theorem succProbability_wordEufCmaGame_le_wordSufCmaGame {SK : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    Game.succProbability (wordEufCmaGame digestEncoding scheme forger) ≤
      Game.succProbability (wordSufCmaGame digestEncoding scheme forger) := by
  simp only [wordEufCmaGame, wordSufCmaGame, worldGame, PMF.monad_bind_eq_bind]
  refine Game.succProbability_bind_mono_on_support _ fun keys _ => ?_
  simp only [eval_world_worldRealize, PMF.monad_bind_eq_bind]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨⟨msig, pairs⟩, _⟩ _ =>
    Game.succProbability_bind_mono_on_support _ fun verified _ => ?_
  by_cases hmem : msig.1 ∈ pairs.map Prod.fst
  · simp [Game.succProbability, hmem]
  · have hnotPair : msig ∉ pairs := fun h => hmem (List.mem_map_of_mem h)
    simp [hmem, hnotPair]

/-- Native ROM SUF-CMA security implies native ROM EUF-CMA security for the same scheme family. -/
theorem SUFCMA.eufCma {Digest : ℕ → Type} [∀ n, Fintype (Digest n)]
    [∀ n, Nonempty (Digest n)] {SK : Type}
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) (Digest n)}
    (h : SUFCMA digestEncoding scheme) : EUFCMA digestEncoding scheme :=
  h.of_succProbability_le fun forger _ n =>
    succProbability_wordEufCmaGame_le_wordSufCmaGame
      (digestEncoding n) (scheme n) (forger n)

/-! ### Saved-coin replay -/

/-- Input `(1ⁿ, pk, tape)` of a saved-coin replay (`savedWordReplay`): the security parameter `n`
in unary, then the public key and the saved coin tape as bit words. The parameter and the public
key are framed. -/
abbrev encReplayInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- The raw calls of a native word forger: a channel bit and a request word, answered by a word. -/
abbrev RawWordSpec : OracleSpec (Bool × List Bool) := fun _ => List Bool

/-- Guard the public input and truncate the saved coin tape before replaying `machine` to its raw
output word, returning `[]` on oversized public keys. -/
def savedRawWordReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c d keyC keyD : ℕ) :
    ℕ × List Bool × List Bool → OracleComp spec (List Bool)
  | (n, pk, tape) =>
    if pk.length ≤ keyC * (n + 1) ^ keyD then
      machine.runCoins query
        (tape.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d))
        (encProd encUnary encBits (n, pk))
    else pure []

/-- The guarded, truncated raw replay is strict oracle-PPT in its full input, including the
security parameter, public key, and arbitrary saved tape. -/
@[fun_prop] theorem isOraclePPTOn_savedRawWordReplay {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c d keyC keyD : ℕ) :
    IsOraclePPTOn encReplayInput encBits
      (savedRawWordReplay machine
        (fun op word => ProbOracleComp.query (op, word)) c d keyC keyD) := by
  have _ := machine.isOraclePPTOn_runCoins
  realize_ppt [savedRawWordReplay]

/-- Every guarded raw replay is the raw-call replay interpreted by its channel calls. -/
theorem savedRawWordReplay_eq_interpret {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c d keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) :
    savedRawWordReplay machine query c d keyC keyD input =
      interpret (fun request => query request.1 request.2)
        (savedRawWordReplay machine
          (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c d keyC keyD input) := by
  rcases input with ⟨n, pk, tape⟩
  simp only [savedRawWordReplay]
  split <;> simp [interpret_runCoins]

/-- Interpreting a guarded raw replay through a sum handler drops the unused private-sampling
branch and interprets the raw-call replay directly through the external handler. -/
theorem interpret_sumHandler_savedRawWordReplay {k : ℕ} {Control : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (machine : MultiTapePTM k Bool Control Bool)
    (left : (n : ℕ) → m (Fin (n + 1)))
    (right : (q : Bool × List Bool) → m (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    interpret (sumHandler left right)
      (savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD input) =
      interpret right
        (savedRawWordReplay machine
          (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c d keyC keyD input) := by
  rw [savedRawWordReplay_eq_interpret, interpret_interpret]
  congr 1 with q
  exact ProbOracleComp.interpret_query left right (q.1, q.2)

/-- A guarded raw replay whose channel calls each make at most one call makes at most
`savedCoinBudget` calls, for every public key and every saved tape. -/
theorem isQueryBounded_savedRawWordReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool))
    (hquery : ∀ op word, IsQueryBounded (query op word) 1) (c d keyC keyD n : ℕ)
    (pk coins : List Bool) :
    IsQueryBounded (savedRawWordReplay machine query c d keyC keyD (n, pk, coins))
      (savedCoinBudget c d keyC keyD n) := by
  dsimp only [savedRawWordReplay]
  split_ifs with hpk
  · refine (machine.isCostBounded_runCoins query 1 hquery _ _).mono ?_
    simpa only [List.length_take, Nat.mul_one] using
      (Nat.min_le_left _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hpk)
  · exact .pure _ _

/-- Every output word in the support of a guarded raw saved-coin replay on a key within the
polynomial key-length bound has length at most `savedCoinBudget c d keyC keyD n`. -/
theorem length_of_mem_support_savedRawWordReplay {k : ℕ} {Control Store : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    (oracle : Bool × List Bool → StateT Store PMF (List Bool))
    (c d keyC keyD n : ℕ) {pk coins w : List Bool} {s s' : Store}
    (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    (h : (w, s') ∈ ((OracleComp.interpret oracle
      (savedRawWordReplay machine
        (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c d keyC keyD (n, pk, coins))).run s).support) :
    w.length ≤ savedCoinBudget c d keyC keyD n := by
  dsimp only [savedRawWordReplay] at h
  rw [ite_eq_left hpk] at h
  exact (machine.length_output_runCoins_le _ oracle _ _ w s s' h).trans
    ((List.length_take_le _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hpk))

/-- Guard the public input, truncate the saved tape, and decode the output, with the original
external channels supplied explicitly. Malformed output uses the existing total pair decoder. -/
def savedWordReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c d keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp spec (List Bool × List Bool) :=
  (Decoder.bits.pair Decoder.bits).decode <$>
    savedRawWordReplay machine query c d keyC keyD input

/-- The complete guarded, truncated, decoded replay is strict oracle-PPT in its full input,
including the security parameter, public key, and arbitrary saved tape. -/
@[fun_prop] theorem isOraclePPTOn_savedWordReplay {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c d keyC keyD : ℕ) :
    IsOraclePPTOn encReplayInput (encProd encBits encBits)
      (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c d keyC keyD) :=
  (isOraclePPTOn_savedRawWordReplay machine c d keyC keyD).map
    (Decoder.bits.pair Decoder.bits).computableInPolyTime

/-- Every guarded replay is the replay with raw calls, interpreted by its channel calls. -/
theorem savedWordReplay_eq_interpret {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c d keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) :
    savedWordReplay machine query c d keyC keyD input =
      interpret (fun request => query request.1 request.2)
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c d keyC keyD input) := by
  rw [savedWordReplay, savedWordReplay, savedRawWordReplay_eq_interpret, interpret_map]

/-- Interpreting a native guarded replay through a sum handler drops the unused private-sampling
branch and interprets the raw-call replay directly through the external handler. -/
theorem interpret_sumHandler_savedWordReplay {k : ℕ} {Control : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (machine : MultiTapePTM k Bool Control Bool)
    (left : (n : ℕ) → m (Fin (n + 1)))
    (right : (q : Bool × List Bool) → m (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    interpret (sumHandler left right)
      (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD input) =
      interpret right
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c d keyC keyD input) := by
  rw [savedWordReplay_eq_interpret, interpret_interpret]
  congr 1 with q
  exact ProbOracleComp.interpret_query left right (q.1, q.2)

/-- Running a native guarded replay against a stateful PMF oracle drops the unused private-sampling
branch and runs the raw-call replay directly under `OracleComp.runWith`. -/
theorem runWith_savedWordReplay {k : ℕ} {Control Store : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c d keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool)
    (oracle : (q : Bool × List Bool) → StateT Store PMF (List Bool)) (s : Store) :
    ProbOracleComp.runWith oracle
      (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD input) s =
      OracleComp.runWith oracle
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c d keyC keyD input) s := by
  rw [ProbOracleComp.runWith_eq_run_interpret, interpret_sumHandler_savedWordReplay,
    OracleComp.runWith_eq_run_interpret]

/-- A guarded replay whose channel calls each make at most one call makes at most
`savedCoinBudget` calls, for every public key and every saved tape. -/
theorem isQueryBounded_savedWordReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool Control Bool)
    (query : Bool → List Bool → OracleComp spec (List Bool))
    (hquery : ∀ op word, IsQueryBounded (query op word) 1) (c d keyC keyD n : ℕ)
    (pk coins : List Bool) :
    IsQueryBounded (savedWordReplay machine query c d keyC keyD (n, pk, coins))
      (savedCoinBudget c d keyC keyD n) :=
  (isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_savedRawWordReplay machine query hquery c d keyC keyD n pk coins)

/-- Use the existing total pair decoder after native replay. Oversized keys make no calls; all
coin tapes, including overlong ones outside the sampling support, are truncated before replay. -/
noncomputable def savedCoinForger {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (c d keyC keyD n : ℕ) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c d keyC keyD n)
  forge pk coins := savedWordReplay machine (wordQuery digestEncoding) c d keyC keyD (n, pk, coins)

/-- The efficient native guarded replay is exactly the typed fixed-coin forger after channel
routing, including the oversized-key branch and total decoding of arbitrary output words. -/
theorem routeWordProgram_savedWordReplay {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (c d keyC keyD n : ℕ) (pk coins : List Bool) :
    routeWordProgram digestEncoding
      (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD (n, pk, coins)) =
    liftOracleForger ((savedCoinForger machine digestEncoding c d keyC keyD n).forge pk coins) := by
  simp only [savedCoinForger, savedWordReplay, savedRawWordReplay]
  split
  · rw [routeWordProgram, interpret_map, ← routeWordProgram, routeWordProgram_runCoins]
    simp only [liftOracleForger, interpret_map]
  · simp only [routeWordProgram, liftOracleForger, interpret_map, interpret_pure]

/-- Signing and hashing each cost at most one external call in the word routing. -/
theorem isQueryBounded_wordQuery (digestEncoding : Digest ↪ List Bool) (op : Bool)
    (word : List Bool) : IsQueryBounded (wordQuery digestEncoding op word) 1 := by
  cases op with
  | false => exact IsCostBounded.query _
  | true => exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

/-- The fixed-coin forger has uniform signing and hash budgets for every key and every tape. -/
theorem callBounded_savedCoinForger {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (c d keyC keyD n : ℕ) :
    (savedCoinForger machine digestEncoding c d keyC keyD n).CallBounded
      (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) := by
  intro pk coins
  change List Bool at coins
  have htotal := isQueryBounded_savedWordReplay machine (wordQuery digestEncoding)
    (isQueryBounded_wordQuery digestEncoding) c d keyC keyD n pk coins
  exact ⟨htotal.of_le (fun q => by cases q <;> simp [signingCost]),
    htotal.of_le (fun q => by cases q <;> simp [hashCost])⟩

private theorem run_interpret_decode_mixture {β : Type} {enc : β ↪ List Bool} (dec : Decoder enc)
    (digestEncoding : Digest ↪ List Bool)
    (program : FunctionOracleComp Bool β) (coins : PMF (List Bool))
    (replay : List Bool → FunctionOracleComp Bool (List Bool))
    (h : ∀ (Store : Type)
      (handler : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith handler (enc <$> program) s =
        coins.bind (fun r => ProbOracleComp.runWith handler (replay r) s))
    (Store : Type) (handler : (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) Digest q)) (s : Store) :
    ProbOracleComp.runWith handler (routeWordProgram digestEncoding program) s =
      coins.bind (fun r => ProbOracleComp.runWith handler
        (dec.decode <$> routeWordProgram digestEncoding (replay r)) s) := by
  have heq := congrArg (PMF.map (Prod.map dec.decode id))
    (h Store (fun request => interpret handler (wordQuery digestEncoding request.1 request.2)) s)
  simp only [PMF.map_bind, ← ProbOracleComp.runWith_map, Functor.map_map, dec.decode_enc,
    id_map'] at heq
  simpa only [ProbOracleComp.runWith_map, run_interpret_routeWordProgram] using heq

/-- An actual uniform native oracle-PPT program returning any `Decoder`-equipped type `β` has a
key-independent guarded raw-word replay `savedRawWordReplay` with parameter-only coin budget
`savedCoinBudget c d keyC keyD n`, retaining full typed signing/hash handler state for every key
with `pk.length ≤ keyC * (n + 1) ^ keyD`. -/
theorem exists_savedRawWordReplay {β : Type} {enc : β ↪ List Bool} (dec : Decoder enc)
    (keyC keyD : ℕ) {program : ℕ → List Bool → FunctionOracleComp Bool β}
    (hprogram : IsOraclePPT enc program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c d : ℕ),
      IsOraclePPTOn encReplayInput encBits
        (savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c d keyC keyD) ∧
      ∀ n pk, pk.length ≤ keyC * (n + 1) ^ keyD →
        ∀ (Digest : Type) (digestEncoding : Digest ↪ List Bool) (Store : Type)
          (handler : (q : List Bool ⊕ List Bool) →
            StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) Digest q)) s,
          ProbOracleComp.runWith handler (routeWordProgram digestEncoding (program n pk)) s =
            (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
              (OracleComp.interpret handler
                (dec.decode <$>
                  OracleComp.interpret (fun req => wordQuery digestEncoding req.1 req.2)
                    (savedRawWordReplay machine
                      (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                      c d keyC keyD (n, pk, coins)))).run s := by
  obtain ⟨k, Control, hfinite, machine, c, d, _, _, hrun⟩ :=
    hprogram.exists_savedCoins_of_length_le keyC keyD
  refine ⟨k, Control, hfinite, machine, c, d,
    isOraclePPTOn_savedRawWordReplay machine c d keyC keyD,
    fun n pk hpk Digest digestEncoding Store handler s => ?_⟩
  rw [run_interpret_decode_mixture dec digestEncoding (program n pk) _ _
    (hrun n pk hpk) Store handler s]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hroute := congrArg (fun p => ProbOracleComp.runWith handler (dec.decode <$> p) s)
    (routeWordProgram_runCoins machine digestEncoding
      (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d))
      (encProd encUnary encBits (n, pk)))
  simp only [savedRawWordReplay, ite_eq_left hpk, interpret_runCoins]
  simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_eq_run_interpret,
    liftOracleForger, interpret_map, StateT.run_map, interpret_interpret,
    OracleComp.sumHandler, ProbOracleComp.interpret_query, OracleComp.interpret_query] using hroute

/-- An actual uniform native forger has a key-independent saved-coin adapter. The key-size guard
is a polynomial bound `keyC * (n + 1) ^ keyD` on the supported public keys, which a strict-PPT key
generator supplies through `IsPPTOn.length_le`. Equality retains the complete state of every
typed signing/hash handler; in particular the handler's own randomness is not pre-sampled here. -/
theorem exists_savedCoinForger
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c d : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c d keyC keyD) ∧
      ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
        ∀ (Digest : Type) (digestEncoding : Digest ↪ List Bool) (Store : Type)
          (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) Digest q)) s,
        ProbOracleComp.runWith handler (routeWordProgram digestEncoding (program n keys.1)) s =
        (savedCoinForger machine digestEncoding c d keyC keyD n).coins.bind (fun coins =>
          ProbOracleComp.runWith handler
            (liftOracleForger
              ((savedCoinForger machine digestEncoding c d keyC keyD n).forge
                keys.1 coins)) s) := by
  obtain ⟨k, Control, hfinite, machine, c, d, _, hrun⟩ :=
    exists_savedRawWordReplay (Decoder.bits.pair Decoder.bits) keyC keyD hprogram
  refine ⟨k, Control, hfinite, machine, c, d,
    isOraclePPTOn_savedWordReplay machine c d keyC keyD,
    fun n keys hkeys Digest digestEncoding Store handler s => ?_⟩
  rw [hrun n keys.1 (hgen n keys hkeys) Digest digestEncoding Store handler s]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  dsimp only [savedCoinForger, savedWordReplay]
  rw [savedRawWordReplay_eq_interpret machine (wordQuery digestEncoding)]
  simp only [ProbOracleComp.runWith_eq_run_interpret, liftOracleForger, interpret_map,
    interpret_interpret, ProbOracleComp.interpret_query]

/-- Unfolding `wordEufCmaGame` into `ROMSignature.handler` execution followed by verification and
message-freshness check. -/
theorem wordEufCmaGame_eq_handler_bind {Digest SK : Type}
    [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame digestEncoding scheme forger = do
      let (pk, sk) ← scheme.keyGen
      let ⟨⟨m, sig⟩, cache, signed⟩ ← ProbOracleComp.runWith (ROMSignature.handler scheme sk)
        (routeWordProgram digestEncoding (forger pk)) ([], [])
      let (ok, _) ← (OracleComp.interpret (ROMSignature.oracle Digest)
        (scheme.verify pk m sig)).run cache
      return ok && !signed.contains m := by
  unfold wordEufCmaGame worldGame
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only
  rw [eval_world_worldRealize, ← runWith_world_runLoggedForger]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨m, sig⟩, pairs⟩, cache⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨ok, _⟩ _ => by simp

/-- If a native word forger and an explicit-coin `Forger` have the same handler-state
distribution on every supported public key of `scheme`, then `wordEufCmaGame` equals
`eufCmaGame`. -/
theorem wordEufCmaGame_eq_eufCmaGame_of_runWith {SK : Type} [Fintype Digest] [Nonempty Digest]
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest)
    (hrun : ∀ keys ∈ scheme.keyGen.support,
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) Digest q)) s,
        ProbOracleComp.runWith handler (routeWordProgram digestEncoding (forger keys.1)) s =
          A.coins.bind fun coins =>
            ProbOracleComp.runWith handler (liftOracleForger (A.forge keys.1 coins)) s) :
    wordEufCmaGame digestEncoding scheme forger = eufCmaGame scheme A := by
  rw [eufCmaGame_eq_worldGame]
  unfold wordEufCmaGame worldGame
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hcontains (pairs : List (List Bool × List Bool)) (msg : List Bool) :
      @List.contains (List Bool) instBEqOfDecidableEq (pairs.map Prod.fst) msg =
        (pairs.map Prod.fst).contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  simpa only [PMF.monad_bind_eq_bind, hcontains] using
    eval_worldRealize_eq_bind scheme keys.1 keys.2 _ _ _
      (hrun keys hkeys)
      (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)

/-- Generic saved-coin EUF-CMA game bridge for an arbitrary key-dependent input word `inputWord`:
if `forger` is realized on every supported public key `keys.1` by `machine.runCoins` on
`encProd encUnary encBits (n, inputWord keys.1)` with
`(inputWord keys.1).length ≤ keyC * (n + 1) ^ keyD`, then `wordEufCmaGame` equals `eufCmaGame` of
the guarded `savedWordReplay` forger. -/
theorem wordEufCmaGame_eq_eufCmaGame_savedWordReplay {SK : Type}
    [Fintype Digest] [Nonempty Digest] {k : ℕ} {Control : Type}
    (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (machine : MultiTapePTM k Bool Control Bool) (c d keyC keyD n : ℕ)
    (inputWord : List Bool → List Bool)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hrun : ∀ keys ∈ scheme.keyGen.support, ∀ (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger keys.1) s =
        (BitString.uniformList
            (c * ((encProd encUnary encBits (n, inputWord keys.1)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits (n, inputWord keys.1))) s)
    (hbound : ∀ keys ∈ scheme.keyGen.support,
      (inputWord keys.1).length ≤ keyC * (n + 1) ^ keyD) :
    wordEufCmaGame digestEncoding scheme forger =
      eufCmaGame scheme
        { Coins := List Bool
          coins := BitString.uniformList (savedCoinBudget c d keyC keyD n)
          forge := fun pk coins =>
            savedWordReplay machine (wordQuery digestEncoding) c d keyC keyD
              (n, inputWord pk, coins) } := by
  refine wordEufCmaGame_eq_eufCmaGame_of_runWith digestEncoding scheme forger _
    fun keys hkeys Store handler s => ?_
  have hpk := hbound keys hkeys
  rw [run_interpret_decode_mixture (Decoder.bits.pair Decoder.bits) digestEncoding
      (forger keys.1) _ _ (hrun keys hkeys) Store handler s,
    ← BitString.uniformList_take (clock_le_savedCoinBudget c d keyC keyD n hpk),
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  dsimp only [Function.comp_def]
  rw [routeWordProgram_runCoins]
  simp only [savedWordReplay, savedRawWordReplay, ite_eq_left hpk, liftOracleForger,
    interpret_map]

/-- The native private-random word forger and its explicit-coin adapter give exactly the same
EUF-CMA game: `wordEufCmaGame` of the forger is `eufCmaGame` of the adapter. Signing, hash queries,
and final verification share one memoized world; freshness excludes only signing the final message,
so repeated signing queries are allowed. One native replay machine and clock work for every digest
type and encoding, which may therefore vary with the security parameter.
The supported public keys need only a polynomial length bound `keyC * (n + 1) ^ keyD`.
This bridge does not assert unforgeability or a discrete-log reduction. -/
theorem exists_eufCmaGame_savedCoinForger
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c d : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c d keyC keyD) ∧
      ∀ n (Digest : Type) [Fintype Digest] [Nonempty Digest]
        (digestEncoding : Digest ↪ List Bool)
        (scheme : Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Digest),
        scheme.keyGen = ProbComp.eval (gen n) →
        (savedCoinForger machine digestEncoding c d keyC keyD n).CallBounded
          (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) ∧
        wordEufCmaGame digestEncoding scheme (program n) =
          eufCmaGame scheme (savedCoinForger machine digestEncoding c d keyC keyD n) := by
  obtain ⟨k, Control, hfinite, machine, c, d, hefficient, hrun⟩ :=
    exists_savedCoinForger hgen hprogram
  refine ⟨k, Control, hfinite, machine, c, d, hefficient,
    fun n Digest _ _ digestEncoding scheme hgen' =>
      ⟨callBounded_savedCoinForger machine digestEncoding c d keyC keyD n,
        wordEufCmaGame_eq_eufCmaGame_of_runWith digestEncoding scheme (program n) _
          fun keys hkeys => hrun n keys (hgen' ▸ hkeys) Digest digestEncoding⟩⟩

/-- The native private-random word forger and its explicit-coin adapter give exactly the same
SUF-CMA game: `wordSufCmaGame` of the forger is `sufCmaGame` of the adapter. Signing, hash queries,
and final verification share one memoized world; freshness excludes the complete returned
message-signature pairs, so a different valid signature on a signed message may win while exact
replay cannot. The signing and hash call bounds remain separate components of `CallBounded`.
One replay machine and clock work for every digest type and encoding, which may vary with the
security parameter. This bridge asserts neither SUF-CMA security nor a reduction to an ML-DSA
assumption. -/
theorem exists_sufCmaGame_savedCoinForger
    {gen : ℕ → ProbComp (List Bool × List Bool)} {keyC keyD : ℕ}
    (hgen : ∀ n keys, keys ∈ (ProbComp.eval (gen n)).support →
      keys.1.length ≤ keyC * (n + 1) ^ keyD)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c d : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c d keyC keyD) ∧
      ∀ n (Digest : Type) [Fintype Digest] [Nonempty Digest]
        (digestEncoding : Digest ↪ List Bool)
        (scheme : Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Digest),
        scheme.keyGen = ProbComp.eval (gen n) →
        (savedCoinForger machine digestEncoding c d keyC keyD n).CallBounded
          (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) ∧
        wordSufCmaGame digestEncoding scheme (program n) =
          sufCmaGame scheme (savedCoinForger machine digestEncoding c d keyC keyD n) := by
  obtain ⟨k, Control, hfinite, machine, c, d, hefficient, hrun⟩ :=
    exists_savedCoinForger hgen hprogram
  refine ⟨k, Control, hfinite, machine, c, d, hefficient,
    fun n Digest _ _ digestEncoding scheme hgen' =>
      ⟨callBounded_savedCoinForger machine digestEncoding c d keyC keyD n, ?_⟩⟩
  unfold wordSufCmaGame sufCmaGame worldGame
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [hgen'] at hkeys
  have hcontains (pairs : List (List Bool × List Bool)) (msig : List Bool × List Bool) :
      @List.contains (List Bool × List Bool)
        (@instBEqProd (List Bool) (List Bool) instBEqOfDecidableEq instBEqOfDecidableEq)
        pairs msig = pairs.contains msig :=
    Bool.eq_iff_iff.mpr (by simp)
  simpa only [PMF.monad_bind_eq_bind, hcontains] using
    eval_worldRealize_eq_bind scheme keys.1 keys.2 _ _ _
      (hrun n keys hkeys Digest digestEncoding)
      (fun verified msig pairs => verified && !pairs.contains msig)

section ConcreteCoinForger

/-- Truncates every external oracle path of a raw-word computation to at most `q` queries,
answering queries beyond the budget with `[]`. -/
def capRawWord {α : Type} : ℕ → OracleComp RawWordSpec α → OracleComp RawWordSpec α
  | _, .pure a => .pure a
  | 0, .liftBind _ cont => capRawWord 0 (cont [])
  | n + 1, .liftBind q cont => .liftBind q fun ans => capRawWord n (cont ans)

/-- `capRawWord q p` makes at most `q` external oracle calls on every path. -/
theorem isQueryBounded_capRawWord {α : Type} (q : ℕ) (p : OracleComp RawWordSpec α) :
    (capRawWord q p).IsQueryBounded q := by
  induction p generalizing q with
  | pure a => exact .pure a q
  | liftBind req cont ih =>
    cases q with
    | zero => exact ih [] 0
    | succ n => exact .liftBind req (fun ans => capRawWord n (cont ans)) n (fun ans => ih ans n)

private theorem capRawWord_eq_self {α : Type} {q : ℕ} {p : OracleComp RawWordSpec α}
    (hp : (OracleComp.interpret (fun req : Bool × List Bool => ProbOracleComp.query req)
      p).IsQueryBounded q) :
    capRawWord q p = p := by
  induction p generalizing q with
  | pure a => rfl
  | liftBind req cont ih =>
    have hq_def : (PFunctor.FreeM.liftBind req cont : OracleComp RawWordSpec α) =
        OracleComp.query req >>= cont := rfl
    rw [hq_def, OracleComp.interpret_bind, OracleComp.interpret_query] at hp
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    cases q with
    | zero => simp at hle
    | succ q' =>
      exact congrArg (PFunctor.FreeM.liftBind req)
        (funext fun ans => ih ans (by simpa using hcont ans))

/-- Interpreting a raw-word computation under a query-capped pure step handler that increments
`used s` by `1` per handled query agrees with interpreting the uncapped step handler on
`capRawWord (q - used st) p`. -/
theorem run_interpret_capStep_eq_capRawWord {S α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (used : S → ℕ) (step : Bool × List Bool → S → List Bool × S)
    (hused : ∀ req s, used (step req s).2 = used s + 1)
    (q : ℕ) (p : OracleComp RawWordSpec α) (st : S) :
    (OracleComp.interpret (m := StateT S m)
        (fun req s => pure (if used s < q then step req s else ([], s))) p).run st =
      (OracleComp.interpret (m := StateT S m)
        (fun req s => pure (step req s)) (capRawWord (q - used st) p)).run st := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind req cont ih =>
    have hql : ∀ (r : Bool × List Bool) (k : List Bool → OracleComp RawWordSpec α),
        (PFunctor.FreeM.liftBind r k : OracleComp RawWordSpec α) = OracleComp.query r >>= k :=
      fun _ _ => rfl
    by_cases hlt : used st < q
    · have hsub : q - used st = (q - (used st + 1)) + 1 := by omega
      have hhead : (if used st < q then step req st else ([], st)) = step req st :=
        ite_eq_left_of_eq_true _ _ (eq_true hlt)
      rw [hsub, capRawWord, hql, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      dsimp only [StateT.run]
      rw [hhead, pure_bind, pure_bind, ← hused req st]
      exact ih _ _
    · have hzero : q - used st = 0 := by omega
      have hhead : (if used st < q then step req st else ([], st)) = ([], st) :=
        ite_eq_right_of_eq_false _ _ (eq_false hlt)
      rw [hzero, capRawWord, hql]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      dsimp only [StateT.run]
      rw [hhead, pure_bind, ← hzero]
      exact ih [] st

/-- Interpreting saved-coin replay through a sum handler drops the unused private-sampling branch
and interprets the raw-call replay directly through the external handler. -/
theorem interpret_sumHandler_runCoins {k : ℕ} {Control : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (machine : MultiTapePTM k Bool Control Bool)
    (left : (n : ℕ) → m (Fin (n + 1)))
    (right : (q : Bool × List Bool) → m (List Bool))
    (coins input : List Bool) :
    OracleComp.interpret (OracleComp.sumHandler left right)
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) =
      OracleComp.interpret right
        (machine.runCoins (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          coins input) := by
  have hsub : machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input =
      OracleComp.interpret (fun req : Bool × List Bool => ProbOracleComp.query req)
        (machine.runCoins (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          coins input) := by
    rw [MultiTapePTM.interpret_runCoins]
    simp only [OracleComp.interpret_query]
  rw [hsub, OracleComp.interpret_interpret]
  congr 1 with q
  exact ProbOracleComp.interpret_query left right q

private theorem runWith_eq_bind_capRawWord {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    {adv : FunctionOracleComp Bool (List Bool × List Bool)} {input : List Bool} {clock q : ℕ}
    (hq : adv.IsQueryBounded q)
    (hadv : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv) s =
        ProbOracleComp.runWith oracle (machine.runOracle clock input) s)
    {State : Type} (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv) s =
      (BitString.uniformList clock).bind fun coins =>
        (OracleComp.interpret oracle (capRawWord q
          (machine.runCoins (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            coins input))).run s := by
  rw [hadv State oracle s, machine.runOracle_eq_bind_runCoins]
  simp only [ProbOracleComp.runWith_eq_run_interpret, interpret_sumHandler_runCoins]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins hmem => ?_
  have hprob_q : ProbOracleComp.IsQueryBounded
      (machine.runCoins (fun op word => ProbOracleComp.query (spec := RawWordSpec) (op, word))
        coins input) q := by
    refine ProbOracleComp.isQueryBounded_of_length_transcript_le
      fun TState toracle ts ts' result tr htr => ?_
    have hmem' : (result, ts', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript toracle)
        ((encProd encBits encBits) <$> adv) (ts, [])).support := by
      rw [hadv (TState × OracleComp.Transcript RawWordSpec) (OracleComp.withTranscript toracle)
          (ts, []), machine.runOracle_eq_bind_runCoins, PMF.mem_support_bind_iff]
      exact ⟨coins, hmem, htr⟩
    exact ProbOracleComp.IsQueryBounded.length_transcript_le
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr hq) toracle hmem'
  have hcap : capRawWord q (machine.runCoins (fun op word =>
      OracleComp.query (spec := RawWordSpec) (op, word)) coins input) =
      machine.runCoins (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        coins input := by
    refine capRawWord_eq_self ?_
    rw [MultiTapePTM.interpret_runCoins]
    simpa only [OracleComp.interpret_query] using hprob_q
  rw [hcap]

/-- Query-capped explicit-coin forger backed by a fixed native oracle machine `machine`, drawing
`clock` private coin bits and forwarding at most `q` external oracle calls on keys of length at most
`pkLen`. -/
noncomputable def concreteCoinForger {Digest : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (pkLen clock q n : ℕ) : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest where
  Coins := List Bool
  coins := BitString.uniformList clock
  forge pk coins :=
    if pk.length ≤ pkLen then
      (Decoder.bits.pair Decoder.bits).decode <$>
        OracleComp.interpret (fun req => wordQuery digestEncoding req.1 req.2)
          (capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, pk))))
    else pure ([], [])

/-- Every concrete query-capped forger satisfies `(q, q)` call bounds unconditionally. -/
theorem callBounded_concreteCoinForger {Digest : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (pkLen clock q n : ℕ) :
    (concreteCoinForger machine digestEncoding pkLen clock q n).CallBounded q q := by
  intro pk coins
  dsimp only [concreteCoinForger]
  split_ifs
  · have hq := isQueryBounded_capRawWord q (machine.runCoins
      (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      coins (encProd encUnary encBits (n, pk)))
    exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hq.interpret fun req =>
          (isQueryBounded_wordQuery digestEncoding req.1 req.2).of_le fun c => by
            cases c <;> simp [signingCost]),
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hq.interpret fun req =>
          (isQueryBounded_wordQuery digestEncoding req.1 req.2).of_le fun c => by
            cases c <;> simp [hashCost])⟩
  · exact ⟨.pure _ q, .pure _ q⟩

/-- Exact equality between the native `wordEufCmaGame` of a query-bounded oracle machine and
the explicit-coin `eufCmaGame` of `concreteCoinForger` whenever every generated public key has
length at most `pkLen`. -/
theorem wordEufCmaGame_eq_concreteCoinForger {Digest SK : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    {pkLen clock q n : ℕ}
    (hpk : ∀ keys ∈ scheme.keyGen.support, keys.1.length ≤ pkLen)
    {adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    wordEufCmaGame digestEncoding scheme adv =
      eufCmaGame scheme (concreteCoinForger machine digestEncoding pkLen clock q n) := by
  rw [wordEufCmaGame, eufCmaGame_eq_worldGame, worldGame]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hklen := hpk keys hkeys
  rw [eval_worldRealize_eq_bind scheme keys.1 keys.2 (routeWordProgram digestEncoding (adv keys.1))
    (BitString.uniformList clock)
    (fun coins =>
      (concreteCoinForger machine digestEncoding pkLen clock q n).forge keys.1 coins)]
  · simp only [concreteCoinForger, Probability.PMF.monad_bind_eq_bind]
    refine congrArg _ (funext fun r => congrArg _ (congrArg _ (funext fun v =>
      funext fun x => funext fun pairs => ?_)))
    congr 1
    exact congrArg (!·) (Bool.eq_iff_iff.mpr (by simp))
  intro Store h s
  dsimp only [concreteCoinForger]
  have hdec : (fun p : List Bool × List Bool =>
      (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits p)) = id := by
    funext p; exact (Decoder.bits.pair Decoder.bits).decode_enc p
  have hrw : adv keys.1 = (Decoder.bits.pair Decoder.bits).decode <$>
      ((encProd encBits encBits) <$> adv keys.1) := by
    simp only [Functor.map_map, hdec, id_map]
  rw [run_interpret_routeWordProgram, hrw, ProbOracleComp.runWith_map]
  have hcap := runWith_eq_bind_capRawWord machine (hq keys.1 hklen) (hadv keys.1 hklen)
    (fun req => OracleComp.interpret h (wordQuery digestEncoding req.1 req.2)) s
  have hmap_cap : ProbOracleComp.runWith
      (fun req => OracleComp.interpret h (wordQuery digestEncoding req.1 req.2))
      ((encProd encBits encBits) <$> adv keys.1) s =
      (BitString.uniformList clock).bind fun coins =>
        (OracleComp.interpret h (OracleComp.interpret
          (fun req => wordQuery digestEncoding req.1 req.2)
          (capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, keys.1)))))).run s := by
    rw [hcap]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    rw [OracleComp.interpret_interpret]
  rw [hmap_cap, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  simp only [hklen, ite_true]
  have hrun_dec : ∀ (p : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
      (List Bool)),
      PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id)
        ((OracleComp.interpret h p).run s) =
        ProbOracleComp.runWith h
          (liftOracleForger ((Decoder.bits.pair Decoder.bits).decode <$> p)) s := by
    intro p
    rw [ProbOracleComp.runWith_eq_run_interpret]
    unfold liftOracleForger
    rw [OracleComp.interpret_interpret]
    simp only [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map,
      ProbOracleComp.interpret_query]
    rfl
  exact hrun_dec _

end ConcreteCoinForger

end Cslib.Crypto.Protocols.ROMSignature
