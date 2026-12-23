/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrSignature.StatisticalROM -- shake: keep
public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Schnorr signatures are EUF-CMA secure under discrete log

This module proves that Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]), in two forms:

1. **Setup-aware EUF-CMA (`DiscreteLog.schnorrSetupEufCma`)**: for any (possibly randomized) setup
   law `setup : ℕ → PMF F.Desc` whose supported encoded descriptions have length bounded by a
   polynomial in `n`, every uniform strict oracle-PPT forger receiving `(1^n, d, pk)` (encoded via
   `F.encDiscreteLogInput`, matching `SchnorrImpersonator`) wins `schnorrSetupWordEufCmaGame` with
   negligible probability (`SchnorrSetupEUFCMA`):
   ```
   theorem DiscreteLog.schnorrSetupEufCma
       (hDL : F.DiscreteLog setup)
       (hsetup : ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
         ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) … :
       F.SchnorrSetupEUFCMA setup width
   ```
   This passes the group description `d` explicitly to the uniform forger (including for randomized
   and uncomputable setups), pairing the random-oracle EUF-CMA game ([BonehShoup2023], Attack
   Game 13.1 and Definition 13.2, pp. 529–530, in the ROM of Section 8.10.2) with the
   group-family / efficient system-parameterization model of Definition 10.9 (p. 413) whenever
   `setup` is efficiently sampled. The discrete-logarithm reduction is
   `schnorrSetupForkingAdversary` (`isPPTOn_schnorrSetupForkingAdversary`), which feeds
   `encProd F.encDesc encBits (d, pk)` to the forger's guarded saved-coin replay and averages the
   per-description forking bound over `d ← setup n` via Jensen's inequality
   (`tsum_mul_sqrt_le_sqrt_tsum`).

2. **Public-key-only `ROMSignature.EUFCMA` (`DiscreteLog.eufCma_schnorrNativeROMScheme`)**: for a
   fixed deterministic schedule `description : ℕ → F.Desc` with polynomially bounded encoded
   lengths,
   ```
   theorem DiscreteLog.eufCma_schnorrNativeROMScheme
       (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
       ROMSignature.EUFCMA (fun n => encBitString (width n))
         (fun n => F.schnorrNativeROMScheme n (description n) (width n))
   ```
   Here `ROMSignature.wordEufCmaGame` gives the uniform forger only `(1^n, pk)` and withholds
   `description n`. Consequently, `ROMSignature.EUFCMA` is proved equivalent to `d`-aware ROM
   EUF-CMA (`SchnorrSetupEUFCMA`, combining Attack Game 13.1 / Definition 13.2 in the ROM with
   [BonehShoup2023] Definition 10.9's group-family parameterization) whenever `description` is
   `ComputableInPolyTime` (`schnorrSetupEUFCMA_pure_iff_eufCma`). Without polynomial-time
   computability of `description`, `ROMSignature.EUFCMA` withholds `description n` from the
   uniform forger (which cannot recompute `description n` from `1^n` to evaluate `F.add`, `F.smul`,
   or verification) and is not guaranteed to match `SchnorrSetupEUFCMA`; use
   `DiscreteLog.schnorrSetupEufCma` whenever `d` must be available to the forger.

`schnorrNativeROMScheme` is the scheme as its native algorithms run it, with the actual key
generator `schnorrSigKeyGen` and nonce sampler `sampleExp`. In both theorems, the forger has
adaptive signing queries, hash queries on arbitrary words, and final-message freshness, and the
challenge width `w` is computable in polynomial time with `2 ^ w ≤ q` and negligible `2⁻ʷ`.

For `DiscreteLog.eufCma_schnorrNativeROMScheme`, the discrete-logarithm adversary is the explicit
program `schnorrForkingAdversary`. It samples the forger's tape, `2B` strict-PPT simulated
transcripts (`schnorrSimulatedTranscript`) and two banks of `B + 1` uniform answers, where `B` is
the forger's saved-coin call budget. It then runs the native pass `schnorrForkPass` on the first
bank, runs it again with the answers from the named index on taken from the second bank, and
outputs `extractNat` of the two forgeries when the fork succeeds. `isPPTOn_schnorrForkingAdversary`
certifies it as strict PPT from the forger's certificate, so `F.DiscreteLog` applies to it.

The proof chains three direct steps, each about existing objects:

1. `exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme` moves from the actual samplers of
   `schnorrNativeROMScheme` to the ideal-sampling typed word game `schnorrWordROMScheme` within
   `(B + 1) / 2 ^ n` (via `closeTo_eufCmaGame_schnorrNativeROMScheme`);
2. `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` bounds that ideal-sampling typed
   game `eufCmaGame (F.schnorrWordROMScheme d m) A` over typed `Forger (F.Carrier d)` by applying
   `succProbability_eufCmaGame_le_of_closeTo` directly to `FiatShamir.reduction` with the
   strict-PPT simulator's law (`schnorrSampledSimulate`), paying `(Qs + Qro) / 2 ^ n`
   simulator-sampling slack outside the square root (not including the `(Qs + 1) / 2 ^ n` native
   key/nonce slack of step 1);
3. `discreteLogGame_schnorrForkingAdversary` identifies that one-way game with the discrete-log game
   of the native adversary, through `map_eval_schnorrForkingAdversary` and the exact pass agreement
   `eval_schnorrForkPass`.

## Main definitions

* `schnorrForkingAdversary`: the native two-pass forking discrete-logarithm adversary for
  public-key-only `ROMSignature.EUFCMA` forgers.
* `schnorrForkOutput`: its extraction step.
* `schnorrSetupWordEufCmaGame`: setup-aware ROM EUF-CMA game passing `(1^n, d, pk)` to the forger
  for an arbitrary (possibly randomized) `setup : ℕ → PMF F.Desc`.
* `SchnorrSetupEUFCMA`: setup-aware ROM EUF-CMA security against uniform oracle-PPT forgers.
* `schnorrSetupForkingAdversary`: the native two-pass forking discrete-logarithm adversary for
  setup-aware `(1^n, d, pk)` forgers.

## Main results

* `isPPTOn_schnorrForkingAdversary`: `schnorrForkingAdversary` is uniform strict PPT.
* `map_eval_schnorrForkingAdversary`: its output law is that of `FiatShamir.reduction` with the
  sampled simulator.
* `succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le`: the concrete ideal-sampling typed
  word-ROM bound targeting the strict-PPT simulator's law directly.
* `discreteLogGame_schnorrForkingAdversary`: its discrete-log game is that typed one-way game.
* `DiscreteLog.eufCma_schnorrNativeROMScheme`: public-key-only `ROMSignature.EUFCMA` security under
  `F.DiscreteLog` (matching `d`-aware EUF-CMA when `description` is `ComputableInPolyTime`).
* `isPPTOn_schnorrSetupForkingAdversary`: `schnorrSetupForkingAdversary` is uniform strict PPT.
* `succProbability_schnorrSetupWordEufCmaGame_le`: concrete setup-averaged ROM EUF-CMA bound
  against `schnorrSetupForkingAdversary`.
* `DiscreteLog.schnorrSetupEufCma`: setup-aware `SchnorrSetupEUFCMA` security under
  `F.DiscreteLog setup` for arbitrary (possibly randomized) setups with polynomially bounded
  encoded descriptions.
* `schnorrSetupEUFCMA_pure_iff_eufCma`: on a `ComputableInPolyTime` deterministic schedule
  `description`, `SchnorrSetupEUFCMA` is equivalent to `ROMSignature.EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.2.2 (Theorem 19.7 and Lemma 19.8).
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- The output of the forking adversary from two native passes: when the first pass names a
query `j`, the second pass on answers spliced at `j` names `j` too, and the two answers at `j`
differ, the witness `extractNat` computed from the two challenges and responses; otherwise the
empty word. -/
@[expose] def schnorrForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × List Bool) : List Bool :=
  (F.schnorrForkOption d answers answers' first second).getD []

/-- **The native forking discrete-logarithm adversary** built from a native forger's guarded
saved-coin replay ([BonehShoup2023], Lemma 19.8; [BellareNeven2006], Lemma 1). On the group
description `d` and an encoded public key, it samples the forger's tape, `2B` simulated
transcripts and two banks of `B + 1` uniform `w n`-bit answers, where `B` is the saved-coin
budget. It runs `schnorrForkPass` once, runs it again with the answers from the named index on
replaced, and extracts a discrete logarithm from the two forgeries. -/
noncomputable def schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrForkPass machine c e keyC keyD d ⟨n, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrForkPass machine c e keyC keyD d
    ⟨n, pk, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-! ### Efficiency of the forking adversary -/

/-- The output step of the forking adversary is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkOutput :
    ComputableInPolyTime
      (fun (d, answers, answers', first, second) =>
        F.schnorrForkOutput d answers answers' first second)
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encBits))
          (encProd encUnary (encProd encBits encBits))))))
      encBits := by
  have hout := F.computableInPolyTime_schnorrForkOption
  unfold schnorrForkOutput
  realize_ppt

/-- **The forking adversary is uniform strict PPT** whenever the challenge width is computable in
polynomial time. The forger enters only through its replay machine, whose full-input certificate
`isPPTOn_schnorrForkPass` is part of the native pass. -/
theorem isPPTOn_schnorrForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.schnorrForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have hsim : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary)))
      encTranscript
      (fun x : ℕ × F.Desc × List Bool × ℕ =>
        F.schnorrSimulatedTranscript x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    F.isPPTOn_schnorrSimulatedTranscript (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpass := F.isPPTOn_schnorrForkPass machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrForkingAdversary
  realize_ppt

/-! ### The adversary's law -/

section Law

variable {F}

/-- Casting `schnorrForkOutput` on native pass indices `forkIndexCode idx₁` and `forkIndexCode idx₂`
to `ZMod (F.order d)` yields `extractNat` on a matching distinct-answer fork and `0` otherwise. -/
theorem ofBits_schnorrForkOutput_eq {m B : ℕ} (d : F.Desc)
    (answers answers' : Fin (B + 1) → BitString m)
    (idx₁ idx₂ : Option (Fin (B + 1))) (ch₁ z₁ ch₂ z₂ : List Bool) :
    (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkIndexCode idx₁, ch₁, z₁)
        (forkIndexCode idx₂, ch₂, z₂)) : ZMod (F.order d)) =
      match idx₁ with
      | none => 0
      | some j =>
        if idx₂ = some j ∧ answers j ≠ answers' j then
          extractNat (F.order d) (ofBits ch₁) (ofBits z₁) (ofBits ch₂) (ofBits z₂)
        else 0 := by
  have hgetD (o : Option (List Bool)) :
      (ofBits (o.getD []) : ZMod (F.order d)) =
        (o.map fun guess => (ofBits guess : ZMod (F.order d))).getD 0 := by
    cases o <;> simp [ofBits]
  rw [schnorrForkOutput, hgetD, F.option_map_ofBits_schnorrForkOption_eq]
  cases idx₁ with
  | none => rfl
  | some j => dsimp only; split_ifs <;> rfl

/-- Two-pass native-to-typed equivalence at fixed `(s, answers, answers')`: for any deterministic
forking algorithm `alg` and any native pass whose evaluation on `(List.ofFn ans).map List.ofFn` is
`forkRunWords (alg s ans)`, splicing at the first pass's returned index and reading
`schnorrForkOutput` as a scalar agrees pointwise with `Probability.Forking.onTapes alg` followed by
`extractNat`. -/
theorem eval_schnorrTwoPassFork_of_pass {m B : ℕ} {Coins M T Query : Type} (d : F.Desc)
    (alg : Coins → (Fin (B + 1) → BitString m) →
      Option (Fin (B + 1)) ×
        ((Option ℕ × ForkingReduction.Outcome M T (BitString m) (List Bool)) × List Query))
    (s : Coins) (answers answers' : Fin (B + 1) → BitString m)
    (pass : List (List Bool) → ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ ans : Fin (B + 1) → BitString m,
      ProbComp.eval (pass ((List.ofFn ans).map List.ofFn)) = PMF.pure (forkRunWords (alg s ans))) :
    ((ProbComp.eval (pass ((List.ofFn answers).map List.ofFn))).bind fun first =>
      (ProbComp.eval (pass (((List.ofFn answers).map List.ofFn).take (first.1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (first.1 - 1)))).bind fun second =>
      PMF.pure (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) first second) : ZMod (F.order d))) =
      PMF.pure (match Probability.Forking.onTapes alg s answers answers' with
        | none => 0
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          extractNat (F.order d) (ofBits (List.ofFn outcome.challenge)) (ofBits outcome.response)
            (ofBits (List.ofFn outcome'.challenge)) (ofBits outcome'.response)) := by
  have h := congrArg (PMF.map fun o : Option (ZMod (F.order d)) => o.getD 0)
    (F.eval_schnorrTwoPassForkOption_of_pass d alg s answers answers' pass hpass)
  simp only [PMF.map_bind, PMF.pure_map] at h
  refine (congrArg (PMF.bind _) (funext fun first =>
    congrArg (PMF.bind _) (funext fun second => congrArg PMF.pure ?_))) |>.trans h |>.trans ?_
  · dsimp only [schnorrForkOutput]
    cases F.schnorrForkOption d _ _ first second <;> simp [ofBits]
  · cases Probability.Forking.onTapes alg s answers answers' <;> rfl

/-- Generic two-pass native forking law: sampling a `tapeLen`-bit tape, `B + B` simulated
transcripts, and two `(B + 1)`-answer banks, then running any native pass agreeing with
`forkingAlgorithm` on `FiatShamir.forkingProgram` and applying `schnorrForkOutput`, induces the
exact scalar law of `Probability.Forking.fork` with `schnorrSampledSimulate` and
`schnorrWordExtract`. -/
theorem map_eval_schnorrTwoPassAdversary {n m tapeLen B : ℕ} (d : F.Desc) (u : F.Carrier d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    (hCoins : A.Coins = List Bool) (hcoins : hCoins ▸ A.coins = BitString.uniformList tapeLen)
    (pass : List Bool → List (List Bool × List Bool × List Bool) → List (List Bool) →
      ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ (tape : List Bool), tape.length = tapeLen →
      ∀ (trs : List (List Bool × BitString m × List Bool)), B ≤ trs.length →
      ∀ (ans : Fin (B + 1) → BitString m),
      ProbComp.eval (pass tape (trs.map transcriptWords) ((List.ofFn ans).map List.ofFn)) =
        PMF.pure (forkRunWords (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m))
          (B + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
            (F.schnorrDecodedForger d A))
          (u, hCoins.symm ▸ tape, trs) ans))) :
    (ProbComp.eval (do
        let tape ← BitString.sampleList tapeLen
        let transcripts ← OracleComp.replicate (B + B)
          (F.schnorrSimulatedTranscript n d (F.encode d u) m)
        let answers ← OracleComp.replicate (B + 1) (BitString.sampleList m)
        let answers' ← OracleComp.replicate (B + 1) (BitString.sampleList m)
        let first ← pass tape transcripts answers
        let second ← pass tape transcripts
          (answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1))
        return F.schnorrForkOutput d answers answers' first second)).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      (Probability.Forking.fork
        (FiatShamir.coins (schnorrSampledSimulate n d) (F.schnorrDecodedForger d A) (B + B) u)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (B + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
            (F.schnorrDecodedForger d A)))).map fun
        | none => 0
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          F.schnorrWordExtract d u outcome.commitment outcome.challenge outcome.response
            outcome'.challenge outcome'.response := by
  rcases A with ⟨Coins, coins, forge⟩
  dsimp only [schnorrDecodedForger] at hCoins hcoins hpass ⊢
  subst hCoins
  simp only [BitString.eval_sampleList, eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_replicate_sampleList, Probability.Forking.fork,
    FiatShamir.coins, hcoins, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hlen := BitString.length_of_mem_support_uniformList htape
  refine congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_)))
  rw [eval_schnorrTwoPassFork_of_pass d _ (u, tape, List.ofFn transcripts) answers answers'
    (pass tape ((List.ofFn transcripts).map transcriptWords))
    (fun ans => hpass tape hlen (List.ofFn transcripts) (by simp) ans)]
  cases Probability.Forking.onTapes _ (u, tape, List.ofFn transcripts) answers answers' <;> rfl

/-- **The native forking adversary realizes the typed forking reduction** with the sampled
simulator: on a canonical public key, its output read as a scalar has exactly the law of
`FiatShamir.reduction` for `schnorrWordROMScheme`, the decoded saved-coin forger and
`schnorrSampledSimulate`, with call budgets `B` and `B`. -/
theorem map_eval_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrForkingAdversary machine c e keyC keyD width n (d, F.encode d u))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
        (F.schnorrDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n))
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) u := by
  rw [FiatShamir.reduction]
  refine (map_eval_schnorrTwoPassAdversary (n := n) d u
    (savedCoinForger machine (encBitString (width n)) c e keyC keyD n) rfl rfl
    (fun tape trs bank =>
      F.schnorrForkPass machine c e keyC keyD d ⟨n, F.encode d u, tape, ⟨trs, bank⟩⟩)
    (fun tape _ trs htrs ans =>
      eval_schnorrForkPass F machine c e keyC keyD n d u tape trs htrs ans
        (Classical.arbitrary _))).trans ?_
  exact congrArg (PMF.map · _) (funext fun r => by cases r <;> rfl)

/-! ### The statistical step -/

/-- The strict-PPT simulator's conversations are within `2⁻ⁿ` of the perfect simulator's. -/
theorem closeTo_simulateConversation_schnorrSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) :
    CloseTo (simulateConversation (F.schnorrWordSimulate d (m := m)) u)
      (simulateConversation (schnorrSampledSimulate n d (m := m)) u) (1 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [pmf_norm]
  refine CloseTo.bind_right _ fun c _ => CloseTo.bind_left ?_ _
  simpa only [schnorrWordSimulate, schnorrSampledSimulate, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, pmf_norm] using
    (F.closeTo_uniform_sampleExp n d).map fun z : ZMod (F.order d) =>
      (F.encode d (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z.val.bits)

/-- Any native discrete-log adversary whose scalar output distribution on `(d, F.encode d u)`
agrees with `R u` induces the typed `oneWayGame` of `R` on a point-mass setup at `d`. -/
theorem discreteLogGame_eq_oneWayGame_of_map_eval
    {adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    {setup : ℕ → PMF F.Desc} {n : ℕ} {d : F.Desc}
    (hsetup : setup n = PMF.pure d)
    {R : F.Carrier d → PMF (ZMod (F.order d))}
    (hmap : ∀ u : F.Carrier d,
      (ProbComp.eval (adv n (d, F.encode d u))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) = R u) :
    F.discreteLogGame setup adv n =
      oneWayGame (schnorrKeyGen (F.generator d)) (fun α u => α • F.generator d = u) R := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, hsetup, pmf_norm]
  refine congrArg _ (funext fun α => ?_)
  rw [← hmap (α • F.generator d), PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- **The native adversary's discrete-log game is the typed one-way game** of the forking
reduction with the strict-PPT simulator's law, at a deterministic group description. -/
theorem discreteLogGame_schnorrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrForkingAdversary machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (FiatShamir.reduction (encProd encBits encBits)
          (F.schnorrWordSigma (description n) (width n))
          (schnorrSampledSimulate n (description n)) (F.schnorrWordExtract (description n)) 0
          (F.schnorrDecodedForger (description n)
            (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)) :=
  discreteLogGame_eq_oneWayGame_of_map_eval rfl
    (map_eval_schnorrForkingAdversary machine c e keyC keyD width n (description n))

/-- **Direct finite-query ideal-sampling typed word-ROM bound targeting the strict-PPT simulator's
law**: bounds `eufCmaGame (F.schnorrWordROMScheme d m) A` over typed `Forger (F.Carrier d)` (using
ideal uniform key and nonce sampling, not `schnorrNativeROMScheme`, which adds `(Qs + 1) / 2 ^ n`
key- and nonce-sampling distance via `closeTo_eufCmaGame_schnorrNativeROMScheme`). Replaces
`schnorrWordSimulate` by `schnorrSampledSimulate` before the forking reduction, paying
`(Qs + Qro) / 2 ^ n` simulator-sampling slack outside the square root. -/
theorem succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (F.schnorrWordROMScheme d m) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) / 2 ^ n + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * Game.succProbability (oneWayGame (schnorrKeyGen (F.generator d))
          (fun α u => α • F.generator d = u)
          (FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d m)
            (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0 A Qs Qro))) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  simpa only [schnorrWordROMScheme, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    succProbability_eufCmaGame_le_of_closeTo (P := F.schnorrWordSigma d m)
      (δ := (F.order d : ℝ≥0)⁻¹) (δsim := (1 / 2 ^ n : ℝ≥0)) (encProd encBits encBits)
      (fun _ h => mem_support_schnorrKeyGen h)
      ((F.schnorrWordSigma_specialSoundness d hm).specialSoundOn (schnorrKeyGen (F.generator d)))
      (F.schnorrWordSigma_specialHVZK d m)
      (fun key _ => closeTo_simulateConversation_schnorrSampledSimulate n d key.2)
      (fun key _ t => by
        rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
        exact F.schnorrWordSigma_commit_map_fst_le d m key.1 key.2 t) 0 A hA

/-- Combines a statistical closeness bound `CloseTo g gWord ((B + 1) / 2 ^ n)` with a sampled-ROM
forking bound on `gWord` when `2 ^ m ≤ F.order d`, collecting the error terms into
`(3 * B + 1) / 2 ^ n + (2 * B ^ 2 + B + 1) / 2 ^ m`. -/
theorem succProbability_le_of_closeTo_sampled_bound (n : ℕ) (d : F.Desc) {m B : ℕ}
    (hm : 2 ^ m ≤ F.order d) {g gWord ow : Game}
    (hgame : CloseTo g gWord ((B + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)))
    (hforgery : (Game.succProbability gWord : ℝ) ≤
      B * (B + B) / F.order d + (B + B) / 2 ^ n + (B + 1) / 2 ^ m +
        √((B + 1) * Game.succProbability ow)) :
    (Game.succProbability g : ℝ) ≤
      √(((B + 1 : ℕ) : ℝ) * Game.succProbability ow) +
      ((3 * B + 1 : ℕ) : ℝ) / 2 ^ n + ((2 * B ^ 2 + B + 1 : ℕ) : ℝ) / 2 ^ m := by
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hgame))
  have hord : (B * (B + B) : ℝ) / F.order d ≤ (2 * (B : ℝ) ^ 2) / 2 ^ m := by
    have hnum : (B * (B + B) : ℝ) ≤ 2 * (B : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) (by exact_mod_cast hm)
  push_cast at hworld hforgery ⊢
  have h1 : ((B : ℝ) + B) / 2 ^ n + (B + 1) * (1 / 2 ^ n) = (3 * B + 1) / 2 ^ n := by ring
  have h2 : 2 * (B : ℝ) ^ 2 / 2 ^ m + (B + 1) / 2 ^ m = (2 * B ^ 2 + B + 1) / 2 ^ m := by ring
  linarith

end Law

/-! ### Security under the discrete-logarithm assumption -/

variable {F} in
/-- **Public-key-only Schnorr EUF-CMA security in the random-oracle model under the
discrete-logarithm assumption** ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]). Fix a deterministic group family `description`, one
description per security parameter with encoded length polynomial in `n`, and a challenge width `w`
computable in polynomial time with `2 ^ w n ≤ q` and negligible `1 / 2 ^ w n`. If discrete
logarithms are hard for `fun n => PMF.pure (description n)`, then the native Schnorr scheme with
`w n`-bit challenges satisfies `ROMSignature.EUFCMA`: every uniform oracle-PPT word forger given
`(1^n, pk)` wins `ROMSignature.wordEufCmaGame` with negligible probability. The game uses the actual
key generator `schnorrSigKeyGen` and nonce sampler `sampleExp`, adaptive signing queries, hash
queries on arbitrary words, and final-message freshness.

The premises are the discrete-logarithm assumption and the parameter side conditions; the
forger's certificate is part of `ROMSignature.EUFCMA`. The proof applies `F.DiscreteLog` to the
explicit two-pass adversary `schnorrForkingAdversary`, whose certificate
`isPPTOn_schnorrForkingAdversary` is derived from the forger's, using
`succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le` and
`discreteLogGame_schnorrForkingAdversary`.

**Scope note on withheld group descriptions:** `ROMSignature.wordEufCmaGame` gives the uniform
forger only `(1^n, pk)` and withholds `description n`. Thus the conclusion is proved equivalent to
`d`-aware ROM EUF-CMA (`SchnorrSetupEUFCMA`, combining [BonehShoup2023] Attack Game 13.1 /
Definition 13.2 in the ROM with Definition 10.9's group-family parameterization) whenever
`description` is `ComputableInPolyTime` (see `schnorrSetupEUFCMA_pure_iff_eufCma`), so that a
uniform forger can recompute `description n` from `1^n`. Without polynomial-time computability of
`description`, the uniform forger is blinded to `description n` (it cannot run `F.add`, `F.smul`,
or verification), so `ROMSignature.EUFCMA` is not guaranteed to match `SchnorrSetupEUFCMA`. For
arbitrary (possibly uncomputable or randomized) setups with `d`-aware uniform oracle-PPT forgers
receiving `(1^n, d, pk)`, use `DiscreteLog.schnorrSetupEufCma`. -/
theorem DiscreteLog.eufCma_schnorrNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme description hdescription width hprogram
  have hbreak := hDL _ (F.isPPTOn_schnorrForkingAdversary machine c e keyC keyD hwidth)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.schnorrNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      √(((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrForkingAdversary machine c e keyC keyD width) n)) +
        ((3 * savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) / 2 ^ n +
        ((2 * (savedCoinBudget c e keyC keyD n) ^ 2 + savedCoinBudget c e keyC keyD n + 1 : ℕ) :
          ℝ) / 2 ^ width n := fun n => by
    obtain ⟨hcall, hclose⟩ := hgame n
    rw [discreteLogGame_schnorrForkingAdversary]
    exact succProbability_le_of_closeTo_sampled_bound n (description n) (hwq n) hclose
      (succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n (description n) (hwq n)
        _ (F.callBounded_schnorrDecodedForger (description n) hcall))
  negligible using hbound

/-! ### Setup-aware ROM EUF-CMA security (for arbitrary and randomized setups) -/

/-- **Setup-aware Schnorr ROM EUF-CMA game**: draw public group parameters `d ← setup n`, generate
keys with the native `schnorrSigKeyGen n d`, and run `ROMSignature.wordEufCmaGame` for
`F.schnorrNativeROMScheme n d (width n)` giving the uniform forger both `d` and `pk` (encoded via
`F.encDiscreteLogInput`). -/
@[expose] noncomputable def schnorrSetupWordEufCmaGame (setup : ℕ → PMF F.Desc)
    (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  wordEufCmaGame (encBitString (width n)) (F.schnorrNativeROMScheme n d (width n))
    (fun pk => forger n (d, pk))

/-- **Setup-aware EUF-CMA security of native Schnorr signatures in the random-oracle model**
([BonehShoup2023], Attack Game 13.1 and Definition 13.2, pp. 529–530, in the ROM of Section 8.10.2,
paired with Definition 10.9's efficient group-family parameterization, p. 413, whenever `setup` is
efficiently sampled): for a (possibly randomized) setup law `setup : ℕ → PMF F.Desc` and challenge
width `width`, every uniform strict oracle-PPT forger receiving `(1^n, d, pk)` (encoded via
`F.encDiscreteLogInput`, matching `SchnorrImpersonator`) wins `schnorrSetupWordEufCmaGame` with
negligible probability. -/
@[expose] def SchnorrSetupEUFCMA (setup : ℕ → PMF F.Desc) (width : ℕ → ℕ) : Prop :=
  ∀ forger : ℕ → F.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool),
    IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => forger input.1 input.2) →
    Negligible fun n => Game.succProbability (F.schnorrSetupWordEufCmaGame setup width forger n)

/-- **The native two-pass forking discrete-logarithm adversary for setup-aware Schnorr forgers**
([BonehShoup2023], Lemma 19.8; [BellareNeven2006], Lemma 1). On `(d, pk)`, it samples the forger's
saved coin tape, `2B` simulated transcripts, and two banks of `B + 1` uniform `width n`-bit
answers, runs two passes of the guarded replay giving the forger `(1^n, d, pk)` (by passing
`encProd F.encDesc encBits (d, pk)` as the public-key word to `schnorrForkRun`) with spliced answer
banks, and extracts the discrete logarithm from the forked forgeries. -/
noncomputable def schnorrSetupForkingAdversary (width : ℕ → ℕ) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrForkFinish d pk answers <$>
    schnorrForkRun machine c e keyC keyD
      ⟨n, encProd F.encDesc encBits (d, pk), tape, ⟨transcripts, answers⟩⟩
  let spliced := answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)
  let second ← F.schnorrForkFinish d pk spliced <$>
    schnorrForkRun machine c e keyC keyD
      ⟨n, encProd F.encDesc encBits (d, pk), tape, ⟨transcripts, spliced⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- **The setup-aware forking adversary is uniform strict PPT** whenever the challenge width is
computable in polynomial time. -/
theorem isPPTOn_schnorrSetupForkingAdversary {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input =>
        F.schnorrSetupForkingAdversary width machine c e keyC keyD input.1 input.2) := by
  have hsim : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary)))
      encTranscript
      (fun x : ℕ × F.Desc × List Bool × ℕ =>
        F.schnorrSimulatedTranscript x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    F.isPPTOn_schnorrSimulatedTranscript (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hrun := isPPTOn_schnorrForkRun machine c e keyC keyD
  have hfin := F.computableInPolyTime_schnorrForkFinish
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrSetupForkingAdversary
  realize_ppt

section SetupProof

variable {F}

/-- Explicit-coin adapter for a setup-aware native machine at fixed group description `d`: passes
`encProd F.encDesc encBits (d, pk)` as the public word to `savedWordReplay`. -/
private noncomputable def savedCoinSetupForger {k : ℕ} {Control Digest : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (digestEncoding : Digest ↪ List Bool) (c e keyC keyD n : ℕ) (d : F.Desc) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  forge pk coins :=
    savedWordReplay machine (wordQuery digestEncoding) c e keyC keyD
      (n, encProd F.encDesc encBits (d, pk), coins)

/-- On a canonical public key `F.encode d u`, the scalar output law of
`schnorrSetupForkingAdversary` agrees with `FiatShamir.reduction` for `savedCoinSetupForger` with
`schnorrSampledSimulate`. -/
private theorem map_eval_schnorrSetupForkingAdversary (width : ℕ → ℕ) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrSetupForkingAdversary width machine c e keyC keyD n
        (d, F.encode d u))).map (fun guess => (ofBits guess : ZMod (F.order d))) =
      FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
        (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
        (F.schnorrDecodedForger d
          (savedCoinSetupForger (F := F) machine (encBitString (width n)) c e keyC keyD n d))
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) u := by
  rw [FiatShamir.reduction]
  dsimp only [schnorrSetupForkingAdversary]
  let pkWord := encProd F.encDesc encBits (d, F.encode d u)
  let A := savedCoinSetupForger (F := F) machine (encBitString (width n)) c e keyC keyD n d
  refine (map_eval_schnorrTwoPassAdversary (n := n) d u A rfl rfl
    (fun tape trs bank =>
      F.schnorrForkFinish d (F.encode d u) bank <$>
        schnorrForkRun machine c e keyC keyD ⟨n, pkWord, tape, ⟨trs, bank⟩⟩)
    (fun tape _ trs htrs ans => by
      have hR := isQueryBounded_savedWordReplay machine
        (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkWord tape
      simpa only [schnorrForkRun, interpret_sumHandler_savedWordReplay]
        using eval_schnorrForkPass_of_raw F d u (F.schnorrDecodedForger d A)
          tape trs htrs ans (Classical.arbitrary _)
          (savedWordReplay machine
            (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            c e keyC keyD (n, pkWord, tape)) hR
          (run_interpret_wordTypedRawStep_savedWordReplay
            (ForkingReduction.handler
              (FiatShamir.signer (Z := List Bool) (encProd encBits encBits)))
            (encProd encBits encBits) (Decoder.bits.pair Decoder.bits).decode machine
            c e keyC keyD n pkWord tape))).trans ?_
  exact congrArg (PMF.map · _) (funext fun r => by cases r <;> rfl)

/-- The native setup-aware word EUF-CMA game at fixed group description `d` equals the typed
`eufCmaGame` of `savedCoinSetupForger` whenever every supported `(d, pk)` fits the saved-coin
length bound. -/
private theorem wordEufCmaGame_eq_savedCoinSetupForger {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (m : ℕ)
    (forger : ℕ → F.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hrun : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ (Store : Type)
        (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger n (d, keys.1)) s =
          (BitString.uniformList
              (c * ((F.encDiscreteLogInput (n, d, keys.1)).length + 1) ^ e)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
                (F.encDiscreteLogInput (n, d, keys.1))) s)
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      (encProd F.encDesc encBits (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m) (fun pk => forger n (d, pk)) =
      eufCmaGame (F.schnorrNativeROMScheme n d m)
        (savedCoinSetupForger (F := F) machine (encBitString m) c e keyC keyD n d) :=
  wordEufCmaGame_eq_eufCmaGame_savedWordReplay (encBitString m) (F.schnorrNativeROMScheme n d m)
    machine c e keyC keyD n (fun pk => encProd F.encDesc encBits (d, pk))
    (fun pk => forger n (d, pk)) hrun hbound

/-- Concrete per-description EUF-CMA bound for a setup-aware native Schnorr forger against the
explicit two-pass forking adversary `schnorrSetupForkingAdversary`. -/
private theorem succProbability_wordEufCmaGame_setup_le (width : ℕ → ℕ) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (n : ℕ) (d : F.Desc) (hwq : 2 ^ width n ≤ F.order d)
    (forger : ℕ → F.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hrun : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ (Store : Type)
        (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger n (d, keys.1)) s =
          (BitString.uniformList
              (c * ((F.encDiscreteLogInput (n, d, keys.1)).length + 1) ^ e)).bind
            fun coins => ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
                (F.encDiscreteLogInput (n, d, keys.1))) s)
    (hbound : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      (encProd F.encDesc encBits (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    (Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n d (width n)) (fun pk => forger n (d, pk))) : ℝ) ≤
      √(((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) *
          Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
            (F.schnorrSetupForkingAdversary width machine c e keyC keyD) n)) +
        ((3 * savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) / 2 ^ n +
        ((2 * (savedCoinBudget c e keyC keyD n) ^ 2 + savedCoinBudget c e keyC keyD n + 1 : ℕ) :
          ℝ) / 2 ^ width n := by
  let B := savedCoinBudget c e keyC keyD n
  let A := savedCoinSetupForger (F := F) machine (encBitString (width n)) c e keyC keyD n d
  have hcall : A.CallBounded B B := fun pk coins =>
    callBounded_savedCoinForger machine (encBitString (width n)) c e keyC keyD n
      (encProd F.encDesc encBits (d, pk)) coins
  rw [wordEufCmaGame_eq_savedCoinSetupForger machine c e keyC keyD n d (width n) forger hrun
      hbound,
    discreteLogGame_eq_oneWayGame_of_map_eval rfl
      (map_eval_schnorrSetupForkingAdversary width machine c e keyC keyD n d)]
  exact succProbability_le_of_closeTo_sampled_bound n d hwq
    (F.closeTo_eufCmaGame_schnorrNativeROMScheme d n (width n) A hcall)
    (succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n d hwq
      (F.schnorrDecodedForger d A) (F.callBounded_schnorrDecodedForger d hcall))

/-- Concrete setup-averaged ROM EUF-CMA bound for `schnorrSetupWordEufCmaGame` against the
explicit two-pass forking adversary `schnorrSetupForkingAdversary`, obtained by averaging the
per-description sampled-ROM forking bound over `d ← setup n` via Jensen's inequality
(`tsum_mul_sqrt_le_sqrt_tsum`). -/
theorem succProbability_schnorrSetupWordEufCmaGame_le (setup : ℕ → PMF F.Desc) (width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hwq : ∀ d ∈ (setup n).support, 2 ^ width n ≤ F.order d)
    (forger : ℕ → F.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hrun : ∀ d ∈ (setup n).support,
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
        ∀ (Store : Type)
          (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
          ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger n (d, keys.1)) s =
            (BitString.uniformList
                (c * ((F.encDiscreteLogInput (n, d, keys.1)).length + 1) ^ e)).bind
              fun coins => ProbOracleComp.runWith oracle
                (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
                  (F.encDiscreteLogInput (n, d, keys.1))) s)
    (hbound : ∀ d ∈ (setup n).support,
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
        (encProd F.encDesc encBits (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    (Game.succProbability (F.schnorrSetupWordEufCmaGame setup width forger n) : ℝ) ≤
      √(((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) *
          Game.succProbability (F.discreteLogGame setup
            (F.schnorrSetupForkingAdversary width machine c e keyC keyD) n)) +
        ((3 * savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ) / 2 ^ n +
        ((2 * (savedCoinBudget c e keyC keyD n) ^ 2 + savedCoinBudget c e keyC keyD n + 1 : ℕ) :
          ℝ) / 2 ^ width n := by
  let B := savedCoinBudget c e keyC keyD n
  let adv := F.schnorrSetupForkingAdversary width machine c e keyC keyD
  let g (d : F.Desc) : Game :=
    wordEufCmaGame (encBitString (width n)) (F.schnorrNativeROMScheme n d (width n))
      (fun pk => forger n (d, pk))
  let dl (d : F.Desc) : Game := F.discreteLogGame (fun _ => PMF.pure d) adv n
  let err : ℝ := ((3 * B + 1 : ℕ) : ℝ) / 2 ^ n + ((2 * B ^ 2 + B + 1 : ℕ) : ℝ) / 2 ^ width n
  have hdl_bind : F.discreteLogGame setup adv n = (setup n).bind dl := by
    simp only [discreteLogGame, dl, PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hpoint (d : F.Desc) (hd : d ∈ (setup n).support) :
      (g d true).toReal ≤ err + √((B + 1 : ℕ) : ℝ) * √(dl d true).toReal := by
    have h := succProbability_wordEufCmaGame_setup_le width machine c e keyC keyD n d
      (hwq d hd) forger (hrun d hd) (hbound d hd)
    rw [Game.coe_succProbability, Game.coe_succProbability,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((B + 1 : ℕ) : ℝ))] at h
    dsimp only [g, dl, err, B]
    linarith
  have hjensen := mul_le_mul_of_nonneg_left
    (Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum (setup n) 1
      (fun _ => ENNReal.toReal_nonneg) (fun d => Probability.PMF.toReal_apply_le_one (dl d) true))
    (Real.sqrt_nonneg ((B + 1 : ℕ) : ℝ))
  have haff := Probability.PMF.tsum_toReal_mul_le_affine_of_unit (setup n)
    (fun _ => ENNReal.toReal_nonneg) (fun d => Probability.PMF.toReal_apply_le_one (g d) true)
    (fun _ => Real.sqrt_nonneg _)
    (fun d => Real.sqrt_le_one.mpr (Probability.PMF.toReal_apply_le_one (dl d) true)) hpoint
  rw [Game.coe_succProbability, Game.coe_succProbability, hdl_bind]
  change (((setup n).bind g) true).toReal ≤
    √(((B + 1 : ℕ) : ℝ) * (((setup n).bind dl) true).toReal) +
      ((3 * B + 1 : ℕ) : ℝ) / 2 ^ n + ((2 * B ^ 2 + B + 1 : ℕ) : ℝ) / 2 ^ width n
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((B + 1 : ℕ) : ℝ))]
  dsimp only [err] at haff
  linarith

end SetupProof

variable {F} in
/-- **Setup-aware Schnorr signatures are EUF-CMA secure in the random-oracle model under the
discrete-logarithm assumption** ([BonehShoup2023], Theorem 19.7 and Lemma 19.8;
[PointchevalStern2000]; [BellareNeven2006]). For any (possibly randomized) group-parameter setup
`setup : ℕ → PMF F.Desc` whose supported encoded descriptions have length bounded by a polynomial
in `n`, and any polynomial-time challenge width `width` with `2 ^ width n ≤ F.order d` on
`(setup n).support` and negligible `1 / 2 ^ width n`, `F.DiscreteLog setup` implies
`F.SchnorrSetupEUFCMA setup width`: every uniform strict oracle-PPT forger receiving
`(1^n, d, pk)` via `F.encDiscreteLogInput` wins `schnorrSetupWordEufCmaGame` with negligible
probability.

Unlike `DiscreteLog.eufCma_schnorrNativeROMScheme`, the uniform forger explicitly receives `d` on
every security parameter, covering both randomized setups and deterministic schedules that are not
polynomial-time computable; when `setup` is sampled by an efficient parameter generator, this
combines the ROM EUF-CMA model ([BonehShoup2023], Attack Game 13.1 and Definition 13.2, pp.
529–530, in the ROM of Section 8.10.2) with the efficient group-family parameterization of
Definition 10.9 (p. 413). The proof applies `F.DiscreteLog setup` to the explicit certified
two-pass forking adversary `schnorrSetupForkingAdversary` (`isPPTOn_schnorrSetupForkingAdversary`)
and averages the per-description forking bound over `d ← setup n` via Jensen's inequality. -/
theorem DiscreteLog.schnorrSetupEufCma {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (hsetup : ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ width n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    F.SchnorrSetupEUFCMA setup width := by
  intro forger hforger
  obtain ⟨B, hB, hBlen⟩ := hsetup
  obtain ⟨genC, genD, hgenLen⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        2 * B n + 2 + genC * (2 * n + 2 + B n + 1) ^ genD by fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, _, hrun⟩ := hforger.exists_savedCoins
  have hbound : ∀ n, ∀ d ∈ (setup n).support,
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
        (encProd F.encDesc encBits (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD := by
    intro n d hd keys hkeys
    have hdLen := hBlen n d hd
    have hpk1 : keys.1.length ≤ (encProd encBits encBits keys).length :=
      length_le_encProd_left encBits encBits keys
    have hpk2 : (encProd encBits encBits keys).length ≤
        genC * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ genD :=
      hgenLen (n, d) keys hkeys
    have hpk3 : (encProd encUnary F.encDesc (n, d)).length ≤ 2 * n + 2 + B n := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hpk4 : genC * ((encProd encUnary F.encDesc (n, d)).length + 1) ^ genD ≤
        genC * (2 * n + 2 + B n + 1) ^ genD :=
      Nat.mul_le_mul_left genC (Nat.pow_le_pow_left (by omega) genD)
    have hpack : (encProd F.encDesc encBits (d, keys.1)).length =
        2 * (F.encDesc d).length + 1 + keys.1.length := by
      simp only [length_encProd, coe_encBits, id_eq]
    exact (by omega : (encProd F.encDesc encBits (d, keys.1)).length ≤
        2 * B n + 2 + genC * (2 * n + 2 + B n + 1) ^ genD).trans (hkeyBound n)
  have hbreak := hDL _ (F.isPPTOn_schnorrSetupForkingAdversary hwidth machine c e keyC keyD)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using fun n =>
    succProbability_schnorrSetupWordEufCmaGame_le setup width machine c e keyC keyD n (hwq n)
      forger (fun d _ keys _ => hrun (n, d, keys.1)) (hbound n)

/-- On any polynomial-time computable deterministic group schedule `description`, setup-aware
`SchnorrSetupEUFCMA` (where the uniform forger receives `(1^n, description n, pk)`) is equivalent
to public-key-only `ROMSignature.EUFCMA` (where the uniform forger receives only `(1^n, pk)` and
can recompute `description n` from `1^n`). -/
theorem schnorrSetupEUFCMA_pure_iff_eufCma {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc) (width : ℕ → ℕ) :
    F.SchnorrSetupEUFCMA (fun n => PMF.pure (description n)) width ↔
      ROMSignature.EUFCMA (fun n => encBitString (width n))
        (fun n => F.schnorrNativeROMScheme n (description n) (width n)) := by
  constructor
  · intro h
    refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
    have hforger : IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
        (fun input : ℕ × F.Desc × List Bool => program input.1 input.2.2) :=
      hprogram.on.preprocess (prepare := fun input : ℕ × F.Desc × List Bool =>
        (input.1, input.2.2)) (by fun_prop)
    refine (h (fun n input => program n input.2) hforger).congr fun n => ?_
    simp only [schnorrSetupWordEufCmaGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
  · intro h forger hforger
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, description p.1, p.2))
        (encProd encUnary encBits) F.encDiscreteLogInput :=
      ComputableInPolyTime.prod (by fun_prop)
        (ComputableInPolyTime.prod (hdesc.comp (by fun_prop)) (by fun_prop))
    have hprog : IsOraclePPT (encProd encBits encBits)
        (fun n pk => forger n (description n, pk)) :=
      hforger.preprocess hprep
    refine (h.negligible (fun n pk => forger n (description n, pk)) hprog).congr fun n => ?_
    simp only [schnorrSetupWordEufCmaGame, PMF.monad_bind_eq_bind, PMF.pure_bind]

end Cslib.Crypto.PrimeOrderGroupFamily
