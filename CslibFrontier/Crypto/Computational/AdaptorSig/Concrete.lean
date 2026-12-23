/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdaptorSig.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete bounds and sharpness witnesses for word-level Schnorr adaptor signatures

Establishes explicit finite-query, explicit-time, finite-control, and unlinkability bounds together
with matching boundary refutations complementing
`CslibFrontier.Crypto.Computational.AdaptorSig.Scheme` and
`CslibFrontier.Crypto.Computational.AdaptorSig.Security`:

1. **Known-witness signing-only pre-signature unforgeability (`knownWitnessPreSigEufCmaGame`):**
   * `succProbability_knownWitnessPreSigEufCmaGame_zeroQuery_le`: unconditional `0`-query bound
     `(1 / 2 ^ n) + (1 / F.order (description n)) + (1 / 2 ^ m)` whenever `2 ^ m ≤ F.order d`,
     independent of `DiscreteLog` and adversary runtime.
   * `succProbability_knownWitnessPreSigEufCmaGame_le`: direct `(machine, clock, q, pkLen)`
     concrete ROM forking reduction yielding `schnorrConcreteError q n (width n)` against
     `F.schnorrConcreteForkingAdversary`.
   * `exists_knownWitnessPreSig_concreteForkingReduction`: existential finite-control
     `(tapes, states, C, D)` `MultiTapePTM` concrete forking reduction certificate
     (`ComputesInControlTimeOn` and `IsPPTOn` uncurried over `F.encSchnorrConcreteForkInput`, plus
     `schnorrConcreteError`) for every computable `description` and `IsOraclePPTOn` forger with
     query budget `q n` on public keys of length `≤ pkLen n`.
   * `knownWitnessBruteForger` and `succProbability_knownWitnessPreSigEufCmaGame_brute_eq_one`:
     explicit `1`-`Hash`-query, `0`-`Sign`-query `IsOraclePPTOn` attacker winning with probability
     `1` whenever `F.order d ≤ M`, separating `q = 0` from `q = 1` without `DiscreteLog`.
2. **Witness-free committed adaptation (`witnessFreeAdaptGame`):**
   * `succProbability_witnessFreeAdaptGame_zeroQuery_le`: unconditional `0`-query bound
     `(1 / 2 ^ n) + (1 / F.order d) + (1 / 2 ^ m)` whenever `2 ^ m ≤ F.order d`.
   * `exists_withinDiscreteLogControl_witnessFreeAdaptToDLAdversary` and
     `succProbability_witnessFreeAdaptGame_le_of_controlWithin`: finite-control `ControlProfile`
     reduction lifting `Game.SuccWithin (F.discreteLogGame ...) (WithinDiscreteLogControl F) εDL`
     to `witnessFreeAdaptGame`, with `witnessFreeAdapt_of_controlWithin` recovering asymptotic
     hardness.
3. **Pre-signature adaptability and unlinkability:**
   * `adaptorUnlink_indistinguishableWithin`: concrete `(2 / 2 ^ n)` indistinguishability between
     `schnorrPreSign` + `schnorrAdapt` and `schnorrROMSign` over arbitrary stateful `m`-bit hash
     oracles and arbitrary resource classes `Within`.
   * `advantage_adaptorMismatch_ge` and `not_adaptorMismatch_indistinguishableWithin`: concrete
     `(1 - 1 / 2 ^ m)` distinguishing separation under witness-statement mismatch `t' ≠ t`,
     proving `stmt = t • g` consistency is necessary for `< 1` unlinkability.
   * `adaptorPreVerifyAdapt_succWithin`: `0`-failure adaptability of accepted pre-signatures under
     `roWordReply m`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.knownWitnessBruteForger`: `1`-query small-order pre-signature
  forger.
* `Cslib.Crypto.PrimeOrderGroupFamily.adaptorUnlinkRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.adaptorUnlinkIdealGame`: concrete stateful-ROM adaptor
  unlinkability experiments.
* `Cslib.Crypto.PrimeOrderGroupFamily.adaptorMismatchRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.adaptorMismatchDistinguisher`: witness-mismatch separation
  experiment and `schnorrROMVerify` distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.adaptorPreVerifyAdaptFailureGame`: concrete pre-verification
  to adaptation failure experiment.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_knownWitnessPreSigEufCmaGame_zeroQuery_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_knownWitnessPreSigEufCmaGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_knownWitnessPreSig_concreteForkingReduction`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_knownWitnessPreSigEufCmaGame_brute_eq_one`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_witnessFreeAdaptGame_zeroQuery_le`,
  `PrimeOrderGroupFamily.exists_withinDiscreteLogControl_witnessFreeAdaptToDLAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_witnessFreeAdaptGame_le_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.witnessFreeAdapt_of_controlWithin`.
* `Cslib.Crypto.PrimeOrderGroupFamily.adaptorUnlink_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_adaptorMismatch_ge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_adaptorMismatch_indistinguishableWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.adaptorPreVerifyAdapt_succWithin`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto Protocols Protocols.AdaptorSig Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Shared finite-group challenge collision and zero-query helpers -/

private theorem uniform_bitString_verify_le (d : F.Desc) (m : ℕ) (α : ZMod (F.order d))
    (hα : α ≠ 0) (hm : 2 ^ m ≤ F.order d) (msg : List Bool) (rs : List Bool × List Bool) :
    ((PMF.uniformOfFintype (BitString m)).bind fun c =>
        PMF.pure (F.schnorrSigVerifyBits (d, F.encode d (α • F.generator d), msg, rs, List.ofFn c)))
      true ≤ (1 / 2 ^ m : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let ver (c : BitString m) :=
    F.schnorrSigVerifyBits (d, F.encode d (α • F.generator d), msg, rs, List.ofFn c)
  have huniq {c₀ c₁ : BitString m} (hc₀ : ver c₀ = true) (hc₁ : ver c₁ = true) : c₁ = c₀ := by
    obtain ⟨R, hR⟩ := F.schnorrSigVerifyBits_commitment_mem_range
      d (α • F.generator d) msg rs.1 rs.2 (List.ofFn c₀) hc₀
    dsimp only [ver] at hc₀ hc₁
    rw [Prod.ext (y := (F.encode d R, rs.2)) hR.symm rfl, schnorrSigVerifyBits_encode,
      decide_eq_true_iff] at hc₀ hc₁
    have hsc := mul_right_cancel₀ hα (F.smul_generator_injective d
      (by simpa only [smul_smul] using add_left_cancel (hc₁.symm.trans hc₀)))
    have hlt (c : BitString m) : ofBits (List.ofFn c) < F.order d :=
      (ofBits_lt_two_pow _).trans_le (by simpa using hm)
    exact List.ofFn_injective (ofBits_injective_of_length_eq (by simp) (by
      simpa [ZMod.val_natCast_of_lt (hlt c₁), ZMod.val_natCast_of_lt (hlt c₀)] using
        congrArg ZMod.val hsc))
  change ((PMF.uniformOfFintype (BitString m)).bind fun c => PMF.pure (ver c)) true ≤ _
  rw [PMF.bind_apply]
  by_cases hex : ∃ c₀, ver c₀ = true
  · obtain ⟨c₀, hc₀⟩ := hex
    rw [tsum_eq_single c₀ fun c hc => by simp [Bool.eq_false_iff.mpr fun ht => hc (huniq hc₀ ht)]]
    simp [PMF.uniformOfFintype_apply, hc₀]
  · simp [show ∀ c, ver c = false from fun c => Bool.eq_false_iff.mpr fun ht => hex ⟨c, ht⟩]

private theorem succProbability_bind_schnorrSigKeyGen_le (n : ℕ) (d : F.Desc) {ε : ℝ≥0}
    (body : List Bool × List Bool → PMF Bool)
    (hbody : ∀ α : ZMod (F.order d), α ≠ 0 →
      body (F.encode d (α • F.generator d), F.encScalar d α) true ≤ (ε : ℝ≥0∞)) :
    Game.succProbability ((ProbComp.eval (F.schnorrSigKeyGen n d)).bind body) ≤
      (1 / 2 ^ n : ℝ≥0) + (1 / F.order d : ℝ≥0) + ε := by
  have hideal : Game.succProbability ((F.schnorrIdealKeyGen d).bind body) ≤
      (1 / F.order d : ℝ≥0) + ε := by
    rw [schnorrIdealKeyGen, PMF.bind_map]
    refine (Game.succProbability_mono (Probability.PMF.bind_apply_mono_on_support _ true
      fun α _ => by
        by_cases h : α = 0 <;> simp [h, PMF.coe_le_one])).trans <|
      (Game.succProbability_bind_ite_pure_true_le _ (fun α => decide (α = 0))
        (fun α => body (F.encode d (α • F.generator d), F.encScalar d α)) fun α _ h => by
        ennreal_to_nnreal [Game.succProbability] using hbody α (by simpa using h)).trans_eq <|
      congrArg (· + ε) (Game.succProbability_eq_iff_apply_true_eq.mpr <| by
        rw [PMF.bind_apply, tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [hα]]
        simp [PMF.uniformOfFintype_apply, ZMod.card, one_div])
  exact (Game.succProbability_le_add_of_advantage_le
    (Game.closeTo_iff_advantage_le.mp ((F.closeTo_schnorrSigKeyGen n d).symm.bind_left body))).trans
    ((add_le_add_left hideal _).trans_eq (by ring))

private theorem roWordReply_schnorrPreVerify_bind_le (d : F.Desc) (m : ℕ)
    (α : ZMod (F.order d)) (hα : α ≠ 0) (hm : 2 ^ m ≤ F.order d)
    (stmt msg ps : List Bool) (f : Bool × List (List Bool × BitString m) → PMF Bool)
    (hf_false : ∀ c, f (false, c) true = 0) :
    ((ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d (α • F.generator d)) stmt msg ps) []).bind f) true ≤
      (1 / 2 ^ m : ℝ≥0) := by
  refine le_trans ?_
    (F.uniform_bitString_verify_le d m α hα hm msg ((Decoder.bits.pair Decoder.bits).decode ps))
  unfold roWordReply
  rw [F.runWith_schnorrPreVerify d (oracle (BitString m))]
  simp only [oracle, memoize, List.lookup_nil, pmf_norm, PMF.bind_apply]
  refine tsum_le_tsum fun c => ?_
  gcongr
  cases hpre : F.schnorrSigVerifyBits (d, F.encode d (α • F.generator d), msg,
      (Decoder.bits.pair Decoder.bits).decode ps, List.ofFn c)
  · simp [hf_false]
  · simpa using PMF.coe_le_one _ true

/-! ### 1. Known-witness signing-only pre-signature unforgeability -/

/-- **Unconditional `0`-query bound for `knownWitnessPreSigEufCmaGame`**: whenever
`2 ^ m ≤ F.order d`, every `0`-query forger (making neither `Sign` nor `Hash` queries, regardless
of runtime) succeeds with probability at most `(1 / 2 ^ n) + (1 / F.order d) + (1 / 2 ^ m)`. -/
theorem succProbability_knownWitnessPreSigEufCmaGame_zeroQuery_le
    (n : ℕ) (d : F.Desc) (m : ℕ) (hm : 2 ^ m ≤ F.order d)
    (forger : F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool))
    (hzero : ∀ pk, (forger (d, pk)).IsQueryBounded 0) :
    Game.succProbability (F.knownWitnessPreSigEufCmaGame n d m forger) ≤
      (1 / 2 ^ n : ℝ≥0) + (1 / F.order d : ℝ≥0) + (1 / 2 ^ m : ℝ≥0) := by
  refine F.succProbability_bind_schnorrSigKeyGen_le n d _ fun α hα => ?_
  dsimp only
  rw [runWith_runLogged_routeWordProgram, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨out, ⟨pairs, cache⟩⟩ hres => ?_
  have hprog : (do
      let (msg, stmt, wit, preSig) ← forger (d, F.encode d (α • F.generator d))
      return (msg, encAdaptorTriple (stmt, wit, preSig))).IsQueryBounded 0 :=
    ((hzero _).bind fun _ => .pure _ 0).mono (by simp)
  rcases Prod.mk.inj
    (ProbOracleComp.snd_eq_of_mem_support_runWith_zero _ hprog ([], []) hres) with ⟨rfl, rfl⟩
  exact F.roWordReply_schnorrPreVerify_bind_le d m α hα hm _ out.1 _ _ fun _ => by simp

/-- **Direct `MultiTapePTM` concrete ROM forking reduction for `knownWitnessPreSigEufCmaGame`**:
any word forger whose adapted signature forger
`F.knownWitnessPreSigToSigForger description forger` runs within `clock` steps and `q` oracle
queries on keys up to `pkLen` has success probability bounded by
`schnorrConcreteError q n (width n)` applied to `F.schnorrConcreteForkingAdversary`. -/
theorem succProbability_knownWitnessPreSigEufCmaGame_le
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (description : ℕ → F.Desc) (width : ℕ → ℕ) (n clock q pkLen : ℕ)
    (hm : 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ u : F.Carrier (description n), (F.encode (description n) u).length ≤ pkLen)
    (forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool))
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen →
      (F.knownWitnessPreSigToSigForger description forger n pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
          ((encProd encBits encBits) <$>
            F.knownWitnessPreSigToSigForger description forger n pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability
        (F.knownWitnessPreSigEufCmaGame n (description n) (width n) (forger n)) ≤
      schnorrConcreteError q n (width n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure (description n))
          (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n)) :=
  (F.succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame description (width n)
      forger n).trans
    (F.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le machine width n clock q pkLen
      (description n) hm hpk (F.knownWitnessPreSigToSigForger description forger n) hq hadv)

/-- **Concrete ROM forking reduction certificate for `knownWitnessPreSigEufCmaGame`**:
for every computable group-description family `description`, challenge width `width` satisfying
`2 ^ width n ≤ F.order (description n)`, public-key length cap `pkLen n`, and uniform strict
oracle-PPT known-witness forger `forger` making at most `q n` queries on keys up to `pkLen n`,
there exist a single forger `MultiTapePTM` `machine` and existential finite-control constants
`(tapes, states, C, D)` (depending on `(machine, F, width)` and raising `clock` to `D`) certifying
one uncurried finite-control solver (`ComputesInControlTimeOn` and `IsPPTOn` on
`F.encSchnorrConcreteForkInput`), together with the concrete `schnorrConcreteError` bound against
`discreteLogGame` across all `n` and all clocks bounding the reduced forger's runtime schedule
`t n`. -/
theorem exists_knownWitnessPreSig_concreteForkingReduction
    {description : ℕ → F.Desc} {width q pkLen : ℕ → ℕ}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun input => forger input.1 input.2))
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n →
      (forger n (description n, pk)).IsQueryBounded (q n)) :
    ∃ (t : ℕ → ℕ → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D : ℕ),
      ComputesOracleInTime (encProd encBits encBits) t
        (F.knownWitnessPreSigToSigForger description forger) ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          C * (n' + (F.encDesc d').length + pk'.length + clock + queryBound + pkLen' + 1) ^ D)
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen' n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen' n' (d', pk')) ∧
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        Game.succProbability
            (F.knownWitnessPreSigEufCmaGame n (description n) (width n) (forger n)) ≤
          schnorrConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.schnorrConcreteForkingAdversary machine width clock (q n) (pkLen n)) n)) := by
  obtain ⟨t, _, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (F.isOraclePPT_knownWitnessPreSigToSigForger hdesc hforger)
  obtain ⟨k, Control, hfin, machine, tapes, states, C, D, htime, hppt, hred⟩ :=
    F.exists_schnorrConcreteForkingReduction_of_computesOracleInTime (q := q)
      hwidth hwq hpk hcomp fun n pk hp => ((hq n pk hp).bind fun _ => .pure _ 0).mono (by simp)
  exact ⟨t, k, Control, hfin, machine, tapes, states, C, D, hcomp, htime, hppt,
    fun n clock hclock => (F.succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame
      description (width n) forger n).trans (hred n clock hclock)⟩

/-- Explicit `1`-`Hash`-query, `0`-`Sign`-query pre-signature forger recovering `sk` by
brute-forcing group exponents up to `M` (capping the random-oracle reply to `m` bits): uses witness
`wit = [true]`, nonce `0`, queries `H([true], stmt)` once, and computes
`sHat = c * sk mod F.order d`. -/
def knownWitnessBruteForger (M m : ℕ) (_ : ℕ) (input : F.Desc × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool) := do
  let d := input.1
  let pk := input.2
  let sk := F.findExpAux d pk M
  let rPoint := F.schnorrCommitBits (d, (0 : ℕ).bits)
  let wit := [true]
  let stmt := F.schnorrCommitBits (d, wit)
  let msg := [true]
  let c ← List.take m <$>
    ProbOracleComp.query (true, encProd encBits encBits (msg, F.add (d, rPoint, stmt)))
  let sHat := ((ofBits c * ofBits sk) % F.order d).bits
  return (msg, stmt, wit, encProd encBits encBits (rPoint, sHat))

/-- `F.knownWitnessBruteForger M m` is uniformly strict oracle-PPT for every fixed `(M, m)`. -/
theorem isOraclePPTOn_knownWitnessBruteForger (M m : ℕ) :
    IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encAdaptorTriple)
      (fun input => F.knownWitnessBruteForger M m input.1 input.2) := by
  have _ := F.computableInPolyTime_findExpAux M
  realize_ppt [knownWitnessBruteForger, encDiscreteLogInput, encAdaptorTriple]

/-- `F.knownWitnessBruteForger M m` makes at most `1` oracle query (and `0` `Sign` queries). -/
theorem isQueryBounded_knownWitnessBruteForger (M m n : ℕ) (input : F.Desc × List Bool) :
    (F.knownWitnessBruteForger M m n input).IsQueryBounded 1 := by
  dsimp only [knownWitnessBruteForger]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact .liftBind _ _ 0 fun _ => .pure _ 0

/-- **Small-order `q = 1` sharpness for `knownWitnessPreSigEufCmaGame`**: whenever `F.order d ≤ M`,
`F.knownWitnessBruteForger M m n` wins `F.knownWitnessPreSigEufCmaGame n d m` with exact
probability `1`, showing `DiscreteLog` / large order is necessary beyond `q = 0`. -/
theorem succProbability_knownWitnessPreSigEufCmaGame_brute_eq_one (M n : ℕ) (d : F.Desc) (m : ℕ)
    (hd : F.order d ≤ M) :
    Game.succProbability
        (F.knownWitnessPreSigEufCmaGame n d m (F.knownWitnessBruteForger M m n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  refine (PMF.map_id _).symm.trans (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_)
  supp_cases hb [knownWitnessPreSigEufCmaGame, eval_schnorrSigKeyGen, pmf_norm] with
    ⟨α, -, ⟨⟨out, pairs⟩, cache⟩, hrun, ⟨preOk, _⟩, hpre, rfl⟩
  rw [runWith_runLogged_routeWordProgram] at hrun
  supp_cases hrun [knownWitnessBruteForger, wordLoggedHandler, runWith_norm, pmf_norm,
    encAdaptorTriple, Decoder.decode_enc] with ⟨⟨c, _⟩, hc, ⟨rfl, rfl⟩, rfl⟩
  have hlookup :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
  dsimp only [id_eq] at hpre ⊢
  simp only [Decoder.decode_enc] at hpre ⊢
  unfold roWordReply at hpre
  rw [runWith_schnorrPreVerify, Decoder.decode_enc] at hpre
  change (preOk, _) ∈ (((oracle (BitString m) _).run cache).map _).support at hpre
  rw [run_oracle_of_lookup_eq_some hlookup] at hpre
  supp_cases hpre with ⟨⟨c', _⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hsk := F.ofBits_findExpAux_eq d (α : ZMod (F.order d)) M
    (Nat.le_trans (Nat.le_of_lt (ZMod.val_lt _)) hd)
  rw [F.schnorrCommitBits_eq_encode, schnorrSigVerifyBits_encode]
  simp [encBitString, List.take_of_length_le (show (List.ofFn c).length ≤ m by simp),
    ofBits_bits, show ofBits [] = 0 from rfl, ZMod.natCast_mod, Nat.cast_mul, hsk, mul_smul]

/-! ### 2. Witness-free committed adaptation (`witnessFreeAdaptGame`) -/

/-- **Unconditional `0`-query bound for `witnessFreeAdaptGame`**: whenever `2 ^ m ≤ F.order d`,
every `0`-query adversary (`AdaptorOp` query bound `0`, regardless of runtime) wins with
probability at most `(1 / 2 ^ n) + (1 / F.order d) + (1 / 2 ^ m)`. -/
theorem succProbability_witnessFreeAdaptGame_zeroQuery_le
    (n : ℕ) (d : F.Desc) (m : ℕ) (hm : 2 ^ m ≤ F.order d)
    (forger : F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool))
    (hzero : ∀ pk stmt, (forger (d, pk, stmt)).IsQueryBounded 0) :
    Game.succProbability (F.witnessFreeAdaptGame n d m forger) ≤
      (1 / 2 ^ n : ℝ≥0) + (1 / F.order d : ℝ≥0) + (1 / 2 ^ m : ℝ≥0) := by
  simp only [witnessFreeAdaptGame, PMF.monad_bind_eq_bind]
  rw [PMF.bind_comm]
  refine F.succProbability_bind_schnorrSigKeyGen_le n d _ fun α hα => ?_
  refine Probability.PMF.bind_apply_le_on_support _ fun tStar _ =>
    Probability.PMF.bind_apply_le_on_support _ fun ⟨⟨msg, ps, sig⟩, cache⟩ hres => ?_
  rw [ProbOracleComp.snd_eq_of_mem_support_runWith_zero _ (hzero _ _) [] hres]
  exact F.roWordReply_schnorrPreVerify_bind_le d m α hα hm _ msg ps _ fun _ => by simp

/-- Every uniform strict oracle-PPT `witnessFreeAdaptGame` adversary admits a single polynomially
bounded finite-control `ControlProfile` certifying `WithinDiscreteLogControl` for its reduction
`witnessFreeAdaptToDLAdversary width forger`. -/
theorem exists_withinDiscreteLogControl_witnessFreeAdaptToDLAdversary
    (width : ℕ → ℕ) (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B (F.witnessFreeAdaptToDLAdversary width forger) :=
  exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_witnessFreeAdaptToDLAdversary width hwidth hforger)

/-- **Concrete finite-control reduction for `witnessFreeAdaptGame`**: any `Game.SuccWithin`
discrete-logarithm bound under `WithinDiscreteLogControl F` transfers concretely to a polynomially
bounded `ControlProfile` error bound `εDL n B` on `witnessFreeAdaptGame` for every uniform strict
oracle-PPT adversary. -/
theorem succProbability_witnessFreeAdaptGame_le_of_controlWithin
    {description : ℕ → F.Desc} {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      (WithinDiscreteLogControl F) εDL)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n : ℕ,
      Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) ≤
        εDL n B := by
  obtain ⟨B, hB, hwith⟩ :=
    F.exists_withinDiscreteLogControl_witnessFreeAdaptToDLAdversary width hwidth hforger
  exact ⟨B, hB, fun n =>
    (F.succProbability_witnessFreeAdaptGame_le_discreteLogGame description width forger n).trans
      (hdlog n B _ (hwith n))⟩

/-- Asymptotic recovery of `DiscreteLog.witnessFreeAdapt_schnorrAdaptor` from a concrete
`WithinDiscreteLogControl` bound whose error surface is negligible along every polynomially
bounded step profile. -/
theorem witnessFreeAdapt_of_controlWithin {description : ℕ → F.Desc}
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      (WithinDiscreteLogControl F) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) :=
  DiscreteLog.witnessFreeAdapt_schnorrAdaptor F
    (F.discreteLog_of_controlWithin hdlog hneg) hwidth hforger

/-! ### 3. Concrete pre-signature adaptability and unlinkability -/

/-- Real unlinkability game: pre-sign `(x, t • g, msg)` under stateful `m`-bit hash oracle
`reply` starting at `state`, adapt with `encScalar d t`, and run distinguisher `D n` on the
resulting `(signature, state')`. -/
@[expose] noncomputable def adaptorUnlinkRealGame (d : F.Desc) {m : ℕ} {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (state : Store) (msg : List Bool)
    (D : ℕ → List Bool × Store → PMF Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
    (do
      let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
      return F.schnorrAdapt d ps (F.encScalar d t))
    state).bind (D n)

/-- Ideal unlinkability game: generate a fresh standard Schnorr signature with `schnorrROMSign`
under the same stateful `m`-bit hash oracle `reply` starting at `state`, then run `D n`. -/
@[expose] noncomputable def adaptorUnlinkIdealGame (d : F.Desc) {m : ℕ} {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) (state : Store) (msg : List Bool)
    (D : ℕ → List Bool × Store → PMF Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
    (F.schnorrROMSign n d m (F.encScalar d x) msg)
    state).bind (D n)

/-- **Concrete pre-signature unlinkability**: for every `(d, m, x, t, state, msg)`, stateful hash
oracle `reply`, and arbitrary resource predicate `Within`, adapting an honest pre-signature is
within concrete distinguishing advantage `2 / 2 ^ n` of `schnorrROMSign`. -/
theorem adaptorUnlink_indistinguishableWithin {Resource : Type*}
    (d : F.Desc) {m : ℕ} {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString m))
    (x t : ZMod (F.order d)) (state : Store) (msg : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool × Store → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (F.adaptorUnlinkRealGame d reply x t state msg)
      (F.adaptorUnlinkIdealGame d reply x state msg)
      Within (fun n _ => (2 / 2 ^ n : ℝ≥0)) := by
  intro n r D _
  exact Game.closeTo_iff_advantage_le.mp
    ((F.closeTo_schnorrAdapt_schnorrROMSign n d reply x t msg state).bind_left (D n))

/-- Mismatched-witness variant of `adaptorUnlinkRealGame` under `roWordReply m`: pre-signs under
statement `t • g` starting from cache `[]`, then adapts with `encScalar d t'`. -/
@[expose] noncomputable def adaptorMismatchRealGame (d : F.Desc) (m : ℕ)
    (x t t' : ZMod (F.order d)) (msg : List Bool)
    (D : ℕ → List Bool × List (List Bool × BitString m) → PMF Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith (roWordReply m)
    (do
      let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
      return F.schnorrAdapt d ps (F.encScalar d t'))
    []).bind (D n)

/-- Explicit verification distinguisher for `(sig, cache)`: evaluates `F.schnorrROMVerify` against
canonical public key `F.encode d (x • g)` at the returned random-oracle cache. -/
@[expose] noncomputable def adaptorMismatchDistinguisher (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) (msg : List Bool)
    (res : List Bool × List (List Bool × BitString m)) : PMF Bool :=
  (ProbOracleComp.runWith (roWordReply m)
    (F.schnorrROMVerify d m (F.encode d (x • F.generator d)) msg res.1) res.2).map Prod.fst

private theorem adaptorUnlinkIdealGame_mismatchDistinguisher_eq_pure_true
    (n : ℕ) (d : F.Desc) (m : ℕ) (x : ZMod (F.order d)) (msg : List Bool) :
    F.adaptorUnlinkIdealGame d (oracle (BitString m)) x [] msg
      (fun _ => F.adaptorMismatchDistinguisher d m x msg) n = PMF.pure true := by
  refine (PMF.map_id _).symm.trans (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_)
  supp_cases hb [adaptorUnlinkIdealGame] with ⟨⟨sig, cache₁⟩, hsign, hdist⟩
  supp_cases hdist [adaptorMismatchDistinguisher] with ⟨⟨v, c₂⟩, hver, rfl⟩
  rw [F.runWith_schnorrROMSign d (oracle (BitString m)) n x (x • F.generator d) msg []] at hsign
  supp_cases hsign [schnorrWordROMScheme_sign, runWith_norm, pmf_norm] with
    ⟨r, -, ⟨c, cSt⟩, hc, rfl, rfl⟩
  have hlookup :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
  unfold roWordReply at hver
  rw [schnorrROMVerify] at hver
  supp_cases hver [runWith_norm, pmf_norm, Decoder.decode_enc] with ⟨⟨c', cSt'⟩, hc', rfl, _⟩
  change (c', cSt') ∈ ((oracle (BitString m) _).run cSt).support at hc'
  rw [schnorrSignCoins_encScalar, run_oracle_of_lookup_eq_some hlookup] at hc'
  supp_cases hc' with ⟨rfl, rfl⟩
  dsimp only [id_eq]
  rw [List.take_of_length_le (by simp), schnorrSignCoins_encScalar, schnorrSigVerifyBits_encode,
    decide_eq_true_iff]
  simp [encScalar, encNat_apply, ofBits_bits, add_smul, mul_smul]

private theorem adaptorMismatchRealGame_mismatchDistinguisher_le
    (n : ℕ) (d : F.Desc) (m : ℕ) (hm : 2 ^ m ≤ F.order d)
    {x t t' : ZMod (F.order d)} (hx : x ≠ 0) (ht : t' ≠ t) (msg : List Bool) :
    (F.adaptorMismatchRealGame d m x t t' msg
      (fun _ => F.adaptorMismatchDistinguisher d m x msg) n) true ≤ (1 / 2 ^ m : ℝ≥0) := by
  unfold adaptorMismatchRealGame roWordReply
  rw [ProbOracleComp.runWith_bind, F.runWith_schnorrPreSign n d (oracle (BitString m)) x
    (t • F.generator d) msg []]
  simp only [pmf_norm]
  refine Probability.PMF.bind_apply_le_on_support _ fun r _ =>
    Probability.PMF.bind_apply_le_on_support _ fun ⟨c, cSt₁⟩ hc => ?_
  supp_cases hc [oracle, memoize, List.lookup_nil, pmf_norm] with ⟨v, -, rfl, rfl⟩
  have hlook : @List.lookup _ (BitString m) instBEqOfDecidableEq
      (encProd encBits encBits
        (msg, F.encode d ((r : ZMod (F.order d)) • F.generator d + t' • F.generator d)))
      [(encProd encBits encBits
        (msg, F.encode d ((r : ZMod (F.order d)) • F.generator d + t • F.generator d)), v)] =
      none := by
    simp only [List.lookup, BEq.beq, decide_eq_false fun h =>
      ht (F.smul_generator_injective d (add_left_cancel (F.encode_injective d
        (Prod.mk.inj ((encProd encBits encBits).injective h)).2)))]
  simp only [runWith_norm, pmf_norm, adaptorMismatchDistinguisher]
  rw [schnorrAdapt_encScalar]
  simp only [schnorrROMVerify, AdaptorSig.adapt, preSign, Decoder.decode_enc, roWordReply,
    oracle, memoize, hlook, runWith_norm, pmf_norm,
    show ∀ c' : BitString m, (List.ofFn c').take m = List.ofFn c' from
      fun _ => List.take_of_length_le (by simp)]
  exact F.uniform_bitString_verify_le d m x hx hm msg _

/-- **Sharpness of witness-statement consistency**: whenever `t' ≠ t`, `x ≠ 0`, and
`2 ^ m ≤ F.order d`, adapting a pre-signature with mismatched witness `t'` separates from
`schnorrROMSign` with concrete distinguishing advantage at least `1 - 1 / 2 ^ m`. -/
theorem advantage_adaptorMismatch_ge (n : ℕ) (d : F.Desc) (m : ℕ)
    (hm : 2 ^ m ≤ F.order d) {x t t' : ZMod (F.order d)} (hx : x ≠ 0) (ht : t' ≠ t)
    (msg : List Bool) :
    1 - (1 / 2 ^ m : ℝ≥0) ≤
      Game.advantage
        (F.adaptorMismatchRealGame d m x t t' msg
          (fun _ => F.adaptorMismatchDistinguisher d m x msg) n)
        (F.adaptorUnlinkIdealGame d (oracle (BitString m)) x [] msg
          (fun _ => F.adaptorMismatchDistinguisher d m x msg) n) := by
  rw [F.adaptorUnlinkIdealGame_mismatchDistinguisher_eq_pure_true n d m x msg,
    Game.advantage_pure_true, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  ennreal_to_nnreal [Game.succProbability] using
    F.adaptorMismatchRealGame_mismatchDistinguisher_le n d m hm hx ht msg

/-- No resource-indexed bound `ε < 1 - 1 / 2 ^ m` can hold against `adaptorMismatchRealGame` for
any resource class `Within` admitting `adaptorMismatchDistinguisher`. -/
theorem not_adaptorMismatch_indistinguishableWithin {Resource : Type*}
    (n : ℕ) (r : Resource) (d : F.Desc) (m : ℕ) (hm : 2 ^ m ≤ F.order d)
    {x t t' : ZMod (F.order d)} (hx : x ≠ 0) (ht : t' ≠ t) (msg : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool × List (List Bool × BitString m) → PMF Bool) → Prop)
    (hadmit : Within n r (fun _ => F.adaptorMismatchDistinguisher d m x msg))
    {ε : ℕ → Resource → ℝ≥0} (hε : ε n r < 1 - (1 / 2 ^ m : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
        (F.adaptorMismatchRealGame d m x t t' msg)
        (F.adaptorUnlinkIdealGame d (oracle (BitString m)) x [] msg)
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hadmit
    (lt_of_lt_of_le hε (F.advantage_adaptorMismatch_ge n d m hm hx ht msg))

/-- Concrete pre-verification to adaptation failure experiment under `roWordReply m`: runs
adversary `A n` to obtain `(msg, ps)`, runs `schnorrPreVerify` on `(F.encode d u, stmt)`, then
checks whether `schnorrROMVerify` rejects `F.schnorrAdapt d ps (F.encScalar d t)`. -/
@[expose] noncomputable def adaptorPreVerifyAdaptFailureGame (d : F.Desc) (m : ℕ)
    (u : F.Carrier d) (t : ZMod (F.order d))
    (A : ℕ → PMF (List Bool × List Bool)) (n : ℕ) : Game := do
  let (msg, ps) ← A n
  let (preOk, cache₁) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m (F.encode d u) (F.encode d (t • F.generator d)) msg ps) []
  let (sigOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrROMVerify d m (F.encode d u) msg (F.schnorrAdapt d ps (F.encScalar d t))) cache₁
  return (preOk && !sigOk)

/-- **Concrete `0`-failure adaptability**: under `roWordReply m`, every accepted pre-signature
adapts with `encScalar d t` to pass `schnorrROMVerify` with failure probability `0`, for every
resource class `Within` and every adversary `A`. -/
theorem adaptorPreVerifyAdapt_succWithin {Resource : Type*}
    (d : F.Desc) (m : ℕ) (u : F.Carrier d) (t : ZMod (F.order d))
    (Within : ℕ → Resource → (ℕ → PMF (List Bool × List Bool)) → Prop) :
    Game.SuccWithin (F.adaptorPreVerifyAdaptFailureGame d m u t) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun n _ A _ b hb => by
    supp_cases hb [adaptorPreVerifyAdaptFailureGame] with
      ⟨⟨msg, ps⟩, -, ⟨preOk, cache₁⟩, hpre, ⟨sigOk, _⟩, hsig, rfl⟩
    cases preOk with
    | false => rfl
    | true =>
      rw [F.schnorrROMVerify_schnorrAdapt_of_preVerify d m u t msg ps [] cache₁ hpre,
        PMF.mem_support_pure_iff] at hsig
      rcases Prod.mk.inj hsig with ⟨rfl, _⟩
      rfl

end Cslib.Crypto.PrimeOrderGroupFamily
