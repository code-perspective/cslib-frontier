/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.AdaptorSig.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Computational Schnorr adaptor signature tests

Substantive checks for `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme` and
`CslibFrontier.Crypto.Computational.AdaptorSig.Security`:

1. Concrete `d23` (order-11 subgroup of `ℤ₂₃*`) checks for `schnorrAdapt`, `schnorrExtractWit`
   (including non-canonical response words modulo `11`), and negative checks rejecting wrong
   witnesses and tampered commitments.
2. Concrete uniform strict oracle-PPT adversaries instantiating
   `DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor` and
   `DiscreteLog.witnessFreeAdapt_schnorrAdaptor` over `schnorrGroups`.
3. Unconditional nonvacuity on fixed `d23`: a polynomial-time adversary queries
   `AdaptorOp.preSign` on `stmtStar`, exhaustively recovers `tStar < 11`, adapts the pre-signature,
   and wins `witnessFreeAdaptGame` with probability `1`.
4. Concrete `(t, q, ε)` unforgeability, extraction, unlinkability, mismatched-witness refutation,
   and `0`-failure adaptability checks for `CslibFrontier.Crypto.Computational.AdaptorSig.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdaptorSigSecurity

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.AdaptorSig Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 1. Concrete word-level positive & negative checks on `d23` -/

private def sk23 : List Bool := (3 : ℕ).bits
private def pk23 : List Bool := schnorrGroups.schnorrCommitBits (d23, sk23)
private def r23 : List Bool := (4 : ℕ).bits
private def t23 : List Bool := (5 : ℕ).bits
private def R23 : List Bool := schnorrGroups.schnorrCommitBits (d23, r23)
private def T23 : List Bool := schnorrGroups.schnorrCommitBits (d23, t23)
private def c23 : List Bool := [true, false, true]
private def sHat23 : List Bool := schnorrGroups.schnorrRespondBits (d23, sk23, r23, c23)
private def ps23 : List Bool := encProd encBits encBits (R23, sHat23)
private def sig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 t23

-- Positive: pre-verification, adaptation verification, and witness extraction.
example :
    schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true], (R23, sHat23), c23) = true ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23 = t23 := by
  decide

-- Non-canonical response word `s + 11` in `sig23`: extraction still recovers exact witness `t23`.
private def sig23NonCanon : List Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig23
  encProd encBits encBits (tz.1, (ofBits tz.2 + 11).bits)

example :
    (Decoder.bits.pair Decoder.bits).decode sig23NonCanon ≠
        (Decoder.bits.pair Decoder.bits).decode sig23 ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23NonCanon, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23NonCanon = t23 := by
  decide

-- Negative boundaries: wrong witness produces a valid signature for a different statement (`2 • g`,
-- not `T23 = 5 • g`), wrong response fails signature verification, and tampered commitment fails
-- both verification and the extraction precondition (`sigR ≠ R + T23`).
private def badWitSig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 (2 : ℕ).bits
private def badRespSig23 : List Bool :=
  encProd encBits encBits (((Decoder.bits.pair Decoder.bits).decode sig23).1, (9 : ℕ).bits)
private def tamperedSig23 : List Bool :=
  encProd encBits encBits (schnorrGroups.schnorrCommitBits (d23, (1 : ℕ).bits),
    ((Decoder.bits.pair Decoder.bits).decode sig23).2)

example :
    ((Decoder.bits.pair Decoder.bits).decode badWitSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode badRespSig23, c23) = false ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode tamperedSig23, c23) = false ∧
      ((Decoder.bits.pair Decoder.bits).decode tamperedSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) := by
  decide

/-! ### 2. Adaptive uniform strict oracle-PPT adversary instantiations -/

private def sampleKnownWitnessPreSigForger (_ : ℕ) (input : schnorrGroups.Desc × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool) := do
  let d := input.1
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  let wit := [true]
  let stmt := schnorrGroups.schnorrCommitBits (d, wit)
  return (digest, stmt, wit, sig)

private theorem sampleKnownWitnessPreSigForger_ppt :
    IsOraclePPTOn schnorrGroups.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun p => sampleKnownWitnessPreSigForger p.1 p.2) := by
  realize_ppt [sampleKnownWitnessPreSigForger, PrimeOrderGroupFamily.encDiscreteLogInput,
    encAdaptorTriple]

example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.knownWitnessPreSigEufCmaGame n (description n) n
        (sampleKnownWitnessPreSigForger n)) :=
  DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor schnorrGroups hDL hdesc (width := fun n => n)
    (by fun_prop) hwq negligible_one_div_two_pow sampleKnownWitnessPreSigForger_ppt

private def sampleWitnessFreeAdaptForger (_ : ℕ)
    (input : schnorrGroups.Desc × List Bool × List Bool) :
    FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true, false]
  let ps ← List.take 32 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let h ← List.take 3 <$> ProbOracleComp.query (.hash, msg)
  return (msg, ps, h)

private theorem sampleWitnessFreeAdaptForger_ppt :
    IsOraclePPTOn (encProd encUnary (encDescBitsPair schnorrGroups.encDesc))
      encAdaptorTriple
      (fun p => sampleWitnessFreeAdaptForger p.1 p.2) := by
  realize_ppt [sampleWitnessFreeAdaptForger, encAdaptorTriple]

example (description : ℕ → schnorrGroups.Desc)
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n (description n) n
        (sampleWitnessFreeAdaptForger n)) :=
  DiscreteLog.witnessFreeAdapt_schnorrAdaptor schnorrGroups hDL (width := fun n => n) (by fun_prop)
    sampleWitnessFreeAdaptForger_ppt

/-! ### 3. Unconditional nonvacuity on fixed `d23` -/

private def findExp23 (stmt : List Bool) : ℕ → List Bool
  | 0 => (0 : ℕ).bits
  | k + 1 =>
    if schnorrGroups.schnorrCommitBits (d23, (k + 1).bits) == stmt then (k + 1).bits
    else findExp23 stmt k

private theorem findExp23_correct (t : ZMod (schnorrGroups.order d23)) :
    findExp23 (schnorrGroups.encode d23 (t • schnorrGroups.generator d23)) 10 = t.val.bits := by
  fin_cases t <;> decide

private theorem computableInPolyTime_findExp23 :
    ComputableInPolyTime (fun w : List Bool => findExp23 w 10) encBits encBits := by
  dsimp only [findExp23]
  fun_prop

private def d23PreSignBreaker (_ : ℕ) (input : schnorrGroups.Desc × List Bool × List Bool) :
    FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true]
  let ps ← List.take 128 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let wit := findExp23 stmt 10
  return (msg, ps, schnorrGroups.schnorrAdapt d23 ps wit)

private theorem d23PreSignBreaker_ppt :
    IsOraclePPTOn (encProd encUnary (encDescBitsPair schnorrGroups.encDesc))
      encAdaptorTriple
      (fun p => d23PreSignBreaker p.1 p.2) := by
  have _ := computableInPolyTime_findExp23
  realize_ppt [d23PreSignBreaker, encAdaptorTriple]

private theorem enc_d23_sig_length_le (R s : ℕ) (hR : R < 23) (hs : s < 11) :
    (encProd encBits encBits (R.bits, s.bits)).length ≤ 128 := by
  have h1 : R.bits.length ≤ 5 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have h2 : s.bits.length ≤ 4 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have hlen : (encProd encBits encBits (R.bits, s.bits)).length =
      2 * R.bits.length + s.bits.length + 1 := by
    simp [encProd_apply, encBits_apply, delimit]; ring
  omega

private theorem preSignBreaker_wins_d23 (n : ℕ) :
    Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)) = 1 := by
  suffices hsupp :
      ∀ b ∈ (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)).support,
      b = true by
    have hf0 : (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)) false = 0 :=
      not_not.mp ((PMF.mem_support_iff _ false).not.mp fun hf =>
        Bool.false_ne_true (hsupp false hf))
    have hsum := (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)).tsum_coe
    simp only [tsum_fintype, Fintype.sum_bool, hf0, add_zero] at hsum
    rw [Game.succProbability, hsum, ENNReal.toNNReal_one]
  intro b hb
  simp only [witnessFreeAdaptGame, eval_schnorrSigKeyGen, d23PreSignBreaker,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨tStar, -, ⟨_, ⟨α, -, rfl⟩, ⟨⟨msg, ps, sig⟩, cache⟩, hforger, ⟨preOk, cache₁⟩,
    hpre, ⟨sigOk, cache₂⟩, hsig, rfl⟩⟩ := hb
  dsimp only at hpre hsig ⊢
  supp_cases hforger [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, witnessFreeAdaptHandler,
    Decoder.decode_enc] with
    ⟨⟨ps0, c0⟩, ⟨⟨psRaw, cRaw⟩, hpsRaw, hTakeEq⟩, ⟨⟨hMsg, hPs, hSig⟩, hCache⟩⟩
  dsimp only [Prod.map_apply, id_eq] at hTakeEq
  rcases Prod.mk.inj hTakeEq with ⟨hTakePs, hTakeC⟩
  have htake : psRaw.take 128 = psRaw := by
    supp_cases hpsRaw [schnorrPreSign, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] with
      ⟨r, -, ⟨c, c'⟩, -, hPsEq, -⟩
    rw [hPsEq, schnorrGroups.schnorrCommitBits_eq_encode]
    simp only [PrimeOrderGroupFamily.schnorrRespondBits]
    have : NeZero (SchnorrGroup.Desc.modulus d23) := ⟨by decide⟩
    exact List.take_of_length_le
      (enc_d23_sig_length_le _ _ (ZMod.val_lt _) (Nat.mod_lt _ (by decide)))
  rw [htake] at hTakePs
  rw [← hTakePs] at hPs hSig
  rw [← hTakeC] at hCache
  rw [hMsg, hPs, hCache] at hpre
  rw [hMsg, hSig, findExp23_correct] at hsig
  rw [hPs, hSig, findExp23_correct]
  have hpreMem : (preOk, cache₁) ∈ (ProbOracleComp.runWith (roWordReply 4)
      (do
        let ps' ← schnorrGroups.schnorrPreSign n d23 4 (schnorrGroups.encScalar d23 α)
          (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true]
        schnorrGroups.schnorrPreVerify d23 4
          (schnorrGroups.encode d23 (α • schnorrGroups.generator d23))
          (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true] ps')
        []).support := by
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
    exact ⟨(psRaw, cRaw), hpsRaw, hpre⟩
  have hpreTrue : preOk = true := schnorrGroups.preVerify_schnorrPreSign_roOracle n d23 4 α
    (schnorrGroups.encode d23 (tStar • schnorrGroups.generator d23)) [true] [] (preOk, cache₁)
    hpreMem
  rw [hpreTrue] at hpre
  have htEq : tStar.val.bits = schnorrGroups.encScalar d23 tStar := rfl
  rw [htEq] at hsig
  have hsigEq := schnorrGroups.schnorrROMVerify_schnorrAdapt_of_preVerify d23 4
    (α • schnorrGroups.generator d23) tStar [true] psRaw cRaw cache₁ hpre
  rw [hsigEq, PMF.mem_support_pure_iff] at hsig
  rcases Prod.mk.inj hsig with ⟨hSigOk, _⟩
  rw [hpreTrue, hSigOk, htEq, schnorrGroups.decode_schnorrAdapt,
    schnorrGroups.schnorrCommitBits_encScalar]
  simp only [Bool.true_and, decide_true]

/-- Unconditional nonvacuity: `d23PreSignBreaker` wins `witnessFreeAdaptGame` with probability `1`
over fixed `d23`. -/
theorem not_witnessFreeAdapt_const_d23 :
    ¬ Negligible fun n => Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)) := by
  simp only [preSignBreaker_wins_d23]
  exact not_negligible_const one_ne_zero

/-- End-to-end nonvacuity: applying `DiscreteLog.witnessFreeAdapt_schnorrAdaptor` to the uniform
strict oracle-PPT adversary `d23PreSignBreaker` refutes `DiscreteLog` on fixed `d23`. -/
theorem not_discreteLog_const_d23 :
    ¬ schnorrGroups.DiscreteLog (fun _ => PMF.pure d23) := fun hDL =>
  not_witnessFreeAdapt_const_d23 <|
    DiscreteLog.witnessFreeAdapt_schnorrAdaptor schnorrGroups hDL (width := fun _ => 4)
      (.const 4) d23PreSignBreaker_ppt

/-! ### 4. Concrete bounds and sharpness checks -/

example :
    Game.succProbability
        (schnorrGroups.knownWitnessPreSigEufCmaGame 4 d23 3 (fun _ => pure ([], [], [], []))) ≤
      (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) ∧
    (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) < 1 := by
  refine ⟨schnorrGroups.succProbability_knownWitnessPreSigEufCmaGame_zeroQuery_le
    4 d23 3 (by decide) (fun _ => pure ([], [], [], []))
    (fun _ => .pure _ 0), ?_⟩
  have hord : schnorrGroups.order d23 = 11 := by decide
  rw [hord]
  norm_num

example :
    IsOraclePPTOn schnorrGroups.encDiscreteLogInput (encProd encBits encAdaptorTriple)
      (fun input => schnorrGroups.knownWitnessBruteForger 11 3 input.1 input.2) :=
  schnorrGroups.isOraclePPTOn_knownWitnessBruteForger 11 3

example (n : ℕ) (input : schnorrGroups.Desc × List Bool) :
    (schnorrGroups.knownWitnessBruteForger 11 3 n input).IsQueryBounded 1 :=
  schnorrGroups.isQueryBounded_knownWitnessBruteForger 11 3 n input

example (n : ℕ) :
    Game.succProbability
      (schnorrGroups.knownWitnessPreSigEufCmaGame n d23 3
        (schnorrGroups.knownWitnessBruteForger 11 3 n)) = 1 :=
  schnorrGroups.succProbability_knownWitnessPreSigEufCmaGame_brute_eq_one 11 n d23 3 (by decide)

example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    (hwq : ∀ n, 2 ^ 3 ≤ schnorrGroups.order (description n))
    (pkLen : ℕ → ℕ)
    (hpk : ∀ n (u : schnorrGroups.Carrier (description n)),
      (schnorrGroups.encode (description n) u).length ≤ pkLen n) :
    ∃ (t : ℕ → ℕ → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D : ℕ),
      ComputesOracleInTime (encProd encBits encBits) t
        (schnorrGroups.knownWitnessPreSigToSigForger description
          (schnorrGroups.knownWitnessBruteForger 11 3)) ∧
      ComputesInControlTimeOn schnorrGroups.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          C * (n' + (schnorrGroups.encDesc d').length + pk'.length +
            clock + queryBound + pkLen' + 1) ^ D)
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock queryBound
            pkLen' n' (d', pk')) ∧
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        Game.succProbability
            (schnorrGroups.knownWitnessPreSigEufCmaGame n (description n) 3
              (schnorrGroups.knownWitnessBruteForger 11 3 n)) ≤
          schnorrConcreteError 1 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure (description n))
              (schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 1
                (pkLen n)) n)) := by
  obtain ⟨t, k, Control, hfin, machine, tapes, states, C, D, hcomp, htime, -, hred⟩ :=
    schnorrGroups.exists_knownWitnessPreSig_concreteForkingReduction
      (width := fun _ => 3) (q := fun _ => 1) (pkLen := pkLen)
      hdesc (.const 3) hwq hpk
      (schnorrGroups.isOraclePPTOn_knownWitnessBruteForger 11 3)
      (fun n _ _ => schnorrGroups.isQueryBounded_knownWitnessBruteForger 11 3 n _)
  exact ⟨t, k, Control, hfin, machine, tapes, states, C, D, hcomp, htime, hred⟩

example :
    Game.succProbability
        (schnorrGroups.witnessFreeAdaptGame 4 d23 3 (fun _ => pure ([], [], []))) ≤
      (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) ∧
    (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) < 1 := by
  refine ⟨schnorrGroups.succProbability_witnessFreeAdaptGame_zeroQuery_le
    4 d23 3 (by decide) (fun _ => pure ([], [], [])) (fun _ _ => .pure _ 0), ?_⟩
  have hord : schnorrGroups.order d23 = 11 := by decide
  rw [hord]
  norm_num

example (description : ℕ → schnorrGroups.Desc) (εDL : ℕ → ControlProfile → ℝ≥0)
    (hdlog : Game.SuccWithin (schnorrGroups.discreteLogGame fun n => PMF.pure (description n))
      (WithinDiscreteLogControl schnorrGroups) εDL) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n : ℕ,
      Game.succProbability (schnorrGroups.witnessFreeAdaptGame n (description n) n
        (sampleWitnessFreeAdaptForger n)) ≤ εDL n B :=
  schnorrGroups.succProbability_witnessFreeAdaptGame_le_of_controlWithin
    hdlog (width := fun n => n) (by fun_prop) sampleWitnessFreeAdaptForger_ppt

example :
    Game.IndistinguishableWithin
      (schnorrGroups.adaptorUnlinkRealGame d23 (ROMSignature.oracle (BitString 3)) 3 5 [] [true])
      (schnorrGroups.adaptorUnlinkIdealGame d23 (ROMSignature.oracle (BitString 3)) 3 [] [true])
      (fun _ (_ : Unit) _ => True) (fun n _ => (2 / 2 ^ n : ℝ≥0)) ∧
    (2 / 2 ^ 3 : ℝ≥0) < 1 :=
  ⟨schnorrGroups.adaptorUnlink_indistinguishableWithin d23 (ROMSignature.oracle (BitString 3))
    3 5 [] [true] _, by norm_num⟩

example :
    ¬ Game.IndistinguishableWithin
      (schnorrGroups.adaptorMismatchRealGame d23 3 3 5 6 [true])
      (schnorrGroups.adaptorUnlinkIdealGame d23 (ROMSignature.oracle (BitString 3)) 3 [] [true])
      (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have : Fact (schnorrGroups.order d23).Prime := ⟨schnorrGroups.prime_order d23⟩
  have hord : schnorrGroups.order d23 = 11 := by decide
  have hm : 2 ^ 3 ≤ schnorrGroups.order d23 := by rw [hord]; decide
  have hx : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    have hnd : ¬ schnorrGroups.order d23 ∣ 3 := by rw [hord]; decide
    intro h
    exact hnd ((ZMod.natCast_eq_zero_iff 3 (schnorrGroups.order d23)).mp h)
  have ht : (6 : ZMod (schnorrGroups.order d23)) ≠ 5 := fun h => by
    have hsub := sub_eq_zero.mpr h
    norm_num at hsub
  exact schnorrGroups.not_adaptorMismatch_indistinguishableWithin 0 () d23 3 hm hx ht [true] _
    trivial (by rw [lt_tsub_iff_right, ← NNReal.coe_lt_coe]; push_cast; norm_num)

example :
    Game.SuccWithin
      (schnorrGroups.adaptorPreVerifyAdaptFailureGame d23 3 (3 • schnorrGroups.generator d23) 5)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  schnorrGroups.adaptorPreVerifyAdapt_succWithin d23 3 (3 • schnorrGroups.generator d23) 5 _

end CslibFrontierTests.Crypto.AdaptorSigSecurity
