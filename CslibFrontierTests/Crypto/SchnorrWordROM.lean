/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Canonical word Schnorr ROM regressions

The order-11 group modulo 23 checks actual word verification, including scalar aliases and
malformed commitment rejection. Four queries (two distinct junk words, a canonical point and a
repeated junk word) retain three separate cache keys without default-key collapse.
-/

noncomputable section

namespace CslibFrontierTests.Crypto.SchnorrWordROM

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature
open Turing.MultiTapeTM
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

local instance : AddCommGroup (schnorrGroups.Carrier d23) := schnorrGroups.addCommGroup d23
local instance : Module (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23
local instance : DecidableEq (schnorrGroups.Carrier d23) :=
  schnorrGroups.instDecidableEqCarrier d23
local instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private theorem challenge_bound : 2 ^ 3 ≤ schnorrGroups.order d23 := by decide

private def c5 : BitString 3 := ![true, false, true]
private def c6 : BitString 3 := ![false, true, true]

-- Scalars are interpreted modulo 11: response 20 is accepted wherever canonical response 9 is.
private theorem accepts5 : (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c5 (Nat.bits 20) := by decide

-- The same literal commitment with a different challenge supports extraction, even with aliases.
private theorem accepts6 : (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c6 (Nat.bits 12) := by decide

example : schnorrGroups.schnorrWordExtract d23
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c5 (Nat.bits 20)
      c6 (Nat.bits 12) = (3 : ZMod (schnorrGroups.order d23)) := by
  apply schnorrGroups.smul_generator_injective d23
  exact schnorrGroups.schnorrWordSigma_specialSoundness d23 challenge_bound
    _ _ _ _ _ _ (by decide : c5 ≠ c6) accepts5 accepts6

-- A commitment alias is rejected by the very same native verifier used by this instance.
example : ¬ (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 32) c5 (Nat.bits 20) := by decide

example : (schnorrGroups.schnorrWordROMScheme d23 3).Correct :=
  schnorrGroups.schnorrWordROMScheme_correct d23 3

example : (schnorrGroups.schnorrWordSigma d23 3).SpecialHVZK
    (fun x u => x • schnorrGroups.generator d23 = u)
    (schnorrGroups.schnorrWordSimulate d23) :=
  schnorrGroups.schnorrWordSigma_specialHVZK d23 3

-- With no challenge bits, distinct challenges cannot occur; completeness still holds.
example : (schnorrGroups.schnorrWordROMScheme d23 0).Correct :=
  schnorrGroups.schnorrWordROMScheme_correct d23 0

-- These two raw words are both outside the hash-point encoding image.
example (msg t : List Bool) : encProd encBits encBits (msg, t) ≠ [] := by
  have h := length_encProd (enc₁ := encBits) (enc₂ := encBits) (msg, t)
  intro he
  rw [he] at h
  simp only [List.length_nil] at h
  omega

example (msg t : List Bool) : encProd encBits encBits (msg, t) ≠ [true] := by
  cases msg with
  | nil => simp [encProd_apply, encBits_apply, delimit]
  | cons b msg =>
    have h := length_encProd (enc₁ := encBits) (enc₂ := encBits) (b :: msg, t)
    intro he
    rw [he] at h
    simp only [encBits_apply, List.length_cons, List.length_nil] at h
    omega

private def queries :
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString 3))
      (BitString 3 × BitString 3 × BitString 3 × BitString 3) := do
  let first ← OracleComp.query (.inr [])
  let canonical ← OracleComp.query (.inr (encProd encBits encBits ([], Nat.bits 9)))
  let other ← OracleComp.query (.inr [true])
  let repeated ← OracleComp.query (.inr [])
  return (first, canonical, other, repeated)

-- Four calls retain three separate cache keys, with no default-key collapse for junk words.
example :
    OracleComp.runWithAnswers c5
      ((OracleComp.interpret
        (ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)))
        queries).run ⟨[], [], 0, []⟩) [c5, c6, c6] =
      (((c5, c6, c6, c5),
        ⟨[([true], c6, some 2), (encProd encBits encBits ([], Nat.bits 9), c6, some 1),
          ([], c5, some 0)], [], 3, []⟩),
        [[], encProd encBits encBits ([], Nat.bits 9), [true]]) := by rfl

/-! ### Setup-aware EUF-CMA boundary witnesses (negative and positive) -/

section SetupBoundary

open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- A `d`-reading uniform oracle-PPT forger on the insecure additive group family `primeFields`:
given `(n, d, pk)` where `pk = α.val.bits = primeFields.encScalar d α`, it computes the commitment
`t = schnorrCommitBits (d, [true])`, queries the shared random oracle at `([], t)`, and outputs the
valid Schnorr signature computed by `schnorrSignCoins (d, pk, [], [true], c)` with no signing
queries. -/
private def primeFieldsForger (width : ℕ → ℕ) (n : ℕ)
    (input : primeFields.Desc × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let (d, pk) := input
  let t := primeFields.schnorrCommitBits (d, [true])
  let c ← List.take (width n) <$> ProbOracleComp.query (true, encProd encBits encBits ([], t))
  return ([], encProd encBits encBits (primeFields.schnorrSignCoins (d, pk, [], [true], c)))

private theorem primeFieldsForger_isOraclePPT {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPTOn primeFields.encDiscreteLogInput (encProd encBits encBits)
      (fun input => primeFieldsForger width input.1 input.2) := by
  unfold primeFieldsForger
  realize_ppt

/-- On `primeFields`, the `d`-reading forger wins `schnorrSetupWordEufCmaGame` with probability `1`
for every group-parameter setup (computable, uncomputable, or randomized) and every challenge
width. -/
private theorem succProbability_primeFieldsForger_eq_one (setup : ℕ → PMF primeFields.Desc)
    (width : ℕ → ℕ) (n : ℕ) :
    Game.succProbability
      (primeFields.schnorrSetupWordEufCmaGame setup width (primeFieldsForger width) n) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  unfold PrimeOrderGroupFamily.schnorrSetupWordEufCmaGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  rw [wordEufCmaGame_eq_handler_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  change keys ∈ (ProbComp.eval (primeFields.schnorrSigKeyGen n d)).support at hkeys
  rw [primeFields.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, rfl⟩ := hkeys
  set pk := primeFields.encode d (α • primeFields.generator d) with hpk_def
  have hpk : pk = primeFields.encScalar d α := by
    have : NeZero d.val := ⟨d.property.ne_zero⟩
    change (α • (1 : ZMod d.val)).val.bits = α.val.bits
    simp only [smul_eq_mul, mul_one]
  have hone : ([true] : List Bool) = primeFields.encScalar d (1 : ZMod (primeFields.order d)) := by
    have : Fact d.val.Prime := ⟨d.property⟩
    have h1 : (1 : ZMod d.val).val = 1 := ZMod.val_one d.val
    change [true] = (1 : ZMod d.val).val.bits
    rw [h1]
    rfl
  dsimp only
  rw [run_interpret_routeWordProgram]
  simp only [primeFieldsForger, wordQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.interpret_map,
    OracleComp.interpret_query]
  simp only [Functor.map, StateT.map, StateT.run, ROMSignature.handler, ROMSignature.oracle,
    memoize, List.lookup, encBitString, Function.Embedding.coeFn_mk, Prod.map, id_eq, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
  have htake : (List.ofFn c).take (width n) = List.ofFn c :=
    List.take_of_length_le (by simp)
  have hsig1 :
      (primeFields.schnorrSignCoins (d, pk, [], [true], List.ofFn c)).1 =
        primeFields.schnorrCommitBits (d, [true]) := rfl
  simp only [htake, PrimeOrderGroupFamily.schnorrNativeROMScheme,
    PrimeOrderGroupFamily.schnorrEncodedROMScheme, Decoder.decode_enc, hsig1,
    OracleComp.interpret_map, OracleComp.interpret_query, ROMSignature.oracle,
    List.contains_nil, Bool.not_false, Bool.and_true]
  simp only [Functor.map, StateT.map, memoize, List.lookup, beq_self_eq_true, pmf_norm]
  congr 1
  have h := primeFields.schnorrSigVerifyBits_schnorrSignCoins d α 1 [] (List.ofFn c)
  rwa [← hpk_def, ← hpk, ← hone] at h

/-- Negative / falsification witness: `primeFields` fails `SchnorrSetupEUFCMA` for every setup
distribution and every polynomial-time challenge width. -/
private theorem not_schnorrSetupEUFCMA_primeFields (setup : ℕ → PMF primeFields.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ primeFields.SchnorrSetupEUFCMA setup width := fun h =>
  not_negligible_const one_ne_zero
    (negligible_of_le (h (primeFieldsForger width) (primeFieldsForger_isOraclePPT hwidth))
      fun n => (succProbability_primeFieldsForger_eq_one setup width n).ge)

private def p11 : primeFields.Desc := ⟨11, by decide⟩

-- Negative boundary on a computable prime schedule: falsifies both `SchnorrSetupEUFCMA` and
-- `ROMSignature.EUFCMA` (the two coincide on computable schedules).
example : ¬ primeFields.SchnorrSetupEUFCMA (fun _ => PMF.pure p11) (fun n => n) ∧
    ¬ ROMSignature.EUFCMA (fun n => encBitString n)
      (fun n => primeFields.schnorrNativeROMScheme n p11 n) := by
  have hnot := not_schnorrSetupEUFCMA_primeFields (fun _ => PMF.pure p11) (width := fun n => n)
    (by fun_prop)
  have hcomp : ComputableInPolyTime (fun _ : ℕ => p11) encUnary primeFields.encDesc :=
    ComputableInPolyTime.const p11
  exact ⟨hnot, fun h => hnot ((primeFields.schnorrSetupEUFCMA_pure_iff_eufCma hcomp _).mpr h)⟩

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  let h := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)
  ⟨h.choose, h.choose_spec.1⟩

-- Negative boundary on a non-polytime-computable growing prime schedule (`2 ^ n < p ≤ 2^(n+1)`):
-- `d`-aware `SchnorrSetupEUFCMA` is still falsified with probability 1 even though `bertrandPrime`
-- is noncomputable.
example : (∀ n, 2 ^ n ≤ primeFields.order (bertrandPrime n)) ∧
    ¬ primeFields.SchnorrSetupEUFCMA (fun n => PMF.pure (bertrandPrime n)) (fun n => n) :=
  ⟨fun n =>
      (Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)).choose_spec.2.1.le,
    not_schnorrSetupEUFCMA_primeFields (fun n => PMF.pure (bertrandPrime n)) (by fun_prop)⟩

/-- A nontrivial `d`-reading adaptive oracle-PPT forger used for positive instantiations: it reads
`d` to form the generator commitment word, signs the empty message, hashes the commitment, and
outputs the resulting digest paired with the signature. -/
private def descReadingForger (F : PrimeOrderGroupFamily) (_ : ℕ)
    (input : F.Desc × List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let (d, _) := input
  let gWord := F.encode d (F.generator d)
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, gWord)
  return (digest, sig)

private theorem descReadingForger_isOraclePPT (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => descReadingForger F input.1 input.2) := by
  unfold descReadingForger
  realize_ppt

-- Positive concrete computable-schedule witness: on the constant computable schedule
-- `fun _ => d23`, `SchnorrSetupEUFCMA` and `ROMSignature.EUFCMA` are unconditionally equivalent.
example : schnorrGroups.SchnorrSetupEUFCMA (fun _ => PMF.pure d23) (fun n => n) ↔
    ROMSignature.EUFCMA (fun n => encBitString n)
      (fun n => schnorrGroups.schnorrNativeROMScheme n d23 n) :=
  schnorrGroups.schnorrSetupEUFCMA_pure_iff_eufCma (ComputableInPolyTime.const d23) (fun n => n)

-- Positive computable-schedule instantiation: any `ComputableInPolyTime` Schnorr group schedule
-- with `2 ^ n ≤ q` and `DiscreteLog` satisfies both `SchnorrSetupEUFCMA` and `ROMSignature.EUFCMA`,
-- and bounds the `d`-reading adaptive forger above.
example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    schnorrGroups.SchnorrSetupEUFCMA (fun n => PMF.pure (description n)) (fun n => n) ∧
    ROMSignature.EUFCMA (fun n => encBitString n)
      (fun n => schnorrGroups.schnorrNativeROMScheme n (description n) n) ∧
    Negligible fun n => Game.succProbability
      (schnorrGroups.schnorrSetupWordEufCmaGame (fun n => PMF.pure (description n)) (fun n => n)
        (descReadingForger schnorrGroups) n) := by
  have hlen : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length :=
    ((ComputableInPolyTime.encoding_length schnorrGroups.encDesc).comp hdesc).polynomiallyBounded
  have hsetup :
      schnorrGroups.SchnorrSetupEUFCMA (fun n => PMF.pure (description n)) (fun n => n) :=
    hDL.schnorrSetupEufCma
      ⟨fun n => (schnorrGroups.encDesc (description n)).length, hlen,
        fun n d hd => by
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
          rw [hd]⟩
      (by fun_prop)
      (fun n d hd => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
        rw [hd]
        exact hwq n)
      negligible_one_div_two_pow
  exact ⟨hsetup,
    (schnorrGroups.schnorrSetupEUFCMA_pure_iff_eufCma hdesc (fun n => n)).mp hsetup,
    hsetup (descReadingForger schnorrGroups) (descReadingForger_isOraclePPT schnorrGroups)⟩

-- Positive randomized-setup instantiation: `DiscreteLog.schnorrSetupEufCma` covers arbitrary
-- randomized setups `setup : ℕ → PMF schnorrGroups.Desc` with polynomially bounded descriptions.
example (setup : ℕ → PMF schnorrGroups.Desc)
    (hsetup : ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n, ∀ d ∈ (setup n).support, (schnorrGroups.encDesc d).length ≤ B n)
    (hwq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ schnorrGroups.order d)
    (hDL : schnorrGroups.DiscreteLog setup) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.schnorrSetupWordEufCmaGame setup (fun n => n)
        (descReadingForger schnorrGroups) n) :=
  (hDL.schnorrSetupEufCma hsetup (by fun_prop) hwq negligible_one_div_two_pow)
    (descReadingForger schnorrGroups) (descReadingForger_isOraclePPT schnorrGroups)

end SetupBoundary

end CslibFrontierTests.Crypto.SchnorrWordROM
