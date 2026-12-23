/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.SchnorrNIZK.Security
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Schnorr ROM and security tests
-/

set_option linter.privateModule false

/-!
## Schnorr security clients

An ordinary `module` client of Schnorr EUF-CMA security under discrete log.

Check the extraction step of the two-pass forking adversary in the order-11 subgroup modulo `23`:
it extracts only when the first pass names a query, the second pass names the same query, and the
two answers there differ; and then it outputs `(c - c')⁻¹ (z - z')` modulo the group order.

Then check that `ROMSignature.wordEufCmaGame` and `schnorrNativeROMScheme` only name the existing
shared-oracle game of the native scheme, and apply `DiscreteLog.eufCma_schnorrNativeROMScheme` with
challenge width `n`, and through it to an actual adaptive native forger. The width's runtime, the
negligibility of `2⁻ⁿ` and the forger's `IsOraclePPT` certificate are discharged here.

* Over Schnorr groups, the group family, its polynomial description length and its bound
  `2 ^ n ≤ q` remain hypotheses, as does the discrete-logarithm assumption: the library constructs
  no family of Schnorr groups of order at least `2 ^ n` with polynomial-size parameters.
* Over the additive groups `ZMod p` of primes `2 ^ n < p ≤ 2 ^ (n + 1)` given by Bertrand's
  postulate, every parameter condition is discharged unconditionally, so the discrete-logarithm
  assumption is the only premise left. No algorithm chooses the primes. Discrete logarithms are
  easy in these groups, since `α • 1` is encoded by the residue of `α`, so the assumption fails
  for them. The example shows only that the parameter conditions hold together without any
  conjecture on primes.
-/
namespace CslibFrontierTests.Crypto.SchnorrSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def answers : List (List Bool) := [[true], [false]]

private def answers' : List (List Bool) := [[false], [false]]

-- Distinct answers at query `0`, challenges `1` and `0`, responses `3` and `1`:
-- the witness is `(1 - 0)⁻¹ (3 - 1) = 2` modulo `11`.
example : schnorrGroups.schnorrForkOutput d23 answers answers' (1, [true], [true, true])
    (1, [false], [true]) = [false, true] := by
  decide

-- No named query: nothing is extracted.
example : schnorrGroups.schnorrForkOutput d23 answers answers' (0, [true], [true, true])
    (1, [false], [true]) = [] := by
  decide

-- The second pass names another query: nothing is extracted.
example : schnorrGroups.schnorrForkOutput d23 answers answers' (1, [true], [true, true])
    (2, [false], [true]) = [] := by
  decide

-- Equal answers at the named query: nothing is extracted.
example : schnorrGroups.schnorrForkOutput d23 answers answers' (2, [true], [true, true])
    (2, [false], [true]) = [] := by
  decide

/-- An adaptive native forger. It makes two signing requests on the empty message, hashes the
first bit of the first signature, and outputs the first three digest bits as its message with
that bit as its signature. -/
private def nativeForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let _ ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem nativeForger_ppt : IsOraclePPT (encProd encBits encBits) nativeForger := by
  unfold IsOraclePPT nativeForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- The names only abbreviate the existing game: the forger's game against the native scheme is,
-- by definition, the shared-oracle game of the encoded scheme with the actual key generator and
-- nonce sampler, the forger routed into it, and final-message freshness.
example (d : schnorrGroups.Desc) (n m : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame (encBitString m) (schnorrGroups.schnorrNativeROMScheme n d m) forger =
      worldGame (schnorrGroups.schnorrEncodedROMScheme d m
          (ProbComp.eval (schnorrGroups.schnorrSigKeyGen n d))
          ((ProbComp.eval (schnorrGroups.sampleExp n d)).map Nat.cast))
        (fun pk => routeWordProgram (⟨List.ofFn, List.ofFn_injective⟩ : BitString m ↪ List Bool)
          (forger pk))
        (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg) :=
  rfl

/-- Over any family of Schnorr groups with polynomial-length parameters and order at least `2 ^ n`
on which discrete logarithms are hard, the native scheme with `n`-bit challenges is EUF-CMA secure
in the random-oracle model. -/
private theorem eufCma_schnorrGroups (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    ROMSignature.EUFCMA (fun n => encBitString n)
      (fun n => schnorrGroups.schnorrNativeROMScheme n (description n) n) :=
  hDL.eufCma_schnorrNativeROMScheme hdescription (width := fun n => n) (by fun_prop) hwq
    negligible_one_div_two_pow

-- In particular, the adaptive forger above wins with negligible probability.
example (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability (wordEufCmaGame (encBitString n)
      (schnorrGroups.schnorrNativeROMScheme n (description n) n) (nativeForger n)) :=
  (eufCma_schnorrGroups description hdescription hwq hDL).negligible nativeForger nativeForger_ppt

/-! ### Unconditional parameters: additive groups of Bertrand primes -/

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

/-- A prime `2 ^ n < p ≤ 2 ^ (n + 1)` by Bertrand's postulate, chosen without any algorithm. -/
private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrime (n : ℕ) :
    2 ^ n ≤ primeFields.order (bertrandPrime n) :=
  (exists_bertrandPrime n).choose_spec.2.1.le

/-- The prime has at most `n + 2` binary digits. -/
private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

/-- The additive family meets the size and order conditions but exposes every exponent. -/
example :
    (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, 2 ^ n ≤ primeFields.order (bertrandPrime n)) ∧
    ¬ primeFields.DiscreteLog (fun n => PMF.pure (bertrandPrime n)) :=
  ⟨polynomiallyBounded_bertrandPrime, two_pow_le_order_bertrandPrime,
    PrimeFieldGroups.not_discreteLog _⟩

/-- Reduction over an abstract family, independent of the insecure additive fixture. -/
example (G : PrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ n ≤ G.order (desc n))
    (hDL : G.DiscreteLog fun n => PMF.pure (desc n)) :
    ROMSignature.EUFCMA (fun n => encBitString n)
      (fun n => G.schnorrNativeROMScheme n (desc n) n) :=
  hDL.eufCma_schnorrNativeROMScheme hsize (width := fun n => n)
    (by fun_prop) horder negligible_one_div_two_pow

/-! ### Setup-aware EUF-CMA boundary witnesses (negative and positive) -/

section SetupBoundary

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

-- Negative boundary on the `noncomputable` Bertrand prime schedule (`2 ^ n < p ≤ 2 ^ (n + 1)`),
-- chosen via `Classical.choose` without an algorithm: both `hsetup` and `hwq` hold, while
-- `d`-aware `SchnorrSetupEUFCMA` is still falsified with probability 1.
example : (PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, 2 ^ n ≤ primeFields.order (bertrandPrime n)) ∧
    ¬ primeFields.SchnorrSetupEUFCMA (fun n => PMF.pure (bertrandPrime n)) (fun n => n) :=
  ⟨polynomiallyBounded_bertrandPrime, two_pow_le_order_bertrandPrime,
    not_schnorrSetupEUFCMA_primeFields (fun n => PMF.pure (bertrandPrime n)) (by fun_prop)⟩

/-- A nontrivial `d`-reading oracle-PPT forger used for positive instantiations: it reads `d` to
form the generator commitment word, makes a signing query on the empty message and a hash query on
that generator word, and outputs the resulting digest paired with the signature. -/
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
-- and bounds the `d`-reading forger above.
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

/-! ### Schnorr Fiat–Shamir NIZK adaptive extraction clients -/

-- An adaptive prover that asks the witness-free simulator oracle directly for a simulated proof on
-- the challenge public key `pk` (supplying no witness), hashes `pk`, and outputs both slices.
private def witnessFreeSimProver (_ : ℕ) (pk : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sim ← List.take 1 <$> ProbOracleComp.query (false, pk)
  let digest ← List.take 3 <$> ProbOracleComp.query (true, pk)
  return (pk, sim ++ digest)

private theorem witnessFreeSimProver_ppt :
    IsOraclePPT (encProd encBits encBits) witnessFreeSimProver := by
  unfold IsOraclePPT witnessFreeSimProver
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- Regression: for every `DecodablePrimeOrderGroupFamily`, querying `schnorrNIZKSimHandler` on the
-- bare generator word `gW` (with no witness supplied) always returns a `true`-tagged simulated
-- proof `(t, z)` verifying against the newly programmed cache entry at `(g, some t)` and logs
-- `(g, some t)` in `proved`, whereas `schnorrNIZKRealHandler` rejects `(0, gW)` with `[]` and
-- unchanged state.
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (respLaw : PMF (ZMod (F.order d)))
    (cache : List ((F.Carrier d × Option (F.Carrier d)) × BitString m))
    (proved : List (F.Carrier d × Option (F.Carrier d))) :
    let g := F.generator d
    let gW := F.encode d g
    (∀ reply cache' proved',
      (reply, (cache', proved')) ∈
        (F.schnorrNIZKSimHandler d m respLaw (false, gW) (cache, proved)).support →
      ∃ c z,
        let t := z • g - (ofBits (List.ofFn c) : ZMod (F.order d)) • g
        reply = true :: encProd encBits encBits (F.encode d t, F.encScalar d z) ∧
          cache' = ((g, some t), c) :: cache ∧
          proved' = (g, some t) :: proved ∧
          F.encodeSchnorrVerify d gW (F.encode d t) (List.ofFn c) (F.encScalar d z) = true) ∧
      F.schnorrNIZKRealHandler d m respLaw (false, encProd encBits encBits ([], gW))
          (cache, proved) =
        PMF.pure ([], (cache, proved)) := by
  intro g gW
  refine ⟨?_, ?_⟩
  · intro reply cache' proved' hmem
    simp only [DecodablePrimeOrderGroupFamily.schnorrNIZKSimHandler, gW, F.decode_encode,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨c, -, z, -, heq⟩ := hmem
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using heq
    refine ⟨c, z, rfl, rfl, rfl, ?_⟩
    rw [F.encodeSchnorrVerify_eq_true_iff]
    have hof : (ofBits (F.encScalar d z) : ZMod (F.order d)) = z := by
      have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
      simp [PrimeOrderGroupFamily.encScalar, ofBits, Nat.foldr_bit_bits]
    simp [g, hof]
  · have hne : ((ofBits ([] : List Bool) : ZMod (F.order d)) • F.generator d) ≠ F.generator d := by
      simpa [ofBits] using (F.generator_ne_zero d).symm
    simp only [DecodablePrimeOrderGroupFamily.schnorrNIZKRealHandler, gW, g, Decoder.decode_enc,
      F.decode_encode, hne, decide_false, Bool.false_eq_true, ↓reduceIte]

-- Over decodable Schnorr groups, both witness-gated real-prove extraction and witness-free
-- adaptive simulation-extractability asymptotic steps apply in `module` mode.
example (description : ℕ → schnorrDecodableGroups.Desc)
    (hdescription :
      PolynomiallyBounded fun n => (schnorrDecodableGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrDecodableGroups.order (description n))
    (hDL : schnorrDecodableGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible (fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGameOn n (description n) n
          (nativeForger n))) ∧
      Negligible (fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKRealExtGame n (description n) n
          (nativeForger n))) ∧
      Negligible (fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKSimExtGameOn n (description n) n
          (witnessFreeSimProver n))) ∧
      Negligible (fun n => Game.succProbability
        (schnorrDecodableGroups.schnorrNativeNIZKSimExtGame n (description n) n
          (witnessFreeSimProver n))) :=
  ⟨DecodablePrimeOrderGroupFamily.DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn hDL
      hdescription (width := fun n => n) (by fun_prop) hwq negligible_one_div_two_pow
      nativeForger_ppt,
    DecodablePrimeOrderGroupFamily.DiscreteLog.negligible_schnorrNativeNIZKRealExtGame hDL
      hdescription (width := fun n => n) (by fun_prop) hwq negligible_one_div_two_pow
      nativeForger_ppt,
    DecodablePrimeOrderGroupFamily.DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn hDL
      hdescription (width := fun n => n) (by fun_prop) hwq negligible_one_div_two_pow
      witnessFreeSimProver_ppt,
    DecodablePrimeOrderGroupFamily.DiscreteLog.negligible_schnorrNativeNIZKSimExtGame hDL
      hdescription (width := fun n => n) (by fun_prop) hwq negligible_one_div_two_pow
      witnessFreeSimProver_ppt⟩

end CslibFrontierTests.Crypto.SchnorrSecurity

/-!
## Native sampled Schnorr ROM regressions

Check bounded reply prefixes, scalar and commitment aliases, total signature decoding, actual
stateful execution, and the separate nonce/key-generation sampling laws.
-/

noncomputable section

namespace CslibFrontierTests.Crypto.SchnorrNativeROM

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature
open Turing.MultiTapeTM
open scoped NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def fixedReply (answer : List Bool) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun query log => PMF.pure (answer, query.2 :: log)

private theorem runVerify_fixed (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (pk msg sig answer : List Bool) (log : List (List Bool)) :
    ProbOracleComp.runWith (fixedReply answer) (F.schnorrROMVerify d m pk msg sig) log =
      PMF.pure (F.schnorrSigVerifyBits
        (d, pk, msg, (Decoder.bits.pair Decoder.bits).decode sig, answer.take m),
        encProd encBits encBits (msg, ((Decoder.bits.pair Decoder.bits).decode sig).1) :: log) := by
  simp [PrimeOrderGroupFamily.schnorrROMVerify, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, fixedReply, PMF.pure_map]

-- The native verifier reads only three bits; an overlong reply cannot change the challenge.
example : ProbOracleComp.runWith (fixedReply [true, false, true, true, true])
    (schnorrGroups.schnorrROMVerify d23 3 (Nat.bits 8) [true]
      (encProd encBits encBits (Nat.bits 9, Nat.bits 20))) [[]] =
      PMF.pure (true, [encProd encBits encBits ([true], Nat.bits 9), []]) := by
  rw [runVerify_fixed]
  congr 1

-- An empty reply is handled totally, as scalar zero; it is not an m-bit ideal-oracle claim.
example : ProbOracleComp.runWith (fixedReply [])
    (schnorrGroups.schnorrROMVerify d23 3 (Nat.bits 8) [true]
      (encProd encBits encBits (Nat.bits 9, Nat.bits 5))) [] =
      PMF.pure (true, [encProd encBits encBits ([true], Nat.bits 9)]) := by
  rw [runVerify_fixed]
  congr 1

-- Commitment aliases still fail through the actual oracle program.
example : ProbOracleComp.runWith (fixedReply [true, false, true])
    (schnorrGroups.schnorrROMVerify d23 3 (Nat.bits 8) [true]
      (encProd encBits encBits (Nat.bits 32, Nat.bits 20))) [] =
      PMF.pure (false, [encProd encBits encBits ([true], Nat.bits 32)]) := by
  rw [runVerify_fixed]
  congr 1

-- The existing total decoder determines the behavior of a malformed outer signature word.
example : (Decoder.bits.pair Decoder.bits).decode [true] = ([], []) := by decide

example : ProbOracleComp.runWith (fixedReply [true, false, true])
    (schnorrGroups.schnorrROMVerify d23 3 (Nat.bits 8) [true] [true]) [] =
      PMF.pure (false, [encProd encBits encBits ([true], [])]) := by
  rw [runVerify_fixed]
  congr 1

-- Private nonce randomness leaves external state alone; exactly one hash request is made.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (sk msg answer : List Bool)
    (count : ℕ) :
    (ProbOracleComp.runWith (fun _ state => PMF.pure (answer, state + 1))
      (F.schnorrROMSign n d m sk msg) count).map Prod.snd = PMF.pure (count + 1) := by
  simp [PrimeOrderGroupFamily.schnorrROMSign, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.bind_const]

private def c5 : BitString 3 := ![true, false, true]
private def c6 : BitString 3 := ![false, true, true]

private def cache : List (List Bool × BitString 3) :=
  [([], c6), (encProd encBits encBits ([true], Nat.bits 9), c5), ([true], c6)]

-- A cache hit uses its original answer and preserves both distinct junk entries and their order.
example : ProbOracleComp.runWith
    (fun (q : Unit × List Bool) st =>
      (oracle (BitString 3) q.2 st).map (Prod.map List.ofFn id))
    (schnorrGroups.schnorrROMVerify d23 3 (Nat.bits 8) [true]
      (encProd encBits encBits (Nat.bits 9, Nat.bits 20))) cache =
      PMF.pure (true, cache) := by
  simp only [PrimeOrderGroupFamily.schnorrROMVerify, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    Decoder.decode_enc]
  have hcache : oracle (BitString 3) (encProd encBits encBits ([true], Nat.bits 9)) cache =
      PMF.pure (c5, cache) := by
    unfold oracle
    exact @memoize_of_some _ _ PMF _ instBEqOfDecidableEq _ _ _ c5 (by decide)
  rw [hcache]
  simp only [PMF.pure_map, PMF.pure_bind]
  rfl

-- Actual m-bit cached answers are sufficient; the whole cache remains in the comparison.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (x : ZMod (F.order d)) (u : F.Carrier d) (msg : List Bool)
    (cache : List (List Bool × BitString m)) :
    CloseTo
      (((F.schnorrWordROMScheme d m).signCoins (x, u) msg).bind fun coins =>
        (OracleComp.runWith (oracle (BitString m))
          ((F.schnorrWordROMScheme d m).sign (x, u) msg coins) cache).map
            (Prod.map (encProd encBits encBits) id))
      (ProbOracleComp.runWith (fun (q : Unit × List Bool) st =>
        (oracle (BitString m) q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrROMSign n d m (F.encScalar d x) msg) cache) (1 / 2 ^ n : ℝ≥0) :=
  F.closeTo_runWith_schnorrROMSign d (oracle (BitString m)) n x u msg cache

-- Key generation pays its own error; the signing theorem does not assert exact native keys.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (F.schnorrIdealKeyGen d) (ProbComp.eval (F.schnorrSigKeyGen n d))
      (1 / 2 ^ n : ℝ≥0) := F.closeTo_schnorrSigKeyGen n d

end CslibFrontierTests.Crypto.SchnorrNativeROM

end

/-!
## Encoded signatures, total decoding and shared freshness

The identity key accepts a missing outer frame terminator. A word forger makes repeated signing
requests and distinct/repeated junk hash queries; the representation bridge retains its budgets,
signature-dependent output, cache and message log.
-/

noncomputable section

namespace CslibFrontierTests.Crypto.SchnorrEncodedROM

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature
open Turing.MultiTapeTM OracleComp

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

local instance : AddCommGroup (schnorrGroups.Carrier d23) := schnorrGroups.addCommGroup d23
local instance : Module (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23
local instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

-- A malformed outer word can decode to a valid commitment and zero response.
example : (Decoder.bits.pair Decoder.bits).decode [true, true] = ([true], []) := by decide

example : ¬ ∃ p, encProd encBits encBits p = [true, true] := by
  rintro ⟨p, hp⟩
  have hfalse : false ∈ encProd encBits encBits p := by simp [encProd_apply, delimit_eq]
  rw [hp] at hfalse
  simp at hfalse

example : schnorrGroups.schnorrSigVerifyBits
    (d23, [true], [], (Decoder.bits.pair Decoder.bits).decode [true, true],
      [true, false, true]) = true := by decide

-- Total outer decoding does not weaken the existing canonical commitment check.
example : schnorrGroups.schnorrSigVerifyBits
    (d23, Nat.bits 8, [], (Nat.bits 32, Nat.bits 20), [true, false, true]) = false := by decide

private def forger (finalMsg : List Bool) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString 3) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let sig ← query (.inl [])
    let _ ← query (.inl [])
    let _ ← query (.inr [])
    let _ ← query (.inr [true])
    let _ ← query (.inr [])
    return (finalMsg, if sig == encProd encBits encBits ([true], []) then [true, true] else [true])

private theorem forger_bound (msg : List Bool) : (forger msg).CallBounded 2 3 := by
  intro _ _
  constructor
  · exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ =>
      .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  · exact .liftBind _ _ 3 fun _ => .liftBind _ _ 3 fun _ =>
      .liftBind _ _ 2 fun _ => .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0

example (msg : List Bool) :
    (schnorrGroups.schnorrDecodedForger d23 (forger msg)).CallBounded 2 3 :=
  schnorrGroups.callBounded_schnorrDecodedForger d23 (forger_bound msg)

-- The ideal game equality applies to this actual forger, including both output branches.
example (msg : List Bool) :
    eufCmaGame (schnorrGroups.schnorrEncodedROMScheme d23 3
      (schnorrGroups.schnorrIdealKeyGen d23)
      (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23)))) (forger msg) =
      eufCmaGame (schnorrGroups.schnorrWordROMScheme d23 3)
        (schnorrGroups.schnorrDecodedForger d23 (forger msg)) :=
  schnorrGroups.eufCmaGame_schnorrEncodedROMScheme_eq d23 (forger msg)

private def c5 : BitString 3 := ![true, false, true]
private def c6 : BitString 3 := ![false, true, true]

private def cache : List (List Bool × BitString 3) :=
  [(encProd encBits encBits ([], [true]), c5), ([], c5), ([true], c6)]

-- The ideal law also retains an already populated junk cache and nonempty signing log.
example (msg : List Bool) :
    runWith (handler (schnorrGroups.schnorrWordROMScheme d23 3) (0, 0))
      ((schnorrGroups.schnorrDecodedForger d23 (forger msg)).forge 0 ()) (cache, [[]]) =
      (runWith (handler (schnorrGroups.schnorrEncodedROMScheme d23 3
        (schnorrGroups.schnorrIdealKeyGen d23)
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))))
        (schnorrGroups.encScalar d23 0))
        ((forger msg).forge (schnorrGroups.encode d23 0) ()) (cache, [[]])).map
          (Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id) :=
  schnorrGroups.runWith_schnorrDecodedForger d23
    (schnorrGroups.schnorrIdealKeyGen d23) (forger msg) 0 0 0 () (cache, [[]])

private def fixture := schnorrGroups.schnorrEncodedROMScheme d23 3
  (PMF.pure ([true], [])) (PMF.pure 0)

private theorem cache_hit (word : List Bool) (value : BitString 3)
    (h : @List.lookup _ _ instBEqOfDecidableEq word cache = some value) :
    oracle (BitString 3) word cache = PMF.pure (value, cache) :=
  @memoize_of_some _ _ PMF _ instBEqOfDecidableEq _ _ _ value h

private theorem fixture_sign (log : List (List Bool)) :
    handler fixture [] (Sum.inl []) (cache, log) =
      PMF.pure (encProd encBits encBits ([true], []), (cache, [] :: log)) := by
  have hcommit : schnorrGroups.schnorrCommitBits (d23, []) = [true] := by decide
  have hscalar : schnorrGroups.encScalar d23 (0 : ZMod (schnorrGroups.order d23)) = [] := by
    decide
  simp only [handler, fixture, PrimeOrderGroupFamily.schnorrEncodedROMScheme,
    PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [interpret_map, interpret_query, StateT.run_map]
  simp only [hscalar, hcommit, StateT.run]
  rw [cache_hit (encProd encBits encBits ([], [true])) c5 (by decide)]
  simp [PrimeOrderGroupFamily.schnorrSignCoins, PrimeOrderGroupFamily.schnorrRespondBits,
    hcommit, ofBits]

private theorem fixture_hash_empty (log : List (List Bool)) :
    handler fixture [] (Sum.inr []) (cache, log) = PMF.pure (c5, (cache, log)) := by
  simp only [handler]
  rw [cache_hit [] c5 (by decide)]
  simp

private theorem fixture_hash_one (log : List (List Bool)) :
    handler fixture [] (Sum.inr [true]) (cache, log) = PMF.pure (c6, (cache, log)) := by
  simp only [handler]
  rw [cache_hit [true] c6 (by decide)]
  simp

-- This fixture uses the actual encoded arithmetic with explicit deterministic laws.
private theorem run_forger (msg : List Bool) :
    runWith (handler fixture []) ((forger msg).forge [true] ()) (cache, []) =
      PMF.pure ((msg, [true, true]), (cache, [[], []])) := by
  simp [forger, fixture_sign, fixture_hash_empty, fixture_hash_one]

-- The repeated signing log permits a fresh final message and rejects a signed final message.
example : (runWith (handler fixture []) ((forger [true]).forge [true] ()) (cache, [])).map
    (fun out => !(out.2.2.contains out.1.1)) = PMF.pure true := by
  rw [run_forger]
  simp

example : (runWith (handler fixture []) ((forger []).forge [true] ()) (cache, [])).map
    (fun out => !(out.2.2.contains out.1.1)) = PMF.pure false := by
  rw [run_forger]
  simp

-- Real sampling stays explicit and differs from the ideal game specialization above.
example (n : ℕ) :
    (schnorrGroups.schnorrEncodedROMScheme d23 3
      (ProbComp.eval (schnorrGroups.schnorrSigKeyGen n d23))
      ((ProbComp.eval (schnorrGroups.sampleExp n d23)).map Nat.cast)).keyGen =
      ProbComp.eval (schnorrGroups.schnorrSigKeyGen n d23) := rfl

end CslibFrontierTests.Crypto.SchnorrEncodedROM

end

/-! Adaptive sampler replacement retains the complete output/cache/log, and an actual native
forger obtains its budget from the actual key generator rather than a supplied call cap. -/

noncomputable section

namespace CslibFrontierTests.Crypto.SchnorrStatisticalROM

open Cslib Cslib.Probability Cslib.Interactive Cslib.Crypto Cslib.Crypto.Protocols ROMSignature
open Turing Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

local instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private def hashOnly :
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString 3)) (BitString 3) := do
  let _ ← query (.inr [])
  let _ ← query (.inr [true])
  query (spec := ForgerSpec (List Bool) (List Bool) (List Bool) (BitString 3)) (.inr [])

private theorem hashOnly_bound : IsCostBounded signingCost hashOnly 0 :=
  .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .query _

-- Even state-mutating hash requests and arbitrary raw secret keys cost no nonce error.
example (sk : List Bool) (n : ℕ)
    (state : List (List Bool × BitString 3) × List (List Bool)) :
    CloseTo
      (runWith (handler (schnorrGroups.schnorrEncodedROMScheme d23 3
        (PMF.pure ([], [])) ((ProbComp.eval (schnorrGroups.sampleExp n d23)).map Nat.cast)) sk)
        hashOnly state)
      (runWith (handler (schnorrGroups.schnorrEncodedROMScheme d23 3
        (PMF.pure ([], [])) (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23)))) sk)
        hashOnly state) 0 := by
  simpa using schnorrGroups.closeTo_runWith_schnorrEncodedROMScheme d23 n 3
    (PMF.pure ([], [])) sk hashOnly hashOnly_bound state

private def forger : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString 3) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let sig ← query (.inl [])
    let _ ← query (.inl [])
    let digest ← query (.inr sig)
    let _ ← query (.inr [])
    let _ ← query (.inr [true])
    return (List.ofFn digest, sig)

private theorem forger_bound : forger.CallBounded 2 3 := by
  intro _ _
  constructor
  · exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ =>
      .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  · exact .liftBind _ _ 3 fun _ => .liftBind _ _ 3 fun _ =>
      .liftBind _ _ 2 fun _ => .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0

private def cache : List (List Bool × BitString 3) :=
  [([], ![true, false, true]), ([true], ![false, true, true])]

-- Nontrivial error 2/16, full candidate output, populated junk cache, and a repeated-signing log.
example (sk pk : List Bool) :
    CloseTo
      (runWith (handler (schnorrGroups.schnorrEncodedROMScheme d23 3
        (PMF.pure ([], [])) ((ProbComp.eval (schnorrGroups.sampleExp 4 d23)).map Nat.cast)) sk)
        (forger.forge pk ()) (cache, [[]]))
      (runWith (handler (schnorrGroups.schnorrEncodedROMScheme d23 3
        (PMF.pure ([], [])) (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23)))) sk)
        (forger.forge pk ()) (cache, [[]])) (1 / 8 : ℝ≥0) := by
  convert schnorrGroups.closeTo_runWith_schnorrEncodedROMScheme d23 4 3
    (PMF.pure ([], [])) sk (forger.forge pk ()) (forger_bound pk ()).1 (cache, [[]]) using 1
  change (↑(1 / 8 : ℝ≥0) : ℝ≥0∞) = 2 * ↑(1 / 2 ^ 4 : ℝ≥0)
  rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_mul]
  norm_num

-- The actual key pair adds 1/16 to the two signing errors; the result is below one.
example : CloseTo (eufCmaGame (schnorrGroups.schnorrNativeROMScheme 4 d23 3) forger)
    (eufCmaGame (schnorrGroups.schnorrWordROMScheme d23 3)
      (schnorrGroups.schnorrDecodedForger d23 forger)) (3 / 16 : ℝ≥0) := by
  convert schnorrGroups.closeTo_eufCmaGame_schnorrNativeROMScheme d23 4 3
    forger forger_bound using 1
  change (↑(3 / 16 : ℝ≥0) : ℝ≥0∞) = 3 * ↑(1 / 2 ^ 4 : ℝ≥0)
  rw [← ENNReal.coe_ofNat 3, ← ENNReal.coe_mul]
  norm_num

private def nativeForger (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let _ ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  return (digest, sig)

private theorem nativeForger_ppt : IsOraclePPT (encProd encBits encBits) nativeForger := by
  unfold IsOraclePPT nativeForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- Instantiate the complete native endpoint, including the derived machine/clock and actual keys.
-- The constant description is a finite example, not an asymptotic security assumption.
example : ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
    IsOraclePPTOn encReplayInput (encProd encBits encBits)
      (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD) ∧
    ∀ n,
      let A := savedCoinForger machine (encBitString 3) c e keyC keyD n
      let budget := savedCoinBudget c e keyC keyD n
      A.CallBounded budget budget ∧
      CloseTo
        (wordEufCmaGame (encBitString 3) (schnorrGroups.schnorrNativeROMScheme n d23 3)
          (nativeForger n))
        (eufCmaGame (schnorrGroups.schnorrWordROMScheme d23 3)
          (schnorrGroups.schnorrDecodedForger d23 A))
        ((budget + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) :=
  schnorrGroups.exists_closeTo_wordEufCmaGame_schnorrNativeROMScheme (fun _ => d23)
    (by fun_prop) (fun _ => 3) nativeForger_ppt

end CslibFrontierTests.Crypto.SchnorrStatisticalROM

end
