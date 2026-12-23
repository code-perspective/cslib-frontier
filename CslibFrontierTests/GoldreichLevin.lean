/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.LocalGoldreichLevinAndNWCSD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
import CslibFrontier.Crypto.Computational.GoldreichLevin.Nonuniform
import CslibFrontier.Crypto.Computational.GoldreichLevin.WordListDecoder
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Tactic.PPT

/-! Decoder checks with imperfect and perfect predictors, overlapping masks, and boundary cases. -/

set_option linter.privateModule false

namespace CslibFrontierTests.GoldreichLevin

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Probability
open Finset
open scoped ENNReal

-- Ties, including the empty vote, are false in the shared majority operation.
example : BitString.strictMajorityOn (∅ : Finset (Fin 2)) (fun _ => true) = false := by decide
example : BitString.strictMajorityOn Finset.univ (fun i : Fin 2 => decide (i = 0)) = false := by
  decide

-- The two subsets overlap; their sums are still independent and uniform.
example (n : ℕ) :
    (PMF.uniformOfFintype (Fin 2 → BitString n)).map (fun masks => (masks 0, masks 0 + masks 1)) =
      PMF.uniformOfFintype (BitString n × BitString n) := by
  simpa using PMF.uniformOfFintype_map_sum_pair (G := BitString n)
    ({0} : Finset (Fin 2)) {0, 1} (by simp) (by simp) (by decide)

private def noisy (r : BitString 2) : Bool := r 0 && r 1
private def target : BitString 2 := ![true, false]

-- A genuinely imperfect predictor agrees with a parity on three of the four queries.
private theorem noisy_agreement : agreement noisy target = 3 / 4 := by
  rw [agreement_eq_probability, PMF.toReal_uniformOfFintype_map_apply_true]
  have hcount : #{r : BitString 2 | (noisy r == target ⬝ᵥ r) = true} = 3 := by decide
  rw [Finset.dens_eq_card_div_card, hcount]
  norm_num [BitString]

-- The concentration hypotheses are instantiated without assuming a perfect predictor.
example : (decode noisy 5).toOuterMeasure {list | target ∉ list} ≤ 1 / 2 := by
  apply decode_failure_le_half noisy target (1 / 4) (by norm_num) (by decide)
  · rw [noisy_agreement]
    norm_num
  · norm_num

-- Perfect prediction retains the target with a fixed all-zero mask.
example : target ∈ candidates (fun r => target ⬝ᵥ r)
    (fun _ : Fin 1 => (![false, false] : BitString 2)) := by decide

-- Zero target length is valid; positive mask count is still an explicit theorem hypothesis.
example : (decode (fun _ : BitString 0 => false) 1).toOuterMeasure {list | 0 ∉ list} ≤ 1 / 2 := by
  apply decode_failure_le_half _ 0 (1 / 2) (by norm_num) (by decide)
  · norm_num [agreement, score, dotProduct, Bool.zero_eq_false]
    rfl
  · norm_num

-- Enumeration is executable, complete, and fixes the expected binary order.
example : BitString.enum 0 = [Fin.elim0] := rfl
example : (BitString.enum 2).map List.ofFn =
    [[false, false], [true, false], [false, true], [true, true]] := by decide

-- A different preimage is accepted, and first-match order is preserved.
example : checkCandidates (fun x : BitString 2 => x 0) true
    [![true, true], ![true, false]] = ![true, true] := by decide
example {n : ℕ} (f : BitString n → Bool) (image : Bool) : checkCandidates f image [] = 0 := rfl

-- The seed type can depend on the image, including images of different weights.
private noncomputable def seedLaw {n : ℕ} (image : BitString n) :
    PMF (BitString (n + BitString.weight image)) :=
  PMF.uniformOfFintype _

private theorem negative_prediction (n : ℕ) :
    parityPredictionExperiment (id : BitString n → BitString n)
      (fun image _ query => !(image ⬝ᵥ query)) seedLaw = PMF.pure false := by
  simp only [parityPredictionExperiment, id_eq, Bool.not_beq_self, PMF.monad_bind_eq_bind,
    PMF.bind_const]
  exact PMF.map_const _ _

-- Perfectly negative bias is handled by the same random-sign inverter, with dependent seeds.
example (n : ℕ) :
    1 / 16 ≤ (inversionExperiment (PMF.uniformOfFintype _) (id : BitString n → BitString n)
      (invertSigned id (fun image _ query => !(image ⬝ᵥ query)) seedLaw (maskCount n 2))
      true).toReal := by
  have h := invertSigned_success_ge (id : BitString n → BitString n)
    (fun image _ query => !(image ⬝ᵥ query)) seedLaw (1 / 2) (by norm_num)
    (maskCount_pos n 2) (by rw [negative_prediction]; norm_num)
    (maskCount_sufficient n 2 (by decide))
  norm_num at h ⊢
  exact h

-- Even degree zero and dimension zero have valid, nonempty parameter choices.
example : precision 0 0 = 1 ∧ maskCount 0 1 = 1 := by decide

open Turing.MultiTapeTM

-- The complete decoder has a closed uniform certificate with an input-dependent parity predictor.
example (degree : ℕ) : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool =>
      wordDecode id (fun query => BitString.listDot p.2.1 query)
        degree p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBits := by polytime

-- Runtime fallback and captured-predicate search compose without exposing a machine.
example : ComputableInPolyTime
    (fun p : ℕ × List (List Bool) =>
      (p.2.find? (fun word => word.length == p.1)).getD (List.replicate p.1 false))
    (encProd encUnary (encList encBits)) encBits := by fun_prop

-- Output-size bounds cannot be silently discarded to certify exponential enumeration.
example : True := by
  fail_if_success
    have : ComputableInPolyTime BitString.enumList encUnary (encList encBits) := by polytime
  trivial

-- The total word algorithms cover ties, short selectors, short rows and out-of-range coordinates.
example : BitString.listStrictMajority [] = false ∧
    BitString.listStrictMajority [true, false] = false := by decide
example : BitString.listSingle 2 5 = [false, false] := by decide
example : BitString.listXorSelected 3 [true] [[true, false], [false, true, true]] =
    [true, false] := by decide
example : wordCheckCandidates (fun _ => []) 3 [] [[true], [false, true]] = [true] := by decide
example (f : List Bool → List Bool) (image : List Bool) :
    wordCheckCandidates f 3 image [] = [false, false, false] := rfl

-- A one-bit mask tape is padded to the requested matrix; the perfect predictor still recovers x.
example : wordDecode id (fun query => BitString.listDot query [true, false])
    0 2 [true, false] [true] = [true, false] := by decide
example : wordDecode id (fun _ => false) 0 0 [] [] = [] := by decide

-- A closed randomized inverter certificate includes captured input and saved-seed processing.
example (c d degree : ℕ) : IsPPT encBits
    (wordInverter id
      (fun input coins => BitString.listDot input.2 coins) c d degree) := by
  ppt

-- The budget uses the actual framing, including the unary parameter and arbitrary image length.
example (c d n : ℕ) (image : List Bool) (query : BitString n) :
    c * ((encProd encUnary encBits (n, image ++ List.ofFn query)).length + 1) ^ d =
      coinBudget c d n image.length := by
  congr 2
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply,
    List.length_append, List.length_ofFn]
  lia

-- Even empty inputs have a concrete game law; zero saved coins are valid for a constant evaluator.
example (degree : ℕ) :
    ProbComp.eval (wordInverter id (fun _ _ => false) 0 0 degree 0 []) = PMF.pure [] := by
  rw [wordInverter_eval]
  exact PMF.map_const _ []

-- Odd lengths preserve the spare bit without including it in the inner product.
example : paddedPredicate [true, true, false] = true ∧
    paddedPredicate [true, true, true] = true := by decide
example : paddedFunction (fun word => word ++ [true]) [false, true, false] =
    [false, true, true, false] := by decide
example : generator id [] = [false] ∧ generator id [true] = [true, false] := by decide

end CslibFrontierTests.GoldreichLevin

/-! ### Simultaneous Goldreich–Levin list decoding checks -/

namespace CslibFrontierTests.GoldreichLevinListDecoding

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Probability
open Turing.MultiTapeTM Finset
open scoped ENNReal

private def noisy (r : BitString 2) : Bool := r 0 && r 1

example : BitString.supportEquiv ![true, false] = ({0} : Finset (Fin 2)) := by decide

private theorem agreement_noisy_zero : 1 / 2 + 1 / (4 : ℝ) ≤ agreement noisy 0 := by
  have hcard : #{r : BitString 2 | noisy r = (0 : BitString 2) ⬝ᵥ r} = 3 := by decide
  rw [agreement_eq_card_div, hcard]
  norm_num

example :
    (1 / 2 : ℝ≥0∞) ≤
      (decodePruned noisy (listMaskCount 2 4) (pruneSampleCount 2 4) 11 16).toOuterMeasure
        {list : Finset (BitString 2) |
          (∀ x : BitString 2, 1 / 2 + 1 / (4 : ℝ) ≤ agreement noisy x → x ∈ list) ∧
          (0 : BitString 2) ∈ list ∧
          (∀ x ∈ list, 1 / 2 + 1 / (2 * (4 : ℝ)) ≤ agreement noisy x) ∧
          list.card ≤ 4 ^ 2} := by
  refine (decodePruned_simultaneous_success_ge_half noisy (by decide)).trans
    ((decodePruned noisy (listMaskCount 2 4) (pruneSampleCount 2 4) 11 16).toOuterMeasure.mono
      fun list ⟨hall, hsound, hcard⟩ => ?_)
  exact ⟨hall, hall 0 agreement_noisy_zero, hsound, hcard⟩

example :
    dedupWords [[true, false], [false, false], [true, false], [true, true]] =
      [[true, false], [false, false], [true, true]] := by decide

example :
    [true, false] ∈
      wordListDecode (fun query => BitString.listDot [true, false] query) 2 1 [false, false] ∧
    (wordListDecode
      (fun query => BitString.listDot [true, false] query) 2 1 [false, false]).Nodup := by
  decide

example :
    wordEmpiricalHits (fun query => BitString.listDot [true, false] query)
      [[false, false], [true, false], [false, true], [true, true]] [true, false] = 4 := by
  decide

example :
    wordPruneCandidates (fun query => BitString.listDot [true, false] query) 3 4
      [[false, false], [true, false], [false, true], [true, true]]
      [[true, false], [false, true], [true, false]] = [[true, false]] := by
  decide

example :
    lookupReply [[false, true], [true, false]] [false, true] [true, false] = true ∧
    lookupReply [[false, true], [true, false]] [false, true] [false, false] = false := by
  decide

example :
    ComputableInPolyTime
      (fun p : ListDecodeParams × List Bool =>
        wordListDecode (fun query => BitString.listDot p.2 query)
          p.1.dimension p.1.precision p.2)
      (encProd encListDecodeParams encBits) (encList encBits) := by
  fun_prop

example :
    ComputableInPolyTime
      (fun p : ListDecodeParams × List Bool =>
        wordListDecodePruned (fun query => BitString.listDot p.2 query)
          p.1.dimension p.1.precision p.2 p.2)
      (encProd encListDecodeParams encBits) (encList encBits) := by
  fun_prop

private theorem oracleListDecodePruned_mem_of_agreement (n precision : ℕ) (hprec : 0 < precision)
    (B : BitString n → Bool) (x₀ : BitString n)
    (hx₀ : 1 / 2 + 1 / (precision : ℝ) ≤ agreement B x₀) :
    let p : ListDecodeParams := ⟨n, precision⟩
    1 / 2 ≤
      (((ProbOracleComp.runWith (bitStringOracle B) (oracleListDecodePruned p) ()).map
          Prod.fst).toOuterMeasure
        {L : List (List Bool) |
          (∀ x : BitString n,
            1 / 2 + 1 / (precision : ℝ) ≤ agreement B x → List.ofFn x ∈ L) ∧
          List.ofFn x₀ ∈ L ∧
          (∀ x : BitString n,
            List.ofFn x ∈ L →
              1 / 2 + 1 / (2 * (precision : ℝ)) ≤ agreement B x) ∧
          (∀ w ∈ L, w.length = n) ∧
          L.Nodup ∧
          L.length ≤ precision ^ 2}).toReal := by
  let p : ListDecodeParams := ⟨n, precision⟩
  let dist := (ProbOracleComp.runWith (bitStringOracle B) (oracleListDecodePruned p) ()).map
    Prod.fst
  have h := oracleListDecodePruned_bitStringOracle_simultaneous_success_ge_half p hprec B
  have hmono :
      (1 / 2 : ℝ≥0∞) ≤
        dist.toOuterMeasure
          {L : List (List Bool) |
            (∀ x : BitString n,
              1 / 2 + 1 / (precision : ℝ) ≤ agreement B x → List.ofFn x ∈ L) ∧
            List.ofFn x₀ ∈ L ∧
            (∀ x : BitString n,
              List.ofFn x ∈ L →
                1 / 2 + 1 / (2 * (precision : ℝ)) ≤ agreement B x) ∧
            (∀ w ∈ L, w.length = n) ∧
            L.Nodup ∧
            L.length ≤ precision ^ 2} :=
    h.trans (dist.toOuterMeasure.mono fun L ⟨hall, hsound, hwordlen, hnodup, hlen⟩ =>
      ⟨hall, hall x₀ hx₀, hsound, hwordlen, hnodup, hlen⟩)
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hmono' := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top dist _) hmono
  rwa [hhalf] at hmono'

example :
    1 / 2 ≤
      (((ProbOracleComp.runWith (bitStringOracle noisy) (oracleListDecodePruned ⟨2, 4⟩) ()).map
          Prod.fst).toOuterMeasure
        {L : List (List Bool) |
          (∀ x : BitString 2,
            1 / 2 + 1 / (4 : ℝ) ≤ agreement noisy x → List.ofFn x ∈ L) ∧
          List.ofFn (0 : BitString 2) ∈ L ∧
          (∀ x : BitString 2,
            List.ofFn x ∈ L →
              1 / 2 + 1 / (2 * (4 : ℝ)) ≤ agreement noisy x) ∧
          (∀ w ∈ L, w.length = 2) ∧
          L.Nodup ∧
          L.length ≤ 4 ^ 2}).toReal :=
  oracleListDecodePruned_mem_of_agreement 2 4 (by decide) noisy 0 agreement_noisy_zero

end CslibFrontierTests.GoldreichLevinListDecoding

/-! ### Constant-depth Goldreich–Levin and Nisan–Wigderson CSD witnesses -/

namespace CslibFrontierTests.LocalGoldreichLevinAndNWCSD

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.PRG.NisanWigderson Finset

private theorem signedBias_constFalse {ℓ M a : ℕ} (des : Design ℓ (1 + 1) a M)
    (T : BitString M → Bool) :
    ((generator des (fun z : BitString (1 + 1) =>
        (fun _ _ => false : BitString 1 → BitString 1) (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ
          (fun j => z (Fin.natAdd 1 j)))).realExperiment (fun y => PMF.pure (T y)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (T y)) true).toReal =
    (if T (fun _ => false) then (1 : ℝ) else 0) -
      ((univ.filter fun y : BitString M => T y = true).card : ℝ) / (2 : ℝ) ^ M := by
  have hg : (fun z : BitString (1 + 1) =>
      (fun _ _ => false : BitString 1 → BitString 1) (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ
        (fun j => z (Fin.natAdd 1 j))) = fun _ => false :=
    funext fun z => by
      rw [dotProduct, Fin.sum_univ_one]
      cases z (Fin.natAdd 1 0) <;> rfl
  have hreal : (generator des (fun _ => false)).realExperiment (fun y => PMF.pure (T y)) =
      PMF.pure (T (fun _ => false)) := by
    simp only [Cslib.Crypto.PRG.Generator.realExperiment, Cslib.Crypto.PRG.Generator.outputDist,
      PMF.bind_map]
    change (Cslib.Probability.PMF.uniformOfFintype (BitString ℓ)).bind
        (fun _ => PMF.pure (T (fun _ => false))) = PMF.pure (T (fun _ => false))
    exact PMF.bind_const _ _
  have hideal : (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (T y)) true).toReal =
      ((univ.filter fun y : BitString M => T y = true).card : ℝ) / (2 : ℝ) ^ M := by
    change (((Cslib.Probability.PMF.uniformOfFintype (BitString M)).bind
        (PMF.pure ∘ T)) true).toReal = _
    rw [PMF.bind_pure_comp, Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true,
      Finset.dens_eq_card_div_card]
    simp
  rw [hg, hreal, hideal]
  cases T (fun _ => false) <;> simp

/-- Negative-bias witness: `D = Circuit.id` against the constant-false generator at `M = 1` has
signed bias `-1 / 2 < 0` yet two-sided advantage `1 / 2`, yielding a depth-`≤ 7` reconstructor
meeting the `(1 / 2) ^ 3 / 10` agreement lower bound. -/
example :
    let des : Design 2 (1 + 1) 0 1 := ⟨fun _ => univ, fun _ => by decide,
      fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
    let f : BitString 1 → BitString 1 := fun _ _ => false
    let g : BitString (1 + 1) → Bool := fun z =>
      f (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ (fun j => z (Fin.natAdd 1 j))
    let D : Circuit extSignature 1 1 := Circuit.id extSignature 1
    let test : BitString 1 → PMF Bool :=
      fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)
    ((generator des g).realExperiment test true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment test true).toReal = -1 / 2 ∧
    ∃ Rec : Circuit extSignature 1 1, Rec.depth ≤ 7 ∧
      (1 / 2 : ℝ) ^ 3 / (10 * (1 : ℝ) * (1 : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval (extInterpretation Cslib.majority) x = f x).card : ℝ) /
          (2 : ℝ) ^ 1 := by
  intro des f g D test
  have hdiff : ((generator des g).realExperiment test true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment test true).toReal = -1 / 2 := by
    have hcard : (univ.filter fun y : BitString 1 => y 0 = true).card = 1 := by decide
    rw [signedBias_constFalse des (fun y => D.eval (extInterpretation Cslib.majority) y 0)]
    change (if false then (1 : ℝ) else 0) -
        ((univ.filter fun y : BitString 1 => y 0 = true).card : ℝ) / (2 : ℝ) ^ 1 = -1 / 2
    rw [hcard]
    norm_num
  obtain ⟨Rec, hRd, -, hRag⟩ := exists_constDepth_nw_gl_reconstructor
    (I := extInterpretation Cslib.majority) (Signature.Hom.id extSignature) le_rfl le_rfl des f D
    (ε := 1 / 2) (by norm_num) (by
      rw [Cslib.Crypto.PRG.Generator.advantage, hdiff]
      norm_num)
  exact ⟨hdiff, Rec, by simpa [D] using hRd, by simpa using hRag⟩

/-- Large-advantage (`ε = 3 / 4 > 1 / 2`) witness: `D(y) = !(y 0) && !(y 1)` at `M = 2` achieves
positive bias `3 / 4` and yields a depth-`(D.depth + 7)` reconstructor meeting the agreement
lower bound. -/
example :
    let f : BitString 1 → BitString 1 := fun _ _ => false
    let D : Circuit extSignature 2 1 :=
      (Circuit.oneGate (σ := extSignature) (.ac (.and 2)) id).comp
        (Circuit.pi fun j : Fin 2 =>
          Circuit.oneGate (σ := extSignature) (.ac .not) fun _ => j)
    ∃ Rec : Circuit extSignature 1 1, Rec.depth ≤ D.depth + 7 ∧
      (3 / 4 : ℝ) ^ 3 / (10 * (1 : ℝ) * (2 : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval (extInterpretation Cslib.majority) x = f x).card : ℝ) /
          (2 : ℝ) ^ 1 := by
  intro f D
  let des : Design 4 (1 + 1) 0 2 :=
    ⟨![{0, 1}, {2, 3}], fun i => by fin_cases i <;> decide,
     fun {i j} h => by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide⟩
  have hD_ev (y : BitString 2) :
      D.eval (extInterpretation Cslib.majority) y 0 = (!y 0 && !y 1) := by
    simp only [D, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      extInterpretation_ac, interpretation_and, interpretation_not, id_eq, Fin.forall_fin_two]
    cases y 0 <;> cases y 1 <;> rfl
  have hdiff : ((generator des (fun z : BitString (1 + 1) =>
      f (fun i => z (Fin.castAdd 1 i)) ⬝ᵥ (fun j => z (Fin.natAdd 1 j)))).realExperiment
        (fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment
        (fun y => PMF.pure (D.eval (extInterpretation Cslib.majority) y 0)) true).toReal =
      3 / 4 := by
    have hcard : (univ.filter fun y : BitString 2 => (!y 0 && !y 1) = true).card = 1 := by decide
    rw [signedBias_constFalse des (fun y => D.eval (extInterpretation Cslib.majority) y 0)]
    simp only [hD_ev, hcard]
    norm_num
  obtain ⟨Rec, hRd, -, hRag⟩ := exists_constDepth_nw_gl_reconstructor
    (I := extInterpretation Cslib.majority) (Signature.Hom.id extSignature) le_rfl (by omega)
    des f D (ε := 3 / 4) (by norm_num) (by
      rw [Cslib.Crypto.PRG.Generator.advantage, hdiff]
      norm_num)
  exact ⟨Rec, hRd, by simpa using hRag⟩

end CslibFrontierTests.LocalGoldreichLevinAndNWCSD
