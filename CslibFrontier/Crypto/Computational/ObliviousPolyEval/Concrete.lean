/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security, finite-control reduction bounds, and sharpness for Naor–Pinkas OPE

Establishes explicit concrete security surfaces, a `< 1` parameter-regime criterion, finite-control
reduction overhead lifts (`WithinOPEExpControl` to `WithinDDHControl`), asymptotic recovery, and
certified concrete sharpness separations across all protocol layers of
`CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security` (Naor–Pinkas, STOC 1999 / SICOMP
2006; [BonehShoup2023]) for configurable width-`t` (`1`-out-of-`t`) OT:

1. **Unconditional statistical concrete bounds:**
   `opeOTHybridSenderPrivacy_indistinguishableWithin` (semi-honest OT-hybrid sender privacy),
   `opeLocalReceiverPrivacy_indistinguishableWithin` (`≤ k`-row local receiver privacy requiring
   `0 < t n`, `k n < (pts n d).length`, and distinct nonzero points on `(setup n).support`), and
   `opeExpReceiverKeysPrivacy_indistinguishableWithin` (OT choice-index privacy) certify explicit
   `(2 * dR) / 2 ^ n`, `(2 * t * k) / 2 ^ n`, and `(2 * m) / 2 ^ n` concrete
   `Game.IndistinguishableWithin` bounds against unbounded distinguishers. Full `m`-row
   computational hiding under NPI/NPR additionally requires staying below the Guruswami–Sudan
   list-decoding threshold `m ≤ t * k` (so `t = 2` is unconditionally broken in PPT for all
   nonlinear `dP ≥ 2, k ≥ 1`).
2. **Plain-model finite-control reduction overhead & semi-honest `OPEExpSenderPrivacy`:**
   `WithinOPEExpControl` assigns separate finite-control `Encryption.StageControlProfile`
   resources `(choose, guess)` to two-stage `OPEExpSenderAdversary` attackers.
   `exists_withinControlProfile_opeExpToDDHDistinguisher` proves that `opeExpToDDHDistinguisher`
   preserves finite control inside `PrimeOrderGroupFamily.WithinDDHControl` with additive
   tape/state constants and polynomial step schedule `Encryption.twoStageWrapperSteps`
   independent of the adversary and `n`. `opeExpSender_indistinguishableWithin_of_control` and
   `opeExpSender_indistinguishableWithin_of_control_of_order_ge` yield explicit concrete security
   bounds (with constants hoisted outside `setup`, `qMin`, and `εDDH`) and
   `opeExpOrderConcreteError_lt_one_of_bounds`, and `ddh_opeExpSenderPrivacy_of_controlWithin`
   recovers asymptotic `OPEExpSenderPrivacy` from single-stage `WithinDDHControl`.
3. **Certified concrete sharpness & necessity separations:**
   * `advantage_opeOTHybridLowDeg_eq_one` and
     `not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero` refute semi-honest
     OT-hybrid sender privacy with exact advantage `1` at `dR = 0 < dP * k = 1 * 1`.
   * `advantage_opeChaffTable_full_ge` and
     `not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ` upgrade
     `opeChaffTable_full_ne_of_ne` to a quantitative `k + 1`-row Lagrange distinguishing bound
     `1 - (t ^ (k + 1) - 1) / q - ((t - 1) * (k + 1)) / 2 ^ n`.
   * `advantage_opeExpSenderGame_zeroBranch_ge` and
     `not_opeExpSender_indistinguishableWithin_const` certify a concrete fixed-group
     `WithinOPEExpControl` attacker achieving advantage at least `(q - 1) / q ^ 2 - 3 / 2 ^ n`.

These theorems are original standalone concrete-security, finite-control reduction, and sharpness
formalizations in this library's `PrimeOrderGroupFamily` / `Game.IndistinguishableWithin`
framework following Naor–Pinkas (STOC 1999; SICOMP 2006); no proceedings page or theorem locators
are claimed.

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeLocalReceiverConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeysConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpConcreteError`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpOrderConcreteError`: explicit concrete error bounds.
* `Cslib.Crypto.ObliviousPolyEval.WithinOPEExpControl`: two-stage finite-control admissibility
  predicate for plain-model `OPEExpSenderAdversary` attackers.
* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridLowDegDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeFullChaffLagrangeDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpZeroBranchChoice`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpEmptyOTCiphertext`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpZeroBranchDistinguisher`: explicit separation
  distinguishers and concrete fixed-group witness.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridSenderPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.ObliviousPolyEval.opeLocalReceiverPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeysPrivacy_indistinguishableWithin`: concrete
  unconditional `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.ObliviousPolyEval.exists_withinControlProfile_opeExpToDDHDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSender_indistinguishableWithin_of_control`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSender_indistinguishableWithin_of_control_of_order_ge`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpOrderConcreteError_lt_one_of_bounds`,
  `Cslib.Crypto.ObliviousPolyEval.ddh_opeExpSenderPrivacy_of_controlWithin`: finite-control DDH
  reduction transfer, `< 1` regime criterion, and asymptotic recovery.
* `Cslib.Crypto.ObliviousPolyEval.advantage_opeOTHybridLowDeg_eq_one`,
  `ObliviousPolyEval.not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeChaffTable_full_ge`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderGame_zeroBranch_ge`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeExpSender_indistinguishableWithin_const_at`,
  `Cslib.Crypto.ObliviousPolyEval.not_opeExpSender_indistinguishableWithin_const`: quantitative
  sharpness bounds and refutations.

## References

* M. Naor, B. Pinkas, *Oblivious Polynomial Evaluation*, STOC 1999 / *SIAM J. Comput.* 2006.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime
  Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderGuessIn_mk_polyTime

public section

/-! ### Section 1: Concrete unconditional statistical security bounds -/

/-- Explicit concrete OT-hybrid sender-privacy statistical error `(2 * dR : ℝ≥0) / 2 ^ n`. -/
@[expose] noncomputable def opeOTHybridConcreteError (dR n : ℕ) : ℝ≥0 :=
  ((2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional semi-honest OT-hybrid sender privacy:** an original standalone concrete
bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D`, the semi-honest
OT-hybrid receiver view `opeOTHybridReceiverView` (honest width-`t` chaff rows and OT selections
from the chosen coins) and `opeSimEvalView` are concretely indistinguishable within error
`opeOTHybridConcreteError (dR n) n = (2 * dR n : ℝ≥0) / 2 ^ n` whenever the degree and input
length bounds hold on `(setup n).support`. -/
theorem opeOTHybridSenderPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ) (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts : ℕ → F.Desc → List ℕ) (chaffRows : ℕ → F.Desc → List (List ℕ))
    (α : ℕ → F.Desc → ℕ) (choices : ℕ → F.Desc → List ℕ)
    (hP : ∀ n, ∀ d ∈ (setup n).support, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n, ∀ d ∈ (setup n).support, (sTail n d).length ≤ k n)
    (hchaff : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (chaffRows n d).length)
    (hchoices : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (choices n d).length)
    (hchoice_le : ∀ n d (hd : d ∈ (setup n).support), ∀ (i : ℕ) (hi : i < (pts n d).length),
      (choices n d)[i]'(lt_of_lt_of_le hi (hchoices n d hd)) ≤
        ((chaffRows n d)[i]'(lt_of_lt_of_le hi (hchaff n d hd))).length) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d)
            (sTail n d) (pts n d) (chaffRows n d) (choices n d))).bind (D n d))
      (fun (D : ℕ → (d : F.Desc) → List ℕ → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
            (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeOTHybridConcreteError (dR n) n) := by
  intro n _ D _
  exact Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
    Game.advantage_bind_le_of_closeTo
      (closeTo_opeOTHybridReceiverView_sim F n d (hP n d hd) (hS n d hd) (hdeg n)
        (hchaff n d hd) (hchoices n d hd) (hchoice_le n d hd)) (D n d)

/-- Explicit concrete local `≤ k`-row receiver-privacy error `(2 * t * k : ℝ≥0) / 2 ^ n` for
row width `t`. -/
@[expose] noncomputable def opeLocalReceiverConcreteError (t k n : ℕ) : ℝ≥0 :=
  ((2 * t * k : ℕ) : ℝ≥0) / 2 ^ n

/-- **Concrete unconditional local `≤ k`-row receiver privacy:** an original standalone concrete
bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D` inspecting at
most `k n` coordinates (`(I n d).card ≤ k n`) of the width-`t n` (`0 < t n`) chaff table, provided
`k n < (pts n d).length` and `pts n d` consists of distinct nonzero elements modulo `F.order d` for
every `d ∈ (setup n).support`, secrets `α₀` and `α₁` are concretely indistinguishable within
`opeLocalReceiverConcreteError (t n) (k n) n`. -/
theorem opeLocalReceiverPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (t k : ℕ → ℕ)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (ht_pos : ∀ n, 0 < t n)
    (hklt : ∀ n, ∀ d ∈ (setup n).support, k n < (pts n d).length)
    (hpts : ∀ n, ∀ d ∈ (setup n).support,
      ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n, ∀ d ∈ (setup n).support, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length))
    (hI : ∀ n, ∀ d ∈ (setup n).support, (I n d).card ≤ k n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n d, (I n d → Fin (t n) → ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (t n) (k n) (α₀ n d) (pts n d))).map
            fun res (i : I n d) (j : Fin (t n)) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d))
      (fun (D : ∀ n d, (I n d → Fin (t n) → ZMod (F.order d)) → Game) n =>
        (setup n).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare F n d (t n) (k n) (α₁ n d) (pts n d))).map
            fun res (i : I n d) (j : Fin (t n)) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeLocalReceiverConcreteError (t n) (k n) n) := by
  intro n _ D _
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
  have hc0 := closeTo_opeChaffTable_restrict_uniform F n d (ht_pos n) (hklt n d hd) (hpts n d hd)
    (hnonzero n d hd) (I n d) (hI n d hd) (α := α₀ n d)
  have hc1 := closeTo_opeChaffTable_restrict_uniform F n d (ht_pos n) (hklt n d hd) (hpts n d hd)
    (hnonzero n d hd) (I n d) (hI n d hd) (α := α₁ n d)
  have htri := Game.coe_advantage_bind_le_of_closeTo (hc0.trans hc1.symm) (D n d)
  rw [← ENNReal.coe_add] at htri
  refine (ENNReal.coe_le_coe.mp htri).trans ?_
  rw [← add_div, ← Nat.cast_add]
  unfold opeLocalReceiverConcreteError
  dsimp only
  gcongr
  have htk : k n + (t n - 1) * (I n d).card ≤ t n * k n := calc
    k n + (t n - 1) * (I n d).card ≤ k n + (t n - 1) * k n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (hI n d hd)) _
    _ = (1 + (t n - 1)) * k n := by ring
    _ = t n * k n := by rw [Nat.add_sub_of_le (ht_pos n)]
  calc
    (k n + (t n - 1) * (I n d).card) + (k n + (t n - 1) * (I n d).card)
      ≤ t n * k n + t n * k n := Nat.add_le_add htk htk
    _ = 2 * t n * k n := by ring

/-- Explicit concrete OT choice-index privacy error `(2 * m : ℝ≥0) / 2 ^ n` for
`opeExpReceiverKeys`. -/
@[expose] noncomputable def opeExpReceiverKeysConcreteError (m n : ℕ) : ℝ≥0 :=
  ((2 * m : ℕ) : ℝ≥0) / 2 ^ n

private theorem closeTo_opeExpReceiverKeys_len (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (u : F.Carrier d) (choices : List ℕ) {ℓ : ℕ} (hc : choices.length = ℓ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) choices))
      ((PMF.uniformOfFintype (Fin ℓ → ZMod (F.order d))).map fun r =>
        List.ofFn fun i : Fin ℓ => F.encode d (r i • F.generator d))
      (((ℓ : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  subst hc
  exact closeTo_opeExpReceiverKeys_uniform F n d u choices

/-- **Concrete unconditional OT choice-index privacy for plain-model OPE:** an original standalone
concrete bound in this library's framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without
claiming a cited theorem locator. Against arbitrary (unbounded) distinguishers `D`, the receiver's
Round-2 key vectors `(u, pk₀)` for any two choice-index vectors `choices₀, choices₁` of length
`m n` on `(setup n).support` are concretely indistinguishable within error
`opeExpReceiverKeysConcreteError (m n) n = (2 * m n : ℝ≥0) / 2 ^ n`. -/
theorem opeExpReceiverKeysPrivacy_indistinguishableWithin (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (choices₀ choices₁ : ℕ → F.Desc → List ℕ)
    (hc0 : ∀ n, ∀ d ∈ (setup n).support, (choices₀ n d).length = m n)
    (hc1 : ∀ n, ∀ d ∈ (setup n).support, (choices₁ n d).length = m n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (choices₀ n d) coins))
      (fun (D : ℕ → (d : F.Desc) → List Bool × List (List Bool) → Game) n =>
        (setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (choices₁ n d) coins))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeExpReceiverKeysConcreteError (m n) n) := by
  intro n _ D _
  let mid : Game :=
    (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        (PMF.uniformOfFintype (Fin (m n) → ZMod (F.order d))).bind fun r =>
          D n d (uWord, List.ofFn fun i : Fin (m n) => F.encode d (r i • F.generator d))
  have hhop (choices : F.Desc → List ℕ) (hc : ∀ d ∈ (setup n).support, (choices d).length = m n) :
      Game.advantage
        ((setup n).bind fun d =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).bind fun coins =>
              D n d (uWord, opeExpReceiverKeys F d uWord (choices d) coins))
        mid ≤ ((m n : ℝ≥0) / 2 ^ n) := by
    refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
    peel_binds
    let u := (a : ZMod (F.order d)) • F.generator d
    have hcl := Game.advantage_bind_le_of_closeTo
      (closeTo_opeExpReceiverKeys_len F n d u (choices d) (hc d hd))
      (fun pk0s => D n d (F.encode d u, pk0s))
    simpa [PMF.bind_map, Function.comp_def, u] using hcl
  game_trans mid using [hhop (choices₀ n) (hc0 n), hhop (choices₁ n) (hc1 n)]
  refine le_of_eq ?_
  rw [← add_div]
  unfold opeExpReceiverKeysConcreteError
  congr 1
  push_cast
  ring

/-! ### Section 2: Plain-model finite-control reduction bounds and asymptotic recovery -/

/-- Concrete two-stage finite-control admissibility predicate for `OPEExpSenderAdversary`:
separately constrains tape count, control-state cardinality, and halting step profile
on `choose` and `guess` via `Encryption.StageControlProfile`. -/
@[expose] def WithinOPEExpControl {F : PrimeOrderGroupFamily} (n : ℕ)
    (B : Encryption.StageControlProfile) (A : OPEExpSenderAdversary F) : Prop :=
  WithinControlProfile (encProd encUnary F.encDesc) encOPEExpSenderChoice n B.choose
      (fun p => A.choose p.1 p.2) ∧
    WithinControlProfile (encOPEExpSenderGuessIn F) encBool n B.guess
      (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctRows)

/-- Extract polynomially bounded `Encryption.StageControlProfile` realizations for both stages of
any uniform strict-PPT `OPEExpSenderAdversary`. -/
theorem OPEExpSenderAdversary.IsPPT.exists_withinOPEExpControl {F : PrimeOrderGroupFamily}
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinOPEExpControl n B A := by
  rw [OPEExpSenderAdversary.isPPT_iff] at hA
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- Concrete plain-model `OPEExpSenderPrivacy` advantage bound parameterized by DDH error `εDDH`,
expected inverse group order `invOrderExp`, row count `m`, row width `t`, mask degree `dR`, and
security parameter `n`. -/
@[expose] noncomputable def opeExpConcreteError (εDDH invOrderExp : ℝ≥0)
    (m t dR n : ℕ) : ℝ≥0 :=
  εDDH + ((t + 1 : ℕ) : ℝ≥0) * invOrderExp +
    ((2 + 7 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Order-bounded concrete plain-model `OPEExpSenderPrivacy` advantage bound using minimum group
order `qMin` (with `t ≤ qMin`) in place of an expected-inverse-order `tsum`. -/
@[expose] noncomputable def opeExpOrderConcreteError (εDDH : ℝ≥0) (qMin m t dR n : ℕ) : ℝ≥0 :=
  εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n

/-- Sufficient parameter-regime condition ensuring
`opeExpOrderConcreteError εDDH qMin m t dR n < 1`: `4 ≤ qMin`, `εDDH ≤ 1 / 2`, and
`4 * (2 + 7 * (m * (t - 1)) + 2 * dR) < 2 ^ n`. -/
theorem opeExpOrderConcreteError_lt_one_of_bounds {εDDH : ℝ≥0} {qMin m t dR n : ℕ}
    (hq : 4 ≤ qMin) (hε : εDDH ≤ 1 / 2)
    (hpow : 4 * (2 + 7 * (m * (t - 1)) + 2 * dR) < 2 ^ n) :
    opeExpOrderConcreteError εDDH qMin m t dR n < 1 := by
  have hinv : (qMin : ℝ≥0)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast hq
  have hsamp : ((2 + 7 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n < 1 / 4 := by
    rw [div_lt_div_iff₀ (pow_pos (by norm_num) n) (by norm_num)]
    simpa [mul_one, mul_comm] using (by exact_mod_cast hpow :
      (4 : ℝ≥0) * ((2 + 7 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n)
  unfold opeExpOrderConcreteError
  calc
    εDDH + (qMin : ℝ≥0)⁻¹ + ((2 + 7 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n
      < 1 / 2 + 1 / 4 + 1 / 4 := add_lt_add_of_le_of_lt (add_le_add hε hinv) hsamp
    _ = 1 := by norm_num

/-- Adversary-independent pre-sampled values drawn in the intermediate stage of the finite-control
`opeExpToDDHDistinguisher` decomposition. -/
private structure OPEExpPreData where
  /-- Word-encoded DDH rerandomization pairs `(vᵢ, wᵢ)`. -/
  ddhWords : List (List Bool × List Bool)
  /-- Sender masking polynomial tail coefficients `rTail`. -/
  rTail : List ℕ
  /-- Chosen-slot ElGamal encryption exponents `tChosen`. -/
  tChosen : List ℕ

/-- Canonical encoding for `OPEExpPreData`. -/
private enc_structure encOPEExpPreData : OPEExpPreData where
  ddhWords : (encList (encProd encBits encBits)),
  rTail : (encList encNat),
  tChosen : (encList encNat)

private noncomputable def opeExpSampPre (F : PrimeOrderGroupFamily) (dR m t : ℕ → ℕ)
    (x : F.DDHInput) : ProbComp OPEExpPreData := do
  let ddhPairs ← OracleComp.replicate (m x.secParam * (t x.secParam - 1))
    (F.ddhFixedURerandomizeComp x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
  let ddhWords := ddhPairs.map fun p =>
    (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)
  return ⟨ddhWords, rTail, tChosen⟩

private theorem eval_opeExpToDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (x : F.DDHInput) :
    ProbComp.eval (opeExpToDDHDistinguisher F dP k dR m t A x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (do
        let ch ← A.choose x.secParam x.groupParameters
        let pre ← opeExpSampPre F dR m t x
        let ctRows := opeExpEmbedDDHPairs F x.groupParameters (t x.secParam) ch pre.rTail
          pre.tChosen pre.ddhWords
        let bit ← A.guess x.secParam x.groupParameters ch.state
          (F.encode x.groupParameters x.leftPublic) ctRows
        return OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) (t x.secParam) ch &&
          bit) := by
  unfold opeExpToDDHDistinguisher opeExpToSingleSecretMultiDDH
    PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher opeExpSampPre
  simp only [ProbComp.eval_bind]
  pmf_swap with ch
  peel_binds
  by_cases hv : OPEExpValid (dP x.secParam) (k x.secParam) (m x.secParam) (t x.secParam) ch
  · simp only [hv, Bool.true_and, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_pure]
  · simp only [hv, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

/-- **Finite-control reduction overhead for `opeExpToDDHDistinguisher`:** there exist fixed
machine-dimension and polynomial-step constants `(kGlue, sGlue, c, d)` (depending only on `F` and
parameter schedules `dP, k, dR, m, t`, never on `n` or the adversary `A`) lifting every two-stage
`WithinOPEExpControl` adversary `A` to `PrimeOrderGroupFamily.WithinDDHControl` on
`opeExpToDDHDistinguisher` with profile
`Encryption.twoStageWrapperControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    {dP k dR m t : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : Encryption.StageControlProfile)
      (A : OPEExpSenderAdversary F),
      WithinOPEExpControl n B A →
      PrimeOrderGroupFamily.WithinDDHControl F n
        (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
        (opeExpToDDHDistinguisher F dP k dR m t A) := by
  have hpair : IsPPTOn F.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
        F.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    F.isPPTOn_encode_ddhFixedURerandomizeComp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hprog : IsPPTOn F.encDDHInput encOPEExpPreData (fun x => do
      let ddhWords ← OracleComp.replicate (m x.secParam * (t x.secParam - 1))
        ((fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
          F.ddhFixedURerandomizeComp x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared)
      let rTail ← OracleComp.replicate (dR x.secParam) (F.sampleExp x.secParam x.groupParameters)
      let tChosen ← OracleComp.replicate (m x.secParam) (F.sampleExp x.secParam x.groupParameters)
      return ⟨ddhWords, rTail, tChosen⟩) := by
    realize_ppt
  have hsamp : IsPPTOn F.encDDHInput encOPEExpPreData (opeExpSampPre F dR m t) :=
    hprog.congr fun x => by simp [opeExpSampPre, OracleComp.replicate_map, bind_map_left]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := Encryption.exists_twoStage_controlTime
    (encX := F.encDDHInput) (encΓ := encOPEExpPreData) (encOut := encBool)
    (encI₁ := encProd encUnary F.encDesc) (encC₁ := encOPEExpSenderChoice)
    (encI₂ := encOPEExpSenderGuessIn F) (encC₂ := encBool)
    (prep₁ := fun x : F.DDHInput => (x.secParam, x.groupParameters)) (by realize_ppt)
    (hsamp.preprocess (input := encProd F.encDDHInput encOPEExpSenderChoice)
      (prepare := Prod.fst) (by fun_prop))
    (prep₂ := fun w : (F.DDHInput × OPEExpSenderChoice) × OPEExpPreData =>
      ({ secParam := w.1.1.secParam,
         desc := w.1.1.groupParameters,
         state := w.1.2.state,
         senderKey := F.encode w.1.1.groupParameters w.1.1.leftPublic,
         ctRows := opeExpEmbedDDHPairs F w.1.1.groupParameters (t w.1.1.secParam) w.1.2
           w.2.rTail w.2.tChosen w.2.ddhWords } : OPEExpSenderGuessIn F))
    (by realize_ppt)
    (post := fun w : ((F.DDHInput × OPEExpSenderChoice) × OPEExpPreData) × Bool =>
      OPEExpValid (dP w.1.1.1.secParam) (k w.1.1.1.secParam) (m w.1.1.1.secParam)
        (t w.1.1.1.secParam) w.1.1.2 && w.2)
    (by realize_ppt)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A ⟨hchoose, hguess⟩ => ?_⟩
  exact (hwrap n B (fun p => A.choose p.1 p.2)
    (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctRows)
    hchoose hguess).congr fun x => (eval_opeExpToDDHDistinguisher_eq F dP k dR m t A x).symm

/-- **Concrete plain-model exponent-domain semi-honest OPE sender privacy (general setup):**
an original standalone formalization in this library's `PrimeOrderGroupFamily` /
`WithinOPEExpControl` framework following Naor–Pinkas (STOC 1999; SICOMP 2006), without claiming
a cited theorem locator. There exist constants `(kGlue, sGlue, c, d)` (independent of `setup`,
`εDDH`, `n`, and the adversary) such that under single-stage finite-control DDH security
`PrimeOrderGroupFamily.WithinDDHControl`, every `WithinOPEExpControl` semi-honest receiver
adversary has advantage at most
`opeExpConcreteError (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
(∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal (m n) (t n) (dR n) n`. -/
theorem opeExpSender_indistinguishableWithin_of_control (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F) εDDH →
        Game.IndistinguishableWithin
          (opeExpSenderRealGame F setup dP k dR m t)
          (opeExpSenderIdealGame F setup dP k dR m t)
          WithinOPEExpControl
          (fun n B => opeExpConcreteError
            (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
            (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal
            (m n) (t n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_opeExpToDDHDistinguisher F hdP hk hdR hm ht
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup εDDH} hDDH n B A hA => ?_⟩
  have h1 := advantage_opeExpSenderPrivacy_le F setup dP k dR m t A n (hdeg n)
  have h2 := hDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (opeExpToDDHDistinguisher F dP k dR m t A) (hmap n B A hA)
  exact h1.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)

/-- **Concrete plain-model exponent-domain semi-honest OPE sender privacy (order-bounded setup):**
an original standalone formalization in this library's framework following Naor–Pinkas (STOC 1999;
SICOMP 2006), without claiming a cited theorem locator. Replaces the expected-inverse-order `tsum`
by `(qMin n)⁻¹` (`opeExpOrderConcreteError`) whenever all descriptors in `(setup n).support` have
order at least `qMin n` with `0 < qMin n` and `t n ≤ qMin n`, with reduction constants
`(kGlue, sGlue, c, d)` hoisted outside `setup`, `qMin`, and `εDDH`. -/
theorem opeExpSender_indistinguishableWithin_of_control_of_order_ge (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {setup : ℕ → PMF F.Desc} (qMin : ℕ → ℕ)
        (_hq : ∀ n, 0 < qMin n) (_htq : ∀ n, t n ≤ qMin n)
        (_hge : ∀ n, ∀ desc ∈ (setup n).support, qMin n ≤ F.order desc)
        {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F) εDDH →
        Game.IndistinguishableWithin
          (opeExpSenderRealGame F setup dP k dR m t)
          (opeExpSenderIdealGame F setup dP k dR m t)
          WithinOPEExpControl
          (fun n B => opeExpOrderConcreteError
            (εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B))
            (qMin n) (m n) (t n) (dR n) n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_opeExpToDDHDistinguisher F hdP hk hdR hm ht
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {setup} qMin hq htq hge {εDDH} hDDH n B A hA => ?_⟩
  have h1 := advantage_opeExpSenderPrivacy_le_of_le F setup dP k dR m t A n (hdeg n)
    fun desc hmem => (htq n).trans (hge n desc hmem)
  have h2 := hDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
    (opeExpToDDHDistinguisher F dP k dR m t A) (hmap n B A hA)
  have hord : (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal ≤ (qMin n : ℝ≥0)⁻¹ := by
    have _ := hq n
    have htsum : ∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹ ≤ (qMin n : ℝ≥0∞)⁻¹ :=
      Cslib.Probability.PMF.tsum_mul_le_of_support (setup n) fun desc hmem => by
        gcongr
        exact_mod_cast hge n desc hmem
    ennreal_to_nnreal using htsum
  exact h1.trans (add_le_add (add_le_add h2 hord) le_rfl)

/-- **Concrete-to-asymptotic recovery for plain-model semi-honest OPE sender privacy:** an original
standalone formalization in this library's framework following Naor–Pinkas (STOC 1999; SICOMP
2006), without claiming a cited theorem locator. Single-stage finite-control `DDH` security
(`PrimeOrderGroupFamily.WithinDDHControl F`) that is negligible for every polynomially bounded
single-stage `ControlProfile` implies full asymptotic semi-honest `OPEExpSenderPrivacy`
(`DDH.opeExpSenderPrivacy`). -/
theorem ddh_opeExpSenderPrivacy_of_controlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {dP k dR m t : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m t :=
  DDH.opeExpSenderPrivacy (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)
    hdP hk hdR hm ht hdeg

/-! ### Section 3: Certified concrete sharpness and necessity separations -/

/-- OT-hybrid distinguisher testing whether the first two evaluation coordinates agree:
`vals.getD 0 0 = vals.getD 1 0`. -/
@[expose] noncomputable def opeOTHybridLowDegDistinguisher : List ℕ → Game :=
  fun vals => PMF.pure (decide (vals.getD 0 0 = vals.getD 1 0))

/-- **Certified concrete sharpness of the OT-hybrid degree requirement `dP * k ≤ dR`:** an
original standalone concrete bound in this library's framework at `dP = 1, k = 1, dR = 0`
(`pCoeffs = [0, 1]`, `sTail = [1]`, `pts = [1, 2]`), separating the semi-honest OT-hybrid real
and simulated receiver views with exact distinguishing advantage `1` for every
`PrimeOrderGroupFamily`, every descriptor `d`, every secret `α`, and every `n`. -/
theorem advantage_opeOTHybridLowDeg_eq_one (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (α : ℕ) :
    Game.advantage
      ((ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [[0], [0]]
        [0, 0])).bind opeOTHybridLowDegDistinguisher)
      ((ProbComp.eval (opeSimEvalView F n d 0 [1, 2]
        (opePolyEvalNat (F.order d) [0, 1] α))).bind opeOTHybridLowDegDistinguisher) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  have hreal_eq : ProbComp.eval (opeOTHybridReceiverView F n d 0 [0, 1] α [1] [1, 2] [[0], [0]]
        [0, 0]) =
      PMF.pure [opePolyEvalNat q (α :: [1]) 1, opePolyEvalNat q (α :: [1]) 2] := by
    simp [opeOTHybridReceiverView, opeSenderRespond, opeBuildChaffRows, opeSenderEvalRows,
      opeSelectOT, opeEvalPointNat, opePolyEvalNat, q]
  have hsim_eq :
      ProbComp.eval (opeSimEvalView F n d 0 [1, 2] (opePolyEvalNat q [0, 1] α)) =
        PMF.pure [opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1,
          opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2] := by
    simp [opeSimEvalView, q]
  have hne : opePolyEvalNat q (α :: [1]) 1 ≠ opePolyEvalNat q (α :: [1]) 2 := by
    intro heq
    have hcast := congrArg (Nat.cast : ℕ → ZMod q) heq
    simp only [opePolyEvalNat_cast_eq, opePolyOfList, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero,
      add_zero] at hcast
    have h10 : (1 : ZMod q) = 0 := by linear_combination -hcast
    exact one_ne_zero h10
  have heq_sim : opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 1 =
      opePolyEvalNat q [opePolyEvalNat q [0, 1] α] 2 := by
    simp [opePolyEvalNat]
  rw [hreal_eq, hsim_eq]
  simp [opeOTHybridLowDegDistinguisher, Game.advantage, Game.succProbability, hne, heq_sim]

/-- Refutes concrete semi-honest OT-hybrid `IndistinguishableWithin` at `dR = 0 < dP * k = 1 * 1`
for every error bound `< 1`. -/
theorem not_opeOTHybridSenderPrivacy_indistinguishableWithin_of_maskDeg_zero
    (F : PrimeOrderGroupFamily) (d : F.Desc) (α : ℕ) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeOTHybridReceiverView F m d 0 [0, 1] α [1] [1, 2] [[0], [0]]
          [0, 0])).bind D)
      (fun (D : List ℕ → Game) m =>
        (ProbComp.eval (opeSimEvalView F m d 0 [1, 2]
          (opePolyEvalNat (F.order d) [0, 1] α))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 () opeOTHybridLowDegDistinguisher trivial
    (by simpa [advantage_opeOTHybridLowDeg_eq_one] using hε)

/-- Full `(k + 1)`-row chaff-table distinguisher for row width `t`: checks whether any of the
`t ^ (k + 1)` slot selections on the first `k + 1` rows of `pts` interpolates at `0` modulo `q` to
`α₀ % q`. -/
@[expose] noncomputable def opeFullChaffLagrangeDistinguisher (q t k α₀ : ℕ) (pts : List ℕ) :
    List (List ℕ) → Game :=
  fun tbl => PMF.pure <| decide <| ∃ mask : Fin (k + 1) → Fin t,
    opeInterpolateZeroNat q (pts.take (k + 1))
      (List.ofFn fun i : Fin (k + 1) => (tbl.getD i.val []).getD (mask i).val 0) = α₀ % q

private theorem opeInterpolateZeroNat_ofFn_cast {q : ℕ} (pts : List ℕ) {n : ℕ}
    (hlen : pts.length = n) (f : Fin n → ℕ) :
    ((opeInterpolateZeroNat q pts (List.ofFn f) : ℕ) : ZMod q) =
      ∑ i : Fin n,
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts (pts[i.val]'(by omega)) 0 : ZMod q) *
          (f i : ZMod q) := by
  subst hlen
  rw [opeInterpolateZeroNat, foldl_opeInterpolate_cast, Nat.cast_zero, zero_add, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi₁ _ => by simp

private noncomputable def opePrefixEquiv {k : ℕ} {pts : List ℕ} (hcard : k + 1 ≤ pts.length) :
    Fin (k + 1) ≃ ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) :=
  Equiv.ofBijective
    (fun i => ⟨Fin.castLE hcard i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => Fin.castLE_injective hcard (Subtype.ext_iff.mp h), fun ⟨_, hy⟩ =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      ⟨i, Subtype.ext hi⟩⟩

private theorem opePrefixEquiv_val {k : ℕ} {pts : List ℕ} (hcard : k + 1 ≤ pts.length)
    (i : Fin (k + 1)) : (opePrefixEquiv hcard i).val.val = i.val := rfl

private noncomputable def opeLagrangeZModPred {q t k : ℕ} (α₀ : ℕ) (pts : List ℕ)
    (hcard : k + 1 ≤ pts.length)
    (tbl : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → Fin t → ZMod q) :
    Bool :=
  decide (∃ mask : Fin (k + 1) → Fin t,
    ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
        ((pts.take (k + 1))[i.val]'(by rw [List.length_take_of_le hcard]; exact i.isLt)) 0 :
          ZMod q) *
        tbl (opePrefixEquiv hcard i) (mask i) = (α₀ : ZMod q))

private theorem opeFullChaffLagrangeDistinguisher_eq_zmod {q t k α₀ : ℕ} [Fact q.Prime]
    {pts : List ℕ} (hcard : k + 1 ≤ pts.length) (tbl : List (List ℕ)) :
    opeFullChaffLagrangeDistinguisher q t k α₀ pts tbl =
      PMF.pure (opeLagrangeZModPred (t := t) α₀ pts hcard fun i (j : Fin t) =>
        ((tbl.getD i.val.val []).getD j.val 0 : ZMod q)) := by
  simp only [opeFullChaffLagrangeDistinguisher, opeLagrangeZModPred]
  refine congrArg PMF.pure (Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    refine exists_congr fun mask => ?_
    rw [← Nat.mod_eq_of_lt (opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos _ _),
      ← Nat.mod_eq_of_lt (Nat.mod_lt α₀ (Fact.out : q.Prime).pos),
      ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_mod,
      opeInterpolateZeroNat_ofFn_cast (pts.take (k + 1)) (List.length_take_of_le hcard)]
    refine iff_of_eq (congrArg (· = (α₀ : ZMod q)) (Finset.sum_congr rfl fun i _ => ?_))
    rw [opePrefixEquiv_val hcard i]))

private theorem bind_opeFullChaffLagrangeDistinguisher_eq_zmod
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {t k α α₀ : ℕ} {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length) :
    (((ProbComp.eval (opeReceiverPrepare F n d t k α pts)).map Prod.snd).bind
        (opeFullChaffLagrangeDistinguisher (F.order d) t k α₀ pts)) =
      ((ProbComp.eval (opeReceiverPrepare F n d t k α pts)).map fun res
          (i : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length))) (j : Fin t) =>
        ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind
        (fun tbl => PMF.pure (opeLagrangeZModPred α₀ pts hcard tbl)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ =>
    opeFullChaffLagrangeDistinguisher_eq_zmod (q := F.order d) hcard _

private theorem opeLagrange_sum_poly_eq {q k α : ℕ} [Fact q.Prime] {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup)
    (sTail : List ℕ) (hsLen : sTail.length = k) :
    ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1))
        ((pts.take (k + 1))[i.val]'(by rw [List.length_take_of_le hcard]; exact i.isLt)) 0 :
          ZMod q) *
        (opePolyOfList q (α :: sTail)).eval (pts[i.val]'(by omega) : ZMod q) = (α : ZMod q) := by
  let pts' := pts.take (k + 1)
  have hpts'_len : pts'.length = k + 1 := List.length_take_of_le hcard
  have h0 := PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hpts
    (f := opePolyOfList q (α :: sTail)) (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr ((natDegree_opePolyOfList_le q _).trans_lt (by
        simp [hsLen]; omega)))) 0
  have hsum_eq : (pts'.map fun j => (PrimeOrderGroupFamily.lagrangeWeightNat q pts' j 0 : ZMod q) *
      (opePolyOfList q (α :: sTail)).eval (j : ZMod q)).sum = ∑ i : Fin (k + 1),
      (PrimeOrderGroupFamily.lagrangeWeightNat q pts' (pts'[i.val]'(by omega)) 0 : ZMod q) *
        (opePolyOfList q (α :: sTail)).eval (pts[i.val]'(by omega) : ZMod q) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp [hpts'_len]) fun _ _ _ => by
      simp [pts', -List.ofFn_succ])
  rw [← hsum_eq, ← h0]
  simp [opePolyOfList]

private noncomputable def opeLagrangePolyTest {q t k : ℕ} (ht : 0 < t) (α₀ α : ℕ) (pts : List ℕ)
    (hcard : k + 1 ≤ pts.length) (sTail : List ℕ)
    (u : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → Fin (t - 1) → ZMod q)
    (choices : List ℕ) : Bool :=
  opeLagrangeZModPred α₀ pts hcard fun i =>
    opeInsertSlot ht (choices.getD i.val.val 0)
      ((opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q)) (u i)

private theorem opeLagrangePolyTest_self {q t k α : ℕ} [Fact q.Prime] (ht : 0 < t) {pts : List ℕ}
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup)
    (sTail : List ℕ) (hsLen : sTail.length = k)
    (u : ↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) → Fin (t - 1) → ZMod q)
    (choices : List ℕ) (hch : ∀ i : Fin (k + 1), choices.getD i.val 0 < t) :
    opeLagrangePolyTest (q := q) ht α α pts hcard sTail u choices = true := by
  refine decide_eq_true ⟨fun i => ⟨choices.getD i.val 0, hch i⟩,
    (Finset.sum_congr rfl fun x _ => ?_).trans
      (opeLagrange_sum_poly_eq (α := α) hcard hpts sTail hsLen)⟩
  have hx := hch x
  simp only [opeInsertSlot, opePrefixEquiv_val hcard x, Fin.getElem_fin,
    Nat.min_eq_left (by omega : choices.getD x.val 0 ≤ t - 1), lt_irrefl, ↓reduceDIte]

private theorem opeInsertSlot_ne_eq {α : Type*} {t : ℕ} (ht : 0 < t) {c : ℕ} (hc : c < t)
    (y : α) (cs : Fin (t - 1) → α) {j : Fin t} (hne : j.val ≠ c) :
    opeInsertSlot ht c y cs j =
      cs ⟨if j.val < c then j.val else j.val - 1, by have := j.isLt; split_ifs <;> omega⟩ := by
  by_cases hlt : j.val < c
  · simp [opeInsertSlot, Nat.min_eq_left (by omega : c ≤ t - 1), hlt]
  · simp [opeInsertSlot, Nat.min_eq_left (by omega : c ≤ t - 1), hlt, hne]

private theorem succProbability_opeLagrangeZMod_uniform_le {q t k α₀ α₁ : ℕ} [Fact q.Prime]
    (ht : 0 < t) {pts : List ℕ} (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup) (hne : (α₀ : ZMod q) ≠ α₁)
    (sTail : List ℕ) (hsLen : sTail.length = k) (choices : List ℕ)
    (hch : ∀ i : Fin (k + 1), choices.getD i.val 0 < t) :
    let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
    Game.succProbability ((PMF.uniformOfFintype (I → Fin (t - 1) → ZMod q)).map fun u =>
      opeLagrangePolyTest ht α₀ α₁ pts hcard sTail u choices) ≤
        ((t ^ (k + 1) - 1 : ℕ) : ℝ≥0) / q := by
  intro I
  let mask₀ : Fin (k + 1) → Fin t := fun i => ⟨choices.getD i.val 0, hch i⟩
  let lam (i : Fin (k + 1)) : ZMod q :=
    PrimeOrderGroupFamily.lagrangeWeightNat q (pts.take (k + 1)) (pts[i.val]'(by omega)) 0
  let v (i : Fin (k + 1)) := (opePolyOfList q (α₁ :: sTail)).eval (pts[i.val]'(by omega) : ZMod q)
  let S (u : I → Fin (t - 1) → ZMod q) (mask : Fin (k + 1) → Fin t) : ZMod q :=
    ∑ i, lam i * opeInsertSlot ht (mask₀ i).val (v i) (u (opePrefixEquiv hcard i)) (mask i)
  let μ := PMF.uniformOfFintype (I → Fin (t - 1) → ZMod q)
  have hsum := Cslib.Probability.PMF.sum_exists_eq_true_bind_le (β := ↥(Finset.univ.erase mask₀))
    μ (fun u mask => decide (S u mask.val = α₀))
    (fun u => opeLagrangePolyTest ht α₀ α₁ pts hcard sTail u choices) fun u hu => by
      obtain ⟨mask, hm⟩ := by simpa [opeLagrangePolyTest, opeLagrangeZModPred] using hu
      have hm' : S u mask = α₀ := (Finset.sum_congr rfl fun i _ => by
        simp [mask₀, lam, v, opePrefixEquiv_val hcard i]).trans hm
      exact ⟨⟨mask, Finset.mem_erase.mpr ⟨fun heq => hne.symm
        ((opeLagrange_sum_poly_eq hcard hpts sTail hsLen).symm.trans ((Finset.sum_congr rfl
          fun i _ => by simp [opeInsertSlot, Nat.min_eq_left
            (Nat.le_sub_one_of_lt (mask₀ i).isLt), lam, v]).symm.trans (heq ▸ hm'))),
        Finset.mem_univ _⟩⟩, decide_eq_true hm'⟩
  have hsum' := hsum.trans (Finset.sum_le_sum fun mask _ => show
      (μ.bind fun u => PMF.pure (decide (S u mask.val = α₀))) true ≤ (q : ℝ≥0∞)⁻¹ from by
    by_cases hnz : ∃ i : Fin (k + 1), mask.val i ≠ mask₀ i ∧ lam i ≠ 0
    · obtain ⟨i₀, hne₀, hlam₀⟩ := hnz
      let s₀ : Fin (t - 1) := ⟨if (mask.val i₀).val < (mask₀ i₀).val then (mask.val i₀).val
        else (mask.val i₀).val - 1, by
          have := Fin.val_ne_of_ne hne₀
          split_ifs <;> omega⟩
      let shift (z : ZMod q) := Equiv.piCongrRight fun x : I => Equiv.piCongrRight fun r =>
        if x = opePrefixEquiv hcard i₀ ∧ r = s₀ then Equiv.addRight z else Equiv.refl _
      have hshift (u) (z : ZMod q) : S (shift z u) mask.val = S u mask.val + lam i₀ * z := by
        rw [show lam i₀ * z = ∑ i : Fin (k + 1), if i = i₀ then lam i₀ * z else 0 by simp]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_add_distrib ..)
        by_cases hi : i = i₀
        · simp [hi, opeInsertSlot_ne_eq ht (mask₀ i₀).isLt _ _ (Fin.val_ne_of_ne hne₀),
            shift, s₀, mul_add]
        · simp [hi, shift, (opePrefixEquiv hcard).injective.ne hi]
      rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) μ, congrArg (PMF.bind _) (funext fun z =>
        (by relabel_uniform (shift z) : PMF.uniformOfFintype _ = (PMF.uniformOfFintype _).map _))]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, id_eq]
      rw [PMF.bind_comm, PMF.bind_apply]
      refine le_of_eq <| (tsum_congr fun u => congrArg (μ u * ·) (?_ : _ = (q : ℝ≥0∞)⁻¹)).trans
        (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
      rw [← Function.comp_def PMF.pure, PMF.bind_pure_comp, show
        (fun z => decide (S (shift z u) mask.val = α₀)) = fun z =>
          decide (z = (lam i₀)⁻¹ * ((α₀ : ZMod q) - S u mask.val)) from funext fun z =>
            decide_eq_decide.mpr (by
              rw [hshift, add_comm, ← eq_sub_iff_add_eq, ← eq_inv_mul_iff_mul_eq₀ hlam₀]),
        PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
    · simp only [show ∀ u, decide (S u mask.val = α₀) = false from fun u => decide_eq_false fun
        heq => hne (heq.symm.trans <| (Finset.sum_congr rfl fun i _ => by
          by_cases hmi : mask.val i = mask₀ i
          · simp [hmi, opeInsertSlot, Nat.min_eq_left (Nat.le_sub_one_of_lt (mask₀ i).isLt), lam, v]
          · simp [lam, not_not.mp fun hl => hnz ⟨i, hmi, hl⟩]).trans
          (opeLagrange_sum_poly_eq hcard hpts sTail hsLen)), PMF.bind_const, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, zero_le])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← div_eq_mul_inv] at hsum'
  ennreal_to_nnreal [Game.succProbability, PMF.map, Function.comp_def] using hsum'

/-- **Quantitative `k + 1`-row chaff-table separation (an original standalone sharpening of
`opeChaffTable_full_ne_of_ne`):** for any row width `0 < t`, any `pts` whose first `k + 1`
coordinates are distinct modulo `q = F.order d`, and distinct secrets `(α₀ : ZMod q) ≠ α₁`,
`opeFullChaffLagrangeDistinguisher` achieves distinguishing advantage at least
`1 - (t ^ (k + 1) - 1) / q - ((t - 1) * (k + 1)) / 2 ^ n`. -/
theorem advantage_opeChaffTable_full_ge (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t k α₀ α₁ : ℕ} {pts : List ℕ} (ht : 0 < t)
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (1 : ℝ≥0) - ((t ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
        (((t - 1) * (k + 1) : ℕ) : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (((ProbComp.eval (opeReceiverPrepare F n d t k α₀ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) t k α₀ pts))
        (((ProbComp.eval (opeReceiverPrepare F n d t k α₁ pts)).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (F.order d) t k α₀ pts)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
  let g (α : ℕ) : Game :=
    ((ProbComp.eval (opeReceiverPrepare F n d t k α pts)).map Prod.snd).bind
      (opeFullChaffLagrangeDistinguisher q t k α₀ pts)
  have hchSup : ∀ choices ∈ (ProbComp.eval (OracleComp.replicate pts.length
      (ProbComp.sampleModIndex (n + t) t))).support,
      ∀ i : Fin (k + 1), choices.getD i.val 0 < t := fun choices hc i => by
    obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := choices) (by omega),
      Option.getD_some]
    exact ProbComp.lt_of_mem_support_sampleModNat ht
      (by simpa only [ProbComp.sampleModIndex_eq_sampleModNat _ ht] using
        hmem _ (List.getElem_mem (l := choices) (n := i.val) (by omega)))
  have hdecomp (α : ℕ) : g α = (ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).bind
      fun sTail => (ProbComp.eval (OracleComp.replicate pts.length
        (OracleComp.replicate (t - 1) (F.sampleExp n d)))).bind fun rows =>
        (ProbComp.eval (OracleComp.replicate pts.length
          (ProbComp.sampleModIndex (n + t) t))).bind fun choices =>
          PMF.pure (opeLagrangePolyTest ht α₀ α pts hcard sTail
            (fun i r => ((rows.getD i.val.val []).getD r.val 0 : ZMod q)) choices) := by
    rw [show g α = _ from bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d hcard,
      opeChaffTable_restrict_eq_bind F n d ht I]
    simp only [pmf_norm, Function.comp_def]
    rfl
  have h0 : Game.succProbability (g α₀) = 1 := by
    rw [hdecomp α₀]
    refine (congrArg Game.succProbability ((PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s hs => (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
        (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun choices hc => by
          rw [opeLagrangePolyTest_self ht hcard hpts s
            ((ProbComp.mem_support_replicate_iff _ _ _).mp hs).1 _ choices
            (hchSup choices hc)]).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _))).trans (by simp [Game.succProbability])
  have h1 : Game.succProbability (g α₁) ≤
      ((t ^ (k + 1) - 1 : ℕ) : ℝ≥0) / q + (((t - 1) * (k + 1) : ℕ) : ℝ≥0) / 2 ^ n := by
    let f (sTail : List ℕ) (u : I → Fin (t - 1) → ZMod q) : Game :=
      (ProbComp.eval (OracleComp.replicate pts.length
        (ProbComp.sampleModIndex (n + t) t))).bind fun choices =>
        PMF.pure (opeLagrangePolyTest ht α₀ α₁ pts hcard sTail u choices)
    have hadv₁ : Game.advantage (g α₁) ((ProbComp.eval (OracleComp.replicate k
        (F.sampleExp n d))).bind fun sTail => (PMF.uniformOfFintype (I → Fin (t - 1) → ZMod q)).bind
          (f sTail)) ≤ (((t - 1) * (k + 1) : ℕ) : ℝ≥0) / 2 ^ n := by
      rw [hdecomp α₁]
      peel_binds
      simpa [PMF.bind_map, Function.comp_def, I, Finset.card_image_of_injective _
        (Fin.castLE_injective hcard), Finset.card_fin, Nat.mul_comm, f] using
        Game.advantage_bind_le_of_closeTo (closeTo_project_replicate_chaffRows F n d I) (f sTail)
    refine (Game.succProbability_le_add_of_advantage_le hadv₁).trans (add_le_add
      (Game.succProbability_bind_le_of_support _ _ fun sTail hsTail => ?_) le_rfl)
    rw [PMF.bind_comm]
    refine Game.succProbability_bind_le_of_support _ _ fun choices hc => ?_
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using
      succProbability_opeLagrangeZMod_uniform_le ht hcard hpts hne sTail
        ((ProbComp.mem_support_replicate_iff _ _ _).mp hsTail).1 choices (hchSup choices hc)
  exact tsub_le_iff_right.mpr <| tsub_le_iff_right.mpr <| (h0.symm.trans_le
    ((Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add h1 le_rfl))).trans_eq
    (by ring)

/-- Refutes concrete local receiver `IndistinguishableWithin` when the inspected index set `I`
equals the first `k + 1` coordinates (`pts.length ≥ k + 1`, violating `I.card ≤ k`), the first
`k + 1` coordinates of `pts` are distinct modulo `F.order d`, and
`ε < 1 - (t ^ (k + 1) - 1) / q - ((t - 1) * (k + 1)) / 2 ^ n`. -/
theorem not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {t k α₀ α₁ : ℕ} {pts : List ℕ}
    (ht : 0 < t)
    (hcard : k + 1 ≤ pts.length)
    (hpts : ((pts.take (k + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d)))
    {ε : ℝ≥0}
    (hε : ε < (1 : ℝ≥0) - ((t ^ (k + 1) - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) -
      (((t - 1) * (k + 1) : ℕ) : ℝ≥0) / 2 ^ n) :
    let I : Finset (Fin pts.length) := Finset.univ.image (Fin.castLE hcard)
    ¬ Game.IndistinguishableWithin
      (fun (D : (I → Fin t → ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d t k α₀ pts)).map fun res (i : I) (j : Fin t) =>
          ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind D)
      (fun (D : (I → Fin t → ZMod (F.order d)) → Game) m =>
        ((ProbComp.eval (opeReceiverPrepare F m d t k α₁ pts)).map fun res (i : I) (j : Fin t) =>
          ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) := by
  dsimp only
  let D : (↥(Finset.univ.image (Fin.castLE hcard) : Finset (Fin pts.length)) →
      Fin t → ZMod (F.order d)) → Game :=
    fun tbl => PMF.pure (opeLagrangeZModPred α₀ pts hcard tbl)
  refine Game.IndistinguishableWithin.not_of_lt n () D trivial ?_
  rw [← bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d (α := α₀) hcard,
    ← bind_opeFullChaffLagrangeDistinguisher_eq_zmod F n d (α := α₁) hcard]
  exact hε.trans_le (advantage_opeChaffTable_full_ge F n d ht hcard hpts hne)

/-- Fixed valid input choice for plain-model fixed-group separation (`dP = 1, k = 0, dR = 0,
m = 1, t = 2`): `P(y) = y`, `α = 0`, `pts = [1]`, `chaffRows = [[1]]`, `choices = [0]`,
`recvCoins = [0]`. -/
@[expose] def opeExpZeroBranchChoice : OPEExpSenderChoice :=
  { pCoeffs := [0, 1]
    secret := 0
    sTail := []
    pts := [1]
    chaffRows := [[1]]
    choices := [0]
    recvCoins := [0]
    state := [] }

/-- Empty ciphertext fallback used by `List.getD` in `opeExpZeroBranchDistinguisher`. -/
@[expose] def opeExpEmptyOTCiphertext : OPEExpOTCiphertext :=
  ⟨[], []⟩

/-- Concrete uniform finite-control adversary for fixed-group non-vacuity: outputs
`opeExpZeroBranchChoice` and checks `uWord = F.encode d 0` and
`((ctRows.headD []).getD 1 opeExpEmptyOTCiphertext).body = F.encode d (F.generator d)`. -/
@[expose] noncomputable def opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    OPEExpSenderAdversary F :=
  { choose := fun _ _ => pure opeExpZeroBranchChoice
    guess := fun _ d _ uWord ctRows =>
      pure (decide (uWord = F.encode d 0) &&
        decide (((ctRows.headD []).getD 1 opeExpEmptyOTCiphertext).body =
          F.encode d (F.generator d))) }

/-- `opeExpZeroBranchDistinguisher` is uniform strict PPT. -/
theorem isPPT_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    (opeExpZeroBranchDistinguisher F).IsPPT := by
  rw [OPEExpSenderAdversary.isPPT_iff]
  constructor
  · realize_ppt [opeExpZeroBranchDistinguisher]
  · have hhead : ComputableInPolyTime
        (fun x : OPEExpSenderGuessIn F => x.ctRows.headD [])
        (encOPEExpSenderGuessIn F) (encList encOPEExpOTCiphertext) :=
      ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (.const [])
    have hget : ComputableInPolyTime
        (fun x : OPEExpSenderGuessIn F => (x.ctRows.headD []).getD 1 opeExpEmptyOTCiphertext)
        (encOPEExpSenderGuessIn F) encOPEExpOTCiphertext :=
      ComputableInPolyTime.listGetDWithInput hhead (.const 1) opeExpEmptyOTCiphertext
    realize_ppt [opeExpZeroBranchDistinguisher]

/-- Certified `Encryption.StageControlProfile` realization of `opeExpZeroBranchDistinguisher`. -/
theorem exists_withinOPEExpControl_opeExpZeroBranchDistinguisher (F : PrimeOrderGroupFamily) :
    ∃ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) :=
  (isPPT_opeExpZeroBranchDistinguisher F).exists_withinOPEExpControl

private theorem eval_opeExpSenderRealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        PMF.pure (decide ((a : ZMod (F.order d)) = 0)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold opeExpSenderRealGame opeExpZeroBranchDistinguisher opeExpSenderReply
    opeExpSenderReplyWithCoins opeExpReceiverKeys opeBuildChaffRows opeSenderEvalRows
    opeEvalPointNat opePolyEvalNat opeExpEncryptBranch OPEExpValid
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    opeExpZeroBranchChoice, List.length_cons, List.length_nil,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.take_zero, List.drop_zero,
    List.nil_append, List.foldl_cons, List.foldl_nil, Nat.zero_mod, Nat.one_mul, Nat.mul_one,
    Nat.mod_eq_of_lt (F.prime_order d).one_lt, List.headD_cons, List.getD_eq_getElem?_getD,
    F.smul_encode, F.add_encode, F.wordSub_encode, Nat.cast_zero, zero_smul, sub_zero, zero_add,
    decide_true, Bool.and_true]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [(F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero d, or_false]
  by_cases ha : (a : ZMod (F.order d)) = 0 <;> simp [ha, PMF.bind_const]

private theorem eval_opeExpSenderIdealGame_zeroBranch (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun a : ℕ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun zU : ℕ =>
          PMF.pure
            (decide ((a : ZMod (F.order d)) = 0) && decide ((zU : ZMod (F.order d)) = 1)) := by
  unfold opeExpSenderIdealGame opeExpZeroBranchDistinguisher opeExpSimCiphertexts
    opeExpSimCiphertextsWithCoins OPEExpValid
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    opeExpZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_map, PMF.pure_map,
    PMF.bind_bind, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, List.take_zero, List.drop_zero, List.nil_append,
    List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, F.smul_encode, (F.encode_injective d).eq_iff, smul_eq_zero,
    F.generator_ne_zero d, or_false, PMF.bind_const, decide_true, Bool.and_true]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun zU => ?_))
  have h1 : ((zU : ZMod (F.order d)) • F.generator d = F.generator d) ↔
      (zU : ZMod (F.order d)) = 1 := by
    simpa only [one_smul] using (F.smul_generator_injective d).eq_iff (a := (zU : ZMod (F.order d)))
      (b := 1)
  simp only [h1]

/-- **Quantitative concrete fixed-group separation for plain-model semi-honest OPE
(`WithinOPEExpControl`):** an original standalone concrete bound in this library's framework.
Against the constant-group setup `fun _ => PMF.pure d`, `opeExpZeroBranchDistinguisher F` achieves
distinguishing advantage at least `(F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at every
security parameter `n`. -/
theorem advantage_opeExpSenderGame_zeroBranch_ge (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n ≤
      Game.advantage
        (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n)
        (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n) := by
  let q := F.order d
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  set GReal := opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n
  set GIdeal := opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher F) n
  let uReal : Game := (PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)
  let uIdeal : Game := (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)
  have hr : Game.advantage uReal GReal ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [show GReal = _ from eval_opeExpSenderRealGame_zeroBranch F d n, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n d fun a => PMF.pure (decide (a = 0))
  have hi : Game.advantage GIdeal uIdeal ≤ (2 : ℝ≥0) / 2 ^ n := by
    rw [show GIdeal = _ from eval_opeExpSenderIdealGame_zeroBranch F d n]
    exact F.advantage_bind_sampleExp_pair_le n d fun a zU =>
      PMF.pure (decide (a = 0) && decide (zU = 1))
  have htri : Game.advantage uReal uIdeal ≤
      (1 : ℝ≥0) / 2 ^ n + Game.advantage GReal GIdeal + (2 : ℝ≥0) / 2 ^ n := by
    game_trans GReal, GIdeal using [hr, le_rfl, hi]
  rw [Game.advantage_uniformOfFintype_single_vs_pair_eq, ZMod.card] at htri
  refine tsub_le_iff_right.mpr (htri.trans_eq ?_)
  rw [add_right_comm, ← add_div, add_comm]
  norm_num

/-- Concrete single-parameter refutation of fixed-group `IndistinguishableWithin` for
plain-model semi-honest OPE whenever `ε n B < (F.order d - 1) / (F.order d) ^ 2 - 3 / 2 ^ n` at a
certified profile `B` of `opeExpZeroBranchDistinguisher`. -/
theorem not_opeExpSender_indistinguishableWithin_const_at (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∃ B : Encryption.StageControlProfile, ∃ n,
      WithinOPEExpControl n B (opeExpZeroBranchDistinguisher F) ∧
        ε n B < ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 - (3 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2))
      WithinOPEExpControl ε := by
  obtain ⟨B, n, hw, hlt⟩ := hneg
  exact Game.IndistinguishableWithin.not_of_lt n B (opeExpZeroBranchDistinguisher F) hw
    (hlt.trans_le (advantage_opeExpSenderGame_zeroBranch_ge F d n))

/-- Concrete asymptotic refutation: no error surface `ε` that is negligible for polynomially
bounded `Encryption.StageControlProfile`s can witness `IndistinguishableWithin` on a fixed group
`PMF.pure d` (showing that the computational `DDH` hardness assumption is load-bearing). -/
theorem not_opeExpSender_indistinguishableWithin_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hneg : ∀ B : Encryption.StageControlProfile, PolynomiallyBounded B.choose.profile →
      PolynomiallyBounded B.guess.profile → Negligible fun n => ε n B) :
    ¬ Game.IndistinguishableWithin
      (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2))
      (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2))
      WithinOPEExpControl ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := exists_withinOPEExpControl_opeExpZeroBranchDistinguisher F
  intro hind
  have hε := hneg B hBc hBg
  have hconst : Negligible fun _ : ℕ =>
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
    have hle : ∀ n, ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 ≤
        ε n B + (3 : ℝ≥0) / 2 ^ n := fun n =>
      tsub_le_iff_right.mp ((advantage_opeExpSenderGame_zeroBranch_ge F d n).trans
        (hind n B (opeExpZeroBranchDistinguisher F) (hw n)))
    negligible using hle
  refine not_negligible_const (div_ne_zero ?_ ?_) hconst
  · exact_mod_cast Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt
  · exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)

end

end Cslib.Crypto.ObliviousPolyEval
