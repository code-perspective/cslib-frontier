/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Decoding
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Crypto.Computational.GoldreichLevin.ListDecoding
import CslibFrontier.Crypto.Computational.GoldreichLevin.Nonuniform
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import CslibFrontier.Probability.SmallBias.DeterministicPRG
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Constant-depth Goldreich–Levin local list decoding and Nisan–Wigderson CSD

This module develops quantitative Fourier list-size bounds for the Hadamard code, constant-depth
local Goldreich–Levin hardcore inverters over any Boolean basis extending `Unbounded.extSignature`
with majority gates, constant-depth Nisan–Wigderson plus Goldreich–Levin circuit-size-depth
(`CSD`) reconstructors, and tight Hadamard list-decoding list-size bounds via `Cslib.ListCode` and
`Cslib.Code.IsListDecodable`.

## Depth convention

All circuit depth bounds in this module use the unweighted `Cslib.Circuits.Circuit.depth`, which
counts **every** gate on a root-to-leaf path, including constant gates and `NOT` gates (in contrast
to negation-free weighted depths such as `Circuit.depthWith Unbounded.andOrCost` or
`Circuit.depthWith Threshold.thresholdCost`). In particular:

* A shared constant bank (`false`, `true`) adds depth `1` and `2` gates.
* Conditional negation adds depth at most `1` and at most `1` gate.
* An odd-arity majority gate adds depth `1` and `1` gate.
* The local Goldreich–Levin word circuit has depth at most `C.depth + 3`, and composing it with a
  depth-`3` DNF synthesis (shared input-negation layer of depth `1`, minterm `AND` layer of depth
  `1`, top `OR` layer of depth `1`) plus one optional output negation for the Nisan–Wigderson
  next-bit hybrid (`D.depth + 4`) yields depth at most `D.depth + 7`.

## Main definitions

* `Cslib.Circuits.Boolean.ipBent`: the inner-product bent function on `2 * m` bits.

## Main results

* `Cslib.Circuits.Boolean.card_filter_two_mul_agreement_sub_one_le`: two-sided Parseval list bound
  `≤ 1 / (4 * ε ^ 2)` for parity agreement.
* `Cslib.Circuits.Boolean.card_filter_agreement_ge_lt`,
  `Cslib.Circuits.Boolean.card_filter_agreement_ge_le_ceil_sub_one`: strict one-sided Parseval list
  bound `< 1 / (4 * ε ^ 2)` and `≤ ⌈1 / (4 * ε ^ 2)⌉ - 1` for `0 < ε < 1 / 2`.
* `Cslib.Circuits.Boolean.card_filter_two_mul_agreement_ipBent_eq`,
  `Cslib.Circuits.Boolean.card_filter_agreement_ipBent_eq`: exact `4 ^ m` two-sided and
  `2 ^ (2 * m - 1) + 2 ^ (m - 1)` one-sided list sizes for `ipBent m`.
* `Cslib.Circuits.Boolean.exists_majority_agreement_list_lb`: the
  `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)` one-sided list-size lower bound witnessed by odd-arity
  `Cslib.majority`.
* `Cslib.Circuits.Boolean.exists_glLocalWordCircuit`,
  `Cslib.Circuits.Boolean.exists_glLocalInverter`: depth-`(C.depth + 3)` local Goldreich–Levin word
  circuit and `ε ^ 3 / (10 * n)` hardcore inverter.
* `Cslib.Circuits.Boolean.exists_constDepth_nw_gl_reconstructor`: depth-`(D.depth + 7)`
  Nisan–Wigderson plus Goldreich–Levin reconstructor recovering `f` on at least an
  `ε ^ 3 / (10 * t * M ^ 3)` fraction of inputs.
* `Cslib.Circuits.Boolean.hadamardCode_isListDecodable_ceil_sub_one`,
  `Cslib.Circuits.Boolean.exists_hadamard_listCode_ceil_sub_one`,
  `Cslib.Circuits.Boolean.le_listSize_of_hadamard_listDecodes`: tight Hadamard list-size sandwich
  `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1) ≤ L ≤ ⌈1 / (4 * ε ^ 2)⌉ - 1` in terms of `Code.IsListDecodable`
  and `ListCode.ListDecodes`.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [E. Kushilevitz, Y. Mansour, *Learning Decision Trees Using the Fourier Spectrum*]
  [KushilevitzMansour1993]
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001]
* [R. Shaltiel, E. Viola, *Hardness Amplification Proofs Require Majority*][ShaltielViola2010]
  (background motivation for using majority gates; this module does not formalize its lower bound)
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* Constant-depth local Goldreich–Levin and Nisan–Wigderson reconstruction also follows the
  constant-depth list-decoding framework of E. Viola (Computational Complexity, 2005).
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.GoldreichLevin Cslib.Crypto.PRG.NisanWigderson
open scoped BigOperators

/-! ### Inner-product bent function and Parseval list bounds -/

/-- The inner-product bent function on `2 * m` bits: `(r₀, …, r_{m-1}) ⬝ (r_m, …, r_{2m-1})`. -/
@[expose] def ipBent (m : ℕ) (r : BitString (2 * m)) : Bool :=
  (fun j : Fin m => r ⟨j.val, by omega⟩) ⬝ᵥ (fun j : Fin m => r ⟨m + j.val, by omega⟩)

open scoped Classical in
/-- **Two-sided Parseval parity-agreement list bound** [GoldreichLevin1989],
[KushilevitzMansour1993]: for any predictor on `n` bits and `ε > 0`, at most `1 / (4 * ε ^ 2)`
strings `x` satisfy `2 * ε ≤ |2 * agreement predictor x - 1|`. -/
theorem card_filter_two_mul_agreement_sub_one_le {n : ℕ}
    (predictor : BitString n → Bool) {ε : ℝ} (hε : 0 < ε) :
    ((univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|).card : ℝ) ≤
      1 / (4 * ε ^ 2) := by
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun x hx => ?_).trans
    ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq
      (sum_two_mul_agreement_sub_one_sq predictor))
  nlinarith [sq_abs (2 * agreement predictor x - 1), (mem_filter.1 hx).2]

open scoped Classical in
/-- **Strict one-sided Parseval list bound** [GoldreichLevin1989], [KushilevitzMansour1993]:
for any predictor on `n` bits and `0 < ε < 1 / 2`, strictly fewer than `1 / (4 * ε ^ 2)` strings
satisfy `1 / 2 + ε ≤ agreement predictor x`. -/
theorem card_filter_agreement_ge_lt {n : ℕ}
    (predictor : BitString n → Bool) {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ((univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x).card : ℝ) < 1 / (4 * ε ^ 2) := by
  set T : Finset (BitString n) := univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x
  refine lt_of_le_of_ne (card_filter_agreement_ge_le predictor hε) fun heq => ?_
  have hmul : (T.card : ℝ) * (4 * ε ^ 2) = 1 := by
    rw [heq, one_div_mul_cancel (by positivity)]
  have hT_sq : (T.card : ℝ) * (4 * ε ^ 2) ≤ ∑ x ∈ T, (2 * agreement predictor x - 1) ^ 2 := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => by nlinarith [(mem_filter.1 hx).2]
  have hcompl_zero : ∑ x ∈ Tᶜ, (2 * agreement predictor x - 1) ^ 2 = 0 := by
    have hsplit := (sum_add_sum_compl T fun x => (2 * agreement predictor x - 1) ^ 2).trans
      (sum_two_mul_agreement_sub_one_sq predictor)
    have hnn : 0 ≤ ∑ x ∈ Tᶜ, (2 * agreement predictor x - 1) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsum_compl : ∑ x ∈ Tᶜ, (2 * agreement predictor x - 1) = 0 :=
    sum_eq_zero fun x hx => sq_eq_zero_iff.1 <|
      (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hcompl_zero x hx
  have hsum_T : (T.card : ℝ) * (2 * ε) ≤ ∑ x ∈ T, (2 * agreement predictor x - 1) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => by linarith [(mem_filter.1 hx).2]
  have heval0 : ∑ x : BitString n, (2 * agreement predictor x - 1) = signVal (predictor 0) := by
    simpa only [BitString.supportEquiv_apply, fourierCoeff_signVal_eq_two_mul_agreement_sub_one,
      chi_zero, mul_one] using
      (Equiv.sum_comp BitString.supportEquiv fun S =>
        fourierCoeff (fun r => signVal (predictor r)) S * chi ℝ S 0).trans
        (sum_fourierCoeff_mul_chi (fun r => signVal (predictor r)) 0)
  have hsplit := sum_add_sum_compl T fun x => 2 * agreement predictor x - 1
  nlinarith [(le_abs_self (signVal (predictor 0))).trans_eq (abs_signVal _)]

open scoped Classical in
/-- Integer form of the strict one-sided Parseval list bound: for `0 < ε < 1 / 2`, at most
`⌈1 / (4 * ε ^ 2)⌉ - 1` strings satisfy `1 / 2 + ε ≤ agreement predictor x`. -/
theorem card_filter_agreement_ge_le_ceil_sub_one {n : ℕ}
    (predictor : BitString n → Bool) {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    (univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x).card ≤
      Nat.ceil (1 / (4 * ε ^ 2)) - 1 :=
  Nat.le_sub_one_of_lt <| Nat.cast_lt.1 <|
    (card_filter_agreement_ge_lt predictor hε hεhalf).trans_le (Nat.le_ceil _)

/-! ### Exact inner-product bent correlations and odd-majority list lower bound -/

/-- Split a `2 * m`-bit string into its first and second halves of length `m`. -/
private def splitHalf (m : ℕ) : BitString (2 * m) ≃ BitString m × BitString m :=
  (Equiv.arrowCongr (finCongr (two_mul m)) (Equiv.refl Bool)).trans (Fin.appendEquiv m m).symm

/-- Exact inner-product bent correlation:
`2 * agreement (ipBent m) x - 1 = signVal (a ⬝ᵥ b) / 2 ^ m` where `(a, b) = splitHalf m x`. -/
private theorem two_mul_agreement_ipBent_sub_one (m : ℕ) (x : BitString (2 * m)) :
    2 * agreement (ipBent m) x - 1 =
      signVal ((splitHalf m x).1 ⬝ᵥ (splitHalf m x).2) / (2 : ℝ) ^ m := by
  set a := (splitHalf m x).1
  set b := (splitHalf m x).2
  have hx : x = (splitHalf m).symm (a, b) := ((splitHalf m).symm_apply_apply x).symm
  have hdot (u v : BitString m) :
      x ⬝ᵥ (splitHalf m).symm (u, v) = ((a ⬝ᵥ u) ^^ (b ⬝ᵥ v)) := by
    rw [hx]
    change ∑ i : Fin (2 * m), _ = (a ⬝ᵥ u) + (b ⬝ᵥ v)
    rw [← (finCongr (two_mul m)).symm.sum_comp, Fin.sum_univ_add]
    have hright (f g : BitString m) (j : Fin m) : Fin.append f g (j.addNat m) = g j := by
      rw [show j.addNat m = Fin.natAdd m j from Fin.ext (add_comm _ _), Fin.append_right]
    simp [splitHalf, dotProduct, hright]
  have hip (u v : BitString m) : ipBent m ((splitHalf m).symm (u, v)) = u ⬝ᵥ v := by
    change (splitHalf m ((splitHalf m).symm (u, v))).1 ⬝ᵥ
      (splitHalf m ((splitHalf m).symm (u, v))).2 = u ⬝ᵥ v
    rw [Equiv.apply_symm_apply]
  have hadd (u : BitString m) : u + b = 0 ↔ u = b := by
    rw [add_eq_zero_iff_eq_neg,
      show -b = b from funext fun i => neg_eq_iff_add_eq_zero.2 (BooleanRing.add_self (b i))]
  rw [← fourierCoeff_signVal_eq_two_mul_agreement_sub_one, fourierCoeff_eq_sum, Fintype.card_fin]
  have hsum : ∑ r : BitString (2 * m), signVal (ipBent m r) * chi ℝ {i | x i = true} r =
      (2 : ℝ) ^ m * signVal (a ⬝ᵥ b) := by
    rw [← Equiv.sum_comp (splitHalf m).symm, Fintype.sum_prod_type]
    have hpt (u v : BitString m) :
        signVal (ipBent m ((splitHalf m).symm (u, v))) *
            chi ℝ {i | x i = true} ((splitHalf m).symm (u, v)) =
          signVal (a ⬝ᵥ u) * (if (u + b) ⬝ᵥ v then (-1 : ℝ) else 1) := by
      rw [chi_eq_signVal_parityOn, ← BitString.dotProduct_eq_parityOn _ x, dotProduct_comm _ x,
        hip, hdot, signVal_xor, add_dotProduct, Bool.add_eq_xor]
      change _ = signVal (a ⬝ᵥ u) * signVal ((u ⬝ᵥ v) ^^ (b ⬝ᵥ v))
      rw [signVal_xor]
      ring
    simp_rw [hpt, ← mul_sum, sum_ite_dotProduct, Fintype.card_fin, hadd, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true, mul_comm]
  rw [hsum, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul]]
  field_simp

/-- Singleton Fourier coefficient of `Cslib.majority (2 * m + 1)` lifted to `BitString n`
for `2 * m + 1 ≤ n`. -/
private theorem agreement_liftedMajority_single {m n : ℕ} (hmn : 2 * m + 1 ≤ n)
    (j : Fin (2 * m + 1)) :
    2 * agreement (fun r : BitString n =>
        Cslib.majority (2 * m + 1) (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩))
      (Pi.single ⟨j.val, by omega⟩ true) - 1 =
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  let jn : Fin n := ⟨j.val, by omega⟩
  have hsupp :
      (univ.filter fun i : Fin n => (Pi.single jn true : BitString n) i = true) = {jn} := by
    ext i
    simp [Pi.single_apply]
  rw [← fourierCoeff_signVal_eq_two_mul_agreement_sub_one, hsupp,
    ← fourierCoeff_signVal_majority_singleton m j, fourierCoeff, fourierCoeff]
  let e : BitString n ≃ BitString (2 * m + 1) × BitString (n - (2 * m + 1)) :=
    (Equiv.arrowCongr (finCongr (by omega : n = (2 * m + 1) + (n - (2 * m + 1))))
      (Equiv.refl Bool)).trans (Fin.appendEquiv (2 * m + 1) (n - (2 * m + 1))).symm
  refine (Fintype.expect_equiv e _ (fun p => signVal (Cslib.majority (2 * m + 1) p.1) *
    chi ℝ {j} p.1) fun r => ?_).trans
      (Fintype.expect_comp_fst fun u => signVal (Cslib.majority (2 * m + 1) u) * chi ℝ {j} u)
  have hfst : (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩) = (e r).1 :=
    funext fun t => congrArg r (Fin.ext rfl)
  rw [hfst, chi_singleton, chi_singleton, ← congrFun hfst j]

open scoped Classical in
/-- **Sharp two-sided bent list size** [ODonnell2014]: `ipBent m` achieves two-sided correlation
`1 / 2 ^ m` on all `4 ^ m` parities, matching `card_filter_two_mul_agreement_sub_one_le` at
`ε = 1 / 2 ^ (m + 1)`. -/
theorem card_filter_two_mul_agreement_ipBent_eq (m : ℕ) :
    (univ.filter fun x => (1 : ℝ) / 2 ^ m ≤ |2 * agreement (ipBent m) x - 1|).card = 4 ^ m := by
  rw [filter_eq_self.2 fun x _ => by
      simp [two_mul_agreement_ipBent_sub_one, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)],
    card_univ, BitString.card, pow_mul]
  norm_num

open scoped Classical in
/-- **Exact one-sided bent list size**: for `m ≥ 1`, `ipBent m` achieves one-sided agreement
`1 / 2 + 1 / 2 ^ (m + 1)` on exactly `2 ^ (2 * m - 1) + 2 ^ (m - 1)` parities. -/
theorem card_filter_agreement_ipBent_eq {m : ℕ} (hm : 1 ≤ m) :
    (univ.filter fun x => 1 / 2 + (1 : ℝ) / 2 ^ (m + 1) ≤ agreement (ipBent m) x).card =
      2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
  have hfilt : (univ.filter fun x : BitString (2 * m) =>
        1 / 2 + (1 : ℝ) / 2 ^ (m + 1) ≤ agreement (ipBent m) x) =
      univ.filter fun x => (splitHalf m x).1 ⬝ᵥ (splitHalf m x).2 = false := by
    refine filter_congr fun x _ => ?_
    have hcorr := two_mul_agreement_ipBent_sub_one m x
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
    have h2 : 2 * ((1 : ℝ) / 2 ^ (m + 1)) = 1 / (2 : ℝ) ^ m := by
      rw [pow_succ]
      ring
    cases h : (splitHalf m x).1 ⬝ᵥ (splitHalf m x).2
    · simp only [h, signVal, Bool.false_eq_true, ↓reduceIte, iff_true] at hcorr ⊢
      linarith
    · simp only [h, signVal, ↓reduceIte, neg_div, Bool.true_eq_false, iff_false, not_le] at hcorr ⊢
      linarith
  rw [hfilt,
    card_equiv (t := univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = false)
      (splitHalf m) fun _ => by simp]
  have htrue0 := BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin m)
  rw [Fintype.card_fin] at htrue0
  have htrue :
      2 * #{q : BitString m × BitString m | q.1 ⬝ᵥ q.2 = true} + 2 ^ m = 2 ^ m * 2 ^ m := by
    convert htrue0
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (BitString m × BitString m))) fun q => q.1 ⬝ᵥ q.2 = true
  simp only [Bool.not_eq_true, card_univ, Fintype.card_prod, BitString.card] at hsplit
  have hpow1 : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hpow2 : 2 * 2 ^ (2 * m - 1) = 2 ^ m * 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), two_mul, pow_add]
  omega

open scoped Classical in
/-- **Odd-majority one-sided list-size lower bound** [ODonnell2014]: for every `0 < ε ≤ 1 / 4` and
`n ≥ ⌊1 / (8 * ε ^ 2) + 1 / 2⌋`, odd-arity `Cslib.majority` witnesses at least
`max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)` parities with agreement at least `1 / 2 + ε`. -/
theorem exists_majority_agreement_list_lb {ε : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hn : Nat.floor (1 / (8 * ε ^ 2) + 1 / 2) ≤ n) :
    ∃ pred : BitString n → Bool, max 1 (Nat.floor (1 / (8 * ε ^ 2)) - 1) ≤
      (univ.filter fun x => 1 / 2 + ε ≤ agreement pred x).card := by
  set B : ℝ := 1 / (8 * ε ^ 2)
  have hB : 2 ≤ B := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  set m : ℕ := Nat.floor (B / 2 - 1 / 4)
  have hm_le : (m : ℝ) ≤ B / 2 - 1 / 4 := Nat.floor_le (by linarith)
  have hm_lt : B / 2 - 1 / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2m1_le : 2 * m + 1 ≤ n := (Nat.le_floor (by cast_linarith)).trans hn
  have hlb : max 1 (Nat.floor B - 1) ≤ 2 * m + 1 := by
    have hnat : Nat.floor B < 2 * m + 3 :=
      Nat.cast_lt.1 ((Nat.floor_le (by linarith)).trans_lt (by cast_linarith))
    omega
  let pred : BitString n → Bool := fun r =>
    Cslib.majority (2 * m + 1) (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩)
  have hcoeff : 2 * ε ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
    rw [le_div_iff₀ (by positivity)]
    have hcb : ((4 : ℝ) ^ m) ^ 2 ≤ (4 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 := by
      have := Nat.sixteen_pow_le_mul_centralBinom_sq m
      rw [Nat.centralBinom_eq_two_mul_choose, show (16 : ℕ) = 4 ^ 2 by rfl, pow_right_comm] at this
      exact_mod_cast this
    have h4m1 : 4 * ε ^ 2 * (4 * (m : ℝ) + 1) ≤ 1 := by
      have h2B : 4 * ε ^ 2 * (2 * B) = 1 := by
        dsimp only [B]
        field_simp
        norm_num
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hcb (by positivity : 0 ≤ 4 * ε ^ 2)
    have h2 := mul_le_mul_of_nonneg_right h4m1 (sq_nonneg ((2 * m).choose m : ℝ))
    nlinarith [Nat.cast_nonneg (α := ℝ) ((2 * m).choose m)]
  refine ⟨pred, hlb.trans ?_⟩
  rw [← Fintype.card_fin (2 * m + 1), ← card_univ]
  refine card_le_card_of_injOn (fun j : Fin (2 * m + 1) => Pi.single ⟨j.val, by omega⟩ true)
    (fun j _ => ?_) (fun j₁ _ j₂ _ h => ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and]
    have hag := agreement_liftedMajority_single h2m1_le j
    linarith
  · have hv := congrFun h ⟨j₁.val, by omega⟩
    simp only [Pi.single_apply, ite_true, Bool.zero_eq_false] at hv
    split_ifs at hv with heq
    exact Fin.ext (congrArg (Fin.val (n := n)) heq)

/-! ### Constant-depth local Goldreich–Levin circuits and hardcore inverter -/

section LocalGL

variable {σ : Signature} {I : Interpretation σ Bool}

/-- Optional negation gate over any signature extending `Unbounded.extSignature`. -/
private def negIfExt (φ : extSignature.Hom σ) : Bool → Circuit σ 1 1
  | true => (Circuit.oneGate (σ := extSignature) (.ac .not) id).mapOp φ
  | false => Circuit.id σ 1

private theorem eval_negIfExt (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] (b : Bool) (y : Fin 1 → Bool) (o : Fin 1) :
    (negIfExt φ b).eval I y o = (b ^^ y 0) := by
  rw [Subsingleton.elim o 0]
  cases b <;> simp [negIfExt, Circuit.eval_mapOp (I := extInterpretation Cslib.majority)]

private theorem size_negIfExt_le (φ : extSignature.Hom σ) (b : Bool) :
    (negIfExt φ b).size ≤ 1 := by
  cases b <;> simp [negIfExt]

private theorem depth_negIfExt_le (φ : extSignature.Hom σ) (b : Bool) :
    (negIfExt φ b).depth ≤ 1 := by
  cases b <;> simp [negIfExt]

/-- Shared constant bank outputting `(ctx, false, true)` on `m` inputs (size `2`, depth `≤ 1`). -/
private def constBankExt (φ : extSignature.Hom σ) (m : ℕ) : Circuit σ m (m + (1 + 1)) :=
  let φAc : Unbounded.signature.Hom σ := φ.comp Unbounded.toExt
  (Circuit.id σ m).append
    ((Unbounded.constCircuit φAc false).append (Unbounded.constCircuit φAc true))

private theorem size_constBankExt (φ : extSignature.Hom σ) (m : ℕ) :
    (constBankExt φ m).size = 2 := by
  simp [constBankExt, Circuit.size_append, Circuit.id, Unbounded.constCircuit]

private theorem depth_constBankExt_le (φ : extSignature.Hom σ) (m : ℕ) :
    (constBankExt φ m).depth ≤ 1 := by
  circuit_bound [constBankExt, Circuit.id, Unbounded.constCircuit]

/-- Single vote circuit evaluating `C` at `(ctx, r)` and XORing with `g` over the constant bank. -/
private def glVoteCirc (φ : extSignature.Hom σ) {m n : ℕ} (C : Circuit σ (m + n) 1)
    (r : BitString n) (g : Bool) : Circuit σ (m + (1 + 1)) 1 :=
  let wire : Fin (m + n) → Fin (m + (1 + 1)) :=
    Fin.addCases (Fin.castAdd (1 + 1))
      (fun b => Fin.natAdd m (if r b then Fin.natAdd 1 0 else Fin.castAdd 1 0))
  (negIfExt φ g).comp (C.comp (Circuit.wiring σ wire))

private theorem eval_glVoteCirc (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] {m n : ℕ} (C : Circuit σ (m + n) 1)
    (r : BitString n) (g : Bool) (ctx : BitString m) :
    (glVoteCirc φ C r g).eval I ((constBankExt φ m).eval I ctx) 0 =
      (C.eval I (Fin.append ctx r) 0 ^^ g) := by
  have : (φ.comp Unbounded.toExt).Preserves Unbounded.interpretation I :=
    Signature.Hom.Preserves.comp ‹_› (Unbounded.preserves_toExt Cslib.majority)
  have harg : (Circuit.wiring σ (Fin.addCases (Fin.castAdd (1 + 1))
      (fun b => Fin.natAdd m (if r b then Fin.natAdd 1 0 else Fin.castAdd 1 0)))).eval I
      ((constBankExt φ m).eval I ctx) = Fin.append ctx r :=
    funext <| Fin.addCases (fun a => by simp [constBankExt]) fun b => by
      simp only [constBankExt, Circuit.eval_wiring, Function.comp_apply, Fin.addCases_right,
        Circuit.eval_append, Fin.append_right]
      cases hrb : r b
      · simp only [Bool.false_eq_true, ↓reduceIte, Fin.append_left, Unbounded.eval_constCircuit]
      · simp only [↓reduceIte, Fin.append_right, Unbounded.eval_constCircuit]
  simp only [glVoteCirc, Circuit.eval_comp, eval_negIfExt, harg]
  exact Bool.xor_comm _ _

private theorem size_glVoteCirc_le (φ : extSignature.Hom σ) {m n : ℕ} (C : Circuit σ (m + n) 1)
    (r : BitString n) (g : Bool) :
    (glVoteCirc φ C r g).size ≤ C.size + 1 := by
  have h1 := size_negIfExt_le φ g
  simp only [glVoteCirc, Circuit.size_comp, Circuit.size_wiring, Nat.zero_add]
  omega

private theorem depth_glVoteCirc_le (φ : extSignature.Hom σ) {m n : ℕ} (C : Circuit σ (m + n) 1)
    (r : BitString n) (g : Bool) :
    (glVoteCirc φ C r g).depth ≤ C.depth + 1 := by
  have := depth_negIfExt_le φ g
  circuit_bound [glVoteCirc]

/-- **Constant-depth local Goldreich–Levin word circuit** [GoldreichLevin1989]: over any basis
extending `Unbounded.extSignature` with majority gates, any predictor circuit
`C : Circuit σ (m + n) 1` compiles with fixed `masks` and `guess` (`1 ≤ k`) to an `n`-output word
circuit `W : Circuit σ m n` computing `candidate` with
`W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1)` and `W.depth ≤ C.depth + 3` (counting all gates
including constants and negations). -/
theorem exists_glLocalWordCircuit (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {m n k : ℕ} (C : Circuit σ (m + n) 1)
    (masks : Fin k → BitString n) (guess : BitString k) (hk : 1 ≤ k) :
    ∃ W : Circuit σ m n,
      (∀ ctx i, W.eval I ctx i =
        candidate (fun r => C.eval I (Fin.append ctx r) 0) masks guess i) ∧
      W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
      W.depth ≤ C.depth + 3 := by
  classical
  let e : Fin (2 ^ k - 1) ≃ nonemptySubsets k :=
    (Fintype.equivFinOfCardEq
      ((Fintype.card_coe (nonemptySubsets k)).trans (card_nonemptySubsets k))).symm
  let rOf (i : Fin n) (j : Fin (2 ^ k - 1)) : BitString n :=
    Pi.single i 1 + ∑ t ∈ (e j).val, masks t
  let gOf (j : Fin (2 ^ k - 1)) : Bool := ∑ t ∈ (e j).val, guess t
  let majGate : Circuit σ (2 ^ k - 1) 1 :=
    (Circuit.oneGate (σ := extSignature) (.gate (2 ^ k - 1)) id).mapOp φ
  let coordCore (i : Fin n) : Circuit σ (m + (1 + 1)) 1 :=
    majGate.comp (Circuit.pi fun j => glVoteCirc φ C (rOf i j) (gOf j))
  let W : Circuit σ m n := (Circuit.pi coordCore).comp (constBankExt φ m)
  refine ⟨W, fun ctx i => ?_, ?_, ?_⟩
  · have hq : 2 ^ k - 1 = 2 * (2 ^ (k - 1) - 1) + 1 := by
      have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    have hmaj : Cslib.majority (2 ^ k - 1) = Cslib.strictMajority (2 ^ k - 1) :=
      hq ▸ Cslib.majority_eq_strictMajority (2 ^ (k - 1) - 1)
    simp only [W, Circuit.eval_comp, Circuit.eval_pi, coordCore, majGate,
      Circuit.eval_mapOp (I := extInterpretation Cslib.majority), Circuit.eval_oneGate,
      extInterpretation_gate, id_eq, eval_glVoteCirc, vote, rOf, gOf, hmaj,
      Cslib.strictMajority_eq_strictMajorityOn, candidate, BitString.strictMajorityOn,
      card_nonemptySubsets, card_univ, Fintype.card_fin]
    congr 2
    refine Finset.card_bij (fun j _ => (e j).val) (fun j hj => by simp_all [(e j).property])
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun s hs =>
        ⟨e.symm ⟨s, (mem_filter.1 hs).1⟩,
          by simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply,
            (mem_filter.1 hs).2],
          by simp⟩
  · simp only [circuit_simps, W, coordCore, majGate, size_constBankExt]
    have hsum := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
      Nat.add_le_add_right
        (sum_le_sum (s := (univ : Finset (Fin (2 ^ k - 1)))) fun j _ =>
          size_glVoteCirc_le φ C (rOf i j) (gOf j)) 1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · have := fun i j => depth_glVoteCirc_le φ C (rOf i j) (gOf j)
    have := depth_constBankExt_le φ m
    circuit_bound [W, coordCore, majGate]

/-- Parameter arithmetic for `k = Nat.clog 2 (Nat.ceil (2 * n / η ^ 2) + 1)`:
`1 ≤ k`, `n ≤ 2 * (η / 2) ^ 2 * (2 ^ k - 1)`, and `2 ^ (k + 1) ≤ 10 * n / η ^ 2`. -/
private theorem gl_clog_params {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / η ^ 2) + 1)
    1 ≤ k ∧ (n : ℝ) ≤ 2 * (η / 2) ^ 2 * (2 ^ k - 1 : ℕ) ∧
      ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 10 * (n : ℝ) / η ^ 2 := by
  intro k
  set c : ℕ := Nat.ceil (2 * (n : ℝ) / η ^ 2)
  have hc_pos : 0 < c := Nat.ceil_pos.2 (by positivity)
  have hk_pos : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hle_pow : c + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hpow_pred : 2 ^ (k - 1) < c + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow_k_le : 2 ^ (k + 1) ≤ 4 * c := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    omega
  refine ⟨hk_pos, ?_, ?_⟩
  · have h1 : 2 * (n : ℝ) / η ^ 2 ≤ (2 ^ k - 1 : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (show c ≤ 2 ^ k - 1 by omega))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  · have hR : 4 ≤ (n : ℝ) / η ^ 2 :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    have hc_lt : (c : ℝ) < 2 * (n : ℝ) / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    cast_linarith [hpow_k_le, hc_lt, hR, mul_div_assoc 2 (n : ℝ) (η ^ 2),
      mul_div_assoc 10 (n : ℝ) (η ^ 2)]

/-- General constant-depth local Goldreich–Levin inverter over arbitrary index length `d`, context
map `ctxOf`, and target map `target`. -/
private theorem exists_glInverter_general (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {m n d : ℕ} (hn : 1 ≤ n)
    (ctxOf : BitString d → BitString m) (target : BitString d → BitString n)
    (C : Circuit σ (m + n) 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hagree : 1 / 2 + η ≤
      ((univ.filter fun p : BitString d × BitString n =>
        C.eval I (Fin.append (ctxOf p.fst) p.snd) 0 = (target p.fst ⬝ᵥ p.snd)).card : ℝ) /
        (2 : ℝ) ^ (d + n)) :
    let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / η ^ 2) + 1)
    ∃ W : Circuit σ m n, W.depth ≤ C.depth + 3 ∧
      W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
      η ^ 3 / (10 * (n : ℝ)) ≤
        ((univ.filter fun x : BitString d => W.eval I (ctxOf x) = target x).card : ℝ) /
          (2 : ℝ) ^ d := by
  classical
  intro k
  let pred : BitString d → BitString n → Bool := fun x r => C.eval I (Fin.append (ctxOf x) r) 0
  have hexp : 1 / 2 + η ≤ 𝔼 x : BitString d, agreement (pred x) (target x) := by
    refine hagree.trans_eq ?_
    rw [Finset.expect_eq_sum_div_card, card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    simp only [agreement_eq_card_div, ← sum_div, div_div, mul_comm ((2 : ℝ) ^ n), ← pow_add,
      ← Nat.cast_sum, card_filter, Fintype.sum_prod_type, pred]
  set good : Finset (BitString d) :=
    univ.filter fun x => 1 / 2 + η / 2 ≤ agreement (pred x) (target x)
  have hgood : η * (2 : ℝ) ^ d ≤ (good.card : ℝ) := by
    have hrev := Fintype.expect_le_add_mul_dens_filter
      (fun x => agreement_le_one (pred x) (target x)) (1 / 2 + η / 2)
    have hd : η ≤ (dens good : ℝ) := by nlinarith [NNRat.cast_nonneg (α := ℝ) (dens good)]
    rwa [nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      le_div_iff₀ (by positivity)] at hd
  obtain ⟨hk_pos, hsize, h2k1⟩ := gl_clog_params hn hη0 hη1
  obtain ⟨masks, guess, hgl⟩ :=
    exists_card_candidate_eq pred target (η / 2) (by positivity) hk_pos hsize good
      fun x hx => (mem_filter.1 hx).2
  obtain ⟨W, hWeval, hWsize, hWdepth⟩ := exists_glLocalWordCircuit (I := I) φ C masks guess hk_pos
  refine ⟨W, hWdepth, hWsize, ?_⟩
  have hfilt_eq : (univ.filter fun x : BitString d => W.eval I (ctxOf x) = target x) =
      univ.filter fun x => candidate (pred x) masks guess = target x :=
    filter_congr fun x _ => by simp only [funext_iff, hWeval, pred]
  rw [hfilt_eq, le_div_iff₀ (by positivity)]
  have hglR : (good.card : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) *
      ((univ.filter fun x : BitString d =>
        candidate (pred x) masks guess = target x).card : ℝ) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hgl
  have h1 : η ^ 3 / (10 * (n : ℝ)) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤ η := by
    have hmul := mul_le_mul_of_nonneg_left h2k1 (by positivity : 0 ≤ η ^ 3 / (10 * (n : ℝ)))
    have hsimp : η ^ 3 / (10 * (n : ℝ)) * (10 * (n : ℝ) / η ^ 2) = η := by
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hpos_2k1 : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ d)]

open scoped Classical in
/-- **Constant-depth local Goldreich–Levin hardcore inverter** [GoldreichLevin1989]: over any
basis extending `Unbounded.extSignature` with majority gates, any circuit `C : Circuit σ (m + n) 1`
predicting `x ⬝ᵥ r` from `(f x, r)` with advantage `ε ∈ (0, 1 / 2]` yields an inverter
`Inv : Circuit σ m n` of depth at most `C.depth + 3` (counting all gates including constants and
negations) and size at most `2 + n * ((2 ^ k - 1) * (C.size + 1) + 1)` recovering `x` on at least
an `ε ^ 3 / (10 * n)` fraction of inputs. -/
theorem exists_glLocalInverter {σ : Signature} {I : Interpretation σ Bool}
    (φ : extSignature.Hom σ) [φ.Preserves (extInterpretation Cslib.majority) I]
    {m n : ℕ} (hn : 1 ≤ n) (f : BitString n → BitString m)
    (C : Cslib.Circuits.Circuit σ (m + n) 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hagree : 1 / 2 + ε ≤ ((univ.filter fun p : BitString n × BitString n =>
        C.eval I (Fin.append (f p.fst) p.snd) 0 = (p.fst ⬝ᵥ p.snd)).card : ℝ) /
          (2 : ℝ) ^ (2 * n)) :
    let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / ε ^ 2) + 1)
    ∃ Inv : Cslib.Circuits.Circuit σ m n, Inv.depth ≤ C.depth + 3 ∧
      Inv.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
      ε ^ 3 / (10 * (n : ℝ)) ≤
        ((univ.filter fun x => Inv.eval I (f x) = x).card : ℝ) / (2 : ℝ) ^ n := by
  rw [two_mul] at hagree
  exact exists_glInverter_general (I := I) φ hn f id C hε0 hε1 hagree

/-! ### Constant-depth Nisan–Wigderson plus Goldreich–Levin `CSD` reconstructor -/

/-- Shared literal layer outputting `(z, !z)` on `N` inputs (size `N`, depth `≤ 1`). -/
private def litLayerExt (φ : extSignature.Hom σ) (N : ℕ) : Circuit σ N (N + N) :=
  (Circuit.id σ N).append
    (Circuit.pi fun p : Fin N =>
      (Circuit.oneGate (σ := extSignature) (.ac .not) fun _ => p).mapOp φ)

private theorem size_litLayerExt (φ : extSignature.Hom σ) (N : ℕ) :
    (litLayerExt φ N).size = N := by
  simp [litLayerExt, Circuit.id]

private theorem depth_litLayerExt_le (φ : extSignature.Hom σ) (N : ℕ) :
    (litLayerExt φ N).depth ≤ 1 := by
  circuit_bound [litLayerExt, Circuit.id]

/-- Depth-`≤ 2` DNF core over the `N + N` positive/negative literal wires computing any Boolean
function `h : BitString N → Bool` depending only on a subset `S` of size at most `a`, using at
most `2 ^ a + 1` gates. -/
private theorem exists_dnfCoreExt (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {N a : ℕ} {h : BitString N → Bool} {S : Finset (Fin N)}
    (hSa : #S ≤ a) (hdep : DependsOn h S) :
    ∃ G : Circuit σ (N + N) 1,
      (∀ z : BitString N, G.eval I ((litLayerExt φ N).eval I z) 0 = h z) ∧
      G.size ≤ 2 ^ a + 1 ∧
      G.depth ≤ 2 := by
  classical
  let eS : Fin #S ↪o Fin N := S.orderEmbOfFin rfl
  let ext (w : BitString #S) : BitString N := fun idx =>
    if hmem : idx ∈ S then w ((S.orderIsoOfFin rfl).symm ⟨idx, hmem⟩) else false
  let trues : Finset (BitString #S) := univ.filter fun w => h (ext w) = true
  let term (q : Fin #trues) : Circuit σ (N + N) 1 :=
    (Circuit.oneGate (σ := extSignature) (.ac (.and #S)) fun k =>
      if (trues.equivFin.symm q).val k then Fin.castAdd N (eS k)
      else Fin.natAdd N (eS k)).mapOp φ
  let topOr : Circuit σ #trues 1 :=
    (Circuit.oneGate (σ := extSignature) (.ac (.or #trues)) id).mapOp φ
  let G : Circuit σ (N + N) 1 := topOr.comp (Circuit.pi term)
  refine ⟨G, fun z => ?_, ?_, by circuit_bound [G, topOr, term]⟩
  · have hlit (b : Bool) (p : Fin N) :
        ((litLayerExt φ N).eval I z (if b then Fin.castAdd N p else Fin.natAdd N p) = true) ↔
          z p = b := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, litLayerExt, Circuit.eval_append,
          Fin.append_right, Circuit.eval_pi,
          Circuit.eval_mapOp (I := extInterpretation Cslib.majority), Circuit.eval_oneGate,
          extInterpretation_ac, interpretation_not, Bool.not_eq_true']
      · simp [litLayerExt]
    rw [Bool.eq_iff_iff]
    simp only [G, topOr, term, Circuit.eval_comp,
      Circuit.eval_mapOp (I := extInterpretation Cslib.majority),
      Circuit.eval_oneGate, Circuit.eval_pi, extInterpretation_ac, interpretation_or,
      interpretation_and, id_eq, decide_eq_true_eq, hlit, ← funext_iff]
    have hagree : h (ext fun k => z (eS k)) = h z := hdep fun idx hidx => by
      simp only [ext, mem_coe.1 hidx, ↓reduceDIte, eS, ← Finset.coe_orderIsoOfFin_apply,
        OrderIso.apply_symm_apply]
    constructor
    · rintro ⟨q, hq⟩
      simpa only [← hq, hagree] using (mem_filter.1 (trues.equivFin.symm q).property).2
    · intro hhz
      exact ⟨trues.equivFin ⟨fun k => z (eS k), mem_filter.2 ⟨mem_univ _, hagree.trans hhz⟩⟩,
        by simp⟩
  · simp only [circuit_simps, G, topOr, term, mul_one]
    exact Nat.add_le_add_right ((card_filter_le _ _).trans <| by
      simpa [BitString.card] using Nat.pow_le_pow_right (by decide : 0 < 2) hSa) 1

open scoped Classical in
/-- **Constant-depth Nisan–Wigderson plus Goldreich–Levin `CSD` reconstructor**
[NisanWigderson1994], [GoldreichLevin1989]: over any basis extending `Unbounded.extSignature` with
majority gates, a circuit distinguisher `D : Circuit σ M 1` achieving two-sided advantage `ε > 0`
(`Cslib.Crypto.PRG.Generator.advantage`) against the Nisan–Wigderson generator instantiated with
`(x, r) ↦ f x ⬝ᵥ r` yields a circuit `Rec : Circuit σ n t` of depth at most `D.depth + 7` (counting
all gates including constants and negations) and size at most
`2 + t * ((2 ^ k - 1) * (S_nw + 1) + 1)` recovering `f x` on at least an
`ε ^ 3 / (10 * t * M ^ 3)` fraction of inputs. -/
theorem exists_constDepth_nw_gl_reconstructor {σ : Signature} {I : Interpretation σ Bool}
    (φ : extSignature.Hom σ) [φ.Preserves (extInterpretation Cslib.majority) I]
    {ℓ n t a M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M) (des : Design ℓ (n + t) a M)
    (f : BitString n → BitString t) (D : Cslib.Circuits.Circuit σ M 1)
    {ε : ℝ} (hε0 : 0 < ε)
    (hdist : ε ≤ (generator des (fun z : BitString (n + t) =>
        f (fun i => z (Fin.castAdd t i)) ⬝ᵥ (fun j => z (Fin.natAdd n j)))).advantage
          (fun y => PMF.pure (D.eval I y 0))) :
    let k := Nat.clog 2 (Nat.ceil (2 * (t : ℝ) * (M : ℝ) ^ 2 / ε ^ 2) + 1)
    let S_nw := D.size + (n + t) + M * (2 ^ a + 1) + 2
    ∃ Rec : Cslib.Circuits.Circuit σ n t, Rec.depth ≤ D.depth + 7 ∧
      Rec.size ≤ 2 + t * ((2 ^ k - 1) * (S_nw + 1) + 1) ∧
      ε ^ 3 / (10 * (t : ℝ) * (M : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval I x = f x).card : ℝ) / (2 : ℝ) ^ n := by
  intro k S_nw
  let g : BitString (n + t) → Bool := fun z =>
    f (fun i => z (Fin.castAdd t i)) ⬝ᵥ (fun j => z (Fin.natAdd n j))
  let test : BitString M → Bool := fun y => D.eval I y 0
  obtain ⟨flipT, hflip⟩ := (generator des g).exists_xor_advantage_pure_eq test
  obtain ⟨i, s, bit, r, u, hscard, hdep, hagree_nw⟩ :=
    exists_dependsOn_half_add_div_le_card_nextBitGuess_eq des g (fun y => test y ^^ flipT)
      hM (hdist.trans_eq hflip)
  have : (φ.comp Unbounded.toExt).Preserves Unbounded.interpretation I :=
    Signature.Hom.Preserves.comp ‹_› (Unbounded.preserves_toExt Cslib.majority)
  have hinput (j : Fin M) :
      ∃ Cj : Circuit σ ((n + t) + (n + t)) 1,
        (∀ z : BitString (n + t), Cj.eval I ((litLayerExt φ (n + t)).eval I z) 0 =
          if hji : (j : ℕ) < i then bit ⟨j, hji⟩ z else if j = i then r else u j) ∧
        Cj.size ≤ 2 ^ a + 1 ∧ Cj.depth ≤ 2 := by
    by_cases hji : (j : ℕ) < i
    · obtain ⟨Gj, hGje, hGjs, hGjd⟩ :=
        exists_dnfCoreExt (I := I) φ (hscard ⟨j, hji⟩) (hdep ⟨j, hji⟩)
      exact ⟨Gj, fun z => by rw [dite_eq_left hji, hGje z], hGjs, hGjd⟩
    · exact ⟨Unbounded.constCircuit (φ.comp Unbounded.toExt) (if j = i then r else u j),
        fun z => by rw [dite_eq_right hji, Unbounded.eval_constCircuit],
        (Unbounded.size_constCircuit _).le.trans (Nat.le_add_left 1 _),
        (Unbounded.depth_constCircuit_le (φ := φ.comp Unbounded.toExt) _).trans (by decide)⟩
  choose inC hinC using hinput
  let Cnw : Circuit σ (n + t) 1 :=
    (negIfExt φ (flipT ^^ !r)).comp (D.comp ((Circuit.pi inC).comp (litLayerExt φ (n + t))))
  have hCnw_eval (z : BitString (n + t)) :
      Cnw.eval I z 0 =
        Cslib.Crypto.PRG.nextBitGuess (fun y => test y ^^ flipT) i r u (fun j => bit j z) := by
    simp only [Cnw, Circuit.eval_comp, eval_negIfExt, Cslib.Crypto.PRG.nextBitGuess,
      Circuit.eval_pi, fun j => (hinC j).1 z, test]
    cases D.eval I _ 0 <;> cases flipT <;> cases r <;> rfl
  have hCnw_size : Cnw.size ≤ S_nw := by
    have hsum : ∑ j : Fin M, (inC j).size ≤ M * (2 ^ a + 1) :=
      (sum_le_sum fun j _ => (hinC j).2.1).trans_eq (by simp)
    have := size_negIfExt_le φ (flipT ^^ !r)
    simp only [circuit_simps, Cnw, S_nw, size_litLayerExt]
    omega
  have hCnw_depth : Cnw.depth ≤ D.depth + 4 := by
    have := depth_negIfExt_le φ (flipT ^^ !r)
    have := fun j => (hinC j).2.2
    have := depth_litLayerExt_le φ (n + t)
    circuit_bound [Cnw]
  have hη0 : 0 < ε / (M : ℝ) := by positivity
  set good := univ.filter fun p : BitString n × BitString t =>
    Cnw.eval I (Fin.append p.fst p.snd) 0 = (f p.fst ⬝ᵥ p.snd)
  have hpair_agree : 1 / 2 + ε / (M : ℝ) ≤ (good.card : ℝ) / (2 : ℝ) ^ (n + t) := by
    convert hagree_nw using 3
    refine card_equiv (Fin.appendEquiv n t) fun p => ?_
    simp only [good, mem_filter, mem_univ, true_and, ← hCnw_eval, g, Fin.appendEquiv,
      Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
  have hη1 : ε / (M : ℝ) ≤ 1 / 2 := by
    have hcard_le : (good.card : ℝ) ≤ (2 : ℝ) ^ (n + t) := by
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp [pow_add])
    linarith [(div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + t))).2 hcard_le]
  obtain ⟨Rec, hRd, hRs, hRagree⟩ :=
    exists_glInverter_general (I := I) φ ht id f Cnw hη0 hη1 hpair_agree
  refine ⟨Rec, by omega, ?_, ?_⟩
  · rw [show Nat.clog 2 (Nat.ceil (2 * (t : ℝ) / (ε / (M : ℝ)) ^ 2) + 1) = k by
      dsimp only [k]
      congr 2
      field_simp] at hRs
    exact hRs.trans <| Nat.add_le_add_left
      (Nat.mul_le_mul_left t (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hCnw_size 1)) 1)) 2
  · rwa [show (ε / (M : ℝ)) ^ 3 / (10 * (t : ℝ)) = ε ^ 3 / (10 * (t : ℝ) * (M : ℝ) ^ 3) by
      field_simp] at hRagree

end LocalGL

/-! ### Tight Hadamard list-decoding list-size bounds -/

/-- Agreement `1 / 2 + ε ≤ agreement w x` is equivalent to relative Hamming distance at most
`1 / 2 - ε` from `BitString.hadamardCode x`. -/
private theorem half_add_le_agreement_iff_hammingDist_le {n : ℕ}
    (w : BitString n → Bool) (x : BitString n) (ε : ℝ) :
    1 / 2 + ε ≤ agreement w x ↔
      (hammingDist (BitString.hadamardCode x) w : ℝ) ≤
        (1 / 2 - ε) * (Fintype.card (BitString n) : ℝ) := by
  have h := (fourierCoeff_signVal_eq_two_mul_agreement_sub_one w x).symm.trans
    (BitString.fourierCoeff_signVal w _)
  rw [← BitString.hadamardCode_eq_parityOn, hammingDist_comm, Fintype.card_fin, mul_div_assoc] at h
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← div_le_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

/-- **Combinatorial Hadamard list-decoding upper bound** [GoldreichLevin1989], [Trevisan2001]:
for every `n` and `0 < ε < 1 / 2`, the Hadamard code is
`(1 / 2 - ε, ⌈1 / (4 * ε ^ 2)⌉ - 1)`-list-decodable. -/
theorem hadamardCode_isListDecodable_ceil_sub_one {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    Code.IsListDecodable (Set.range (BitString.hadamardCode (ι := Fin n)))
      (1 / 2 - ε) (Nat.ceil (1 / (4 * ε ^ 2)) - 1) := by
  classical
  intro w
  have hsub : {c ∈ Set.range (BitString.hadamardCode (ι := Fin n)) |
      (hammingDist c w : ℝ) ≤ (1 / 2 - ε) * Fintype.card (BitString n)} ⊆
      (((univ.filter fun x => 1 / 2 + ε ≤ agreement w x).image BitString.hadamardCode :
        Finset _) : Set _) := by
    rintro _ ⟨⟨x, rfl⟩, hdist⟩
    exact mem_coe.2 (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ x,
      (half_add_le_agreement_iff_hammingDist_le w x ε).2 hdist⟩, rfl⟩)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact card_image_le.trans (card_filter_agreement_ge_le_ceil_sub_one w hε0 hεhalf)

/-- **List-code Hadamard upper bound** [GoldreichLevin1989], [Trevisan2001]: for every `n` and
`0 < ε < 1 / 2`, there exists a `ListCode` encoding via `BitString.hadamardCode` that list decodes
up to radius `1 / 2 - ε` with list size `⌈1 / (4 * ε ^ 2)⌉ - 1`. -/
theorem exists_hadamard_listCode_ceil_sub_one {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ D : ListCode (BitString n) (BitString n) Bool (Nat.ceil (1 / (4 * ε ^ 2)) - 1),
      D.encode = BitString.hadamardCode ∧ D.ListDecodes (1 / 2 - ε) :=
  (Code.isListDecodable_range_iff_exists_listCode BitString.hadamardCode_injective).1
    (hadamardCode_isListDecodable_ceil_sub_one hε0 hεhalf)

/-- **List-code Hadamard lower bound** [Trevisan2001], [ODonnell2014]: for `0 < ε ≤ 1 / 4` and
`⌊1 / (8 * ε ^ 2) + 1 / 2⌋ ≤ n`, every `ListCode` for `BitString.hadamardCode` that list decodes up
to radius `1 / 2 - ε` requires list size at least `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)`. -/
theorem le_listSize_of_hadamard_listDecodes {n L : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hn : Nat.floor (1 / (8 * ε ^ 2) + 1 / 2) ≤ n)
    (D : ListCode (BitString n) (BitString n) Bool L)
    (henc : D.encode = BitString.hadamardCode) (hdec : D.ListDecodes (1 / 2 - ε)) :
    max 1 (Nat.floor (1 / (8 * ε ^ 2)) - 1) ≤ L := by
  classical
  obtain ⟨pred, hpred⟩ := exists_majority_agreement_list_lb hε0 hε1 hn
  refine hpred.trans ((card_le_card fun x hx => ?_).trans (D.card_candidates_le pred))
  exact D.mem_candidates.2 (hdec x pred <| henc ▸
    (half_add_le_agreement_iff_hammingDist_le pred x ε).1 (mem_filter.1 hx).2)

end Cslib.Circuits.Boolean

end
