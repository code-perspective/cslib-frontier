/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Concrete
import CslibFrontier.Tactic.Negligible
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for word-level Naor–Pinkas OPE and computational security

Concrete execution, parameter-regime, and boundary checks over `schnorrGroups` (`d23` and
growing-order prime subgroups) plus a generic fixed-group non-vacuity witness showing that
`PrimeOrderGroupFamily.DDH` is load-bearing in `DDH.opeExpSenderPrivacy`:

1. **Width-`t` scalar OPE end-to-end execution (`t = 3, dP = 2, k = 2, dR = 4, m = 5`):**
   `opeBuildChaffRows`, `opeSenderEvalRows`, `opeSelectOT`, and `opeInterpolateZeroNat` recover
   `P(4) = 5 (mod 11)` for `P(y) = 3 + 2 y + y²` on `d23` with `m = 5 < t * k = 6` (below the
   Guruswami–Sudan threshold), while altering a choice index changes the OT-selected view.
2. **Width-`t` exponent-domain OPE end-to-end execution (`decide` + `opeExp_complete`):**
   `opeExpReceiverKeys`, `opeExpSenderReplyWithCoins`, and `opeExpDecryptSelected` recover the
   exact encoded group elements `Q(xᵢ, S(xᵢ)) • g` for `t = 3, dP = 2, k = 2, m = 5` on `d23`
   (while altering a choice index fails), and `opeExpReceiverReconstruct` recovers `5 • g`.
3. **Negative `t = 2` recovery witness (`t2_k1_m3_chaffTable_recovers_secret_d23`):**
   at hardcoded `t = 2, k = 1, m = 3 > t * k = 2` on `d23` (`dP = 2`), collinearity testing over
   all `2³ = 8` slot triples uniquely identifies the hidden linear curve `S` and recovers the
   receiver's secret `α = 4` without any prior candidate secret.
4. **Support-quantified `negligible_advantage_opeLocalReceiverPrivacy` positive witnesses:**
   direct invocations on `schnorrGroups` with fixed `PMF.pure d23` (`k = 1` and `t = 3, k = 2,
   m = 5`, previously vacuous on `schnorrGroups` due to order-2 `d3`), on any growing-order setup
   with unbounded `k n = n`, and concretely instantiated on a growing-order `schnorrGroups` setup.
5. **Full-table non-hiding and fixed-group non-vacuity witnesses:**
   `opeChaffTable_d23_full_ne`, `not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ`,
   and `not_opeExpSenderPrivacy_const`.
-/

public section

namespace CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ObliviousPolyEval
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Schnorr group (`p = 23`, `q = 11`, `g = 2`) execution and boundary tests -/

/-- Order-11 Schnorr subgroup modulo `23` with generator `2`. -/
@[expose] def d23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by norm_num
  prime_order := by norm_num
  one_lt_generator := by norm_num
  generator_lt := by norm_num
  generator_pow := by norm_num

/-- Concrete width-3 scalar OPE round-trip and wrong-choice boundary on `d23` (`q = 11`) in the
safe parameter regime `t = 3, dP = 2, k = 2, dR = 4, m = 5 < t * k = 6`:
`P(y) = 3 + 2 y + y²`, `α = 4`, `sTail = [5, 2]`, `rTail = [6, 7, 1, 3]`,
`pts = [1, 2, 3, 4, 5]`, `chaffRows = [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]`,
`choices = [0, 1, 2, 1, 0]` yields `P(4) = 27 ≡ 5 (mod 11)` via `opeInterpolateZeroNat`, while
altering the first OT choice index alters `opeSelectOT`. -/
theorem scalar_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3, 4, 5]
    let chaffRows := [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]
    let choices := [0, 1, 2, 1, 0]
    let rows := opeBuildChaffRows q 4 [5, 2] pts chaffRows choices
    let evalRows := opeSenderEvalRows q pCoeffs [6, 7, 1, 3] pts rows
    opeInterpolateZeroNat q pts (opeSelectOT choices evalRows) = 5 ∧
      opePolyEvalNat q pCoeffs 4 = 5 ∧
      opeSelectOT [1, 1, 2, 1, 0] evalRows ≠ opeSelectOT choices evalRows := by
  have hpts : (([1, 2, 3, 4, 5] : List ℕ).map
      (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).Nodup := by
    decide
  have : Fact (schnorrGroups.order d23).Prime := ⟨schnorrGroups.prime_order d23⟩
  have hcomp := ope_complete (q := schnorrGroups.order d23) (dP := 2) (k := 2) (dR := 4) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5, 2]) (rTail := [6, 7, 1, 3]) (pts := [1, 2, 3, 4, 5])
    (chaffRows := [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]) (choices := [0, 1, 2, 1, 0])
    (by decide) (by decide) (by decide) (by decide) hpts (by decide) (by decide) (by decide)
    (fun i hi => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by simp)
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hflip :
      let q := schnorrGroups.order d23
      let rows := opeBuildChaffRows q 4 [5, 2] [1, 2, 3, 4, 5]
        [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]] [0, 1, 2, 1, 0]
      let evalRows := opeSenderEvalRows q [3, 2, 1] [6, 7, 1, 3] [1, 2, 3, 4, 5] rows
      opeSelectOT [1, 1, 2, 1, 0] evalRows ≠ opeSelectOT [0, 1, 2, 1, 0] evalRows := by
    decide
  exact ⟨hcomp.trans hev, hev, hflip⟩

/-- Concrete width-3 exponent-domain OPE word-level decryption (`decide`) and reconstruction
(`opeExp_complete`) on `d23` (`t = 3, dP = 2, k = 2, dR = 4, m = 5`), plus wrong-choice boundary
rejection. -/
theorem exp_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3, 4, 5]
    let chaffRows := [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]
    let choices := [0, 1, 2, 1, 0]
    let recvCoins := [2, 3, 4, 5, 6]
    let randRows := [[1, 2, 3], [4, 5, 6], [7, 8, 9], [2, 4, 6], [3, 5, 7]]
    let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
    let uWord := schnorrGroups.smul (d23, 7, gW)
    let rows := opeBuildChaffRows q 4 [5, 2] pts chaffRows choices
    let evalRows := opeSenderEvalRows q pCoeffs [6, 7, 1, 3] pts rows
    let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord choices recvCoins
    let ctRows := opeExpSenderReplyWithCoins schnorrGroups d23 pCoeffs [6, 7, 1, 3] pts rows uWord
      pk0s randRows
    let expectedWords := (opeSelectOT choices evalRows).map fun y => schnorrGroups.smul (d23, y, gW)
    opeExpDecryptSelected schnorrGroups d23 choices recvCoins ctRows = expectedWords ∧
      opeExpDecryptSelected schnorrGroups d23 [1, 1, 2, 1, 0] recvCoins ctRows ≠ expectedWords ∧
      opeExpReceiverReconstruct schnorrGroups d23 pts
        ((opeSelectOT choices evalRows).map fun (y : ℕ) =>
          (y : ZMod q) • schnorrGroups.generator d23) =
        (5 : ZMod q) • schnorrGroups.generator d23 := by
  have hdec :
      let q := schnorrGroups.order d23
      let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
      let uWord := schnorrGroups.smul (d23, 7, gW)
      let rows := opeBuildChaffRows q 4 [5, 2] [1, 2, 3, 4, 5]
        [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]] [0, 1, 2, 1, 0]
      let evalRows := opeSenderEvalRows q [3, 2, 1] [6, 7, 1, 3] [1, 2, 3, 4, 5] rows
      let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord [0, 1, 2, 1, 0] [2, 3, 4, 5, 6]
      let ctRows := opeExpSenderReplyWithCoins schnorrGroups d23 [3, 2, 1] [6, 7, 1, 3]
        [1, 2, 3, 4, 5] rows uWord pk0s
        [[1, 2, 3], [4, 5, 6], [7, 8, 9], [2, 4, 6], [3, 5, 7]]
      let expectedWords := (opeSelectOT [0, 1, 2, 1, 0] evalRows).map fun y =>
        schnorrGroups.smul (d23, y, gW)
      opeExpDecryptSelected schnorrGroups d23 [0, 1, 2, 1, 0] [2, 3, 4, 5, 6] ctRows =
          expectedWords ∧
        opeExpDecryptSelected schnorrGroups d23 [1, 1, 2, 1, 0] [2, 3, 4, 5, 6] ctRows ≠
          expectedWords := by
    decide
  have hchoice_le : ∀ (i : ℕ) (hi : i < ([1, 2, 3, 4, 5] : List ℕ).length),
      ([0, 1, 2, 1, 0] : List ℕ)[i]'(by omega) ≤
        (([[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]] : List (List ℕ))[i]'(by omega)).length :=
    fun i hi => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by simp
  have hrand_row : ∀ (i : ℕ) (hi : i < ([1, 2, 3, 4, 5] : List ℕ).length),
      (([[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]] : List (List ℕ))[i]'(by omega)).length + 1 ≤
        (([[1, 2, 3], [4, 5, 6], [7, 8, 9], [2, 4, 6], [3, 5, 7]] :
          List (List ℕ))[i]'(by omega)).length :=
    fun i hi => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by simp
  have hrec := (opeExp_complete schnorrGroups d23 (dP := 2) (k := 2) (dR := 4) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5, 2]) (rTail := [6, 7, 1, 3]) (pts := [1, 2, 3, 4, 5])
    (chaffRows := [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]) (choices := [0, 1, 2, 1, 0])
    (recvCoins := [2, 3, 4, 5, 6])
    (randRows := [[1, 2, 3], [4, 5, 6], [7, 8, 9], [2, 4, 6], [3, 5, 7]])
    ((7 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hchoice_le hrand_row).2
  have hsel := opeSelectOT_senderEvalRows_chaffRows (schnorrGroups.order d23) 4 [3, 2, 1]
    [6, 7, 1, 3] [5, 2] [1, 2, 3, 4, 5] [[8, 9], [10, 1], [2, 3], [4, 5], [6, 7]]
    [0, 1, 2, 1, 0] le_rfl le_rfl hchoice_le
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hevZ : (opePolyOfList (schnorrGroups.order d23) [3, 2, 1]).eval
      (4 : ZMod (schnorrGroups.order d23)) = (5 : ZMod (schnorrGroups.order d23)) := by
    have h4 := opePolyEvalNat_cast_eq (schnorrGroups.order d23) [3, 2, 1] 4
    rw [hev] at h4
    simpa only [Nat.cast_ofNat] using h4.symm
  refine ⟨hdec.1, hdec.2, ?_⟩
  rw [hsel, List.map_map]
  simpa only [Function.comp_def, Nat.cast_ofNat, hevZ] using hrec

/-- Negative `t = 2` recovery witness on `d23` (`q = 11`): for nonlinear degree `dP = 2` with
`k = 1` and width `t = 2`, completeness requires `m ≥ dP * k + 1 = 3 > t * k = 2` evaluation
points (`pts = [1, 2, 3]`). Scanning the `2³ = 8` slot triples `(j₀, j₁, j₂)` of the width-2 chaff
table for collinearity (`y₀ + y₂ ≡ 2 y₁ (mod 11)`) uniquely identifies the receiver's true slots
`(0, 1, 0)` and recovers the hidden secret `α = 4` (`2 y₀ - y₁ ≡ 4 (mod 11)`) directly from the
chaff table alone. -/
theorem t2_k1_m3_chaffTable_recovers_secret_d23 :
    let q := schnorrGroups.order d23
    let rows := opeBuildChaffRows q 4 [5] [1, 2, 3] [[8], [2], [10]] [0, 1, 0]
    let y (r : ℕ) (j : Fin 2) : ZMod q := ((rows.getD r []).getD j.val 0 : ZMod q)
    let collinear (j : Fin 2 × Fin 2 × Fin 2) : Prop :=
      y 0 j.1 + y 2 j.2.2 = 2 * y 1 j.2.1
    (∀ j : Fin 2 × Fin 2 × Fin 2, collinear j ↔ j = (0, 1, 0)) ∧
      (∀ j : Fin 2 × Fin 2 × Fin 2, collinear j → 2 * y 0 j.1 - y 1 j.2.1 = (4 : ZMod q)) := by
  decide

/-- Concrete instantiation of the full chaff-table non-hiding boundary on `d23`: with `t = 3`,
`k = 1`, `pts = [1, 2]` (`k + 1 = 2`), and `n = 4`, secrets `0` and `1` induce distinct
full chaff-table laws. -/
theorem opeChaffTable_d23_full_ne :
    (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 3 1 0 [1, 2])).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 3 1 1 [1, 2])).map Prod.snd :=
  opeChaffTable_full_ne_of_ne schnorrGroups 4 d23 (by decide)
    (hpts := by decide) (hcard := by decide) (hne := by decide)

/-! ### Positive witnesses for support-quantified `negligible_advantage_opeLocalReceiverPrivacy` -/

/-- Direct invocation of `negligible_advantage_opeLocalReceiverPrivacy` on `schnorrGroups` with
`setup = fun _ => PMF.pure d23` and `k = fun _ => 1` (previously vacuous on `schnorrGroups` due to
order-2 descriptors in `schnorrGroups.Desc`). -/
theorem negligible_opeLocalReceiverPrivacy_d23
    (D : ∀ _ d, (({0} : Finset (Fin ([1, 2] : List ℕ).length)) → Fin 3 →
      ZMod (schnorrGroups.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((PMF.pure d23).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 1 0 [1, 2])).map
          fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind (D n d))
      ((PMF.pure d23).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 1 1 [1, 2])).map
          fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind
          (D n d)) :=
  negligible_advantage_opeLocalReceiverPrivacy schnorrGroups (fun _ => PMF.pure d23)
    (fun _ => 3) (fun _ => 1) (fun _ => by decide) ⟨3, 0, fun _ => by simp⟩
    ⟨1, 0, fun _ => by simp⟩ (fun _ _ => [1, 2]) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ _ => by decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ _ => {0}) (fun _ _ _ => by decide) D

/-- Positive local `≤ 2`-row receiver-privacy witness for the safe `t = 3, dP = 2, k = 2, m = 5`
regime on `d23` (`pts = [1, 2, 3, 4, 5]`, `I = {0, 1}`). -/
theorem negligible_opeLocalReceiverPrivacy_t3_k2_d23
    (D : ∀ _ d, (({0, 1} : Finset (Fin ([1, 2, 3, 4, 5] : List ℕ).length)) → Fin 3 →
      ZMod (schnorrGroups.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((PMF.pure d23).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 2 4 [1, 2, 3, 4, 5])).map
          fun res (i : ({0, 1} : Finset (Fin ([1, 2, 3, 4, 5] : List ℕ).length))) (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind (D n d))
      ((PMF.pure d23).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 2 7 [1, 2, 3, 4, 5])).map
          fun res (i : ({0, 1} : Finset (Fin ([1, 2, 3, 4, 5] : List ℕ).length))) (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind
          (D n d)) :=
  negligible_advantage_opeLocalReceiverPrivacy schnorrGroups (fun _ => PMF.pure d23)
    (fun _ => 3) (fun _ => 2) (fun _ => by decide) ⟨3, 0, fun _ => by simp⟩
    ⟨2, 0, fun _ => by simp⟩ (fun _ _ => [1, 2, 3, 4, 5]) (fun _ _ => 4) (fun _ _ => 7)
    (fun _ _ _ => by decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ _ => {0, 1}) (fun _ _ _ => by decide) D

/-- Direct invocation of `negligible_advantage_opeLocalReceiverPrivacy` on any growing-order setup
(`n + 2 ≤ F.order d` on `(setup n).support`) with unbounded linear curve-degree schedule `k n = n`
and `pts n _ = List.range' 1 (n + 1)`. -/
theorem negligible_opeLocalReceiverPrivacy_unbounded_k (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (hord : ∀ n, ∀ d ∈ (setup n).support, n + 2 ≤ F.order d)
    (α₀ α₁ : ℕ → F.Desc → ℕ)
    (D : ∀ n d,
      ((Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n) →
        Fin 3 → ZMod (F.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d 3 n (α₀ n d) (List.range' 1 (n + 1)))).map
          fun res (i : Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n)
              (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d))
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d 3 n (α₁ n d) (List.range' 1 (n + 1)))).map
          fun res (i : Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n)
              (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d)) := by
  refine negligible_advantage_opeLocalReceiverPrivacy F setup (fun _ => 3) (fun n => n)
    (fun _ => by decide) ⟨3, 0, fun _ => by simp⟩ ⟨1, 1, fun n => by simp⟩
    (fun n _ => List.range' 1 (n + 1)) α₀ α₁ (fun n _ _ => by simp) ?_ ?_
    (fun n _ => Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n) ?_ D
  · intro n d hd
    have hge := hord n d hd
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    rw [List.nodup_map_iff_inj_on (List.nodup_range' (s := 1) (n := n + 1) (step := 1) Nat.one_pos)]
    intro x hx y hy hxy
    simp only [List.mem_range'] at hx hy
    have hcast : x % F.order d = y % F.order d := (ZMod.natCast_eq_natCast_iff' x y _).mp hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast
  · intro n d hd x hx
    have hge := hord n d hd
    simp only [List.mem_range'] at hx
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro n _ _
    have hsub : (Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n) ⊆
        Finset.univ.image (Fin.castLE (by simp : n ≤ (List.range' 1 (n + 1)).length)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp))

/-- Non-vacuity of growing-order Schnorr setups: for every `n`, there exists a valid Schnorr
subgroup descriptor of prime order at least `n + 2` (via Dirichlet's theorem on primes in
arithmetic progressions and cyclicity of `(ZMod p)ˣ`). -/
theorem exists_schnorrDesc_order_ge (n : ℕ) :
    ∃ d : schnorrGroups.Desc, n + 2 ≤ schnorrGroups.order d := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (n + 2)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq q (q := q) (a := 1) hq_prime.ne_zero
      (Nat.coprime_one_left q)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp_prime.one_le).mp hp_mod.symm
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have : p - 1 = 0 := by rw [hk, show k = 0 by omega, mul_zero]
    have := hp_prime.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  let u : (ZMod p)ˣ := g ^ k
  have hu_pow : u ^ q = 1 := by
    dsimp only [u]; rw [← pow_mul, mul_comm, ← hk, ← hord, pow_orderOf_eq_one]
  have hu_ne : u ≠ 1 := by
    intro h1
    have hle : orderOf g ≤ k := Nat.le_of_dvd hk_pos (orderOf_dvd_of_pow_eq_one h1)
    have hq2 := hq_prime.two_le
    nlinarith
  have hval_ne0 : (u : ZMod p).val ≠ 0 := by
    intro h0; exact u.ne_zero ((ZMod.val_eq_zero _).mp h0)
  have hval_ne1 : (u : ZMod p).val ≠ 1 := by
    intro h1
    apply hu_ne; apply Units.ext
    rw [Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod p), h1, Nat.cast_one]
  refine ⟨{
    modulus := p
    order := q
    generatorResidue := (u : ZMod p).val
    prime_modulus := hp_prime
    prime_order := hq_prime
    one_lt_generator := by omega
    generator_lt := ZMod.val_lt _
    generator_pow := by
      have hmod : (((u : ZMod p).val ^ q : ℕ) : ZMod p) = (1 : ZMod p) := by
        push_cast; rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
      have h2 := (ZMod.natCast_eq_natCast_iff' ((u : ZMod p).val ^ q) 1 p).mp (by simpa using hmod)
      rwa [Nat.mod_eq_of_lt hp_prime.one_lt] at h2 }, hq_ge⟩

/-- Concrete zero-hypothesis instantiation of `negligible_opeLocalReceiverPrivacy_unbounded_k` on
`schnorrGroups` with unbounded linear curve degree `k n = n`. -/
noncomputable def growingSchnorrSetup (n : ℕ) : PMF schnorrGroups.Desc :=
  PMF.pure (exists_schnorrDesc_order_ge n).choose

example (D : ∀ n d,
    ((Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n) →
      Fin 3 → ZMod (schnorrGroups.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((growingSchnorrSetup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 n 0 (List.range' 1 (n + 1)))).map
          fun res (i : Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n)
              (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind (D n d))
      ((growingSchnorrSetup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 n 1 (List.range' 1 (n + 1)))).map
          fun res (i : Finset.univ.filter fun i : Fin (List.range' 1 (n + 1)).length => i.val < n)
              (j : Fin 3) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind
          (D n d)) :=
  negligible_opeLocalReceiverPrivacy_unbounded_k schnorrGroups growingSchnorrSetup
    (fun n d hd => by
      rw [growingSchnorrSetup, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd; exact (exists_schnorrDesc_order_ge n).choose_spec)
    (fun _ _ => 0) (fun _ _ => 1) D

/-! ### Generic fixed-group non-vacuity (`not_opeExpSenderPrivacy_const`) -/

/-- **Fixed-group non-vacuity of `OPEExpSenderPrivacy`:** for every `PrimeOrderGroupFamily F` and
every fixed descriptor `d : F.Desc`, `OPEExpSenderPrivacy` fails on `fun _ => PMF.pure d`, showing
that the `PrimeOrderGroupFamily.DDH` premise of `DDH.opeExpSenderPrivacy` is load-bearing. -/
theorem not_opeExpSenderPrivacy_const (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ OPEExpSenderPrivacy F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 2) := by
  intro hsec
  have hneg := hsec (opeExpZeroBranchDistinguisher F) (isPPT_opeExpZeroBranchDistinguisher F)
  have hconst : Negligible fun _ : ℕ =>
      ((F.order d - 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) ^ 2 := by
    negligible using fun n => tsub_le_iff_right.mp (advantage_opeExpSenderGame_zeroBranch_ge F d n)
  exact not_negligible_const (div_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))) hconst

/-! ### Concrete security, finite-control reduction, and sharpness checks (`Concrete.lean`) -/

example : opeOTHybridConcreteError 2 3 < 1 := by norm_num [opeOTHybridConcreteError]
example : opeLocalReceiverConcreteError 3 1 4 < 1 := by
  norm_num [opeLocalReceiverConcreteError]
example : opeExpReceiverKeysConcreteError 3 3 < 1 := by
  norm_num [opeExpReceiverKeysConcreteError]
example : opeExpOrderConcreteError (1 / 2) 11 1 3 2 8 < 1 :=
  opeExpOrderConcreteError_lt_one_of_bounds (by norm_num) le_rfl (by norm_num)

example :
    Game.IndistinguishableWithin
      (fun (D : ∀ _ d,
          (({0} : Finset (Fin ([1, 2] : List ℕ).length)) →
            Fin 3 → ZMod (schnorrGroups.order d)) → Game) n =>
        (PMF.pure d23).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 1 0 [1, 2])).map
            fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) (j : Fin 3) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind
            (D n d))
      (fun (D : ∀ _ d,
          (({0} : Finset (Fin ([1, 2] : List ℕ).length)) →
            Fin 3 → ZMod (schnorrGroups.order d)) → Game) n =>
        (PMF.pure d23).bind fun d =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups n d 3 1 1 [1, 2])).map
            fun res (i : ({0} : Finset (Fin ([1, 2] : List ℕ).length))) (j : Fin 3) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d))).bind
            (D n d))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => opeLocalReceiverConcreteError 3 1 n) :=
  opeLocalReceiverPrivacy_indistinguishableWithin schnorrGroups (fun _ => PMF.pure d23)
    (fun _ => 3) (fun _ => 1) (fun _ _ => [1, 2]) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ => by decide) (fun _ _ _ => by decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ d hd => by rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun _ _ => {0}) (fun _ _ _ => by decide)

example :
    (1 : ℝ≥0) - ((3 ^ (1 + 1) - 1 : ℕ) : ℝ≥0) / (schnorrGroups.order d23 : ℝ≥0) -
        (((3 - 1) * (1 + 1) : ℕ) : ℝ≥0) / 2 ^ 6 ≤
      Game.advantage
        (((ProbComp.eval (opeReceiverPrepare schnorrGroups 6 d23 3 1 0 [1, 2])).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (schnorrGroups.order d23) 3 1 0 [1, 2]))
        (((ProbComp.eval (opeReceiverPrepare schnorrGroups 6 d23 3 1 1 [1, 2])).map Prod.snd).bind
          (opeFullChaffLagrangeDistinguisher (schnorrGroups.order d23) 3 1 0 [1, 2])) ∧
      let I : Finset (Fin ([1, 2] : List ℕ).length) :=
        Finset.univ.image (Fin.castLE (by decide : 1 + 1 ≤ ([1, 2] : List ℕ).length))
      ¬ Game.IndistinguishableWithin
        (fun (D : (I → Fin 3 → ZMod (schnorrGroups.order d23)) → Game) m =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups m d23 3 1 0 [1, 2])).map
            fun res (i : I) (j : Fin 3) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d23))).bind D)
        (fun (D : (I → Fin 3 → ZMod (schnorrGroups.order d23)) → Game) m =>
          ((ProbComp.eval (opeReceiverPrepare schnorrGroups m d23 3 1 1 [1, 2])).map
            fun res (i : I) (j : Fin 3) =>
              ((res.2.getD i.val.val []).getD j.val 0 : ZMod (schnorrGroups.order d23))).bind D)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  have hnodup :
      ((([1, 2] : List ℕ).take (1 + 1)).map
        (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).Nodup := by
    decide
  have hne : (0 : ZMod (schnorrGroups.order d23)) ≠ (1 : ZMod (schnorrGroups.order d23)) := by
    decide
  refine ⟨advantage_opeChaffTable_full_ge schnorrGroups 6 d23
    (by decide) (by decide) hnodup hne, ?_⟩
  refine not_opeLocalReceiverPrivacy_indistinguishableWithin_of_card_succ schnorrGroups 6 d23
    (by decide) (by decide) hnodup hne ?_
  rw [lt_tsub_iff_right, lt_tsub_iff_right]
  dsimp only [d23, schnorrGroups]
  norm_num

example :
    ((schnorrGroups.order d23 - 1 : ℕ) : ℝ≥0) / (schnorrGroups.order d23 : ℝ≥0) ^ 2 -
        (3 : ℝ≥0) / 2 ^ 6 ≤
      Game.advantage
        (opeExpSenderRealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher schnorrGroups) 6)
        (opeExpSenderIdealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 2) (opeExpZeroBranchDistinguisher schnorrGroups) 6) ∧
      ¬ Game.IndistinguishableWithin
        (opeExpSenderRealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 2))
        (opeExpSenderIdealGame schnorrGroups (fun _ => PMF.pure d23) (fun _ => 1) (fun _ => 0)
          (fun _ => 0) (fun _ => 1) (fun _ => 2))
        WithinOPEExpControl (fun _ _ => (1 / 1000 : ℝ≥0)) := by
  refine ⟨advantage_opeExpSenderGame_zeroBranch_ge schnorrGroups d23 6, ?_⟩
  obtain ⟨B, _, _, hw⟩ := exists_withinOPEExpControl_opeExpZeroBranchDistinguisher schnorrGroups
  refine not_opeExpSender_indistinguishableWithin_const_at schnorrGroups d23
    ⟨B, 6, hw 6, ?_⟩
  rw [lt_tsub_iff_right, show schnorrGroups.order d23 = 11 from rfl,
    show (11 - 1 : ℕ) = 10 from rfl]
  norm_num

end CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity
