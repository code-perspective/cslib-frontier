/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security tests for Schnorr ROM signatures

Ordinary-import client checks for `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete`:
concrete `schnorrConcreteError` checks (128-bit regime, `q = 1` `< 1` regime vs vacuous `≥ 1`
boundaries, `q = 0` boundary), concrete `d23` `ComputesOracleInTime` instantiations (both `0`-query
and `1`-query input-reading word forgers with concrete `pkLen = 5`), uniform `F.DiscreteLog` and
`WithinDiscreteLogControl` discharge from the schedule-uniform certificate, and negative boundary
checks rejecting exponential schedules and zero-state finite-control bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrMerkle

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal

/-- Fixed Schnorr group description (`p = 23`, `q = 11`, `g = 2`) for concrete tests. -/
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem width3_poly : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary := by
  fun_prop

private theorem width3_le_d23 (_ : ℕ) : 2 ^ 3 ≤ schnorrGroups.order d23 := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  omega

private theorem schnorrGroups_encode_length_le_size (d : schnorrGroups.Desc)
    (u : schnorrGroups.Carrier d) : (schnorrGroups.encode d u).length ≤ d.modulus.size := by
  have : NeZero d.modulus := ⟨d.prime_modulus.ne_zero⟩
  simpa [schnorrGroups, SchnorrGroup.encode, Nat.size_eq_bits_len] using
    Nat.size_le_size (Nat.le_of_lt (ZMod.val_lt _))

-- Concrete 128-bit security parameter check: `n = 128`, `m = 128`, `q = 2^20`, `ε_DL = 2^(-256)`.
example : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) < 1 / 2 ^ 80 := by
  have hcoe : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) =
      √(1048577 * (1 / 2 ^ 256 : ℝ)) +
        ((3 * 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) +
        ((2 * (2 ^ 20) ^ 2 + 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) := by
    simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast
    norm_num
  have hsqrt : √(1048577 * (1 / 2 ^ 256 : ℝ)) ≤ 1 / 2 ^ 117 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · norm_num
  rw [hcoe]
  norm_num at hsqrt ⊢
  linarith

-- Boundary case `q = 0` (zero signing/hash queries): statistical error only `(1/2^n + 1/2^m)`.
example (n m : ℕ) :
    schnorrConcreteError 0 n m 0 = 1 / 2 ^ n + 1 / 2 ^ m := by
  simp [schnorrConcreteError]

-- Concrete `q = 1` non-vacuous `< 1` regime vs vacuous `≥ 1` boundaries (large `ε_DL` / small `m`).
example :
    schnorrConcreteError 1 6 5 (1 / 64 : ℝ≥0) < 1 ∧
      1 ≤ schnorrConcreteError 1 6 5 (1 / 2 : ℝ≥0) ∧
      1 ≤ schnorrConcreteError 1 6 2 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsqrt : NNReal.sqrt (((1 : ℕ) + 1 : ℝ≥0) * (1 / 64 : ℝ≥0)) ≤ (1 / 4 : ℝ≥0) := by
      have hsq : ((1 : ℕ) + 1 : ℝ≥0) * (1 / 64 : ℝ≥0) ≤ (1 / 4 : ℝ≥0) * (1 / 4 : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; norm_num
      simpa [NNReal.sqrt_mul_self] using NNReal.sqrt_le_sqrt.mpr hsq
    have hlt : (1 / 4 : ℝ≥0) + ((3 * 1 + 1 : ℕ) : ℝ≥0) / (2 ^ 6 : ℝ≥0) +
        ((2 * 1 ^ 2 + 1 + 1 : ℕ) : ℝ≥0) / (2 ^ 5 : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; norm_num
    refine lt_of_le_of_lt ?_ hlt
    unfold schnorrConcreteError
    gcongr
  · have h1 : (1 : ℝ≥0) ≤ NNReal.sqrt (((1 : ℕ) + 1 : ℝ≥0) * (1 / 2 : ℝ≥0)) := by
      have heq : ((1 : ℕ) + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 := by ext; norm_num
      rw [heq, NNReal.sqrt_one]
    exact h1.trans (le_add_right (le_add_right le_rfl))
  · have h1 : (1 : ℝ≥0) ≤ ((2 * 1 ^ 2 + 1 + 1 : ℕ) : ℝ≥0) / (2 ^ 2 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; norm_num
    exact h1.trans (le_add_left le_rfl)

-- Explicit `ComputesOracleInTime` constant word-forger instantiation on `d23` with concrete
-- `pkLen = 5`: yields one fixed finite-control uncurried reduction machine outside `∀ n clock`.
private noncomputable def constEmptyWordForger :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun _ _ => pure ([], [])

example :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D : ℕ),
      ComputesInControlTimeOn schnorrGroups.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          C * (n' + (schnorrGroups.encDesc d').length + pk'.length +
            clock + queryBound + pkLen' + 1) ^ D)
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock queryBound
            pkLen' n' (d', pk')) ∧
      IsPPTOn schnorrGroups.encSchnorrConcreteForkInput encBits
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock queryBound
            pkLen' n' (d', pk')) ∧
      ∀ n clock : ℕ, 3 ≤ clock →
        Game.succProbability (wordEufCmaGame (encBitString 3)
            (schnorrGroups.schnorrNativeROMScheme n d23 3) (constEmptyWordForger n)) ≤
          schnorrConcreteError 0 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
              (schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0 5)
              n)) := by
  have hconst := computableInTimeAndSpace_almostConstTime
    (encIn := encProd encUnary encBits) (encOut := encProd encBits encBits)
    (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) (fun _ _ => rfl)
  have hlen : almostConstTime (encProd encUnary encBits) (encProd encBits encBits)
      (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) = 3 := by
    simp [almostConstTime, encProd_apply, delimit, encBits_apply]
  have hcomp : ComputesOracleInTime (encProd encBits encBits) (fun _ _ => 3)
      constEmptyWordForger :=
    ((hconst.computesOracleInTimeOn).mono fun _ => by rw [hlen]).congr fun _ _ _ _ => rfl
  have hq : ∀ n (pk : List Bool), pk.length ≤ 5 → (constEmptyWordForger n pk).IsQueryBounded 0 :=
    fun _ _ _ => OracleComp.IsCostBounded.pure _ 0
  obtain ⟨k, Control, hfin, machine, tapes, states, C, D, htime, hppt, hred⟩ :=
    schnorrGroups.exists_schnorrConcreteForkingReduction_of_computesOracleInTime
      width3_poly width3_le_d23 (fun _ u => schnorrGroups_encode_length_le_size d23 u) hcomp hq
  exact ⟨k, Control, hfin, machine, tapes, states, C, D, htime, hppt,
    fun n clock hclock => hred n clock fun _ _ => hclock⟩

/-- Concrete `1`-query input-reading word forger: queries the random oracle on `pk` (capping the
reply to `3` bits) and outputs `(pk, reply)`. -/
private def oneQueryWordForger :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun _ pk => do
    let c ← List.take 3 <$> ProbOracleComp.query (true, pk)
    return (pk, c)

private theorem isOraclePPT_oneQueryWordForger :
    IsOraclePPT (encProd encBits encBits) oneQueryWordForger := by
  realize_ppt [oneQueryWordForger]

private theorem isQueryBounded_oneQueryWordForger (n : ℕ) (pk : List Bool) :
    (oneQueryWordForger n pk).IsQueryBounded 1 := by
  dsimp only [oneQueryWordForger]
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (true, pk))).bind fun _ => .pure _ 0

-- Positive concrete `d23` witness (`q = 1`, `pkLen = 5`, zero uninstantiated hypotheses):
-- instantiates the schedule-uniform certificate and single `ControlProfile` across all `n`.
example :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (clock : ℕ → ℕ)
        (B : ControlTime.ControlProfile),
      let dlAdv : ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) (clock n) 1 5 n input
      PolynomiallyBounded B.profile ∧
      IsPPTOn schnorrGroups.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, schnorrGroups.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (wordEufCmaGame (encBitString 3)
            (schnorrGroups.schnorrNativeROMScheme n d23 3) (oneQueryWordForger n)) ≤
          schnorrConcreteError 1 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23) dlAdv n)) := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp isOraclePPT_oneQueryWordForger
  obtain ⟨c, d, hle⟩ := ht.exists_le
  have hcap : ∀ n m, m ≤ 5 → t n m ≤ c * (n + 6) ^ d := fun n m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp; omega) d))
  obtain ⟨k, Control, hfin, machine, -, -, -, -, B, hBpoly, -, hppt, hwithin, hred⟩ :=
    schnorrGroups.exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime
      (description := fun _ => d23) (width := fun _ => 3) (clock := fun n => c * (n + 6) ^ d)
      (q := fun _ => 1) (pkLen := fun _ => 5) width3_poly (by fun_prop) (by fun_prop) (by fun_prop)
      width3_le_d23 (fun _ u => schnorrGroups_encode_length_le_size d23 u) hcomp hcap
      (fun n pk _ => isQueryBounded_oneQueryWordForger n pk)
  exact ⟨k, Control, hfin, machine, fun n => c * (n + 6) ^ d, B, hBpoly, hppt, hwithin, hred⟩

-- Positive witness discharging `F.DiscreteLog` and `WithinDiscreteLogControl` directly from the
-- schedule-uniform concrete reduction certificate with `q = 1` and concrete polynomial `pkLen`.
example (F : PrimeOrderGroupFamily) (description : ℕ → F.Desc) {pkLen : ℕ → ℕ}
    (hpkLen : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    {εDL : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      F.WithinDiscreteLogControl εDL) :
    Negligible (fun n => Game.succProbability (wordEufCmaGame (encBitString n)
        (F.schnorrNativeROMScheme n (description n) n) (oneQueryWordForger n))) ∧
      ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n : ℕ,
          Game.succProbability (wordEufCmaGame (encBitString n)
              (F.schnorrNativeROMScheme n (description n) n) (oneQueryWordForger n)) ≤
            schnorrConcreteError 1 n n (εDL n B) := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp isOraclePPT_oneQueryWordForger
  obtain ⟨c, d, hle⟩ := ht.exists_le
  have hcap : ∀ n m, m ≤ pkLen n → t n m ≤ c * (n + pkLen n + 1) ^ d := fun n m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp; omega) d))
  obtain ⟨_, _, _, machine, -, -, -, -, B, hBpoly, -, hppt, hwithin, hred⟩ :=
    F.exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime
      (description := description) (width := fun n => n)
      (clock := fun n => c * (n + pkLen n + 1) ^ d) (q := fun _ => 1) (pkLen := pkLen)
      (by fun_prop) (by fun_prop) (by fun_prop) hpkLen hwq hpk hcomp hcap
      (fun n pk _ => isQueryBounded_oneQueryWordForger n pk)
  let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
    fun n input =>
      F.schnorrConcreteForkingAdversary machine (fun m => m) (c * (n + pkLen n + 1) ^ d) 1
        (pkLen n) n input
  have hdlNeg := hDL dlAdv hppt
  refine ⟨?_, B, hBpoly, fun n => (hred n).trans (schnorrConcreteError_mono 1 n n
    (hdlog n B dlAdv (hwithin n)))⟩
  have hbound : ∀ n,
      (Game.succProbability (wordEufCmaGame (encBitString n)
          (F.schnorrNativeROMScheme n (description n) n) (oneQueryWordForger n)) : ℝ) ≤
        √((2 : ℝ) * (Game.succProbability
          (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n) : ℝ)) +
          ((4 : ℝ) / 2 ^ n) + ((4 : ℝ) / 2 ^ n) := fun n => by
    have hleR := NNReal.coe_le_coe.mpr (hred n)
    simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt,
      Nat.cast_one, one_add_one_eq_two, show ((3 * 1 + 1 : ℕ) : ℝ) = 4 by norm_num,
      show ((2 * 1 ^ 2 + 1 + 1 : ℕ) : ℝ) = 4 by norm_num] at hleR
    exact hleR
  negligible using hbound

-- Negative boundaries: exponential schedules (`q n = 2 ^ n`) are rejected by the schedule-uniform
-- unary-computability hypothesis, and zero control states cannot satisfy `ComputesInControlTimeOn`.
example {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (tapes C D : ℕ) :
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary ∧
      ¬ ComputesInControlTimeOn schnorrGroups.encSchnorrConcreteForkInput encBits tapes 0
        (fun ((clock, q, pkLen), (n, d, pk)) =>
          C * (n + (schnorrGroups.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D)
        (fun ((clock, q, pkLen), (n, d, pk)) =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock q pkLen n
            (d, pk)) := by
  refine ⟨fun h => ?_, not_computesInControlTimeOn_zero_states⟩
  have hb : PolyBounded (fun n : ℕ => n) (fun n : ℕ => 2 ^ n) := by
    simpa [encUnary_apply] using h.polyBounded
  obtain ⟨n, hn⟩ :=
    (PolyBounded.polynomiallyBounded (f := fun n => 2 ^ n) hb).eventually_lt_two_pow.exists
  exact lt_irrefl _ hn

end CslibFrontierTests.Crypto.ConcreteSchnorrMerkle
