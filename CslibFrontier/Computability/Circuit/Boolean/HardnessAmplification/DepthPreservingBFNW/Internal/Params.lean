/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.WorstCase
public import CslibFrontier.Computability.Circuit.Boolean.XorPower
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField.Bits
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# BFNW schedule parameters and amplified hard function (internal)

Defines the scalar parameter schedule (`bfnwB`, `bfnwU`, `bfnwD`, `bfnwW`, `bfnwN0`, `bfnwNDelta`,
`bfnwT`, `bfnwTHc`, `bfnwNg`, `bfnwA`, `bfnwSeed`, `bfnwKOf`, `bfnwPadExp`), the padded
low-degree/Hadamard/XOR hard function (`padSlice`, `bfnwQ`, `bfnwG0`, `bfnwHardFn`), greedy design
existence, and polynomial growth bounds shared by the BFNW reconstruction and estimator.
-/

@[expose] public section

namespace Cslib.Complexity.DepthPreservingBFNW.Internal

open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG.NisanWigderson

/-- Canonical BFNW block bit-width `⌈log₂(K + 3)⌉` for slice length `K`. -/
def bfnwB (K : ℕ) : ℕ := Nat.clog 2 (K + 3)
/-- BFNW low-degree extension variable count `⌊K / b⌋ + 1`. -/
def bfnwU (K : ℕ) : ℕ := K / bfnwB K + 1
/-- BFNW total polynomial degree `u * (2 ^ b - 1)`. -/
def bfnwD (K : ℕ) : ℕ := bfnwU K * (2 ^ bfnwB K - 1)
/-- BFNW binary field bit-width `⌈log₂(D + 2)⌉`. -/
def bfnwW (K : ℕ) : ℕ := Nat.clog 2 (bfnwD K + 2)
/-- BFNW single-block Hadamard-LDE input length `u * w + w`. -/
def bfnwN0 (K : ℕ) : ℕ := bfnwU K * bfnwW K + bfnwW K
/-- BFNW reciprocal single-block error budget `12 * w * (D + 1)`. -/
def bfnwNDelta (K : ℕ) : ℕ := 12 * bfnwW K * (bfnwD K + 1)
/-- BFNW XOR-power repetition count. -/
def bfnwT (K m : ℕ) : ℕ := bfnwNDelta K * (Nat.log 2 (24 * m) + 2)
/-- BFNW hard-core majority-vote count `3 * (24 * m) ^ 2 * Nδ ^ 2 + 1`. -/
def bfnwTHc (K m : ℕ) : ℕ := 3 * (24 * m) ^ 2 * bfnwNDelta K ^ 2 + 1
/-- BFNW amplified hard function input length `t * n₀`. -/
def bfnwNg (K m : ℕ) : ℕ := bfnwT K m * bfnwN0 K
/-- BFNW Nisan–Wigderson design overlap parameter `⌊log₂ m⌋ + 1`. -/
def bfnwA (m : ℕ) : ℕ := Nat.log 2 m + 1
/-- BFNW Nisan–Wigderson seed length `10 * ng ^ 2 + 1`. -/
def bfnwSeed (K m : ℕ) : ℕ := 10 * bfnwNg K m ^ 2 + 1
/-- Target hard-slice arity `Nat.nthRoot E m - 2` recovered from circuit arity `m`. -/
def bfnwKOf (E m : ℕ) : ℕ := Nat.nthRoot E m - 2
/-- Padding exponent sufficient for every enumeration in the BFNW estimator. -/
def bfnwPadExp (c_E E m : ℕ) : ℕ :=
  let K := bfnwKOf E m
  (K + 1) ^ max c_E 1 + bfnwSeed K m + bfnwU K * bfnwB K + bfnwW K + 4

private theorem bfnwB_ge_two (K : ℕ) : 2 ≤ bfnwB K := by
  dsimp only [bfnwB]
  nat_log

theorem bfnwB_le_two_mul (K : ℕ) : 2 ^ bfnwB K ≤ 2 * (K + 3) := by
  dsimp only [bfnwB]
  nat_log

theorem bfnw_K_le_ub (K : ℕ) : K ≤ bfnwU K * bfnwB K := by
  have hb := bfnwB_ge_two K
  have := Nat.lt_div_mul_add (a := K) (b := bfnwB K) (by omega)
  dsimp only [bfnwU]
  rw [Nat.add_mul, one_mul]
  omega

theorem bfnwU_pos (K : ℕ) : 1 ≤ bfnwU K := Nat.succ_pos _

theorem bfnwB_le_bfnwW (K : ℕ) : bfnwB K ≤ bfnwW K := by
  have hle : 2 ^ bfnwB K ≤ bfnwD K + 2 := by
    have : 2 ^ bfnwB K - 1 ≤ bfnwD K := Nat.le_mul_of_pos_left _ (bfnwU_pos K)
    omega
  exact (Nat.clog_pow 2 (bfnwB K) Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 hle)

theorem bfnwW_ge_two (K : ℕ) : 2 ≤ bfnwW K := (bfnwB_ge_two K).trans (bfnwB_le_bfnwW K)

theorem bfnwW_ne_zero (K : ℕ) : bfnwW K ≠ 0 := by
  have := bfnwW_ge_two K
  omega

theorem bfnwD_add_two_le_two_pow_w (K : ℕ) : bfnwD K + 2 ≤ 2 ^ bfnwW K :=
  Nat.le_pow_clog Nat.one_lt_two _

theorem bfnwNDelta_pos (K : ℕ) : 1 ≤ bfnwNDelta K :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le Nat.zero_lt_two (bfnwW_ge_two K)))
    (Nat.succ_pos _)

theorem bfnwKOf_pow {E : ℕ} (hE : 1 ≤ E) (K : ℕ) : bfnwKOf E ((K + 2) ^ E) = K := by
  dsimp only [bfnwKOf]
  rw [Nat.nthRoot_pow (by omega : E ≠ 0)]
  omega

theorem bfnw_greedy_length_ge (K m : ℕ) :
    m ≤ (greedyMasks (bfnwSeed K m) (bfnwNg K m) (bfnwA m)).length := by
  have han : bfnwA m < bfnwNg K m := by
    have h4 : 4 ≤ bfnwN0 K := by
      have := bfnwW_ge_two K
      have := bfnwU_pos K
      dsimp only [bfnwN0]
      nlinarith
    have hlog : Nat.log 2 m ≤ Nat.log 2 (24 * m) := Nat.log_mono_right (by omega)
    have hnd := Nat.le_mul_of_pos_left (Nat.log 2 (24 * m) + 2) (bfnwNDelta_pos K)
    dsimp only [bfnwA, bfnwNg, bfnwT]
    nlinarith
  have hℓ : 10 * bfnwNg K m ^ 2 < bfnwSeed K m * bfnwA m :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm_le : m ≤ 2 ^ (bfnwA m + 1) := by
    dsimp only [bfnwA]
    nat_log
  exact hm_le.trans (two_pow_succ_le_length_greedyMasks han hℓ)

/-- The padded slice of `f : BooleanFunction K` onto `bfnwU K * bfnwB K` bits. -/
def padSlice (K : ℕ) (f : BooleanFunction K) : BooleanFunction (bfnwU K * bfnwB K) :=
  fun z => f fun i => z (Fin.castLE (bfnw_K_le_ub K) i)

/-- Low-degree extension of `padSlice K f` over `BinaryField (bfnwW K)`. -/
noncomputable def bfnwQ (K : ℕ) (f : BooleanFunction K) :
    (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K) :=
  truthTableExtension (BinaryField.embed (bfnwW_ne_zero K) (bfnwB_le_bfnwW K)) (padSlice K f)

/-- Single-block Hadamard inner product of `bfnwQ K f` on `bfnwN0 K` bits. -/
noncomputable def bfnwG0 (K : ℕ) (f : BooleanFunction K) : BooleanFunction (bfnwN0 K) :=
  hardnessEncode (BinaryField.equivBits (bfnwW_ne_zero K)).toEquiv
    (BinaryField.embed (bfnwW_ne_zero K) (bfnwB_le_bfnwW K)) (padSlice K f)

/-- The BFNW hard function `g = xorPower (bfnwG0 K f) (bfnwT K m)` on `bfnwNg K m` bits. -/
noncomputable def bfnwHardFn (K m : ℕ) (f : BooleanFunction K) : BooleanFunction (bfnwNg K m) :=
  xorPower (bfnwG0 K f) (bfnwT K m)

private theorem bfnwB_le (K : ℕ) : bfnwB K ≤ K + 2 := by
  dsimp only [bfnwB]
  nat_log

theorem bfnwU_le (K : ℕ) : bfnwU K ≤ K + 1 :=
  Nat.add_le_add_right (Nat.div_le_self K (bfnwB K)) 1

theorem bfnwD_le (K : ℕ) : bfnwD K ≤ 2 * (K + 2) ^ 2 := by
  have h2b := bfnwB_le_two_mul K
  exact (Nat.mul_le_mul (bfnwU_le K) (by omega : 2 ^ bfnwB K - 1 ≤ 2 * K + 5)).trans
    (by nlinarith)

theorem bfnwD_add_one_le (K : ℕ) : bfnwD K + 1 ≤ 3 * (K + 2) ^ 2 := by
  have h1 : 1 ≤ (K + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hD := bfnwD_le K
  omega

theorem bfnwW_le (K : ℕ) : bfnwW K ≤ 4 * (K + 2) := by
  refine Nat.clog_le_of_le_pow ?_
  have hD := bfnwD_le K
  have h1 : 1 ≤ (K + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hsq : (K + 2) ^ 2 ≤ 2 ^ (2 * (K + 2)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans_eq (by rw [← pow_mul, mul_comm])
  have h4 : 4 * (K + 2) ^ 2 ≤ 2 ^ (2 + 2 * (K + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 4 hsq
  exact (by omega : bfnwD K + 2 ≤ 4 * (K + 2) ^ 2).trans
    (h4.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))

theorem bfnwNDelta_le (K : ℕ) : bfnwNDelta K ≤ 144 * (K + 2) ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (bfnwW_le K)) (bfnwD_add_one_le K)).trans_eq (by ring)

/-- Explicit polynomial bound on `bfnwPadExp c_E E m` for all `m : ℕ` (`E ≥ 1`). -/
theorem bfnwPadExp_le (c_E E m : ℕ) (hE : 1 ≤ E) :
    bfnwPadExp c_E E m ≤
      (10 * (576 * (E + 7)) ^ 2 + 12) * (bfnwKOf E m + 2) ^ max c_E 13 := by
  set K := bfnwKOf E m
  set P := (K + 2) ^ max c_E 13
  have hE0 : E ≠ 0 := by omega
  have hnr_le : Nat.nthRoot E m ≤ K + 2 := by
    dsimp only [K, bfnwKOf]
    omega
  have hm_lt : m < (K + 3) ^ E :=
    (Nat.lt_pow_nthRoot_add_one hE0 m).trans_le (Nat.pow_le_pow_left (by omega) E)
  have hN0 : bfnwN0 K ≤ 4 * (K + 2) ^ 2 := by
    have h0 : bfnwN0 K = (bfnwU K + 1) * bfnwW K := by
      dsimp only [bfnwN0]
      ring
    exact h0.trans_le <|
      (Nat.mul_le_mul (Nat.add_le_add_right (bfnwU_le K) 1) (bfnwW_le K)).trans_eq (by ring)
  have hlog24m : Nat.log 2 (24 * m) + 2 ≤ (E + 7) * (K + 2) := by
    have hK3_le : K + 3 ≤ 2 ^ (K + 2) := Nat.lt_two_pow_self
    have hm2 : m ≤ 2 ^ (E * (K + 2)) :=
      hm_lt.le.trans <|
        (Nat.pow_le_pow_left hK3_le E).trans_eq (by rw [← pow_mul, mul_comm])
    have h1 : 24 * m < 2 ^ (E * (K + 2) + 5) := by
      rw [pow_add]
      nlinarith only [hm2, Nat.one_le_two_pow (n := E * (K + 2))]
    have hlog : Nat.log 2 (24 * m) < E * (K + 2) + 5 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · exact (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).2 h1
    nlinarith only [hlog]
  have hNg : bfnwNg K m ≤ 576 * (E + 7) * (K + 2) ^ 6 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (bfnwNDelta_le K) hlog24m) hN0).trans_eq (by ring)
  have hSeed : bfnwSeed K m ≤ 10 * (576 * (E + 7)) ^ 2 * P + 1 := by
    have hsq : bfnwNg K m ^ 2 ≤ (576 * (E + 7)) ^ 2 * (K + 2) ^ 12 :=
      (Nat.pow_le_pow_left hNg 2).trans_eq (by ring)
    have h12 : (K + 2) ^ 12 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have h10 := Nat.mul_le_mul_left 10 (hsq.trans (Nat.mul_le_mul_left _ h12))
    dsimp only [bfnwSeed]
    nlinarith only [h10]
  have h1 : (K + 1) ^ max c_E 1 ≤ P :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hub : bfnwU K * bfnwB K ≤ P :=
    ((Nat.mul_le_mul (bfnwU_le K) (bfnwB_le K)).trans (by nlinarith : (K + 1) * (K + 2) ≤
      (K + 2) ^ 2)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hW : bfnwW K ≤ 4 * P :=
    (bfnwW_le K).trans (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) _))
  have h1p : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  dsimp only [bfnwPadExp]
  nlinarith only [h1, hub, hW, h1p, hSeed]

end Cslib.Complexity.DepthPreservingBFNW.Internal
