/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt0
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Unconditional UC Realization of `fHComMul` from `(fHComAnd, fotFixedLen)` and from Bit OT

This module assembles all four static-corruption simulation theorems for `hComMulProtocol cap`
(`eval_exec_hComMul_bothHonest` for `C = ∅`, `closeTo_exec_hComMul_corrupt0` for `C = {0}`,
`closeTo_exec_hComMul_corrupt1` for `C = {1}`, and `eval_exec_hComMul_bothCorrupt` for
`C = {0, 1}`) into the unconditional statistical UC realization of `fHComMul cap`, and then
instantiates both subroutines (`fHComAnd (mulExtCap cap)` and
`(fotFixedLen mulOTLen).multiSession MulOTSID`) with their bit-OT-hybrid realizations
(`hComAndProtocolOfFot` and `dynStringOTProtocol`) via heterogeneous multi-session composition
(`Emulates.composeHetFamily`).

## Security guarantees and model scope

* **Exact `0`-error simulation** for both-honest (`0 ∉ C ∧ 1 ∉ C`) and both-corrupt
  (`0 ∈ C ∧ 1 ∈ C`) executions, and **statistical error at most
  `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`** across all four static corruption sets `C : Finset (Fin 2)`
  against `dummyAdversary` with the constant-budget straight-line simulator `hComMulSim cap`
  (`PolyBounded 4`), independent of adversary and environment call budgets
  (`advantage_hComMul_dummy_le`, `realizesWithin_hComMul`).
* **Asymptotic UC realization** in the `(fHComAnd, fotFixedLen.multiSession)`-hybrid model
  (`realizes_hComMul`) and end-to-end in the bidirectional 1-out-of-2 bit-OT (`fot Bool`) hybrid
  model (`realizes_hComMul_of_fot`) whenever `PolynomiallyBounded cap`, with zero computational
  hardness assumptions.
* **Call-bounded statistical UC model:** `RealizesWithin` and `Realizes` quantify over
  call-bounded adversaries and environments (`PolyBounded`) in this library's static-corruption,
  pull-only UC execution model (`Execution.lean`, `DummyAdversary.lean`, `HetMultiSession.lean`).
  The bit-OT-hybrid composition `hComMulProtocolOfFot` inherits authenticated-channel wire guards
  on the outer network ports of `hComAndProtocolOfFot`. Strict-PPT `Computational.EmulatesOn`
  (tracked under `#11047`) and full honest-run completeness of `hComMulProtocol` remain separate
  under `#1212`; no equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulFotNQ`, `Cslib.Crypto.Protocols.UC.HComMulFotNR`,
  `Cslib.Crypto.Protocols.UC.hComMulFotSubs`, `Cslib.Crypto.Protocols.UC.hComMulProtocolOfFot`:
  end-to-end bit-OT-hybrid protocol instantiating `hComMulHybrid cap` with
  `hComAndProtocolOfFot (mulExtCap cap)` and `dynStringOTProtocol MulOTSID mulOTLen`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_hComMul_dummy_le`: concrete dummy-adversary distinguishing
  advantage bound `≤ cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` across all static corruption sets `C`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_hComMul`: concrete UC realization of `fHComMul cap`
  by `hComMulProtocol cap` with black-box simulator overhead `compSimPoly 4` and statistical error
  `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for every `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.realizes_hComMul`: unconditional asymptotic UC realization
  `Realizes (hComMulProtocol cap) (fHComMul cap)` for `PolynomiallyBounded cap`.
* `Cslib.Crypto.Protocols.UC.hComMulProtocolOfFot_polyBounded`: explicit polynomial call-budget
  bound for `hComMulProtocolOfFot cap` when `cap κ ≤ pCap.eval κ`.
* `Cslib.Crypto.Protocols.UC.realizes_hComMul_of_fot`: unconditional end-to-end bit-OT-hybrid
  UC realization `Realizes (hComMulProtocolOfFot cap) (fHComMul cap)` for
  `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Section 6.3: UC
  realization, dummy adversary, and heterogeneous hybrid composition adapted to this library's
  call-bounded static-corruption port model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  homomorphic bit commitment interface extended by `fHComMul`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Full `(fHComAnd, fotFixedLen.multiSession)`-hybrid UC realization -/

/-- Concrete dummy-adversary distinguishing advantage bound
`≤ cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` across all four static corruption sets `C : Finset (Fin 2)`
and arbitrary environments `Z`, for any capacity schedule `cap : ℕ → ℕ`. -/
theorem advantage_hComMul_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulProtocol cap) (fHComMul cap).toProtocol
      (dummyAdversary 2 _ _) (hComMulSim cap) C Z κ z ≤
      (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have hcoe :
      (((cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) : ℝ≥0) : ℝ≥0∞) =
        (cap κ : ℝ≥0∞) * (κ + 2 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
    simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  dsimp only [advantage]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · rw [eval_exec_hComMul_bothCorrupt cap κ h0 h1 Z z]
    simp
  · rw [← Game.closeTo_iff_advantage_le, hcoe]
    exact closeTo_exec_hComMul_corrupt0 cap κ h0 h1 Z z
  · have hle : (κ + 1 : ℕ) ≤ κ + 2 := Nat.le_succ _
    rw [← Game.closeTo_iff_advantage_le, hcoe]
    exact (closeTo_exec_hComMul_corrupt1 cap κ h0 h1 Z z).mono (by gcongr)
  · rw [eval_exec_hComMul_bothHonest cap κ h0 h1 Z z]
    simp

/-- Concrete unconditional UC realization of `fHComMul cap` by `hComMulProtocol cap` in the
`(fHComAnd (mulExtCap cap), (fotFixedLen mulOTLen).multiSession MulOTSID)`-hybrid model, with
straight-line black-box simulator overhead `compSimPoly 4` and environment-independent statistical
error `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for every `cap : ℕ → ℕ`. -/
theorem realizesWithin_hComMul (cap : ℕ → ℕ) :
    RealizesWithin (hComMulProtocol cap) (fHComMul cap)
      (compSimPoly 4)
      (fun _ _ κ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComMulSim cap, hComMulSim_polyBounded cap, fun C Z _ _ κ z =>
      advantage_hComMul_dummy_le cap C Z κ z⟩

/-- Unconditional asymptotic UC realization of `fHComMul cap` by `hComMulProtocol cap` in the
`(fHComAnd (mulExtCap cap), (fotFixedLen mulOTLen).multiSession MulOTSID)`-hybrid,
static-corruption, pull-only, call-bounded UC model whenever `PolynomiallyBounded cap` (zero
computational assumptions). -/
theorem realizes_hComMul {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hComMulProtocol cap) (fHComMul cap) := by
  refine (realizesWithin_hComMul cap).emulates fun _ _ => ?_
  have hpb : PolynomiallyBounded (fun κ : ℕ => cap κ * (κ + 2)) := hcap.mul (by fun_prop)
  simpa only [Nat.cast_mul, pow_succ, inv_pow, ← mul_assoc] using
    Crypto.Negligible.mul_const hpb.negligible_mul_inv_two_pow (2 : ℝ≥0)⁻¹

/-! ### End-to-end bit-OT-hybrid composition (`hComMulProtocolOfFot`) -/

/-- Session-indexed network query types for the bit-OT-hybrid subroutines of
`hComMulProtocolOfFot`: session `0` is `hComAndProtocolOfFot`, session `1` is
`dynStringOTProtocol`. -/
@[expose] def HComMulFotNQ : Fin 2 → Type
  | 0 => ComAndNetQ ⊕ RoutedNetQ 2 HComInput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput
        (DynNetQ ℕ HCom.HComNetQ (RoutedNetQ 2 (OTInput (List Bool))
          (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))))))
  | 1 => DynNetQ MulOTSID Empty
      (RoutedNetQ 2 (OTInput (List Bool))
        (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))

/-- Session-indexed network reply types for the bit-OT-hybrid subroutines of
`hComMulProtocolOfFot`. -/
@[expose] def HComMulFotNR : Fin 2 → Type
  | 0 => ComAndNetR ⊕ RoutedNetR HComOutput
      (Empty ⊕ RoutedNetR HComOutput
        (HCom.HComNetR ⊕ RoutedNetR (OTOutput (List Bool))
          (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)))
  | 1 => Empty ⊕ RoutedNetR (OTOutput (List Bool))
      (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Bit-OT-hybrid subroutine family instantiating `hComMulHybrid cap` with
`hComAndProtocolOfFot (mulExtCap cap)` (session `0`) and `dynStringOTProtocol MulOTSID mulOTLen`
(session `1`). -/
@[expose] def hComMulFotSubs (cap : ℕ → ℕ) :
    (j : Fin 2) → Protocol 2 (HComMulSubIn j) (HComMulSubOut j)
      (HComMulFotNQ j) (HComMulFotNR j)
  | 0 => hComAndProtocolOfFot (mulExtCap cap)
  | 1 => dynStringOTProtocol MulOTSID mulOTLen

/-- End-to-end bidirectional bit-OT-hybrid protocol realizing `fHComMul cap` by instantiating
`hComMulHybrid cap` with `hComAndProtocolOfFot (mulExtCap cap)` and
`dynStringOTProtocol MulOTSID mulOTLen`. -/
abbrev hComMulProtocolOfFot (cap : ℕ → ℕ) :=
  composeHetFamily (hComMulHybrid cap) (hComMulFotSubs cap)

private theorem mulExtCap_le_poly {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) (κ : ℕ) :
    mulExtCap cap κ ≤ (pCap * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)).eval κ := by
  have hc := hcap κ
  simp only [mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

private theorem mulOTLen_le_poly (κ : ℕ) :
    mulOTLen κ ≤ (2 * Polynomial.X + 3).eval κ := by
  simp only [mulOTLen, mulCheckReps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

/-- Explicit polynomial call-budget bound for `hComMulProtocolOfFot cap` when
`cap κ ≤ pCap.eval κ`. -/
theorem hComMulProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    let pExt := pCap * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
    let pHCom2 :=
      6 * ((8 * Polynomial.X + 3) * (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13))
        + 2
    let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
    (hComMulProtocolOfFot cap).PolyBounded
      (((4 * Polynomial.X + 8) + 1) * (Polynomial.C 2 * pSub + 1) + Polynomial.C 2 * pSub) := by
  intro pExt pHCom2 pSub
  refine composeHetFamily_polyBounded (hComMulHybrid_polyBounded cap) fun j => ?_
  fin_cases j
  · exact hComAndProtocolOfFot_polyBounded (mulExtCap_le_poly hcap)
  · exact (dynStringOTProtocol_polyBounded MulOTSID mulOTLen_le_poly).mono fun κ => by
      simp only [pSub, pHCom2, pExt, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      nlinarith [Nat.zero_le (16 * ((2 * κ + 1) * (pCap.eval κ * (4 * κ ^ 2 + 10 * κ + 8))))]

/-- Unconditional end-to-end UC realization of `fHComMul cap` from bidirectional 1-out-of-2 bit OT
(`fot Bool` and `(fot Bool).embedPair 1 0 _`), with authenticated-channel wire guards inherited
from `hComAndProtocolOfFot`, whenever `PolynomiallyBounded cap` (zero computational assumptions;
call-bounded static-corruption pull-only UC model). -/
theorem realizes_hComMul_of_fot {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (hComMulProtocolOfFot cap) (fHComMul cap) := by
  obtain ⟨pCap, hpCap⟩ := hcap.exists_polynomial_le
  let pExt := pCap * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
  let pHCom2 :=
    6 * ((8 * Polynomial.X + 3) * (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13))
      + 2
  let pSub : Fin 2 → Polynomial ℕ
    | 0 => (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
    | 1 => 48 * (2 * Polynomial.X + 3) + 66 * Polynomial.X + 41
  refine Emulates.trans
    (Emulates.composeHetFamily (hComMulHybrid_polyBounded cap) (pπ := pSub)
      (fun j => by
        fin_cases j <;> first
          | exact hComAndProtocolOfFot_polyBounded (mulExtCap_le_poly fun κ => (hpCap κ).2)
          | exact dynStringOTProtocol_polyBounded MulOTSID mulOTLen_le_poly)
      (hComMulIdealSubs_polyBounded cap)
      (fun j => by
        fin_cases j <;> first
          | exact realizes_hComAnd_of_fot (mulExtCap_polynomiallyBounded hcap)
          | exact realizes_dynStringOT_of_fot MulOTSID mulOTLen_polynomiallyBounded))
    (realizes_hComMul hcap)

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Non-vacuity of the concrete statistical error bound: at capacity `cap κ = κ + 4`, the bound is
strictly below `1` at `κ = 6` (`10 * 8 / 2^7 = 80 / 128 < 1`) and below `1 / 10` at `κ = 10`
(`14 * 12 / 2^11 = 168 / 2048 < 1 / 10`). -/
private example :
    (((6 + 4 : ℕ) : ℝ≥0) * ((6 + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (6 + 1) < 1) ∧
    (((10 + 4 : ℕ) : ℝ≥0) * ((10 + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (10 + 1) < (10 : ℝ≥0)⁻¹) := by
  norm_num

/-- Concrete instantiation of both the `(fHComAnd, fotFixedLen.multiSession)`-hybrid and end-to-end
bit-OT-hybrid UC realizations at capacity `fun κ => κ + 4`. -/
private example :
    Realizes (hComMulProtocol (fun κ => κ + 4)) (fHComMul (fun κ => κ + 4)) ∧
    Realizes (hComMulProtocolOfFot (fun κ => κ + 4)) (fHComMul (fun κ => κ + 4)) := by
  have hpb : PolynomiallyBounded (fun κ => κ + 4) := by fun_prop
  exact ⟨realizes_hComMul hpb, realizes_hComMul_of_fot hpb⟩

end Cslib.Crypto.Protocols.UC
