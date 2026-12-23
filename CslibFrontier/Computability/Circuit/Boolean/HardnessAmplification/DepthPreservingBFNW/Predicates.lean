/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Zero-advice infinitely-often subexponential deterministic `CAPP` predicates

This module defines the canonical zero-advice infinitely-often subexponential deterministic
Circuit Acceptance Probability Problem (`CAPP`) predicate on native multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInOWithOutput`) and its specializations to `P/poly`, `NCᵏ`, and
polynomial-fan-in `TC⁰`.

## Main definitions

* `Cslib.Complexity.HasIOSubexpDetCAPPAt`: general basis-parametric zero-advice infinitely-often
  subexponential deterministic `±1/12`-`CAPP` predicate.
* `Cslib.Complexity.HasIOSubexpDetCAPPForPPoly`, `Cslib.Complexity.HasIOSubexpDetCAPPForNC`,
  `Cslib.Complexity.HasIOSubexpDetCAPPForTC0`: specializations to `P/poly`, `NCᵏ`, and
  polynomial-fan-in `TC⁰`.
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- **Zero-advice infinitely-often subexponential deterministic `±1/12`-`CAPP`**: for every root
`r ≥ 1`, there exists a deterministic estimator `est` on `Circuit.encCircuit encOp 1` whose runtime
is `O(2 ^ Nat.nthRoot r m)` on all admitted circuits at all sufficiently large input arities
(`∀ᶠ m in atTop`), and which achieves error `≤ 1 / 12` on all admitted circuits at infinitely many
input arities (`∃ᶠ m in atTop`). The estimate is rational and may lie outside `[0, 1]`. -/
@[expose] def HasIOSubexpDetCAPPAt {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ (est : (Σ n, Circuit σ n 1) → ℚ)
      (T S : (Σ n, Circuit σ n 1) → ℕ) (C₀ : ℕ),
      ComputableInOWithOutput est (Circuit.encCircuit encOp 1) encRat T S ∧
      (∀ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        T ⟨m, c⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀) ∧
      ∃ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        |est ⟨m, c⟩ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for `P/poly`. Both the
estimator and the infinite set of accurate arities may depend on the size exponent `d` and root
`r`. -/
@[expose] def HasIOSubexpDetCAPPForPPoly : Prop :=
  ∀ d : ℕ, HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for `NCᵏ`. Both the estimator
and the infinite set of accurate arities may depend on `d`, `c_d`, and `r`. -/
@[expose] def HasIOSubexpDetCAPPForNC (k : ℕ) : Prop :=
  ∀ d c_d : ℕ, HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for polynomial-fan-in `TC⁰`.
Both the estimator and the infinite set of accurate arities may depend on `d`, `Δ`, and `r`. -/
@[expose] def HasIOSubexpDetCAPPForTC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpDetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

end Cslib.Complexity
