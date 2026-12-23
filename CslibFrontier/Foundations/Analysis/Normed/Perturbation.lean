/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Normed/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Norm bounds from an estimate and its error

If `ŷ` estimates `y` with `‖ŷ - y‖ ≤ d`, bounds on `‖ŷ‖` give bounds on `‖y‖`, and a lower bound on
a denominator bounds a quotient.

## Main results

All in `Cslib.ForMathlib`:

* `sub_le_norm_of_le`, `norm_le_add_of_le`: bounds on `‖y‖` from those of an estimate.
* `norm_div_le_of_le`: the norm of a quotient from bounds on its parts.
-/

public section

namespace Cslib.ForMathlib

/-- `τ - d ≤ ‖y‖` from `τ ≤ ‖ŷ‖` and `‖ŷ - y‖ ≤ d`. -/
theorem sub_le_norm_of_le {E : Type*} [SeminormedAddCommGroup E] {y ŷ : E} {τ d : ℝ} (hŷ : τ ≤ ‖ŷ‖)
    (hd : ‖ŷ - y‖ ≤ d) : τ - d ≤ ‖y‖ := by
  linarith [norm_sub_norm_le ŷ y]

/-- `‖y‖ ≤ σ + d` from `‖ŷ‖ ≤ σ` and `‖ŷ - y‖ ≤ d`. -/
theorem norm_le_add_of_le {E : Type*} [SeminormedAddCommGroup E] {y ŷ : E} {σ d : ℝ} (hŷ : ‖ŷ‖ ≤ σ)
    (hd : ‖ŷ - y‖ ≤ d) : ‖y‖ ≤ σ + d := by
  linarith [norm_sub_norm_le y ŷ, norm_sub_rev ŷ y]

/-- `‖x / y‖ ≤ n / τ` from `‖x‖ ≤ n` and `0 < τ ≤ ‖y‖`. -/
theorem norm_div_le_of_le {𝕜 : Type*} [NormedDivisionRing 𝕜] {x y : 𝕜} {n τ : ℝ} (hx : ‖x‖ ≤ n)
    (hτ : 0 < τ) (hy : τ ≤ ‖y‖) : ‖x / y‖ ≤ n / τ := by
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hx) hx hτ hy

end Cslib.ForMathlib
