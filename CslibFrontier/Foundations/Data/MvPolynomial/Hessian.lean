/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, point-evaluated polynomial Hessians)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Point-evaluated gradients and Hessians

Formal derivatives define gradients and Hessians over any commutative semiring. The product
rule expresses a product's Hessian as a linear combination of the two Hessians and two outer
products of gradients. No assumption on the characteristic is needed.

Subtracting arbitrary linear combinations of supplied Hessians gives a family of residual
matrices. Their minimum rank is recorded in `ℕ∞`, for comparison with extended circuit costs.
Unlike circuit complexity, this minimum is always finite: zero coefficients are available.
The coefficients are chosen at the given point, not uniformly over all points.

## Main definitions

* `MvPolynomial.gradient`: the gradient at a point.
* `MvPolynomial.hessian`: the Hessian matrix at a point.
* `MvPolynomial.hessianResidualRank`: minimum rank after subtracting supplied Hessians.

## Main results

* `Cslib.ForMathlib.MvPolynomial.IsHomogeneous.dotProduct_gradient`,
  `Cslib.ForMathlib.MvPolynomial.IsHomogeneous.hessian_mulVec_self`: Euler's gradient and Hessian
  identities for homogeneous polynomials.
* `MvPolynomial.hessian_add`, `MvPolynomial.hessian_C`, `MvPolynomial.hessian_X`.
* `MvPolynomial.hessian_mul`: the product rule for Hessians.
* `MvPolynomial.hessian_sum_X_mul_X`: the pairing polynomial has a block-swap Hessian.
* `MvPolynomial.hessianResidualRank_le`: any choice of coefficients bounds the minimum.
* `MvPolynomial.hessianResidualRank_ne_top`: the minimum is finite.

## References

* Ported from LowerBound/Fusion/Arithmetic/Interaction/Hessian.lean and its `Pairing.lean`
  application in
  [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*][Schlesinger2026Algebraic].
* Ported from LowerBound/Fusion/Arithmetic/Interaction/Hessian/Relative.lean in
  [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*][Schlesinger2026Algebraic].
-/

@[expose] public section

namespace MvPolynomial

variable {ι R : Type*} [CommSemiring R]

/-- The gradient of a formal polynomial, evaluated at a point. -/
noncomputable def gradient (x : ι → R) (p : MvPolynomial ι R) : ι → R :=
  fun i => eval x (pderiv i p)

/-- The Hessian of a formal polynomial, evaluated at a point. -/
noncomputable def hessian (x : ι → R) (p : MvPolynomial ι R) : Matrix ι ι R :=
  fun i j => eval x (pderiv i (pderiv j p))

/-- The Hessian of a sum is the sum of the Hessians. -/
@[simp] theorem hessian_add (x : ι → R) (p q : MvPolynomial ι R) :
    hessian x (p + q) = hessian x p + hessian x q := by
  ext i j
  simp [hessian]

/-- A constant polynomial has zero Hessian. -/
@[simp] theorem hessian_C (x : ι → R) (c : R) : hessian x (C c) = 0 := by
  ext i j
  simp [hessian]

/-- A variable has zero Hessian. -/
@[simp] theorem hessian_X (x : ι → R) (i : ι) : hessian x (X i) = 0 := by
  classical
  ext j k
  by_cases h : i = k <;> simp [hessian, h]

/-- A product's Hessian has two additional outer products of gradients. -/
theorem hessian_mul (x : ι → R) (p q : MvPolynomial ι R) :
    hessian x (p * q) = eval x q • hessian x p + eval x p • hessian x q +
      (Matrix.vecMulVec (gradient x p) (gradient x q) +
        Matrix.vecMulVec (gradient x q) (gradient x p)) := by
  ext i j
  simp only [hessian, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, gradient,
    pderiv_mul, map_add, eval_mul, smul_eq_mul]
  ring

/-- The Hessian of the pairing polynomial swaps the two coordinate blocks. This identity
holds over any commutative semiring, including characteristic two. -/
theorem hessian_sum_X_mul_X [Fintype ι] [DecidableEq ι] (point : (ι ⊕ ι) → R) :
    hessian point (∑ i : ι, X (Sum.inl i) * X (Sum.inr i)) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R).submatrix (Equiv.sumComm ι ι) (Equiv.refl _) := by
  ext i j
  cases i <;> cases j <;>
    simp [hessian, Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

end MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {ι R : Type*} [CommSemiring R]

/-- Euler's homogeneous function identity for the gradient: `∇p(x) · x = d · p(x)`. -/
theorem IsHomogeneous.dotProduct_gradient [Fintype ι] {d : ℕ} {p : MvPolynomial ι R}
    (hp : p.IsHomogeneous d) (x : ι → R) :
    dotProduct (gradient x p) x = (d : R) * eval x p := by
  have h := congrArg (eval x) hp.sum_X_mul_pderiv
  simpa only [dotProduct, gradient, map_sum, map_mul, eval_X, map_nsmul, nsmul_eq_mul,
    map_natCast, mul_comm (x _)] using h

/-- Euler's homogeneous function identity for the Hessian: `H_p(x) · x = (d - 1) · ∇p(x)`. -/
theorem IsHomogeneous.hessian_mulVec_self [Fintype ι] {d : ℕ} {p : MvPolynomial ι R}
    (hp : p.IsHomogeneous d) (x : ι → R) :
    (hessian x p).mulVec x = ((d - 1 : ℕ) : R) • gradient x p := by
  ext i
  have h := congrArg (eval x) (hp.pderiv (i := i)).sum_X_mul_pderiv
  simpa only [Matrix.mulVec, dotProduct, hessian, gradient, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul, eval_X, map_nsmul, nsmul_eq_mul, map_natCast, mul_comm (x _),
    pderiv_comm i] using h

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

variable {ι κ K : Type*} [Field K] [Fintype κ]

/-- The minimum residual Hessian rank at a fixed point after subtracting a linear combination
of the supplied Hessians. The result lies in `ℕ∞` to compare with extended computational costs. -/
noncomputable def hessianResidualRank (point : ι → K) (target : MvPolynomial ι K)
    (sources : κ → MvPolynomial ι K) : ℕ∞ :=
  ⨅ coefficients : κ → K,
    ((hessian point target - ∑ i, coefficients i • hessian point (sources i)).rank : ℕ∞)

/-- The minimum residual Hessian rank is at most the rank of the residual for any choice of
coefficients. -/
theorem hessianResidualRank_le (point : ι → K) (target : MvPolynomial ι K)
    (sources : κ → MvPolynomial ι K) (coefficients : κ → K) :
    hessianResidualRank point target sources ≤
      (hessian point target - ∑ i, coefficients i • hessian point (sources i)).rank :=
  iInf_le _ coefficients

/-- The minimum residual Hessian rank is finite. -/
@[simp] theorem hessianResidualRank_ne_top (point : ι → K) (target : MvPolynomial ι K)
    (sources : κ → MvPolynomial ι K) : hessianResidualRank point target sources ≠ ⊤ :=
  ENat.iInf_natCast_ne_top.mpr ⟨0⟩

end MvPolynomial
