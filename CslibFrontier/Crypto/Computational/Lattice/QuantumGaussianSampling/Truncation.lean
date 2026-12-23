/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.QuantumGaussianSampling

import CslibFrontier.Foundations.Analysis.Normed.Module.Normalize
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

/-!
# BDD unique recovery and ball truncation for quantum Gaussian Fourier sampling

Companion module to `CslibFrontier/Crypto/Computational/Lattice/QuantumGaussianSampling.lean` (an
intermediate step toward `#1213`, after `[Regev2009]`, not registered in `CslibFrontierResults/`).
It connects the modular affine shift `Cslib.Crypto.affineLatticeShift` to
`Cslib.Crypto.BDD.IsSolution` and bounds the `ℓ²` and `Cslib.Probability.CloseTo` error of
restricting `Cslib.Crypto.windowedLatticeGaussianVec` to a finite, non-wrapping, `BDD`-decodable
ball `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`.

## Scope and conventions

* **BDD recovery and truncation only.** Below half `ZLattice.minimum (intLattice B)` and without
  wrap-around modulo `Q`, any `BDD.IsSolution` on `qftGridTarget` uniquely recovers `(u, z)`, so
  `affineLatticeShift` is injective on the truncation ball. This module proves the mathematical
  recovery and finite-ball `ℓ²`/`CloseTo` bounds; compiling a reversible BDD-oracle uncomputation
  circuit, preparing the `n`-dimensional Gaussian-windowed input state, compiling
  `Cslib.Quantum.DyadicGateCode` to a finite universal gate set, proving polynomial-time
  computability of `qftDualDecodeCoords`, iterating the DGS loop, and deriving asymptotic
  `GapSVP`/`SIVP` reductions remain outside this module (`ROADMAP.md`, `#1213`).
* **Norm and distance conventions.** Inherited from
  `CslibFrontier/Crypto/Computational/Lattice/QuantumGaussianSampling.lean`: `‖matR B‖` and
  `‖(matR B)⁻¹‖` use `Matrix.Norms.L2Operator`, and `CloseTo` is half-`L¹` total variation distance
  in `[0, 1]`.

## Main definitions

* `Cslib.Crypto.qftGridTarget`: centered fine-grid `BDD` target `(1 / M) • x.valMinAbs`.
* `Cslib.Crypto.truncatedLatticeGaussianVec`: unnormalized ball-truncated superposition on
  `n * k` qubits.
* `Cslib.Crypto.qftTruncationError`, `Cslib.Crypto.qftTruncationExpBound`: dual-mass and
  elementary closed-form exponential `ℓ²` truncation bounds.

## Main results

* `Cslib.Crypto.bdd_isSolution_affineLatticeShift`,
  `Cslib.Crypto.eq_of_bdd_isSolution_affineLatticeShift`,
  `Cslib.Crypto.injOn_affineLatticeShift`
* `Cslib.Crypto.finite_truncatedGaussianBall`,
  `Cslib.Crypto.truncatedLatticeGaussianVec_eq_sum_ket`,
  `Cslib.Crypto.truncatedLatticeGaussianVec_ne_zero`,
  `Cslib.Crypto.le_norm_sq_truncatedLatticeGaussianVec`
* `Cslib.Crypto.norm_normalize_truncatedLatticeGaussianVec_sub_le`,
  `Cslib.Crypto.norm_normalize_truncatedLatticeGaussianVec_sub_le_exp`,
  `Cslib.Crypto.closeTo_measure_qftNDCodes_truncatedLatticeGaussian`,
  `Cslib.Crypto.closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp`

## References

Cited as background (internal section and lemma locators were not inspected and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.Probability Cslib.Quantum
open LinearMap.BilinForm (dualSubmodule)
open Module ProbabilityTheory ZLattice
open NormedSpace (normalize norm_normalize)
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Real RealInnerProductSpace _root_.Matrix

/-! ### 1. Non-wrapping `BDD` unique recovery -/

section BDDRecovery

variable {n : ℕ}

/-- Centered fine-grid target `(1 / M) • x.valMinAbs` in `EuclideanSpace ℝ (Fin n)` passed to a
`BDD` oracle when uncomputing `(u, z)` from `x = affineLatticeShift B M Q u z`. -/
@[expose] noncomputable def qftGridTarget (M Q : ℕ) (x : Fin n → ZMod Q) :
    EuclideanSpace ℝ (Fin n) :=
  ((M : ℝ)⁻¹) • toVecℤ (fun i => (x i).valMinAbs)

/-- Non-wrapping and `BDD` validity of `affineLatticeShift` on `‖u‖ ≤ Ru, ‖z‖ ≤ M * d` when
`2 * M * (‖matR B‖ * Ru + d) < Q`. -/
theorem bdd_isSolution_affineLatticeShift (B : Matrix (Fin n) (Fin n) ℤ) {M Q : ℕ} (hM : 0 < M)
    {Ru d : ℝ} (hnoWrap : 2 * (M : ℝ) * (‖matR B‖ * Ru + d) < (Q : ℝ))
    {u z : Fin n → ℤ} (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    (∀ i, (affineLatticeShift B M Q u z i).valMinAbs = (M : ℤ) * (B *ᵥ u) i + z i) ∧
      BDD.IsSolution (intLattice B) d
        (qftGridTarget M Q (affineLatticeShift B M Q u z)) (toVecℤ (B *ᵥ u)) := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hval (i : Fin n) :
      (affineLatticeShift B M Q u z i).valMinAbs = (M : ℤ) * (B *ᵥ u) i + z i := by
    refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
    let v : EuclideanSpace ℝ (Fin n) := (M : ℝ) • toVecℤ (B *ᵥ u) + toVecℤ z
    have hBnorm : ‖toVecℤ (B *ᵥ u)‖ ≤ ‖matR B‖ * ‖toVecℤ u‖ := by
      rw [show toVecℤ (B *ᵥ u) = WithLp.toLp 2 (matR B *ᵥ fun j => (u j : ℝ)) from
        PiLp.ext fun j => congrFun (ofLp_toVecℤ_mulVec B u) j]
      exact Matrix.l2_opNorm_mulVec (matR B) (fun j => (u j : ℝ))
    have hvn : ‖v‖ ≤ (M : ℝ) * (‖matR B‖ * Ru + d) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hMR.le]
      have hBu := hBnorm.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      nlinarith
    have hi : |(((M : ℤ) * (B *ᵥ u) i + z i : ℤ) : ℝ)| ≤ ‖v‖ := by
      simpa only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Real.norm_eq_abs] using PiLp.norm_apply_le v i
    exact_mod_cast (by linarith : 2 * |(((M : ℤ) * (B *ᵥ u) i + z i : ℤ) : ℝ)| < (Q : ℝ))
  refine ⟨hval, (mem_intLattice_iff B _).mpr ⟨u, rfl⟩, ?_⟩
  have hsub : qftGridTarget M Q (affineLatticeShift B M Q u z) - toVecℤ (B *ᵥ u) =
      ((M : ℝ)⁻¹) • toVecℤ z := PiLp.ext fun i => by
    simp only [qftGridTarget, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hval i,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hMR.ne']
    ring
  rwa [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMR.le), inv_mul_le_iff₀ hMR]

/-- Exact `BDD` unique recovery for `affineLatticeShift` below half
`ZLattice.minimum (intLattice B)` and without wrap-around modulo `Q`. -/
theorem eq_of_bdd_isSolution_affineLatticeShift {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < minimum (intLattice B))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B‖ * Ru + d) < (Q : ℝ))
    {u z : Fin n → ℤ} (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : BDD.IsSolution (intLattice B) d (qftGridTarget M Q (affineLatticeShift B M Q u z)) v) :
    v = toVecℤ (B *ᵥ u) ∧ ∀ u' : Fin n → ℤ, v = toVecℤ (B *ᵥ u') →
      u' = u ∧ z = fun i =>
        (affineLatticeShift B M Q u z i).valMinAbs - (M : ℤ) * (B *ᵥ u') i := by
  obtain ⟨hval, hsol⟩ := bdd_isSolution_affineLatticeShift B hM hnoWrap hu hz
  have hveq : v = toVecℤ (B *ᵥ u) := BDD.unique_of_lt_half_minimum hd hv hsol
  refine ⟨hveq, fun u' hu' => ?_⟩
  have hu_eq : u' = u :=
    Matrix.mulVec_injective_of_det_ne_zero hB (toVecℤ_injective (hu'.symm.trans hveq))
  exact ⟨hu_eq, funext fun i => by
    rw [hval i, hu_eq]
    ring⟩

/-- `affineLatticeShift` is injective on the non-wrapping `BDD`-decodable ball
`‖u‖ ≤ Ru, ‖z‖ ≤ M * d`. -/
theorem injOn_affineLatticeShift {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {M Q : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < minimum (intLattice B))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B‖ * Ru + d) < (Q : ℝ)) :
    Set.InjOn (fun p : (Fin n → ℤ) × (Fin n → ℤ) => affineLatticeShift B M Q p.1 p.2)
      {p | ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d} := by
  rintro ⟨u₁, z₁⟩ ⟨hu₁, hz₁⟩ ⟨u₂, z₂⟩ ⟨hu₂, hz₂⟩ heq
  dsimp only at hu₁ hz₁ hu₂ hz₂ heq
  obtain ⟨hval₂, hsol₂⟩ := bdd_isSolution_affineLatticeShift B hM hnoWrap hu₂ hz₂
  rw [← heq] at hsol₂
  obtain ⟨hu_eq, hz_eq⟩ :=
    (eq_of_bdd_isSolution_affineLatticeShift hB hM hd hnoWrap hu₁ hz₁ hsol₂).2 u₂ rfl
  refine Prod.ext hu_eq.symm (funext fun i => ?_)
  dsimp only
  rw [hz_eq, heq]
  dsimp only
  rw [hval₂ i, add_sub_cancel_left]

end BDDRecovery

/-! ### 2. Ball truncation and closed-form exponential bounds -/

section Truncation

variable {n : ℕ}

/-- Unnormalized ball-truncated Gaussian-windowed lattice-coset superposition on `n * k` qubits,
retaining only pairs `(u, z)` with `‖u‖ ≤ Ru` and `‖z‖ ≤ M * d`. -/
@[expose] noncomputable def truncatedLatticeGaussianVec
    (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ) (T s Ru d : ℝ) : Qubits (n * k) :=
  WithLp.toLp 2 fun x =>
    ((∑' p : (Fin n → ℤ) × (Fin n → ℤ),
      if ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d ∧
          affineLatticeShift B M (2 ^ k) p.1 p.2 = bitsEquivZModVec k n x then
        gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
      else 0 : ℝ) : ℂ)

private theorem finite_intVec_ball (r : ℝ) : {v : Fin n → ℤ | ‖toVecℤ v‖ ≤ r}.Finite :=
  ((Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le
    (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) r).preimage toVecℤ_injective.injOn).subset
    fun v hv => ⟨(mem_intLattice_iff 1 _).mpr ⟨v, by simp⟩, hv⟩

/-- The truncation ball `{(u, z) | ‖u‖ ≤ Ru ∧ ‖z‖ ≤ M * d}` is finite. -/
theorem finite_truncatedGaussianBall (M : ℕ) (Ru d : ℝ) :
    {p : (Fin n → ℤ) × (Fin n → ℤ) | ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d}.Finite :=
  (finite_intVec_ball Ru).prod (finite_intVec_ball ((M : ℝ) * d))

private theorem truncated_tsum_eq_sum (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ) (T s Ru d : ℝ)
    (S : Finset ((Fin n → ℤ) × (Fin n → ℤ)))
    (hS : ∀ p, p ∈ S ↔ ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d)
    (y : Fin n → ZMod (2 ^ k)) :
    (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
      if ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d ∧
          affineLatticeShift B M (2 ^ k) p.1 p.2 = y then
        gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) else 0) =
      ∑ p ∈ S, if affineLatticeShift B M (2 ^ k) p.1 p.2 = y then
        gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) else 0 := by
  rw [tsum_eq_sum (s := S) fun p hp => ite_eq_right fun h => hp ((hS p).mpr ⟨h.1, h.2.1⟩)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := (hS p).mp hp
  simp only [h1, h2, true_and]

/-- Finite-sum computational-basis expansion of `truncatedLatticeGaussianVec` over any `Finset`
representing the truncation ball `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`. -/
theorem truncatedLatticeGaussianVec_eq_sum_ket
    (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ) (T s Ru d : ℝ)
    (S : Finset ((Fin n → ℤ) × (Fin n → ℤ)))
    (hS : ∀ p, p ∈ S ↔ ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d) :
    truncatedLatticeGaussianVec B M k T s Ru d =
      ∑ p ∈ S,
        ((gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) : ℝ) : ℂ) •
          ket ((bitsEquivZModVec k n).symm (affineLatticeShift B M (2 ^ k) p.1 p.2)) := by
  ext x
  simp only [truncatedLatticeGaussianVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    truncated_tsum_eq_sum B M k T s Ru d S hS, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : (affineLatticeShift B M (2 ^ k) p.1 p.2 = bitsEquivZModVec k n x) ↔
      (x = (bitsEquivZModVec k n).symm (affineLatticeShift B M (2 ^ k) p.1 p.2)) := by
    rw [Equiv.eq_symm_apply, eq_comm]
  simp only [hiff, apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- `truncatedLatticeGaussianVec` is nonzero for all nonnegative radii `Ru, d` (the sum is finitely
supported and `(0, 0)` contributes weight `1`). -/
theorem truncatedLatticeGaussianVec_ne_zero (B : Matrix (Fin n) (Fin n) ℤ) (M k : ℕ)
    (T s : ℝ) {Ru d : ℝ} (hRu : 0 ≤ Ru) (hd : 0 ≤ d) :
    truncatedLatticeGaussianVec B M k T s Ru d ≠ 0 := fun h0 => by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  have hx := congrArg (fun v : Qubits (n * k) =>
    (v.ofLp ((bitsEquivZModVec k n).symm 0)).re) h0
  simp only [truncatedLatticeGaussianVec, Equiv.apply_symm_apply, Complex.ofReal_re,
    WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_re,
    truncated_tsum_eq_sum B M k T s Ru d hfin.toFinset (fun _ => hfin.mem_toFinset)] at hx
  have hz0 : toVecℤ (0 : Fin n → ℤ) = 0 := PiLp.ext fun _ => Int.cast_zero
  have hmem : ((0 : Fin n → ℤ), (0 : Fin n → ℤ)) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (by simp [hz0, hRu, mul_nonneg (Nat.cast_nonneg M) hd])
  have hle := Finset.single_le_sum (f := fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      if affineLatticeShift B M (2 ^ k) p.1 p.2 = 0 then
        gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) else 0)
    (fun _ _ => by split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le
      (gaussianWeight_pos _ _).le]) hmem
  have hsh0 : affineLatticeShift B M (2 ^ k) 0 0 = 0 := funext fun _ => by simp [affineLatticeShift]
  rw [ite_eq_left hsh0, hz0] at hle
  have hg0 (r : ℝ) : gaussianWeight r (0 : EuclideanSpace ℝ (Fin n)) = 1 := by simp [gaussianWeight]
  rw [hg0, hg0, mul_one] at hle
  linarith

private theorem sum_gaussianWeight_intVec_ball_ge {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (r / √2) 0 *
        (1 - (2 : ℝ) ^ n * Real.exp (-3 * π * R ^ 2 / (2 * r ^ 2))) ≤
      ∑ z ∈ (finite_intVec_ball (n := n) R).toFinset, gaussianWeight (r / √2) (toVecℤ z) := by
  classical
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  have : IsZLattice ℝ Z := isZLattice_intLattice (by simp)
  let emb (v : Fin n → ℤ) : Z := ⟨toVecℤ v, (mem_intLattice_iff 1 _).mpr ⟨v, by simp⟩⟩
  have hemb : Function.Injective emb := fun _ _ h => toVecℤ_injective (congrArg Subtype.val h)
  let F : Finset Z := (finite_intVec_ball (n := n) R).toFinset.image emb
  have hF (q : Z) : q ∈ F ↔ ‖(q : EuclideanSpace ℝ (Fin n)) - 0‖ ≤ R := by
    rw [sub_zero, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (finite_intVec_ball R).mem_toFinset.mp hv
    · intro hq
      obtain ⟨v, hv⟩ := (mem_intLattice_iff 1 q.val).mp q.property
      rw [Matrix.one_mulVec] at hv
      rw [hv] at hq
      exact ⟨v, (finite_intVec_ball R).mem_toFinset.mpr hq, Subtype.ext hv.symm⟩
  have hball := Cslib.ForMathlib.ZLattice.le_sum_gaussianWeight_ball
    Z (div_pos hr (Real.sqrt_pos.mpr two_pos)) hR 0 F
    (fun q => (hF q).mpr)
  rw [Finset.sum_image (fun _ _ _ _ h => hemb h), finrank_euclideanSpace_fin,
    show -3 * π * R ^ 2 / (4 * (r / √2) ^ 2) = -3 * π * R ^ 2 / (2 * r ^ 2) by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring] at hball
  simp only [emb, sub_zero] at hball
  linarith

/-- Diagonal lower bound on the squared `ℓ²` norm of `truncatedLatticeGaussianVec`. -/
theorem le_norm_sq_truncatedLatticeGaussianVec (B : Matrix (Fin n) (Fin n) ℤ) {M : ℕ} (k : ℕ)
    (hM : 0 < M) {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd : 0 ≤ d) :
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0 *
        (1 - (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) -
          (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) ≤
      ‖truncatedLatticeGaussianVec B M k T s Ru d‖ ^ 2 := by
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMs : 0 < (M : ℝ) * s := mul_pos hMR hs
  set Zu := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0
  set Zz := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0
  set du := (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2))
  set dz := (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))
  have hZu : 0 < Zu := gaussianMass_pos _ _ (div_pos hT h2) 0
  have hZz : 0 < Zz := gaussianMass_pos _ _ (div_pos hMs h2) 0
  by_cases h1 : du + dz ≤ 1
  · let Su := (finite_intVec_ball (n := n) Ru).toFinset
    let Sz := (finite_intVec_ball (n := n) ((M : ℝ) * d)).toFinset
    have hS (p : (Fin n → ℤ) × (Fin n → ℤ)) :
        p ∈ Su ×ˢ Sz ↔ ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d := by
      simp [Su, Sz, Finset.mem_product]
    have hbu := sum_gaussianWeight_intVec_ball_ge (n := n) hT hRu
    have hbz := sum_gaussianWeight_intVec_ball_ge (n := n) hMs (mul_nonneg hMR.le hd)
    rw [show -3 * π * ((M : ℝ) * d) ^ 2 / (2 * ((M : ℝ) * s) ^ 2) =
        -3 * π * d ^ 2 / (2 * s ^ 2) by field_simp [hMR.ne']] at hbz
    let w (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
      gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
    have hw (p) : 0 ≤ w p := mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le
    have hstep : Zu * Zz * (1 - du - dz) ≤ (Zu * (1 - du)) * (Zz * (1 - dz)) := by
      linarith [show 0 ≤ Zu * Zz * (du * dz) by positivity,
        show (Zu * (1 - du)) * (Zz * (1 - dz)) = Zu * Zz * (1 - du - dz) + Zu * Zz * (du * dz) by
          ring]
    have hmul := mul_le_mul hbu hbz (mul_nonneg hZz.le (by linarith [show 0 ≤ du by positivity]))
      (Finset.sum_nonneg fun _ _ => (gaussianWeight_pos _ _).le)
    have hprod : (∑ u ∈ Su, gaussianWeight (T / √2) (toVecℤ u)) *
        (∑ z ∈ Sz, gaussianWeight ((M : ℝ) * s / √2) (toVecℤ z)) = ∑ p ∈ Su ×ˢ Sz, w p ^ 2 := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [w, gaussianWeight, mul_pow, sq (Real.exp _), ← Real.exp_add, div_pow,
        Real.sq_sqrt zero_le_two]
      congr 1
      ring
    let g (x : Fin (n * k) → Bool) (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
      if affineLatticeShift B M (2 ^ k) p.1 p.2 = bitsEquivZModVec k n x then w p else 0
    have hg (x p) : 0 ≤ g x p := by
      dsimp only [g]
      split_ifs <;> simp [hw p]
    refine (hstep.trans (hmul.trans_eq hprod)).trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ p ∈ Su ×ˢ Sz, w p ^ 2)
        = ∑ x : Fin (n * k) → Bool, ∑ p ∈ Su ×ˢ Sz, g x p ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [g, ← Equiv.symm_apply_eq, apply_ite (· ^ 2), zero_pow two_ne_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
            simp only [truncatedLatticeGaussianVec, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              truncated_tsum_eq_sum B M k T s Ru d (Su ×ˢ Sz) hS]
            rw [sq (∑ p ∈ Su ×ˢ Sz, g x p), Finset.sum_mul]
            exact Finset.sum_le_sum fun p hp => (sq (g x p)).trans_le
              (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun q _ => hg x q) hp) (hg x p))
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos hZu hZz).le (by linarith)).trans (sq_nonneg _)

/-- Explicit `ℓ²` truncation error bound between the normalized ball-truncated and full
Gaussian-windowed lattice-coset states. -/
@[expose] noncomputable def qftTruncationError
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s Ru d : ℝ) : ℝ :=
  2 * √((gaussianMass (intLattice B) (√2 * s) 0 - 1) + 2 * qftWrapError B M Q T s +
    (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
    (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)))

private theorem norm_normalize_sub_le_two_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {r : ℝ} (hr : 1 ≤ r) : ‖normalize u - normalize v‖ ≤ 2 * √r := by
  calc ‖normalize u - normalize v‖ ≤ ‖normalize u‖ + ‖normalize v‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (Cslib.ForMathlib.NormedSpace.norm_normalize_le_one u)
        (Cslib.ForMathlib.NormedSpace.norm_normalize_le_one v)
    _ = 2 * √1 := by norm_num
    _ ≤ 2 * √r := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) zero_le_two

/-- `ℓ²` closeness of the normalized ball-truncated and full Gaussian-windowed lattice-coset
superpositions for a full-rank integer lattice (`B.det ≠ 0`). Does not require
`2 * d < minimum (intLattice B)` or a non-wrapping bound, since all amplitudes are nonnegative. -/
theorem norm_normalize_truncatedLatticeGaussianVec_sub_le
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ) (hM : 0 < M)
    {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd : 0 ≤ d) :
    ‖normalize (truncatedLatticeGaussianVec B M k T s Ru d) -
        normalize (windowedLatticeGaussianVec B M k T s)‖ ≤
      qftTruncationError B M (2 ^ k) T s Ru d := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  set Φ := windowedLatticeGaussianVec B M k T s
  set Ψ := truncatedLatticeGaussianVec B M k T s Ru d
  set eL := gaussianMass (intLattice B) (√2 * s) 0 - 1
  set ew := qftWrapError B M (2 ^ k) T s
  set du := (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2))
  set dz := (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))
  have heL : 0 ≤ eL := gaussianMass_zero_sub_one_nonneg _ _ (mul_pos h2 hs)
  have hew : 0 ≤ ew := qftWrapError_nonneg B hM (Nat.two_pow_pos k) T hs
  have hdu : 0 ≤ du := by positivity
  have hdz : 0 ≤ dz := by positivity
  by_cases heL1 : 1 ≤ eL
  · exact norm_normalize_sub_le_two_sqrt Ψ Φ (by linarith)
  push Not at heL1
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  have hdiff_sq : ‖Φ - Ψ‖ ^ 2 ≤ ‖Φ‖ ^ 2 - ‖Ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    set ax : ℝ := ∑ p ∈ hfin.toFinset,
      if affineLatticeShift B M (2 ^ k) p.1 p.2 = bitsEquivZModVec k n x then
        gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) else 0
    set bx : ℝ := windowedLatticeGaussianAmp B M (2 ^ k) T s (bitsEquivZModVec k n x)
    have ha0 : 0 ≤ ax := Finset.sum_nonneg fun _ _ => by
      split_ifs <;> simp [mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le]
    have hab : ax ≤ bx := sum_le_windowedLatticeGaussianAmp B (2 ^ k) hM hT hs hfin.toFinset _
    have hΨx : Ψ.ofLp x = (ax : ℂ) := congrArg Complex.ofReal
      (truncated_tsum_eq_sum B M k T s Ru d hfin.toFinset (fun _ => hfin.mem_toFinset) _)
    change ‖(bx : ℂ) - Ψ.ofLp x‖ ^ 2 ≤ ‖(bx : ℂ)‖ ^ 2 - ‖Ψ.ofLp x‖ ^ 2
    rw [hΨx, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
    nlinarith
  set Z0 := gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
    gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0
  have hZ0 : 0 ≤ Z0 := mul_nonneg (gaussianMass_pos _ _ (div_pos hT h2) 0).le
    (gaussianMass_pos _ _ (div_pos (mul_pos (Nat.cast_pos.mpr hM) hs) h2) 0).le
  have hΨ_ge : Z0 * (1 - du - dz) ≤ ‖Ψ‖ ^ 2 :=
    le_norm_sq_truncatedLatticeGaussianVec B k hM hT hs hRu hd
  have hΦ_lo : Z0 ≤ ‖Φ‖ ^ 2 :=
    (norm_sq_windowedLatticeGaussianVec B M k T s).symm ▸
      le_sum_sq_windowedLatticeGaussianAmp B hM hT hs
  have hΦ_hi : ‖Φ‖ ^ 2 ≤ Z0 * (1 + eL) * (1 + ew) := by
    rw [norm_sq_windowedLatticeGaussianVec]
    simpa only [Z0, eL, ew, add_sub_cancel] using sum_sq_windowedLatticeGaussianAmp_le hB hM hT hs
  have hΦ_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr (windowedLatticeGaussianVec_ne_zero B k hM hT hs)
  have hratio : ‖Φ - Ψ‖ / ‖Φ‖ ≤ √(eL + 2 * ew + du + dz) := by
    refine Real.le_sqrt_of_sq_le ((div_pow _ _ _).trans_le
      ((div_le_iff₀ (sq_pos_of_pos hΦ_pos)).mpr ?_))
    have h1 : (1 + eL) * (1 + ew) - (1 - du - dz) ≤ eL + 2 * ew + du + dz := by nlinarith
    exact (by nlinarith : ‖Φ - Ψ‖ ^ 2 ≤ (eL + 2 * ew + du + dz) * Z0).trans
      (mul_le_mul_of_nonneg_left hΦ_lo (by linarith))
  have hnorm : ‖normalize Φ - normalize Ψ‖ ≤ ‖Φ - Ψ‖ / ‖Φ‖ + |‖Ψ‖ / ‖Φ‖ - 1| :=
    Cslib.ForMathlib.NormedSpace.norm_sub_normalize_le LinearMap.id Φ Ψ
  have habs : |‖Ψ‖ / ‖Φ‖ - 1| ≤ ‖Φ - Ψ‖ / ‖Φ‖ := by
    rw [show ‖Ψ‖ / ‖Φ‖ - 1 = (‖Ψ‖ - ‖Φ‖) / ‖Φ‖ by field_simp [hΦ_pos.ne'],
      abs_div, abs_of_pos hΦ_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le Φ Ψ) hΦ_pos.le
  rw [norm_sub_rev]
  exact (hnorm.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hratio zero_le_two)

/-- Dual-lattice `CloseTo` bound for applying `qftNDCodes k n` directly to the normalized
ball-truncated lattice-coset Gaussian superposition. -/
theorem closeTo_measure_qftNDCodes_truncatedLatticeGaussian
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s Ru d R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd : 0 ≤ d)
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
    let ψ := normalize (truncatedLatticeGaussianVec B M k T s Ru d)
    have hψ : ‖C.eval ψ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize
        (truncatedLatticeGaussianVec_ne_zero B M k T s hRu hd)]
    CloseTo
      ((Quantum.measure (C.eval ψ) hψ).map (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (qftTruncationError B M (2 ^ k) T s Ru d +
        qftDualSamplingError B M (2 ^ k) T s R δ)) := by
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B)⁻¹) hδ0])
  have hψ0 : ‖normalize (truncatedLatticeGaussianVec B M k T s Ru d)‖ = 1 :=
    norm_normalize (truncatedLatticeGaussianVec_ne_zero B M k T s hRu hd)
  exact (closeTo_measure_qftNDCodes_of_unit hB k hT hs hR hδ0 hδ1 hM hψ0).mono
    (ENNReal.ofReal_le_ofReal (add_le_add
      (norm_normalize_truncatedLatticeGaussianVec_sub_le hB k hMpos hT hs hRu hd) le_rfl))

/-- Elementary closed-form exponential upper bound corresponding to `qftTruncationError` when
`2 * d ≤ ZLattice.minimum (intLattice B)`. -/
@[expose] noncomputable def qftTruncationExpBound
    (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s Ru d : ℝ) : ℝ :=
  let mx := max s (T * ‖matR B‖)
  2 * √(3 * (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) +
    4 * (2 * √2) ^ n * Real.exp (-3 * π * (Q : ℝ) ^ 2 / (64 * mx ^ 2 * (M : ℝ) ^ 2)) +
    (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)))

/-- Elementary closed-form exponential `ℓ²` truncation bound under
`2 * d ≤ ZLattice.minimum (intLattice B)` (with no smallness premise on the bound). -/
theorem norm_normalize_truncatedLatticeGaussianVec_sub_le_exp
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ) (hM : 0 < M)
    {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d ≤ minimum (intLattice B)) :
    ‖normalize (truncatedLatticeGaussianVec B M k T s Ru d) -
        normalize (windowedLatticeGaussianVec B M k T s)‖ ≤
      qftTruncationExpBound B M (2 ^ k) T s Ru d := by
  set tL := (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))
  set tw := 2 * (2 * √2) ^ n * Real.exp (-3 * π * ((2 ^ k : ℕ) : ℝ) ^ 2 /
    (64 * max s (T * ‖matR B‖) ^ 2 * (M : ℝ) ^ 2))
  set tu := (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2))
  have htL : 0 < tL := by positivity
  have htw : 0 ≤ tw := by positivity
  have htu : 0 ≤ tu := by positivity
  by_cases hrad : 1 ≤ 3 * tL + 2 * tw + tu
  · exact norm_normalize_sub_le_two_sqrt _ _ (by linarith)
  push Not at hrad
  have hd_pos : 0 < d := by
    rcases hd0.eq_or_lt with rfl | h
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      simp only [tL, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hrad
      linarith
    · exact h
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  have hgap : ∀ w : dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) D,
      w ≠ 0 → 2 * d ≤ ‖(w : EuclideanSpace ℝ (Fin n))‖ := fun w hw =>
    hd.trans (minimum_le_norm
      ((SetLike.ext_iff.mp (dualSubmodule_dualSubmodule (intLattice B)) _).mp w.property)
      fun h0 => hw (Subtype.ext h0))
  have hwidth : (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) *
      Real.exp (-3 * π * (1 / (√2 * s)) ^ 2 * (2 * d) ^ 2 / 4) ≤ 2 * tL / (1 + 2 * tL) := by
    rw [finrank_euclideanSpace_fin,
      show -3 * π * (1 / (√2 * s)) ^ 2 * (2 * d) ^ 2 / 4 = -3 * π * d ^ 2 / (2 * s ^ 2) by
        rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        field_simp [hs.ne']
        ring]
    change tL ≤ 2 * tL / (1 + 2 * tL)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hL_le := gaussianMass_dual_sub_one_le_of_gap D (1 / (√2 * s)) (by positivity)
    (2 * d) (by linarith) hgap (2 * tL) (by positivity) hwidth
  rw [dualSubmodule_dualSubmodule, one_div_one_div] at hL_le
  have hw_le := qftWrapError_le_exp B hM (Nat.two_pow_pos k) T hs (by linarith)
  refine (norm_normalize_truncatedLatticeGaussianVec_sub_le hB k hM hT hs hRu hd0).trans ?_
  unfold qftTruncationError qftTruncationExpBound
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two

/-- Elementary closed-form exponential `CloseTo` bound for applying `qftNDCodes k n` to the
normalized ball-truncated lattice-coset Gaussian superposition, with no `gaussianMass` terms and no
smallness premises on the error bounds. -/
theorem closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {M : ℕ} (k : ℕ)
    {T s Ru d R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d ≤ minimum (intLattice B))
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B)⁻¹‖ * δ < (M : ℝ) / 2) :
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)
    let ψ := normalize (truncatedLatticeGaussianVec B M k T s Ru d)
    have hψ : ‖C.eval ψ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize
        (truncatedLatticeGaussianVec_ne_zero B M k T s hRu hd0)]
    CloseTo
      ((Quantum.measure (C.eval ψ) hψ).map (qftDualDecode B hB M (2 ^ k) ∘ bitsEquivZModVec k n))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (qftTruncationExpBound B M (2 ^ k) T s Ru d +
        qftDualSamplingExpBound B M (2 ^ k) T s R δ)) := by
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B)⁻¹) hδ0])
  by_cases hle : qftDualSamplingExpBound B M (2 ^ k) T s R δ ≤ 1
  · have hψ0 : ‖normalize (truncatedLatticeGaussianVec B M k T s Ru d)‖ = 1 :=
      norm_normalize (truncatedLatticeGaussianVec_ne_zero B M k T s hRu hd0)
    exact (closeTo_measure_qftNDCodes_of_unit hB k hT hs hR hδ0 hδ1 hM hψ0).mono
      (ENNReal.ofReal_le_ofReal (add_le_add
        (norm_normalize_truncatedLatticeGaussianVec_sub_le_exp hB k hMpos hT hs hRu hd0 hd)
        (qftDualSamplingError_le_expBound hB hMpos (Nat.two_pow_pos k) hT hs hR hδ0 hle)))
  · push Not at hle
    intro _ _ _ E
    have htr : 0 ≤ qftTruncationExpBound B M (2 ^ k) T s Ru d :=
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (qftTruncationExpBound B M (2 ^ k) T s Ru d +
        qftDualSamplingExpBound B M (2 ^ k) T s R δ) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (PMF.toOuterMeasure_le_one _ E).trans (h1.trans le_add_self)

end Truncation

/-! ### 3. Concrete unconditional non-vacuity witnesses -/

section Examples

private theorem l2_opNorm_le_of_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 ≤ c ^ 2) : ‖A‖ ≤ c := by
  refine (Matrix.l2_opNorm_le_frobenius_norm A).trans ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left hc]
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private theorem mat3_props :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![3]
    ‖matR B‖ ≤ 3 ∧ ‖(matR B)⁻¹‖ ≤ 1 / 3 ∧ (3 : ℝ) ≤ minimum (intLattice B) := by
  intro B
  have hnormB : ‖matR B‖ ≤ 3 := l2_opNorm_le_of_sum_sq _ (by norm_num) (by
    norm_num [B, matR, Fin.sum_univ_one])
  have hinv : (matR B)⁻¹ = !![(1 / 3 : ℝ)] := Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [B, matR, Matrix.mul_apply, Fin.sum_univ_one]
  have hnormInv : ‖(matR B)⁻¹‖ ≤ 1 / 3 := by
    rw [hinv]
    exact l2_opNorm_le_of_sum_sq _ (by norm_num) (by norm_num [Fin.sum_univ_one])
  have hne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨toVecℤ ![3], (mem_intLattice_iff B _).mpr ⟨![1], PiLp.ext fun i => by
        fin_cases i
        simp [B]⟩,
      fun h0 => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
        norm_num at this⟩
  refine ⟨hnormB, hnormInv, (le_minimum_iff hne).mpr fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff B v).mp hv
  have hBc : (B *ᵥ c) 0 = 3 * c 0 := by simp [B, Matrix.mulVec, dotProduct]
  have hc0 : c 0 ≠ 0 := fun h => hv0 <| PiLp.ext fun i => by
    fin_cases i
    simp [hBc, h]
  have h1 : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
  have hle : |((B *ᵥ c) 0 : ℝ)| ≤ ‖(WithLp.toLp 2 fun i => ((B *ᵥ c) i : ℝ) :
      EuclideanSpace ℝ (Fin 1))‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 fun i => ((B *ᵥ c) i : ℝ)) 0
  rw [hBc, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hle
  linarith

private theorem exp_neg_three_pi_div_le {a b : ℝ} (hb : 0 < b) (h : 2 * b ≤ a) :
    Real.exp (-3 * π * a / b) ≤ (1 / 2 : ℝ) ^ 18 := by
  refine Real.exp_le_half_pow 18 ?_
  rw [Nat.cast_ofNat, div_le_iff₀ hb]
  nlinarith only [Real.pi_gt_three, hb, h]

private theorem expBounds_le_of_margin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {M Q : ℕ} {T s Ru d R δ bMax invMax : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hb1 : 1 ≤ bMax)
    (hB : ‖matR B‖ ≤ bMax) (hinv : ‖(matR B)⁻¹‖ ≤ invMax)
    (hds : 2 * s ≤ d) (hRu : 2 * T ≤ Ru) (hsR : 2 ≤ s * R) (hTδ : 2 ≤ T * δ)
    (hT4 : 4 ≤ T) (hMs : 4 ≤ (M : ℝ) * s) (hQ : 12 * max s (T * bMax) * (M : ℝ) ≤ (Q : ℝ)) :
    qftTruncationExpBound B M Q T s Ru d + qftDualSamplingExpBound B M Q T s R δ ≤
      2 * √((4 * (2 : ℝ) ^ n + 4 * (4 : ℝ) ^ n) * (1 / 2 : ℝ) ^ 18) +
        (8 * s ^ 2 * (2 * R * (invMax * δ) + (invMax * δ) ^ 2) +
          (9 * (2 : ℝ) ^ n + 2 * (4 : ℝ) ^ n) * (1 / 2 : ℝ) ^ 18) := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT0 : 0 < T := by linarith only [hT4]
  have h2s : (2 * √2) ^ n ≤ (4 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [Real.sq_sqrt zero_le_two]) n
  set bN := max (1 : ℝ) ‖matR B‖
  set mx := max s (T * ‖matR B‖)
  have hbN_pos : 0 < bN := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmx_pos : 0 < mx := lt_of_lt_of_le hs (le_max_left _ _)
  have hmx_le : mx ≤ max s (T * bMax) :=
    max_le (le_max_left _ _) ((mul_le_mul_of_nonneg_left hB hT0.le).trans (le_max_right _ _))
  have hQw : 12 * (mx * (M : ℝ)) ≤ (Q : ℝ) := by
    linarith only [hQ, mul_le_mul_of_nonneg_right hmx_le hMR.le]
  have hQP : 4 * (T * (M : ℝ) * bN) ≤ (Q : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (max_le hb1 hB) hT0.le).trans (le_max_right s _)) hMR.le
    linarith only [hQ, h1, show 0 ≤ T * bN * (M : ℝ) by positivity,
      show T * (M : ℝ) * bN = T * bN * (M : ℝ) by ring]
  have e_ds := exp_neg_three_pi_div_le (by positivity : 0 < 2 * s ^ 2)
    (by nlinarith only [pow_le_pow_left₀ (by positivity) hds 2] : 2 * (2 * s ^ 2) ≤ d ^ 2)
  have e_Ru := exp_neg_three_pi_div_le (by positivity : 0 < 2 * T ^ 2)
    (by nlinarith only [pow_le_pow_left₀ (by positivity) hRu 2] : 2 * (2 * T ^ 2) ≤ Ru ^ 2)
  have e_prod {x y b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hbc : 2 * b ≤ c ^ 2) (hxy : c ≤ x * y) :
      Real.exp (-3 * π * x ^ 2 * y ^ 2 / b) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [mul_assoc (-3 * π), ← mul_pow]
    exact exp_neg_three_pi_div_le hb (hbc.trans (pow_le_pow_left₀ hc hxy 2))
  have e_sR := e_prod two_pos zero_le_two (by norm_num) hsR
  have e_Tδ := e_prod two_pos zero_le_two (by norm_num) hTδ
  have e_T := exp_neg_three_pi_div_le (by norm_num : (0 : ℝ) < 8)
    (by nlinarith only [hT4] : 2 * (8 : ℝ) ≤ T ^ 2)
  have e_Ms := e_prod (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hMs
  have e_P := exp_neg_three_pi_div_le (by positivity : 0 < 8 * T ^ 2 * (M : ℝ) ^ 2 * bN ^ 2)
    (by nlinarith only [pow_le_pow_left₀ (by positivity) hQP 2,
      show (4 * (T * (M : ℝ) * bN)) ^ 2 = 16 * T ^ 2 * (M : ℝ) ^ 2 * bN ^ 2 by ring] :
      2 * (8 * T ^ 2 * (M : ℝ) ^ 2 * bN ^ 2) ≤ (Q : ℝ) ^ 2)
  have e_w := exp_neg_three_pi_div_le (by positivity : 0 < 64 * mx ^ 2 * (M : ℝ) ^ 2)
    (by nlinarith only [pow_le_pow_left₀ (by positivity) hQw 2,
      show (12 * (mx * (M : ℝ))) ^ 2 = 144 * mx ^ 2 * (M : ℝ) ^ 2 by ring,
      show 0 ≤ mx ^ 2 * (M : ℝ) ^ 2 by positivity] :
      2 * (64 * mx ^ 2 * (M : ℝ) ^ 2) ≤ (Q : ℝ) ^ 2)
  have hw_mul := mul_le_mul h2s e_w (Real.exp_pos _).le (by positivity)
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hη : ‖(matR B)⁻¹‖ * δ ≤ invMax * δ := mul_le_mul_of_nonneg_right hinv hδ
  have hη0 : 0 ≤ ‖(matR B)⁻¹‖ * δ := mul_nonneg (norm_nonneg _) hδ
  have hlip : 2 * π * s ^ 2 * (2 * R * (‖(matR B)⁻¹‖ * δ) + (‖(matR B)⁻¹‖ * δ) ^ 2) ≤
      8 * s ^ 2 * (2 * R * (invMax * δ) + (invMax * δ) ^ 2) :=
    mul_le_mul (by nlinarith only [Real.pi_lt_four, sq_nonneg s])
      (by nlinarith only [hη, hη0, hR]) (by positivity) (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two) ?_
  · linarith only [mul_le_mul_of_nonneg_left e_ds h2n, mul_le_mul_of_nonneg_left e_Ru h2n, hw_mul]
  · unfold qftDualSamplingExpBound
    dsimp only
    linarith only [hlip, mul_le_mul_of_nonneg_left e_sR h2n, mul_le_mul_of_nonneg_left e_Tδ h2n,
      mul_le_mul_of_nonneg_left e_P h2n, mul_le_mul_of_nonneg_left e_T h2n,
      mul_le_mul_of_nonneg_left e_Ms h2n, hw_mul]

/-- Concrete `BDD` unique-recovery witness on `B = !![3]` (`L = 3 ℤ`) with negative coordinate
`u = ![-1]` and offset `z = ![1]` at `M = 2, Q = 32, d = 1`. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![3]
    BDD.IsSolution (intLattice B) 1
        (qftGridTarget 2 32 (affineLatticeShift B 2 32 ![-1] ![1])) (toVecℤ (B *ᵥ ![-1])) ∧
      ∀ u' : Fin 1 → ℤ,
        BDD.IsSolution (intLattice B) 1
          (qftGridTarget 2 32 (affineLatticeShift B 2 32 ![-1] ![1])) (toVecℤ (B *ᵥ u')) →
        u' = ![-1] ∧ (![(1 : ℤ)] : Fin 1 → ℤ) =
          fun i => (affineLatticeShift B 2 32 ![-1] ![1] i).valMinAbs - 2 * (B *ᵥ u') i := by
  intro B
  obtain ⟨hnormB, -, hmin⟩ := mat3_props
  have hu : ‖toVecℤ (![(-1 : ℤ)] : Fin 1 → ℤ)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num
  have hz : ‖toVecℤ (![(1 : ℤ)] : Fin 1 → ℤ)‖ ≤ (2 : ℕ) * (1 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num
  have hnw : 2 * ((2 : ℕ) : ℝ) * (‖matR B‖ * 1 + 1) < ((32 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨(bdd_isSolution_affineLatticeShift B (by norm_num : 0 < 2) hnw hu hz).2,
    fun u' hsol => (eq_of_bdd_isSolution_affineLatticeShift (by decide : B.det ≠ 0)
      (by norm_num : 0 < 2) (by linarith) hnw hu hz hsol).2 u' rfl⟩

/-- Non-vacuous 1-D odd-determinant witness: for `B = !![3]` (`det B = 3 ∤ 2 ^ 21`),
`qftNDCodes 21 1` on the normalized non-wrapping `BDD`-decodable truncated superposition achieves
`CloseTo` distance strictly below `1 / 20` to
`discreteGaussian (intLattice B)* (1 / (√2 * (1 / 2))) _ 0`. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![3]
    have hB : B.det ≠ 0 := by decide
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (1 * 21) (qftNDCodes 21 1)
    let ψ := normalize (truncatedLatticeGaussianVec B 16 21 2000 (1 / 2) 4000 1)
    have hψ : ‖C.eval ψ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize
        (truncatedLatticeGaussianVec_ne_zero B 16 21 2000 (1 / 2) (by norm_num) (by norm_num))]
    Set.InjOn (fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) => affineLatticeShift B 16 (2 ^ 21) p.1 p.2)
        {p | ‖toVecℤ p.1‖ ≤ 4000 ∧ ‖toVecℤ p.2‖ ≤ (16 : ℝ) * 1} ∧
      qftTruncationExpBound B 16 (2 ^ 21) 2000 (1 / 2) 4000 1 +
        qftDualSamplingExpBound B 16 (2 ^ 21) 2000 (1 / 2) 4 (1 / 1000) < 1 / 20 ∧
      CloseTo
        ((Quantum.measure (C.eval ψ) hψ).map
          (qftDualDecode B hB 16 (2 ^ 21) ∘ bitsEquivZModVec 21 1))
        (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B))
          (1 / (√2 * (1 / 2))) (by positivity) 0)
        (ENNReal.ofReal (1 / 20)) := by
  intro B hB C ψ hψ
  obtain ⟨hnormB, hnormInv, hmin⟩ := mat3_props
  have hbd := expBounds_le_of_margin B (M := 16) (Q := 2 ^ 21) (T := 2000) (s := 1 / 2)
    (Ru := 4000) (d := 1) (R := 4) (δ := 1 / 1000) (bMax := 3) (invMax := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnormB hnormInv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsq : √((4 * (2 : ℝ) ^ 1 + 4 * (4 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 18) < 1 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : qftTruncationExpBound B 16 (2 ^ 21) 2000 (1 / 2) 4000 1 +
      qftDualSamplingExpBound B 16 (2 ^ 21) 2000 (1 / 2) 4 (1 / 1000) < 1 / 20 := by
    linarith
  have hnw : 2 * ((16 : ℕ) : ℝ) * (‖matR B‖ * 4000 + 1) < ((2 ^ 21 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hM : (4 : ℝ) + ‖(matR B)⁻¹‖ * (1 / 1000) < ((16 : ℕ) : ℝ) / 2 := by
    push_cast
    linarith
  exact ⟨injOn_affineLatticeShift hB (by norm_num) (by linarith) hnw, hlt,
    (closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp hB 21 (M := 16) (T := 2000)
      (s := 1 / 2) (Ru := 4000) (d := 1) (R := 4) (δ := 1 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      hM).mono (ENNReal.ofReal_le_ofReal hlt.le)⟩

/-- Non-vacuous 2-D skewed non-diagonal witness: for `B = !![2, 1; 0, 3]` (`det B = 6 ∤ 2 ^ 23`),
`qftNDCodes 23 2` on `46` qubits achieves `CloseTo` distance strictly below `1 / 10` to
`discreteGaussian (intLattice B)* (1 / (√2 * (1 / 4))) _ 0`, with injective `affineLatticeShift` on
the truncation ball. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 3]
    have hB : B.det ≠ 0 := by decide
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B)) :=
      discreteTopology_dualSubmodule (intLattice B)
    let C := Circuit.ofDyadicCodes (2 * 23) (qftNDCodes 23 2)
    let ψ := normalize (truncatedLatticeGaussianVec B 32 23 2000 (1 / 4) 4000 (1 / 2))
    have hψ : ‖C.eval ψ‖ = 1 := by
      rw [Circuit.norm_eval, norm_normalize
        (truncatedLatticeGaussianVec_ne_zero B 32 23 2000 (1 / 4) (by norm_num) (by norm_num))]
    Set.InjOn (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => affineLatticeShift B 32 (2 ^ 23) p.1 p.2)
        {p | ‖toVecℤ p.1‖ ≤ 4000 ∧ ‖toVecℤ p.2‖ ≤ (32 : ℝ) * (1 / 2)} ∧
      qftTruncationExpBound B 32 (2 ^ 23) 2000 (1 / 4) 4000 (1 / 2) +
        qftDualSamplingExpBound B 32 (2 ^ 23) 2000 (1 / 4) 8 (1 / 1000) < 1 / 10 ∧
      CloseTo
        ((Quantum.measure (C.eval ψ) hψ).map
          (qftDualDecode B hB 32 (2 ^ 23) ∘ bitsEquivZModVec 23 2))
        (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B))
          (1 / (√2 * (1 / 4))) (by positivity) 0)
        (ENNReal.ofReal (1 / 10)) := by
  intro B hB C ψ hψ
  have hnormB : ‖matR B‖ ≤ 4 := l2_opNorm_le_of_sum_sq _ (by norm_num) (by
    norm_num [B, matR, Fin.sum_univ_two])
  have hinv : (matR B)⁻¹ = !![(1 / 2 : ℝ), -1 / 6; 0, 1 / 3] := Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matR, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hnormInv : ‖(matR B)⁻¹‖ ≤ 1 := by
    rw [hinv]
    exact l2_opNorm_le_of_sum_sq _ (by norm_num) (by norm_num [Fin.sum_univ_two])
  have hne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨toVecℤ ![2, 0], (mem_intLattice_iff B _).mpr ⟨![1, 0], PiLp.ext fun i => by
        fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      fun h0 => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
        norm_num at this⟩
  have hmin : (2 : ℝ) ≤ minimum (intLattice B) := (le_minimum_iff hne).mpr fun v hv hv0 => by
    obtain ⟨c, rfl⟩ := (mem_intLattice_iff B v).mp hv
    have hsq : (4 : ℝ) ≤ ‖toVecℤ (B *ᵥ c)‖ ^ 2 := by
      rw [← norm_sq_toVecℤ, Fin.sum_univ_two]
      have h0 : (B *ᵥ c) 0 = 2 * c 0 + c 1 := by
        simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (B *ᵥ c) 1 = 3 * c 1 := by
        simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      have hZ : (4 : ℤ) ≤ (2 * c 0 + c 1) ^ 2 + (3 * c 1) ^ 2 := by
        by_cases hc1 : c 1 = 0
        · have hc0 : c 0 ≠ 0 := fun h => hv0 <| PiLp.ext fun i => by
            fin_cases i <;> simp [B, h, hc1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hc1]
          nlinarith only [Int.one_le_abs hc0, sq_abs (c 0)]
        · nlinarith only [Int.one_le_abs hc1, sq_abs (c 1), sq_nonneg (2 * c 0 + c 1)]
      exact_mod_cast hZ
    nlinarith only [hsq, norm_nonneg (toVecℤ (B *ᵥ c))]
  have hbd := expBounds_le_of_margin B (M := 32) (Q := 2 ^ 23) (T := 2000) (s := 1 / 4)
    (Ru := 4000) (d := 1 / 2) (R := 8) (δ := 1 / 1000) (bMax := 4) (invMax := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnormB hnormInv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsq : √((4 * (2 : ℝ) ^ 2 + 4 * (4 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 18) < 1 / 40 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : qftTruncationExpBound B 32 (2 ^ 23) 2000 (1 / 4) 4000 (1 / 2) +
      qftDualSamplingExpBound B 32 (2 ^ 23) 2000 (1 / 4) 8 (1 / 1000) < 1 / 10 := by
    linarith
  have hnw : 2 * ((32 : ℕ) : ℝ) * (‖matR B‖ * 4000 + 1 / 2) < ((2 ^ 23 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hM : (8 : ℝ) + ‖(matR B)⁻¹‖ * (1 / 1000) < ((32 : ℕ) : ℝ) / 2 := by
    push_cast
    linarith
  exact ⟨injOn_affineLatticeShift hB (by norm_num) (by linarith) hnw, hlt,
    (closeTo_measure_qftNDCodes_truncatedLatticeGaussian_exp hB 23 (M := 32) (T := 2000)
      (s := 1 / 4) (Ru := 4000) (d := 1 / 2) (R := 8) (δ := 1 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      hM).mono (ENNReal.ofReal_le_ofReal hlt.le)⟩

end Examples

end Cslib.Crypto
