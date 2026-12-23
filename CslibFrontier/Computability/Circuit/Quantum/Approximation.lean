/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Approximating the gates of a quantum circuit

Replacing every gate of a circuit by a nearby gate moves the circuit's unitary by at most the sum of
the distances, in the operator norm (`Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le`):
`‖U_m ⋯ U_1 - V_m ⋯ V_1‖ ≤ ∑ ‖U_i - V_i‖`. The same holds when whole subcircuits are replaced
(`Cslib.Quantum.Circuit.norm_matrix_flatten_sub_matrix_flatten_le`), which is how a circuit over one
gate set is compiled into another. The final states move by at most the distance of the unitaries
times the norm of the initial state (`Cslib.Quantum.Circuit.norm_eval_sub_eval_le`), and the
probability of every set of measurement outcomes by at most the distance of the unitaries
(`Cslib.Quantum.Circuit.abs_measureProb_eval_sub_le`), through
`Cslib.Quantum.abs_measureProb_sub_le_norm_sub`. Gates `ε`-close to the original ones therefore
change every measurement probability by at most `m ε`
(`Cslib.Quantum.Circuit.abs_measureProb_run_sub_le`).

The norm on matrices is the operator norm on `ℓ²`, the scoped instance
`Matrix.Norms.L2Operator` of Mathlib; it makes matrices a C⋆-ring, in which unitaries have norm
one. Statements mentioning `‖(U : Matrix _ _ ℂ)‖` refer to it and need
`open scoped Matrix.Norms.L2Operator`.

## Main results

* `Cslib.Quantum.norm_mul_sub_mul_le_of_mem_unitary`: `‖a u - b v‖ ≤ ‖u - v‖ + ‖a - b‖` for
  unitaries `a` and `v` of a C⋆-ring.
* `Cslib.Quantum.norm_place_sub_smul_le`: wire placement does not increase `‖U - z • V‖`.
* `Cslib.Quantum.Circuit.norm_matrix_append_sub_smul_le`,
  `Cslib.Quantum.Circuit.norm_matrix_append_sub_le`: hybrid composition bounds for concatenated
  circuits (with or without scalar phase factors).
* `Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le`: gate by gate, the distances add up.
* `Cslib.Quantum.Circuit.norm_matrix_flatten_sub_matrix_flatten_le`: block by block, the distances
  add up.
* `Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le_mul`: gates `ε`-close give unitaries `m ε`-close.
* `Cslib.Quantum.Circuit.norm_eval_sub_smul_eval_le`,
  `Cslib.Quantum.Circuit.norm_eval_sub_eval_le`,
  `Cslib.Quantum.Circuit.abs_measureProb_eval_sub_le_of_smul`,
  `Cslib.Quantum.Circuit.abs_measureProb_eval_sub_le`: nearby unitaries (exact or up to a scalar
  multiple) give nearby final states and nearby measurement probabilities.
* `Cslib.Quantum.Circuit.abs_measureProb_run_sub_le`: the measurement probabilities of circuits
  whose gates are `ε`-close differ by at most `m ε`.
* `Cslib.Quantum.Circuit.measureProb_eval_smul_unit`,
  `Cslib.Quantum.Circuit.measureProb_run_smul_unit`: two circuit unitaries differing by a scalar
  multiple (automatically of norm `1`) produce identical measurement probabilities.

These are the standard error estimates of circuit approximation (the hybrid argument); no source
locator is claimed. They are the bookkeeping step of the comparison of `BQP` with Arora and Barak's
definition by arbitrary elementary gates ([Arora, Barak][AroraBarak09]).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

variable {n : ℕ}

/-- **One step of the hybrid argument**: in a C⋆-ring, `‖a u - b v‖ ≤ ‖u - v‖ + ‖a - b‖` when `a`
and `v` are unitary, since `a u - b v = a (u - v) + (a - b) v`. -/
theorem norm_mul_sub_mul_le_of_mem_unitary {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    {a b u v : E} (ha : a ∈ unitary E) (hv : v ∈ unitary E) :
    ‖a * u - b * v‖ ≤ ‖u - v‖ + ‖a - b‖ := by
  have e : a * u - b * v = a * (u - v) + (a - b) * v := by noncomm_ring
  rw [e, ← CStarRing.norm_mem_unitary_mul (u - v) ha, ← CStarRing.norm_mul_mem_unitary (a - b) hv]
  exact norm_add_le _ _

/-- **Operator-norm stability under wire placement**: placing `k`-qubit gates `U, V` onto any
`k` wires of an `n`-qubit register does not increase `‖U - z • V‖` for any scalar `z : ℂ`. -/
theorem norm_place_sub_smul_le {k n : ℕ} (e : Fin k ↪ Fin n) (U V : Gate k) (z : ℂ) :
    ‖((place e U : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        z • ((place e V : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤
      ‖(U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) -
        z • (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)‖ := by
  let A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) - z • (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
  let Irest : Matrix ({j // ¬∃ i, e i = j} → Bool) ({j // ¬∃ i, e i = j} → Bool) ℂ := 1
  have hsub :
      ((place e U : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          z • ((place e V : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (A ⊗ₖ Irest).submatrix (splitEquiv e) (splitEquiv e) := by
    ext y x
    simp only [A, Irest, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, place_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitEquiv_apply_fst,
      splitEquiv_apply_snd, Matrix.one_apply, funext_iff, Subtype.forall]
    split_ifs <;> ring
  rw [hsub, Matrix.l2_opNorm_submatrix_equiv]
  exact Matrix.l2_opNorm_kronecker_one_le A

namespace Circuit

/-- **Hybrid argument with scalar phases**: composing two circuit approximations with scalar
factors `z₁` (`‖z₁‖ ≤ 1`) and `z₂` adds their `ℓ²` operator-norm errors and multiplies the scalar
factors. -/
theorem norm_matrix_append_sub_smul_le (C₁ C₂ D₁ D₂ : Circuit n)
    {z₁ : ℂ} (hz₁ : ‖z₁‖ ≤ 1) (z₂ : ℂ) :
    ‖(matrix (C₁ ++ C₂) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        (z₁ * z₂) • (matrix (D₁ ++ D₂) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤
      ‖(matrix C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          z₁ • (matrix D₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ +
        ‖(matrix C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          z₂ • (matrix D₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ := by
  set U₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (matrix C₁).val
  set U₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (matrix C₂).val
  set V₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (matrix D₁).val
  set V₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (matrix D₂).val
  rw [matrix_append, matrix_append, Submonoid.coe_mul, Submonoid.coe_mul]
  have hsplit : U₂ * U₁ - (z₁ * z₂) • (V₂ * V₁) =
      U₂ * (U₁ - z₁ • V₁) + z₁ • ((U₂ - z₂ • V₂) * V₁) := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul,
      mul_comm z₁ z₂]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [CStarRing.norm_mem_unitary_mul (U₁ - z₁ • V₁) (matrix C₂).property]
  · rw [norm_smul, CStarRing.norm_mul_mem_unitary (U₂ - z₂ • V₂) (matrix D₁).property]
    exact mul_le_of_le_one_left (norm_nonneg _) hz₁

/-- Running `C ++ C'` instead of `D ++ D'` moves the unitary by at most the two distances. -/
theorem norm_matrix_append_sub_le (C C' D D' : Circuit n) :
    ‖(matrix (C ++ C') : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix (D ++ D')‖ ≤
      ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖ +
        ‖(matrix C' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D'‖ := by
  have h := norm_matrix_append_sub_smul_le C C' D D' (norm_one (α := ℂ)).le 1
  rwa [one_mul, one_smul, one_smul, one_smul] at h

/-- **Approximating a circuit gate by gate**: for circuits of the same length,
`‖U_m ⋯ U_1 - V_m ⋯ V_1‖ ≤ ∑ ‖U_i - V_i‖`. -/
theorem norm_matrix_sub_matrix_le (C D : Circuit n) (h : C.length = D.length) :
    ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖ ≤
      (List.zipWith (fun g g' => ‖(g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        g'.matrix‖) C D).sum := by
  induction C generalizing D with
  | nil =>
    cases D with
    | nil => simp
    | cons _ _ => simp at h
  | cons g C ih =>
    cases D with
    | nil => simp at h
    | cons g' D =>
      rw [List.length_cons, List.length_cons, add_left_inj] at h
      rw [List.zipWith_cons_cons, List.sum_cons, matrix_cons, matrix_cons, Submonoid.coe_mul,
        Submonoid.coe_mul]
      have := norm_mul_sub_mul_le_of_mem_unitary (u := (g.matrix : Matrix _ _ ℂ))
        (b := (matrix D : Matrix _ _ ℂ)) (matrix C).property g'.matrix.property
      linarith [ih D h]

/-- **Approximating a circuit block by block**: replacing the subcircuits `C_1, …, C_m` by
`D_1, …, D_m` moves the unitary by at most `∑ ‖U(C_i) - U(D_i)‖`. -/
theorem norm_matrix_flatten_sub_matrix_flatten_le (Cs Ds : List (Circuit n))
    (h : Cs.length = Ds.length) :
    ‖(matrix Cs.flatten : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix Ds.flatten‖ ≤
      (List.zipWith (fun C D : Circuit n =>
        ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖) Cs Ds).sum := by
  induction Cs generalizing Ds with
  | nil =>
    cases Ds with
    | nil => simp
    | cons _ _ => simp at h
  | cons C Cs ih =>
    cases Ds with
    | nil => simp at h
    | cons D Ds =>
      rw [List.length_cons, List.length_cons, add_left_inj] at h
      rw [List.zipWith_cons_cons, List.sum_cons, List.flatten_cons, List.flatten_cons]
      linarith [norm_matrix_append_sub_le C Cs.flatten D Ds.flatten, ih Ds h]

/-- **Uniformly close gates**: if corresponding gates of two circuits of length `m` are `ε`-close,
their unitaries are `m ε`-close. -/
theorem norm_matrix_sub_matrix_le_mul {C D : Circuit n} {ε : ℝ}
    (h : List.Forall₂ (fun g g' => ‖(g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      g'.matrix‖ ≤ ε) C D) :
    ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖ ≤ C.length * ε := by
  refine (norm_matrix_sub_matrix_le C D h.length_eq).trans ?_
  induction h with
  | nil => simp
  | cons hgg' _ ih =>
    rw [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm _ ε]
    exact add_le_add hgg' ih

/-- **Nearby unitaries up to scalar multiple give nearby final states**:
`‖C ψ - z • D ψ‖ ≤ ‖U(C) - z • U(D)‖ ‖ψ‖`. -/
theorem norm_eval_sub_smul_eval_le (C D : Circuit n) (z : ℂ) (ψ : Qubits n) :
    ‖eval C ψ - z • eval D ψ‖ ≤
      ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        z • (matrix D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ * ‖ψ‖ := by
  have e : eval C ψ - z • eval D ψ = (EuclideanSpace.equiv (Fin n → Bool) ℂ).symm
      (((matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        z • (matrix D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ ψ.ofLp) := by
    ext y
    simp [eval, sub_mulVec, Matrix.smul_mulVec]
  rw [e]
  exact l2_opNorm_mulVec _ ψ

/-- **Nearby unitaries give nearby final states**: `‖C ψ - D ψ‖ ≤ ‖U(C) - U(D)‖ ‖ψ‖`. -/
theorem norm_eval_sub_eval_le (C D : Circuit n) (ψ : Qubits n) :
    ‖eval C ψ - eval D ψ‖ ≤
      ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖ * ‖ψ‖ := by
  have h := norm_eval_sub_smul_eval_le C D 1 ψ
  rwa [one_smul, one_smul] at h

/-- **Phase-invariant measurement-probability transport**: for any state `ψ`, any scalar `z : ℂ`
(in particular any global phase `Complex.exp (Complex.I * φ)`), and any outcome set `S`,
`|P_{C ψ}(S) - P_{D ψ}(S)| ≤ ‖ψ‖² ‖U(C) - z • U(D)‖`. -/
theorem abs_measureProb_eval_sub_le_of_smul (C D : Circuit n) (z : ℂ)
    (ψ : Qubits n) (S : Finset (Fin n → Bool)) :
    |measureProb (eval C ψ) S - measureProb (eval D ψ) S| ≤
      ‖ψ‖ ^ 2 *
        ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          z • (matrix D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ := by
  refine (abs_measureProb_sub_le_norm_sub_smul_of_norm_eq
    (by rw [norm_eval, norm_eval]) z S).trans ?_
  rw [norm_eval]
  refine (mul_le_mul_of_nonneg_left (norm_eval_sub_smul_eval_le C D z ψ)
    (norm_nonneg _)).trans_eq ?_
  rw [mul_comm _ ‖ψ‖, ← mul_assoc, ← sq]

/-- **Nearby unitaries give nearby measurement probabilities**: started in a unit state, two
circuits give every set of outcomes probabilities differing by at most `‖U(C) - U(D)‖`. -/
theorem abs_measureProb_eval_sub_le (C D : Circuit n) {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (S : Finset (Fin n → Bool)) :
    |measureProb (eval C ψ) S - measureProb (eval D ψ) S| ≤
      ‖(matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - matrix D‖ := by
  have h := abs_measureProb_eval_sub_le_of_smul C D 1 ψ S
  rwa [hψ, one_pow, one_mul, one_smul] at h

/-- **Measuring circuits with `ε`-close gates**: if corresponding gates of two circuits of length
`m` are `ε`-close, then from every basis state they give every set of outcomes probabilities
differing by at most `m ε`. -/
theorem abs_measureProb_run_sub_le {C D : Circuit n} {ε : ℝ}
    (h : List.Forall₂ (fun g g' => ‖(g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      g'.matrix‖ ≤ ε) C D) (x : Fin n → Bool) (S : Finset (Fin n → Bool)) :
    |measureProb (run C x) S - measureProb (run D x) S| ≤ C.length * ε :=
  (abs_measureProb_eval_sub_le C D (norm_ket x) S).trans (norm_matrix_sub_matrix_le_mul h)

private lemma eval_eq_smul_of_matrix_eq_smul {C₁ C₂ : Circuit n} {z : ℂ}
    (h : (matrix C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      z • (matrix C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (ψ : Qubits n) :
    eval C₁ ψ = z • eval C₂ ψ := by
  ext y
  simp only [eval, unitaryEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, h, Matrix.smul_mulVec]

/-- **Global-phase invariance of `measureProb` under `Circuit.eval`**: if two circuit unitaries
differ by a scalar multiple `z` (automatically `‖z‖ = 1` by unitarity), they produce identical
measurement probabilities on every input state. -/
theorem measureProb_eval_smul_unit {C₁ C₂ : Circuit n} {z : ℂ}
    (h : (matrix C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      z • (matrix C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (ψ : Qubits n) (S : Finset (Fin n → Bool)) :
    measureProb (eval C₁ ψ) S = measureProb (eval C₂ ψ) S := by
  have hz : ‖z‖ = 1 := by
    have hn := congrArg (‖·‖) (eval_eq_smul_of_matrix_eq_smul h (ket (fun _ => false)))
    rw [norm_eval, norm_smul, norm_eval, norm_ket, mul_one] at hn
    exact hn.symm
  rw [eval_eq_smul_of_matrix_eq_smul h ψ, measureProb_smul, hz, one_pow, one_mul]

/-- **Global-phase invariance of `measureProb` under `Circuit.run`**: if two circuit unitaries
differ by a scalar multiple `z` (automatically `‖z‖ = 1` by unitarity), they produce identical
measurement probabilities on every basis state. -/
theorem measureProb_run_smul_unit {C₁ C₂ : Circuit n} {z : ℂ}
    (h : (matrix C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      z • (matrix C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (x : Fin n → Bool) (S : Finset (Fin n → Bool)) :
    measureProb (run C₁ x) S = measureProb (run C₂ x) S :=
  measureProb_eval_smul_unit h (ket x) S

end Circuit

end Cslib.Quantum
