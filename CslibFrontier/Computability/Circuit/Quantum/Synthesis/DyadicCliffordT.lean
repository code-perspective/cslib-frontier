/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Computability.Circuit.Quantum.QFT
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Computability.Circuit.Quantum.Synthesis.SolovayKitaev
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existential polylogarithmic `DyadicGateCode` to Clifford+T compilation

**Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's worst-case to average-case
lattice reduction after `[Regev2009]`), not a registered cited result in `CslibFrontierResults/`.**
This module bridges circuits written over the unbounded-precision dyadic gate set
`Cslib.Quantum.DyadicGateCode` (`CslibFrontier/Computability/Circuit/Quantum/DyadicCode.lean`)
into the finite universal Clifford+T gate set
`{⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩}` (equal to `Cslib.Quantum.cliffordTBasis`
by `Cslib.Quantum.coe_cliffordTBasis`), and instantiates the bridge on the exact 1-D and `n`-D
dyadic QFT circuits `Cslib.Quantum.qftCodes` and `Cslib.Quantum.qftNDCodes`
(`CslibFrontier/Computability/Circuit/Quantum/QFT.lean`).

## Scope and limitations

1. **Exact part (`ctrlPhaseDecomp`, `toffoliCliffordT`, `compilePhaseCodes`):**
   Every `PhaseGateCode` (Hadamard, NOT, CNOT, Toffoli, `S`, `S⁻¹`, controlled-`S`, and
   controlled-`S⁻¹`, dropping ill-formed codes identically to `Circuit.ofPhaseCodes`) compiles
   *exactly* — zero error, zero global phase, and zero ancillas — into `{H, T, CNOT}` with at most
   `33` gates per code (`X = H T⁴ H`, `S = T²`, `S⁻¹ = T⁶`, controlled-`S` via `T`/`T⁷` and two
   `CNOT`s, and `33`-gate ancilla-free Toffoli via `H`, six `CNOT`s, four `T`s, and three `T⁷`s).
   Controlled phase gates `Λ(P(θ))` decompose exactly into `P(θ/2)` on each wire, `CNOT`,
   `P(-θ/2)` on the target, and `CNOT` (`ctrlPhaseDecomp`).
2. **Existential (`Prop`-valued) polylogarithmic compilation for arbitrary rotations and dyadic
   gates:**
   The controlled-phase and dyadic-circuit approximation theorems
   (`exists_cliffordT_approx_ctrlPhase`, `exists_cliffordT_approx_ofDyadicCodes`,
   `exists_cliffordT_approx_qft`, `exists_cliffordT_approx_qftND`) are `noncomputable`, purely
   existential (`Prop`-valued) word-length bounds inheriting
   `Cslib.Quantum.Synthesis.solovayKitaev_compile_singleQubit` (after `[DawsonNielsen2006]` and
   `[NielsenChuang2010]`, tracked under `#3350`). They do **not** construct a uniform
   polynomial-time classical compiler or prove a classical compilation runtime bound, and they
   inherit the relaxed degree-`4` `Nat.clog` exponent
   `C * L * (Nat.clog 2 ⌈L / ε⌉₊ + 1) ^ 4` rather than the sharp Solovay–Kitaev exponent
   `Real.log 5 / Real.log (3 / 2)`.
3. **Global phase vs. measurement probabilities:**
   Unitary approximation is stated up to a global phase `Complex.exp (Complex.I * φ)`. This phase
   factor is mathematically unavoidable in `{H, T, CNOT}` (for `m ≥ 4`, every `{H, T, CNOT}` circuit
   has determinant `1`, whereas `DyadicGateCode.ctrlPhase` need not). Measurement probabilities are
   phase-invariant: `Cslib.Quantum.Circuit.abs_measureProb_eval_sub_le_of_smul` converts any
   up-to-phase operator-norm bound `‖U(C) - z • U(D)‖ ≤ ε` directly into a `‖ψ‖ ^ 2 * ε` bound
   on `|measureProb (C.eval ψ) S - measureProb (D.eval ψ) S|` for every state `ψ` and every
   outcome set `S`.

## Main definitions

* `Cslib.Quantum.Synthesis.ctrlPhaseDecomp`: exact `5`-gate decomposition of
  `Gate.controlled (Gate.phase θ)` into three single-qubit phase gates and two `CNOT`s.
* `Cslib.Quantum.Synthesis.toffoliCliffordT`: exact ancilla-free `33`-gate `{H, T, CNOT}` circuit
  implementing `Gate.toffoli`.
* `Cslib.Quantum.Synthesis.compilePhaseCodes`: exact linear-overhead `{H, T, CNOT}` compilation of
  an arbitrary `List PhaseGateCode`.

## Main results

* `Cslib.Quantum.Synthesis.matrix_ctrlPhaseDecomp`: exact unitary identity for `ctrlPhaseDecomp`.
* `Cslib.Quantum.Synthesis.isOver_toffoliCliffordT`,
  `Cslib.Quantum.Synthesis.length_toffoliCliffordT`,
  `Cslib.Quantum.Synthesis.matrix_toffoliCliffordT`: gate basis, length `33`, and exact unitary
  identity for `toffoliCliffordT`.
* `Cslib.Quantum.Synthesis.isOver_compilePhaseCodes`,
  `Cslib.Quantum.Synthesis.length_compilePhaseCodes_le`,
  `Cslib.Quantum.Synthesis.matrix_compilePhaseCodes`: exact `{H, T, CNOT}` compilation of every
  `List PhaseGateCode` with at most `33 * gs.length` gates and zero error.
* `Cslib.Quantum.Synthesis.exists_cliffordT_approx_ctrlPhase`: existential polylogarithmic
  `{H, T, CNOT}` approximation of `place (wire2 c t hct) (Gate.controlled (Gate.phase θ))` for any
  real angle `θ`.
* `Cslib.Quantum.Synthesis.exists_cliffordT_approx_ofDyadicCodes`: existential polylogarithmic
  `{H, T, CNOT}` compilation of an arbitrary `List DyadicGateCode` with gate count
  `≤ C * gs.length * (Nat.clog 2 ⌈gs.length / ε⌉₊ + 1) ^ 4` and operator-norm error `≤ ε` up to
  global phase.
* `Cslib.Quantum.Synthesis.exists_cliffordT_approx_qft`,
  `Cslib.Quantum.Synthesis.exists_cliffordT_approx_qftND`: existential polylogarithmic
  `{H, T, CNOT}` approximations of the 1-D QFT `Cslib.Quantum.qft (2 ^ k)` and the `n`-D tensor
  QFT `Cslib.Quantum.qftNDCodes k n`.

## References

* [C. M. Dawson, M. A. Nielsen, *The Solovay–Kitaev Algorithm*][DawsonNielsen2006]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Finset
open scoped Matrix.Norms.L2Operator Real

/-! ### 1. Exact `{H, T, CNOT}` primitives and `PhaseGateCode` compilation -/

private lemma mem_hadamard : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ∈
    ({⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} : Set (Σ k, Gate k)) :=
  Or.inl rfl

private lemma mem_phaseT : (⟨1, Gate.phaseT⟩ : Σ k, Gate k) ∈
    ({⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} : Set (Σ k, Gate k)) :=
  Or.inr (Or.inl rfl)

private lemma mem_cnot : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈
    ({⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} : Set (Σ k, Gate k)) :=
  Or.inr (Or.inr rfl)

private lemma isOver_lift_ht {m : ℕ} {C : Circuit m}
    (hC : C.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩}) :
    C.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := fun pg hpg =>
  (hC pg hpg).elim Or.inl fun h => Or.inr (Or.inl h)

private lemma phase_mul (θ₁ θ₂ : ℝ) :
    Gate.phase θ₁ * Gate.phase θ₂ = Gate.phase (θ₁ + θ₂) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [Gate.phase_apply, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      cases hy : y 0
      · simp
      · simp only [↓reduceIte, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    · simp [hyx]
  · intro z _ hzx
    simp [Gate.phase_apply, hzx]
  · intro h
    exact absurd (Finset.mem_univ x) h

private lemma phase_zero : Gate.phase 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp [Gate.phase_apply, Matrix.one_apply]

private lemma phase_pi_div_four : Gate.phase (π / 4) = Gate.phaseT := by
  apply Subtype.ext
  ext y x
  simp [Gate.phase_apply, Gate.phaseT_apply, funext_iff, Fin.forall_fin_one]

private lemma phaseT_pow_eq_phase (k : ℕ) :
    Gate.phaseT ^ k = Gate.phase ((k : ℝ) * (π / 4)) := by
  induction k with
  | zero => simp [phase_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← phase_pi_div_four, phase_mul]
    congr 1
    push_cast
    ring

private lemma phase_eq_of_exp_eq {θ₁ θ₂ : ℝ}
    (h : Complex.exp (Complex.I * (θ₁ : ℂ)) = Complex.exp (Complex.I * (θ₂ : ℂ))) :
    Gate.phase θ₁ = Gate.phase θ₂ := by
  apply Subtype.ext
  ext y x
  simp [Gate.phase_apply, h]

private lemma phaseT_pow_two_eq_ctrlPhase : Gate.phaseT ^ 2 = Gate.ctrlPhase 1 := by
  apply Subtype.ext
  ext y x
  rw [phaseT_pow_eq_phase, Gate.phase_apply]
  have h : (Gate.ctrlPhase 1 : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 then Complex.I else 1) else 0 := by
    simpa [Fin.forall_fin_one] using Gate.ctrlPhase_cond_apply 1 false y x
  rw [h]
  have hexp : Complex.exp (Complex.I * (((2 : ℕ) : ℝ) * (π / 4) : ℝ)) = Complex.I := by
    rw [show Complex.I * (((((2 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ)) = (π / 2 : ℂ) * Complex.I by
      push_cast
      ring, Complex.exp_pi_div_two_mul_I]
  rw [hexp]

private lemma phaseT_pow_six_eq_ctrlPhase_inv : Gate.phaseT ^ 6 = (Gate.ctrlPhase 1)⁻¹ := by
  apply Subtype.ext
  ext y x
  rw [phaseT_pow_eq_phase, Gate.phase_apply]
  have h : (((Gate.ctrlPhase 1)⁻¹ : Gate 1) : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 then -Complex.I else 1) else 0 := by
    simpa [Fin.forall_fin_one] using Gate.ctrlPhase_cond_apply 1 true y x
  rw [h]
  have hexp : Complex.exp (Complex.I * (((6 : ℕ) : ℝ) * (π / 4) : ℝ)) = -Complex.I := by
    rw [show Complex.I * (((((6 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ)) =
      ((π : ℂ) * Complex.I) + ((π / 2 : ℂ) * Complex.I) by
      push_cast
      ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  rw [hexp]

private lemma phaseT_pow_seven_eq_phase_neg : Gate.phaseT ^ 7 = Gate.phase (-(π / 4)) := by
  rw [phaseT_pow_eq_phase]
  apply phase_eq_of_exp_eq
  rw [show Complex.I * ((((7 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ) =
    Complex.I * ((-(π / 4) : ℝ) : ℂ) + (2 * (π : ℂ) * Complex.I) by
    push_cast
    ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma matrix_mapWires_eq_place {k m : ℕ} (e : Fin k ↪ Fin m) (C : Circuit k) :
    Circuit.matrix (Circuit.mapWires e C) = place e (Circuit.matrix C) := by
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, place_apply]
  exact if_congr (forall_congr' fun _ => imp_congr_left not_exists.symm) rfl rfl

private lemma isOver_mapWires {k m : ℕ} {B : Set (Σ j, Gate j)} (e : Fin k ↪ Fin m)
    {C : Circuit k} (hC : C.IsOver B) : (Circuit.mapWires e C).IsOver B := by
  intro pg hpg
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpg
  exact hC g hg

private lemma isOver_append {m : ℕ} {B : Set (Σ j, Gate j)} {C₁ C₂ : Circuit m}
    (h₁ : C₁.IsOver B) (h₂ : C₂.IsOver B) : (C₁ ++ C₂).IsOver B := fun pg hpg =>
  (List.mem_append.mp hpg).elim (h₁ pg) (h₂ pg)

private lemma isOver_replicate {m : ℕ} {B : Set (Σ j, Gate j)} (k : ℕ) {a : ℕ} {U : Gate a}
    {e : Fin a ↪ Fin m} (hU : ⟨a, U⟩ ∈ B) :
    Circuit.IsOver B (List.replicate k (⟨a, U, e⟩ : PlacedGate m)) := fun pg hpg => by
  rw [(List.mem_replicate.mp hpg).2]
  exact hU

private lemma isOver_singleton {m : ℕ} {B : Set (Σ j, Gate j)} {a : ℕ} {U : Gate a}
    {e : Fin a ↪ Fin m} (hU : ⟨a, U⟩ ∈ B) :
    Circuit.IsOver B [⟨a, U, e⟩] := fun pg hpg => by
  rw [List.mem_singleton.mp hpg]
  exact hU

private lemma matrix_replicate_single {m : ℕ} (k : ℕ) (U : Gate 1) (e : Fin 1 ↪ Fin m) :
    Circuit.matrix (List.replicate k (⟨1, U, e⟩ : PlacedGate m)) = place e (U ^ k) := by
  induction k with
  | zero => simp [map_one]
  | succ k ih =>
    rw [List.replicate_succ, Circuit.matrix_cons, ih, PlacedGate.matrix, ← map_mul, pow_succ]

private lemma eval_place_phase_ket {m : ℕ} (θ : ℝ) (q : Fin m) (x : Fin m → Bool) :
    (PlacedGate.mk 1 (Gate.phase θ) (wire1 q)).eval (ket x) =
      (if x q then Complex.exp (Complex.I * (θ : ℂ)) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.phase_apply, WithLp.ofLp_smul,
    Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Function.comp_apply, wire1_apply, mul_one, implies_true]
    rfl
  · rw [ite_eq_right hyx, mul_zero]
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hne : y ∘ wire1 q ≠ x ∘ wire1 q := fun h => hyx (funext fun j => by
        by_cases hj : j = q
        · subst hj
          exact congrFun h 0
        · exact hoff j fun ⟨_, hi⟩ => hj hi.symm)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

private lemma eval_replicate_phaseT_ket {m : ℕ} (q : Fin m) (k : ℕ) (x : Fin m → Bool) :
    Circuit.eval (List.replicate k (⟨1, Gate.phaseT, wire1 q⟩ : PlacedGate m)) (ket x) =
      (if x q then Complex.exp (Complex.I * (((k : ℝ) * (π / 4) : ℝ) : ℂ)) else 1) • ket x := by
  have hmat : Circuit.matrix (List.replicate k (⟨1, Gate.phaseT, wire1 q⟩ : PlacedGate m)) =
      (PlacedGate.mk 1 (Gate.phase ((k : ℝ) * (π / 4))) (wire1 q)).matrix := by
    rw [matrix_replicate_single, phaseT_pow_eq_phase, PlacedGate.matrix]
  have hev : Circuit.eval (List.replicate k (⟨1, Gate.phaseT, wire1 q⟩ : PlacedGate m)) (ket x) =
      (PlacedGate.mk 1 (Gate.phase ((k : ℝ) * (π / 4))) (wire1 q)).eval (ket x) := by
    simp only [Circuit.eval, PlacedGate.eval, hmat]
  rw [hev, eval_place_phase_ket]

private lemma eval_place_cnot_ket {m : ℕ} {c t : Fin m} (hct : c ≠ t) (x : Fin m → Bool) :
    (PlacedGate.mk 2 Gate.cnot (wire2 c t hct)).eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  simpa [Gate.cnot, Gate.ofInvolutive] using
    PlacedGate.eval_ofPerm_ket_of_update (A := wire2 c t hct)
      (i := (1 : Fin 2)) (f := fun z => z 1 ^^ z 0)
      (σ := (show Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0))
        from fun z => by
          funext i
          fin_cases i <;> simp [Function.update]).toPerm _)
      (fun _ => rfl) x

private lemma eval_place_hadamard_ket {m : ℕ} (q : Fin m) (x : Fin m → Bool) :
    (PlacedGate.mk 1 Gate.hadamard (wire1 q)).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x q false) +
          (if x q then (-1 : ℂ) else 1) • ket (Function.update x q true)) := by
  have hwire : (⟨![q], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) = wire1 q :=
    Function.Embedding.ext fun i => by rw [Fin.eq_zero i]; rfl
  have hg : GateCode.toPlacedGate? m ⟨true, q.val, []⟩ =
      some (PlacedGate.mk 1 Gate.hadamard (wire1 q)) := by
    simp [GateCode.toPlacedGate?, q.isLt, ← hwire]
  rw [GateCode.eval_toPlacedGate_hadamard_ket hg q.isLt x, Fintype.sum_bool]
  simp only [Fin.eta, Bool.and_false, Bool.false_eq_true, ite_false, one_mul, Bool.and_true,
    smul_add, smul_smul]
  rw [mul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), add_comm]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Exact `5`-gate decomposition of `Gate.controlled (Gate.phase θ)` on `2` qubits into three
single-qubit phase gates `P(θ/2), P(θ/2), P(-θ/2)` and two `CNOT`s. -/
noncomputable def ctrlPhaseDecomp (θ : ℝ) : Circuit 2 :=
  [ ⟨1, Gate.phase (θ / 2), wire1 0⟩,
    ⟨1, Gate.phase (θ / 2), wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, Gate.phase (-(θ / 2)), wire1 1⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩ ]

/-- `ctrlPhaseDecomp θ` has length `5`. -/
theorem length_ctrlPhaseDecomp (θ : ℝ) : (ctrlPhaseDecomp θ).length = 5 := by
  simp [ctrlPhaseDecomp]

/-- **Exact controlled-phase decomposition**: `ctrlPhaseDecomp θ` realizes
`Gate.controlled (Gate.phase θ)` with zero error and zero global phase. -/
theorem matrix_ctrlPhaseDecomp (θ : ℝ) :
    Circuit.matrix (ctrlPhaseDecomp θ) = Gate.controlled (Gate.phase θ) := by
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  have hstep : (ctrlPhaseDecomp θ).eval (ket x) =
      (if x 0 && x 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1) • ket x := by
    simp only [ctrlPhaseDecomp, Circuit.eval_cons, Circuit.eval_nil, eval_place_phase_ket,
      eval_place_cnot_ket, map_smul, Function.update_idem, smul_smul]
    update_simp
    have hrest : Function.update x 1 (x 1 ^^ x 0 ^^ x 0) = x := by
      funext i
      fin_cases i <;> simp [Function.update]
    rw [hrest]
    have hcancel : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((-(θ / 2) : ℝ) : ℂ) = 0 := by
        push_cast
        ring
      rw [h0, Complex.exp_zero]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, hcancel]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hstep, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, Gate.controlled_apply]
  have hfin2 : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  have hfin1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hfin2 rfl rfl]
  by_cases h0 : y 0 = x 0
  · cases hx0 : x 0 <;> by_cases h1 : y 1 = x 1 <;>
      simp [h0, hx0, h1, Gate.phase_apply, hfin1]
  · simp [h0]

private noncomputable def tPow (q : Fin 3) (k : ℕ) : Circuit 3 :=
  List.replicate k ⟨1, Gate.phaseT, wire1 q⟩

private noncomputable def cczCliffordT : Circuit 3 :=
  tPow 0 1 ++ tPow 1 1 ++ tPow 2 1 ++
  [⟨2, Gate.cnot, wire2 0 1 (by decide)⟩] ++ tPow 1 7 ++
  [⟨2, Gate.cnot, wire2 2 1 (by decide)⟩] ++ tPow 1 1 ++
  [⟨2, Gate.cnot, wire2 0 1 (by decide)⟩] ++ tPow 1 7 ++
  [⟨2, Gate.cnot, wire2 2 1 (by decide)⟩] ++
  [⟨2, Gate.cnot, wire2 0 2 (by decide)⟩] ++ tPow 2 7 ++
  [⟨2, Gate.cnot, wire2 0 2 (by decide)⟩]

private lemma eval_cczCliffordT_ket (x : Fin 3 → Bool) :
    cczCliffordT.eval (ket x) = (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  simp only [cczCliffordT, tPow, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    eval_replicate_phaseT_ket, eval_place_cnot_ket, map_smul, smul_smul, Function.update_idem]
  update_simp
  have hrest : Function.update
      (Function.update x 1 (x 1 ^^ x 0 ^^ x 2 ^^ x 0 ^^ x 2)) 2 (x 2 ^^ x 0 ^^ x 0) = x := by
    funext i
    fin_cases i
    · simp [Function.update]
    · change Function.update
        (Function.update x 1 (x 1 ^^ x 0 ^^ x 2 ^^ x 0 ^^ x 2)) 2 (x 2 ^^ x 0 ^^ x 0) 1 = x 1
      update_simp
      cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
    · simp [Function.update]
  rw [hrest]
  congr 1
  have h17 : Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * (π / 4) : ℝ)) *
      Complex.exp (Complex.I * (((7 : ℕ) : ℝ) * (π / 4) : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    have h2pi : Complex.I * ((((1 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ) +
        Complex.I * ((((7 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ) = 2 * (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2pi, Complex.exp_two_pi_mul_I]
  have h4 : Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * (π / 4) : ℝ)) ^ 4 = -1 := by
    rw [← Complex.exp_natCast_mul]
    have hpi : (4 : ℕ) * (Complex.I * ((((1 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ)) =
        (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hpi, Complex.exp_pi_mul_I]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
  all_goals first
    | linear_combination h4
    | linear_combination (Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * (π / 4) : ℝ)) *
        Complex.exp (Complex.I * (((7 : ℕ) : ℝ) * (π / 4) : ℝ)) + 1) * h17

/-- Exact ancilla-free `33`-gate `{H, T, CNOT}` circuit implementing `Gate.toffoli` on `3` qubits
(qubits `0, 1` controls, qubit `2` target; `T†` expanded as `T^7`). -/
noncomputable def toffoliCliffordT : Circuit 3 :=
  [⟨1, Gate.hadamard, wire1 2⟩] ++ cczCliffordT ++ [⟨1, Gate.hadamard, wire1 2⟩]

/-- `toffoliCliffordT` uses only gates from `{H, T, CNOT}`. -/
theorem isOver_toffoliCliffordT :
    toffoliCliffordT.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := by
  dsimp only [toffoliCliffordT, cczCliffordT, tPow]
  refine isOver_append (isOver_append (isOver_singleton mem_hadamard) ?_)
    (isOver_singleton mem_hadamard)
  iterate 12 apply isOver_append
  all_goals first | exact isOver_replicate _ mem_phaseT | exact isOver_singleton mem_cnot

/-- `toffoliCliffordT` has length `33`. -/
theorem length_toffoliCliffordT : toffoliCliffordT.length = 33 := by
  simp [toffoliCliffordT, cczCliffordT, tPow]

/-- **Exact Clifford+T Toffoli identity**: `toffoliCliffordT` realizes `Gate.toffoli` with zero
error, zero global phase, and zero ancillas. -/
theorem matrix_toffoliCliffordT : Circuit.matrix toffoliCliffordT = Gate.toffoli := by
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  have hstep : toffoliCliffordT.eval (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    simp only [toffoliCliffordT, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_place_hadamard_ket, map_smul, map_add, eval_cczCliffordT_ket, Function.update_idem,
      smul_add, smul_smul]
    update_simp
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | linear_combination (ket (Function.update x 2 false)).ofLp z * (2 * inv_sqrt_two_mul_self)
      | linear_combination (ket (Function.update x 2 true)).ofLp z * (2 * inv_sqrt_two_mul_self)
  have htoff : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 :=
    Gate.ofPerm_apply _ y x
  rw [hstep, ket_apply, htoff]

private noncomputable def notCliffordT : Circuit 1 :=
  [⟨1, Gate.hadamard, wire1 0⟩] ++ List.replicate 4 ⟨1, Gate.phaseT, wire1 0⟩ ++
  [⟨1, Gate.hadamard, wire1 0⟩]

private lemma matrix_notCliffordT : Circuit.matrix notCliffordT = Gate.not := by
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  have hfour : Complex.exp (Complex.I * (((4 : ℕ) : ℝ) * (π / 4) : ℝ)) = -1 := by
    rw [show Complex.I * (((((4 : ℕ) : ℝ) * (π / 4) : ℝ) : ℂ)) = (π : ℂ) * Complex.I by
      push_cast
      ring, Complex.exp_pi_mul_I]
  have hstep : notCliffordT.eval (ket x) = ket (fun _ => !x 0) := by
    simp only [notCliffordT, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_place_hadamard_ket, eval_replicate_phaseT_ket, map_smul, map_add, map_neg,
      Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte, hfour, smul_add,
      smul_smul, one_smul, neg_smul]
    ext z
    have hupd (b : Bool) : Function.update x 0 b = fun _ => b :=
      funext fun i => by rw [Fin.eq_zero i, Function.update_self]
    simp only [hupd, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    cases hx : x 0 <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    all_goals first
      | linear_combination (ket (fun _ => true)).ofLp z * (2 * inv_sqrt_two_mul_self)
      | linear_combination (ket (fun _ => false)).ofLp z * (2 * inv_sqrt_two_mul_self)
  rw [hstep, ket_apply]
  exact (show (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
    if y = (fun _ => !x 0) then 1 else 0 from Gate.ofPerm_apply _ y x).symm

private noncomputable def csCliffordT (inv : Bool) : Circuit 2 :=
  let p1 := if inv then 7 else 1
  let p2 := if inv then 1 else 7
  List.replicate p1 ⟨1, Gate.phaseT, wire1 0⟩ ++
  List.replicate p1 ⟨1, Gate.phaseT, wire1 1⟩ ++
  [⟨2, Gate.cnot, wire2 0 1 (by decide)⟩] ++
  List.replicate p2 ⟨1, Gate.phaseT, wire1 1⟩ ++
  [⟨2, Gate.cnot, wire2 0 1 (by decide)⟩]

private lemma isOver_csCliffordT (inv : Bool) :
    (csCliffordT inv).IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := by
  dsimp only [csCliffordT]
  repeat apply isOver_append
  all_goals first | exact isOver_replicate _ mem_phaseT | exact isOver_singleton mem_cnot

private lemma length_csCliffordT_le (inv : Bool) : (csCliffordT inv).length ≤ 17 := by
  cases inv <;> simp [csCliffordT]

private lemma matrix_csCliffordT (inv : Bool) :
    Circuit.matrix (csCliffordT inv) = bif inv then (Gate.ctrlPhase 2)⁻¹ else Gate.ctrlPhase 2 := by
  have hdecomp : Circuit.matrix (csCliffordT inv) =
      Circuit.matrix (ctrlPhaseDecomp (if inv then -(π / 2) else π / 2)) := by
    cases inv <;>
      simp only [csCliffordT, ctrlPhaseDecomp, ↓reduceIte, Bool.false_eq_true,
        Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
        matrix_replicate_single, pow_one, phaseT_pow_seven_eq_phase_neg,
        show -(π / 2) / 2 = -(π / 4) by ring, show (π / 2) / 2 = π / 4 by ring, neg_neg,
        phase_pi_div_four, PlacedGate.matrix, mul_assoc]
  rw [hdecomp, matrix_ctrlPhaseDecomp]
  apply Subtype.ext
  ext y x
  rw [Gate.controlled_apply, Gate.ctrlPhase_cond_apply]
  have hpi : Complex.exp (Complex.I * ((π : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hnpi : Complex.exp (-(Complex.I * ((π : ℂ) / 2))) = -Complex.I := by
    rw [Complex.exp_neg, hpi, inv_eq_iff_eq_inv]
    simp
  have hfin1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rcases eq_or_ne y x with rfl | hyx
  · cases inv <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp [Gate.phase_apply, Fin.forall_fin_two, hy0, hy1, hpi, hnpi]
  · rw [ite_eq_right hyx]
    by_cases h0 : y 0 = x 0
    · have h1 : y 1 ≠ x 1 := fun h1 => hyx (funext fun i => by fin_cases i <;> assumption)
      cases inv <;> cases hx0 : x 0 <;> simp [h0, h1, hx0, Gate.phase_apply, hfin1]
    · simp [h0]

private def wire3 {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin m :=
  ⟨![a, b, c], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl⟩

private noncomputable def compilePhaseGate (m : ℕ) : PhaseGateCode → Circuit m
  | ⟨false, ⟨true, t, []⟩⟩ =>
    if h : t < m then [⟨1, Gate.hadamard, wire1 ⟨t, h⟩⟩] else []
  | ⟨false, ⟨false, t, []⟩⟩ =>
    if h : t < m then Circuit.mapWires (wire1 ⟨t, h⟩) notCliffordT else []
  | ⟨false, ⟨false, t, [c]⟩⟩ =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      [⟨2, Gate.cnot, wire2 ⟨c, h.1⟩ ⟨t, h.2.1⟩ (by simp [Fin.ext_iff, h.2.2])⟩]
    else []
  | ⟨false, ⟨false, t, [c₁, c₂]⟩⟩ =>
    if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      Circuit.mapWires
        (wire3 ⟨c₁, h.1⟩ ⟨c₂, h.2.1⟩ ⟨t, h.2.2.1⟩
          (by simp [Fin.ext_iff, h.2.2.2.1])
          (by simp [Fin.ext_iff, h.2.2.2.2.1])
          (by simp [Fin.ext_iff, h.2.2.2.2.2]))
        toffoliCliffordT
    else []
  | ⟨true, ⟨inv, t, []⟩⟩ =>
    if h : t < m then List.replicate (if inv then 6 else 2) ⟨1, Gate.phaseT, wire1 ⟨t, h⟩⟩
    else []
  | ⟨true, ⟨inv, t, [c]⟩⟩ =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      Circuit.mapWires (wire2 ⟨c, h.1⟩ ⟨t, h.2.1⟩ (by simp [Fin.ext_iff, h.2.2]))
        (csCliffordT inv)
    else []
  | _ => []

private lemma isOver_compilePhaseGate (m : ℕ) (c : PhaseGateCode) :
    (compilePhaseGate m c).IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := by
  have hnot : notCliffordT.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} :=
    isOver_append
      (isOver_append (isOver_singleton mem_hadamard) (isOver_replicate 4 mem_phaseT))
      (isOver_singleton mem_hadamard)
  rcases c with ⟨_ | _, ⟨inv, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩⟩ <;>
    cases inv <;> simp only [compilePhaseGate]
  all_goals try split_ifs
  all_goals first
    | exact isOver_mapWires _ hnot
    | exact isOver_singleton mem_cnot
    | exact isOver_mapWires _ isOver_toffoliCliffordT
    | exact isOver_singleton mem_hadamard
    | exact isOver_replicate _ mem_phaseT
    | exact isOver_mapWires _ (isOver_csCliffordT _)
    | simp [Circuit.IsOver]

private lemma length_compilePhaseGate_le (m : ℕ) (c : PhaseGateCode) :
    (compilePhaseGate m c).length ≤ 33 := by
  rcases c with ⟨_ | _, ⟨inv, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩⟩ <;>
    cases inv <;> simp only [compilePhaseGate]
  all_goals try split_ifs
  all_goals first
    | (rw [Circuit.mapWires, List.length_map]
       exact (length_csCliffordT_le _).trans (by decide))
    | simp [notCliffordT]
    | simp [Circuit.mapWires, length_toffoliCliffordT]

private lemma place_congr {k m : ℕ} {e₁ e₂ : Fin k ↪ Fin m} (h : e₁ = e₂) (U : Gate k) :
    place e₁ U = place e₂ U :=
  h ▸ rfl

private lemma matrix_compilePhaseGate_false (m : ℕ) (g : GateCode) :
    Circuit.matrix (compilePhaseGate m ⟨false, g⟩) =
      Circuit.matrix (Circuit.ofPhaseCodes m [⟨false, g⟩]) := by
  rcases g with ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    simp only [compilePhaseGate, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?]
  all_goals split_ifs with h
  all_goals try rfl
  all_goals simp only [matrix_mapWires_eq_place, matrix_notCliffordT, matrix_toffoliCliffordT,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
  all_goals refine place_congr (Function.Embedding.ext fun i => ?_) _
  · rw [Fin.eq_zero i]
    rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rw [Fin.eq_zero i]
    rfl

private lemma matrix_compilePhaseGate_true (m : ℕ) (g : GateCode) :
    Circuit.matrix (compilePhaseGate m ⟨true, g⟩) =
      Circuit.matrix (Circuit.ofPhaseCodes m [⟨true, g⟩]) := by
  rcases g with ⟨inv, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    simp only [compilePhaseGate, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      PhaseGateCode.toPlacedGate?]
  · by_cases h : t < m
    · rw [dite_eq_left h, dite_eq_left h, matrix_replicate_single, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul, PlacedGate.ctrlPhase, PlacedGate.matrix]
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Bool.cond_true,
        phaseT_pow_two_eq_ctrlPhase, phaseT_pow_six_eq_ctrlPhase_inv] <;>
        exact place_congr (Function.Embedding.ext fun i => by
          rw [Fin.eq_zero i]
          rfl) _
    · simp [h]
  · by_cases h : c₁ < m ∧ t < m ∧ c₁ ≠ t
    · rw [dite_eq_left h, dite_eq_left h, matrix_mapWires_eq_place, matrix_csCliffordT,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.ctrlPhase, PlacedGate.matrix]
      exact place_congr (Function.Embedding.ext fun i => by fin_cases i <;> rfl) _
    · simp [h]

/-- Exact compilation of a list of `PhaseGateCode`s into `{H, T, CNOT}` on `m` qubits (dropping
ill-formed codes identically to `Circuit.ofPhaseCodes`). -/
noncomputable def compilePhaseCodes (m : ℕ) (gs : List PhaseGateCode) : Circuit m :=
  gs.flatMap (compilePhaseGate m)

/-- Every gate emitted by `compilePhaseCodes m gs` belongs to `{H, T, CNOT}`. -/
theorem isOver_compilePhaseCodes (m : ℕ) (gs : List PhaseGateCode) :
    (compilePhaseCodes m gs).IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} := by
  intro pg hpg
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hpg
  exact isOver_compilePhaseGate m c pg hc

/-- `compilePhaseCodes m gs` expands each `PhaseGateCode` to at most `33` `{H, T, CNOT}` gates. -/
theorem length_compilePhaseCodes_le (m : ℕ) (gs : List PhaseGateCode) :
    (compilePhaseCodes m gs).length ≤ 33 * gs.length := by
  induction gs with
  | nil => simp [compilePhaseCodes]
  | cons c gs ih =>
    rw [compilePhaseCodes, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := length_compilePhaseGate_le m c
    have h2 : (gs.flatMap (compilePhaseGate m)).length ≤ 33 * gs.length := ih
    omega

/-- **Exact `{H, T, CNOT}` compilation of `PhaseGateCode` circuits**: `compilePhaseCodes m gs`
implements the exact same unitary as `Circuit.ofPhaseCodes m gs` with zero error and zero global
phase (for all `m` and all `gs`, including empty or ill-formed codes). -/
theorem matrix_compilePhaseCodes (m : ℕ) (gs : List PhaseGateCode) :
    Circuit.matrix (compilePhaseCodes m gs) = Circuit.matrix (Circuit.ofPhaseCodes m gs) := by
  induction gs with
  | nil => simp [compilePhaseCodes, Circuit.ofPhaseCodes]
  | cons c gs ih =>
    rw [compilePhaseCodes, List.flatMap_cons, Circuit.matrix_append, ← compilePhaseCodes, ih]
    have hgate : Circuit.matrix (compilePhaseGate m c) =
        Circuit.matrix (Circuit.ofPhaseCodes m [c]) := by
      rcases c with ⟨_ | _, g⟩
      · exact matrix_compilePhaseGate_false m g
      · exact matrix_compilePhaseGate_true m g
    have hcons : Circuit.ofPhaseCodes m (c :: gs) =
        Circuit.ofPhaseCodes m [c] ++ Circuit.ofPhaseCodes m gs := by
      cases h : PhaseGateCode.toPlacedGate? m c <;> simp [Circuit.ofPhaseCodes, h]
    rw [hgate, hcons, Circuit.matrix_append]

/-! ### 2. Existential polylogarithmic `{H, T, CNOT}` compilation of `DyadicGateCode` circuits -/

private lemma singleWireEmb_eq_wire1 {m : ℕ} (q : Fin m) : singleWireEmb q = wire1 q :=
  Function.Embedding.ext fun i => by rw [singleWireEmb_apply, wire1_apply]

private lemma norm_matrix_append_sub_exp_le {m : ℕ} (C₁ C₂ D₁ D₂ : Circuit m) (φ₁ φ₂ : ℝ) :
    ‖((Circuit.matrix (C₁ ++ C₂) : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) •
          ((Circuit.matrix (D₁ ++ D₂) : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤
      ‖((Circuit.matrix C₁ : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        Complex.exp (Complex.I * (φ₁ : ℂ)) •
          ((Circuit.matrix D₁ : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ +
      ‖((Circuit.matrix C₂ : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        Complex.exp (Complex.I * (φ₂ : ℂ)) •
          ((Circuit.matrix D₂ : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ := by
  have hnorm : ‖Complex.exp (Complex.I * (φ₁ : ℂ))‖ ≤ 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hexp : Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (Complex.I * (φ₂ : ℂ)) =
      Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp]
  exact Circuit.norm_matrix_append_sub_smul_le C₁ C₂ D₁ D₂ hnorm
    (Complex.exp (Complex.I * (φ₂ : ℂ)))

private lemma clog_ceil_three_div_le {δ : ℝ} (hδ : 0 < δ) :
    Nat.clog 2 ⌈3 / δ⌉₊ + 1 ≤ 3 * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) := by
  have hceil : ⌈3 / δ⌉₊ ≤ 4 * ⌈1 / δ⌉₊ := by
    refine Nat.ceil_le.mpr ?_
    have hle : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil (1 / δ)
    push_cast
    have hpos : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith [show 3 / δ = 3 * (1 / δ) by ring]
  have hclog4 : Nat.clog 2 (4 * ⌈1 / δ⌉₊) ≤ Nat.clog 2 ⌈1 / δ⌉₊ + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hpow : ⌈1 / δ⌉₊ ≤ 2 ^ Nat.clog 2 ⌈1 / δ⌉₊ := Nat.le_pow_clog (by decide) _
    calc 4 * ⌈1 / δ⌉₊ ≤ 4 * 2 ^ Nat.clog 2 ⌈1 / δ⌉₊ := Nat.mul_le_mul_left 4 hpow
      _ = 2 ^ (Nat.clog 2 ⌈1 / δ⌉₊ + 2) := by ring
  have hmono : Nat.clog 2 ⌈3 / δ⌉₊ ≤ Nat.clog 2 (4 * ⌈1 / δ⌉₊) :=
    Nat.clog_mono_right 2 hceil
  omega

/-- **Existential polylogarithmic `{H, T, CNOT}` approximation of controlled phase gates** (an
intermediate step toward `#1213` and `#3350`, after `[DawsonNielsen2006]` and
`[NielsenChuang2010]`): a `noncomputable`, purely existential (`Prop`-valued) word-length bound
(no uniform classical compiler or runtime bound).

There exists a universal constant `C : ℕ` such that for every register width `m`, distinct wires
`c ≠ t : Fin m`, real angle `θ : ℝ`, and accuracy `ε > 0`, there exist an `m`-qubit `{H, T, CNOT}`
circuit of length at most `C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4` and a global phase `φ : ℝ`
approximating `place (wire2 c t hct) (Gate.controlled (Gate.phase θ))` within `ε` in `ℓ²` operator
norm. -/
theorem exists_cliffordT_approx_ctrlPhase :
    ∃ C : ℕ, ∀ {m : ℕ} {c t : Fin m} (hct : c ≠ t) (θ ε : ℝ), 0 < ε →
      ∃ (C_m : Circuit m) (φ : ℝ),
        C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_m.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            (place (wire2 c t hct) (Gate.controlled (Gate.phase θ)) :
              Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨C_sk, hsk⟩ := solovayKitaev_compile_singleQubit
  refine ⟨243 * C_sk + 2, fun {m} {c} {t} hct θ ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨C₁, φ₁, hO₁, hL₁, hE₁⟩ := hsk c (Gate.phase (θ / 2)) (ε / 3) hε3
  obtain ⟨C₂, φ₂, hO₂, hL₂, hE₂⟩ := hsk t (Gate.phase (θ / 2)) (ε / 3) hε3
  obtain ⟨C₃, φ₃, hO₃, hL₃, hE₃⟩ := hsk t (Gate.phase (-(θ / 2))) (ε / 3) hε3
  let cnotG : Circuit m := [⟨2, Gate.cnot, wire2 c t hct⟩]
  have hOcnot : cnotG.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} :=
    isOver_singleton mem_cnot
  refine ⟨C₁ ++ C₂ ++ cnotG ++ C₃ ++ cnotG, φ₁ + φ₂ + 0 + φ₃ + 0, ?_, ?_, ?_⟩
  · exact isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_lift_ht hO₁) (isOver_lift_ht hO₂)) hOcnot) (isOver_lift_ht hO₃)) hOcnot
  · have hclog : (Nat.clog 2 ⌈1 / (ε / 3)⌉₊ + 1) ^ 4 ≤ 81 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 := by
      rw [show 1 / (ε / 3) = 3 / ε by ring]
      calc (Nat.clog 2 ⌈3 / ε⌉₊ + 1) ^ 4
          ≤ (3 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1)) ^ 4 :=
            Nat.pow_le_pow_left (clog_ceil_three_div_le hε) 4
        _ = 81 * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 := by ring
    have hpow1 : 1 ≤ (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos _)
    simp only [cnotG, List.length_append, List.length_singleton]
    nlinarith [Nat.mul_le_mul_left C_sk hclog]
  · let D₁ : Circuit m := [⟨1, Gate.phase (θ / 2), wire1 c⟩]
    let D₂ : Circuit m := [⟨1, Gate.phase (θ / 2), wire1 t⟩]
    let D₃ : Circuit m := [⟨1, Gate.phase (-(θ / 2)), wire1 t⟩]
    have hDm : Circuit.matrix (D₁ ++ D₂ ++ cnotG ++ D₃ ++ cnotG) =
        place (wire2 c t hct) (Gate.controlled (Gate.phase θ)) := by
      have hmap : D₁ ++ D₂ ++ cnotG ++ D₃ ++ cnotG =
          Circuit.mapWires (wire2 c t hct) (ctrlPhaseDecomp θ) := by
        simp only [D₁, D₂, D₃, cnotG, ctrlPhaseDecomp, Circuit.mapWires, PlacedGate.mapWires,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.cons.injEq, PlacedGate.mk.injEq, heq_eq_eq, true_and, and_true]
        refine ⟨Function.Embedding.ext fun i => by simp [Fin.eq_zero i],
          Function.Embedding.ext fun i => by simp [Fin.eq_zero i],
          Function.Embedding.ext fun i => by fin_cases i <;> rfl,
          Function.Embedding.ext fun i => by simp [Fin.eq_zero i],
          Function.Embedding.ext fun i => by fin_cases i <;> rfl⟩
      rw [hmap, matrix_mapWires_eq_place, matrix_ctrlPhaseDecomp]
    have hD1 : Circuit.matrix D₁ = place (singleWireEmb c) (Gate.phase (θ / 2)) := by
      simp [D₁, PlacedGate.matrix, singleWireEmb_eq_wire1]
    have hD2 : Circuit.matrix D₂ = place (singleWireEmb t) (Gate.phase (θ / 2)) := by
      simp [D₂, PlacedGate.matrix, singleWireEmb_eq_wire1]
    have hD3 : Circuit.matrix D₃ = place (singleWireEmb t) (Gate.phase (-(θ / 2))) := by
      simp [D₃, PlacedGate.matrix, singleWireEmb_eq_wire1]
    have hEc : ‖((Circuit.matrix cnotG : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) •
          ((Circuit.matrix cnotG : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ 0 := by
      simp
    rw [← hDm]
    linarith [hD1 ▸ hE₁, hD2 ▸ hE₂, hD3 ▸ hE₃,
      norm_matrix_append_sub_exp_le C₁ C₂ D₁ D₂ φ₁ φ₂,
      norm_matrix_append_sub_exp_le (C₁ ++ C₂) cnotG (D₁ ++ D₂) cnotG (φ₁ + φ₂) 0,
      norm_matrix_append_sub_exp_le (C₁ ++ C₂ ++ cnotG) C₃ (D₁ ++ D₂ ++ cnotG) D₃ (φ₁ + φ₂ + 0) φ₃,
      norm_matrix_append_sub_exp_le (C₁ ++ C₂ ++ cnotG ++ C₃) cnotG
        (D₁ ++ D₂ ++ cnotG ++ D₃) cnotG (φ₁ + φ₂ + 0 + φ₃) 0]

private lemma exists_cliffordT_approx_singleDyadic :
    ∃ C : ℕ, ∀ (m : ℕ) (g : DyadicGateCode) (δ : ℝ), 0 < δ →
      ∃ (C_m : Circuit m) (φ : ℝ),
        C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_m.length ≤ C * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((Circuit.matrix (Circuit.ofDyadicCodes m [g]) : Gate m) :
              Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ δ := by
  obtain ⟨C_sk, hsk⟩ := solovayKitaev_compile_singleQubit
  obtain ⟨C_cp, hcp⟩ := exists_cliffordT_approx_ctrlPhase
  refine ⟨C_sk + C_cp + 33, fun m g δ hδ => ?_⟩
  have hpow1 : 1 ≤ (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos _)
  have hrot : ∀ (t : ℕ) (U : Gate 1) (g' : DyadicGateCode),
      DyadicGateCode.toPlacedGate? m g' =
        (if h : t < m then some ⟨1, U, wire1 ⟨t, h⟩⟩ else none) →
      ∃ (C_m : Circuit m) (φ : ℝ),
        C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_m.length ≤ (C_sk + C_cp + 33) * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((Circuit.matrix (Circuit.ofDyadicCodes m [g']) : Gate m) :
              Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ δ := fun t U g' hpg => by
    by_cases h : t < m
    · obtain ⟨C_m, φ, hO, hL, hE⟩ := hsk ⟨t, h⟩ U δ hδ
      have hmat : Circuit.matrix (Circuit.ofDyadicCodes m [g']) = place (singleWireEmb ⟨t, h⟩) U :=
        by simp [Circuit.ofDyadicCodes, hpg, h, PlacedGate.matrix, singleWireEmb_eq_wire1]
      exact ⟨C_m, φ, isOver_lift_ht hO, by nlinarith, hmat ▸ hE⟩
    · exact ⟨[], 0, by simp [Circuit.IsOver], Nat.zero_le _,
        by simp [Circuit.ofDyadicCodes, hpg, h, hδ.le]⟩
  cases g with
  | base c =>
    refine ⟨compilePhaseCodes m [c], 0, isOver_compilePhaseCodes m [c], ?_, ?_⟩
    · have hlen := length_compilePhaseCodes_le m [c]
      simp only [List.length_singleton, mul_one] at hlen
      nlinarith
    · have hmat : Circuit.ofDyadicCodes m [.base c] = Circuit.ofPhaseCodes m [c] := by
        simpa using Circuit.ofDyadicCodes_map_base (m := m) [c]
      rw [hmat, matrix_compilePhaseCodes]
      simp [hδ.le]
  | rotZ t num logDen => exact hrot t (rotZ (dyadicAngle num logDen)) _ rfl
  | rotY t num logDen => exact hrot t (rotY (dyadicAngle num logDen)) _ rfl
  | ctrlPhase c t num logDen =>
    by_cases h : c < m ∧ t < m ∧ c ≠ t
    · obtain ⟨C_m, φ, hO, hL, hE⟩ :=
        hcp (c := ⟨c, h.1⟩) (t := ⟨t, h.2.1⟩) (Fin.ne_of_val_ne h.2.2)
          (dyadicAngle num logDen) δ hδ
      refine ⟨C_m, φ, hO, by nlinarith, ?_⟩
      simpa [Circuit.ofDyadicCodes, DyadicGateCode.toPlacedGate?, h, PlacedGate.matrix] using hE
    · exact ⟨[], 0, by simp [Circuit.IsOver], Nat.zero_le _, by
        simp [Circuit.ofDyadicCodes, DyadicGateCode.toPlacedGate?, h, hδ.le]⟩

private lemma exists_cliffordT_approx_list {C : ℕ}
    (h1 : ∀ (m : ℕ) (g : DyadicGateCode) (δ : ℝ), 0 < δ →
      ∃ (C_m : Circuit m) (φ : ℝ),
        C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_m.length ≤ C * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((Circuit.matrix (Circuit.ofDyadicCodes m [g]) : Gate m) :
              Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ δ)
    (m : ℕ) (gs : List DyadicGateCode) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C_m : Circuit m) (φ : ℝ),
      C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      C_m.length ≤ C * gs.length * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 ∧
      ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        Complex.exp (Complex.I * (φ : ℂ)) •
          ((Circuit.matrix (Circuit.ofDyadicCodes m gs) : Gate m) :
            Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ gs.length * δ := by
  induction gs with
  | nil => exact ⟨[], 0, by simp [Circuit.IsOver], by simp, by simp [Circuit.ofDyadicCodes]⟩
  | cons g gs ih =>
    obtain ⟨Cg, φg, hOg, hLg, hEg⟩ := h1 m g δ hδ
    obtain ⟨Cgs, φgs, hOgs, hLgs, hEgs⟩ := ih
    refine ⟨Cg ++ Cgs, φg + φgs, isOver_append hOg hOgs, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      have hmul : C * (gs.length + 1) * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 =
          C * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 +
            C * gs.length * (Nat.clog 2 ⌈1 / δ⌉₊ + 1) ^ 4 := by ring
      omega
    · have hcomb := norm_matrix_append_sub_exp_le Cg Cgs
        (Circuit.ofDyadicCodes m [g]) (Circuit.ofDyadicCodes m gs) φg φgs
      rw [← Circuit.ofDyadicCodes_append [g] gs, List.singleton_append] at hcomb
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith

/-- **Existential polylogarithmic `{H, T, CNOT}` compilation of `DyadicGateCode` circuits** (an
intermediate step toward `#1213` and `#3350`, after `[DawsonNielsen2006]` and
`[NielsenChuang2010]`): a `noncomputable`, purely existential (`Prop`-valued) compilation bound
(no uniform classical compiler or runtime bound, and relaxed degree-`4` `Nat.clog` exponent).

There exists a universal constant `C : ℕ` such that for every register width `m`, every list
`gs : List DyadicGateCode` (including empty lists and ill-formed/out-of-range codes), and every
accuracy `ε > 0`, there exist a circuit `C_m : Circuit m` over `{H, T, CNOT}` and a global phase
`φ : ℝ` with gate count at most `C * gs.length * (Nat.clog 2 ⌈gs.length / ε⌉₊ + 1) ^ 4` whose
unitary approximates `Circuit.ofDyadicCodes m gs` up to `Complex.exp (Complex.I * φ)` within `ε`
in `ℓ²` operator norm (and hence approximates every measurement probability within `‖ψ‖ ^ 2 * ε` by
`Cslib.Quantum.Circuit.abs_measureProb_eval_sub_le_of_smul`). -/
theorem exists_cliffordT_approx_ofDyadicCodes :
    ∃ C : ℕ, ∀ (m : ℕ) (gs : List DyadicGateCode) (ε : ℝ), 0 < ε →
      ∃ (C_m : Circuit m) (φ : ℝ),
        C_m.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_m.length ≤ C * gs.length * (Nat.clog 2 ⌈(gs.length : ℝ) / ε⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_m : Gate m) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((Circuit.matrix (Circuit.ofDyadicCodes m gs) : Gate m) :
              Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨C, h1⟩ := exists_cliffordT_approx_singleDyadic
  refine ⟨C, fun m gs ε hε => ?_⟩
  cases gs with
  | nil =>
    exact ⟨[], 0, by simp [Circuit.IsOver], by simp, by simp [Circuit.ofDyadicCodes, hε.le]⟩
  | cons g gs =>
    have hLpos : (0 : ℝ) < ((g :: gs).length : ℝ) := by
      simp only [List.length_cons, Nat.cast_succ]
      positivity
    obtain ⟨C_m, φ, hO, hL, hE⟩ :=
      exists_cliffordT_approx_list h1 m (g :: gs) (div_pos hε hLpos)
    rw [show 1 / (ε / ((g :: gs).length : ℝ)) = ((g :: gs).length : ℝ) / ε by field_simp] at hL
    rw [mul_div_cancel₀ ε hLpos.ne'] at hE
    exact ⟨C_m, φ, hO, hL, hE⟩

/-! ### 3. Instantiation on 1-D and `n`-D Quantum Fourier Transform circuits -/

private lemma polylog_length_mono {C a b : ℕ} {ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    C * a * (Nat.clog 2 ⌈(a : ℝ) / ε⌉₊ + 1) ^ 4 ≤
      C * b * (Nat.clog 2 ⌈(b : ℝ) / ε⌉₊ + 1) ^ 4 := by
  have habR : (a : ℝ) / ε ≤ (b : ℝ) / ε :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hε.le
  have hclog : Nat.clog 2 ⌈(a : ℝ) / ε⌉₊ + 1 ≤ Nat.clog 2 ⌈(b : ℝ) / ε⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.ceil_mono habR)) 1
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C hab) (Nat.pow_le_pow_left hclog 4)

/-- **Existential polylogarithmic `{H, T, CNOT}` approximation of the 1-D QFT** (an intermediate
step toward `#1213` and `#3350`, instantiating `exists_cliffordT_approx_ofDyadicCodes` on
`Cslib.Quantum.qftCodes`): a `noncomputable`, `Prop`-valued existence bound (no classical compiler
runtime bound).

There exists a universal constant `C : ℕ` such that for every `k : ℕ` and accuracy `ε > 0`, there
exist a `k`-qubit `{H, T, CNOT}` circuit of length at most
`C * (k ^ 2 + 2 * k) * (Nat.clog 2 ⌈(k ^ 2 + 2 * k) / ε⌉₊ + 1) ^ 4` and a global phase `φ : ℝ`
approximating `Cslib.Quantum.qft (2 ^ k)` (reindexed by `Cslib.Quantum.bitsEquivZMod k`) within
`ε` in `ℓ²` operator norm. -/
theorem exists_cliffordT_approx_qft :
    ∃ C : ℕ, ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ (C_k : Circuit k) (φ : ℝ),
        C_k.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_k.length ≤
          C * (k ^ 2 + 2 * k) *
            (Nat.clog 2 ⌈((k ^ 2 + 2 * k : ℕ) : ℝ) / ε⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_k : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((qft (2 ^ k) : Matrix (ZMod (2 ^ k)) (ZMod (2 ^ k)) ℂ).submatrix
              (bitsEquivZMod k) (bitsEquivZMod k))‖ ≤ ε := by
  obtain ⟨C, hC⟩ := exists_cliffordT_approx_ofDyadicCodes
  refine ⟨C, fun k ε hε => ?_⟩
  obtain ⟨C_k, φ, hO, hL, hE⟩ := hC k (qftCodes k) ε hε
  have hmat : ((Circuit.matrix (Circuit.ofDyadicCodes k (qftCodes k)) : Gate k) :
      Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      (qft (2 ^ k) : Matrix (ZMod (2 ^ k)) (ZMod (2 ^ k)) ℂ).submatrix
        (bitsEquivZMod k) (bitsEquivZMod k) := by
    ext y x
    exact qftCodes_matrix_eq_qft k y x
  rw [hmat] at hE
  exact ⟨C_k, φ, hO, hL.trans (polylog_length_mono (length_qftCodes_le k) hε), hE⟩

/-- **Existential polylogarithmic `{H, T, CNOT}` approximation of the `n`-D tensor QFT** (an
intermediate step toward `#1213` and `#3350`, instantiating `exists_cliffordT_approx_ofDyadicCodes`
on `Cslib.Quantum.qftNDCodes`, whose exact Fourier entries are given by
`Cslib.Quantum.qftNDCodes_matrix_eq_exp`): a `noncomputable`, `Prop`-valued existence bound (no
classical compiler runtime bound).

There exists a universal constant `C : ℕ` such that for all `k n : ℕ` and accuracy `ε > 0`, there
exist an `(n * k)`-qubit `{H, T, CNOT}` circuit of length at most
`C * (n * (k ^ 2 + 2 * k)) * (Nat.clog 2 ⌈(n * (k ^ 2 + 2 * k)) / ε⌉₊ + 1) ^ 4` and a global phase
`φ : ℝ` approximating `Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)` within `ε` in `ℓ²` operator
norm. -/
theorem exists_cliffordT_approx_qftND :
    ∃ C : ℕ, ∀ (k n : ℕ) (ε : ℝ), 0 < ε →
      ∃ (C_nk : Circuit (n * k)) (φ : ℝ),
        C_nk.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
        C_nk.length ≤
          C * (n * (k ^ 2 + 2 * k)) *
            (Nat.clog 2 ⌈((n * (k ^ 2 + 2 * k) : ℕ) : ℝ) / ε⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_nk : Gate (n * k)) :
            Matrix (Fin (n * k) → Bool) (Fin (n * k) → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            ((Circuit.matrix (Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)) :
              Gate (n * k)) :
              Matrix (Fin (n * k) → Bool) (Fin (n * k) → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := exists_cliffordT_approx_ofDyadicCodes
  refine ⟨C, fun k n ε hε => ?_⟩
  obtain ⟨C_nk, φ, hO, hL, hE⟩ := hC (n * k) (qftNDCodes k n) ε hε
  have hlen : (qftNDCodes k n).length ≤ n * (k ^ 2 + 2 * k) := by
    rw [length_qftNDCodes]
    exact Nat.mul_le_mul_left n (length_qftCodes_le k)
  exact ⟨C_nk, φ, hO, hL.trans (polylog_length_mono hlen hε), hE⟩

/-! ### 4. Inline concrete non-vacuity witnesses -/

/-- Exact `PhaseGateCode` compilation witness exercising `H`, `NOT`, `CNOT`, `Toffoli`, `S`,
`S⁻¹`, `CS`, and `CS⁻¹` on `3` qubits. -/
private example :
    let gs : List PhaseGateCode :=
      [ ⟨false, ⟨true, 0, []⟩⟩,
        ⟨false, ⟨false, 1, []⟩⟩,
        ⟨false, ⟨false, 1, [0]⟩⟩,
        ⟨false, ⟨false, 2, [0, 1]⟩⟩,
        ⟨true, ⟨false, 0, []⟩⟩,
        ⟨true, ⟨true, 0, []⟩⟩,
        ⟨true, ⟨false, 1, [0]⟩⟩,
        ⟨true, ⟨true, 1, [0]⟩⟩ ]
    (compilePhaseCodes 3 gs).IsOver
        {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      (compilePhaseCodes 3 gs).length ≤ 33 * 8 ∧
      Circuit.matrix (compilePhaseCodes 3 gs) = Circuit.matrix (Circuit.ofPhaseCodes 3 gs) :=
  ⟨isOver_compilePhaseCodes 3 _, length_compilePhaseCodes_le 3 _, matrix_compilePhaseCodes 3 _⟩

/-- Exact `ctrlPhaseDecomp` witness at `θ = π / 2`: length `5` and exact `|1, 1⟩ ↦ i |1, 1⟩`
entry. -/
private example :
    (ctrlPhaseDecomp (π / 2)).length = 5 ∧
      ((Circuit.matrix (ctrlPhaseDecomp (π / 2)) : Gate 2) : Matrix _ _ ℂ)
        ![true, true] ![true, true] = Complex.I := by
  refine ⟨length_ctrlPhaseDecomp (π / 2), ?_⟩
  rw [matrix_ctrlPhaseDecomp, Gate.controlled_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Gate.phase_apply]
  rw [mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- Concrete `{H, T, CNOT}` dyadic compilation + measurement-probability witness on `2` qubits at
non-vacuous accuracy `ε = 1 / 10`, including an out-of-range ill-formed gate code. -/
private example :
    let gs : List DyadicGateCode :=
      [ .base ⟨false, ⟨true, 0, []⟩⟩,
        .ctrlPhase 0 1 1 3,
        .rotY 1 1 4,
        .rotZ 5 1 2 ]
    ∃ C_2 : Circuit 2,
      C_2.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      ∀ (x : Fin 2 → Bool) (S : Finset (Fin 2 → Bool)),
        |measureProb (Circuit.run C_2 x) S -
          measureProb (Circuit.run (Circuit.ofDyadicCodes 2 gs) x) S| ≤ (1 : ℝ) / 10 := by
  intro gs
  obtain ⟨_, hC⟩ := exists_cliffordT_approx_ofDyadicCodes
  obtain ⟨C_2, φ, hO, _, hE⟩ := hC 2 gs ((1 : ℝ) / 10) (by norm_num)
  refine ⟨C_2, hO, fun x S => ?_⟩
  have hmeas := Circuit.abs_measureProb_eval_sub_le_of_smul C_2 (Circuit.ofDyadicCodes 2 gs)
    (Complex.exp (Complex.I * (φ : ℂ))) (ket x) S
  rw [norm_ket, one_pow, one_mul] at hmeas
  exact hmeas.trans hE

/-- Concrete 1-D and 2-D QFT Clifford+T witnesses at non-vacuous accuracy `ε = 1 / 8`, plus the
degenerate `L = 0` (`gs = []`, `m = 0`) case. -/
private example :
    (∃ (C_2 : Circuit 2) (φ : ℝ),
      C_2.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      ‖((Circuit.matrix C_2 : Gate 2) : Matrix _ _ ℂ) -
        Complex.exp (Complex.I * (φ : ℂ)) •
          ((qft (2 ^ 2) : Matrix (ZMod (2 ^ 2)) (ZMod (2 ^ 2)) ℂ).submatrix
            (bitsEquivZMod 2) (bitsEquivZMod 2))‖ ≤ (1 : ℝ) / 8) ∧
    (∃ (C_4 : Circuit (2 * 2)) (φ : ℝ),
      C_4.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      ‖((Circuit.matrix C_4 : Gate (2 * 2)) :
          Matrix (Fin (2 * 2) → Bool) (Fin (2 * 2) → Bool) ℂ) -
        Complex.exp (Complex.I * (φ : ℂ)) •
          ((Circuit.matrix (Circuit.ofDyadicCodes (2 * 2) (qftNDCodes 2 2)) : Gate (2 * 2)) :
            Matrix (Fin (2 * 2) → Bool) (Fin (2 * 2) → Bool) ℂ)‖ ≤ (1 : ℝ) / 8) ∧
    (∃ (C_0 : Circuit 0) (φ : ℝ),
      C_0.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩, ⟨2, Gate.cnot⟩} ∧
      C_0.length = 0 ∧
      ‖((Circuit.matrix C_0 : Gate 0) : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) -
        Complex.exp (Complex.I * (φ : ℂ)) •
          ((Circuit.matrix (Circuit.ofDyadicCodes 0 []) : Gate 0) :
            Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)‖ ≤ (1 : ℝ) / 8) := by
  obtain ⟨_, hqft⟩ := exists_cliffordT_approx_qft
  obtain ⟨_, hqftND⟩ := exists_cliffordT_approx_qftND
  obtain ⟨_, hdyad⟩ := exists_cliffordT_approx_ofDyadicCodes
  obtain ⟨C_2, φ₂, hO₂, _, hE₂⟩ := hqft 2 ((1 : ℝ) / 8) (by norm_num)
  obtain ⟨C_4, φ₄, hO₄, _, hE₄⟩ := hqftND 2 2 ((1 : ℝ) / 8) (by norm_num)
  obtain ⟨C_0, φ₀, hO₀, hL₀, hE₀⟩ := hdyad 0 [] ((1 : ℝ) / 8) (by norm_num)
  exact ⟨⟨C_2, φ₂, hO₂, hE₂⟩, ⟨C_4, φ₄, hO₄, hE₄⟩,
    ⟨C_0, φ₀, hO₀, Nat.eq_zero_of_le_zero (by simpa using hL₀), hE₀⟩⟩

end Cslib.Quantum.Synthesis
