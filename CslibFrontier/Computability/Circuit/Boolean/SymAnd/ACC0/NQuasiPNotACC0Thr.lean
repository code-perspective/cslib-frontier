/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.ThresholdClass
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrWitnessVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.EasyWitnessLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Murray–Williams Thm. 1.3: `NQuasiP` lacks fixed-exponent quasi-polynomial `ACC⁰ ∘ THR` circuits

This module proves [MurrayWilliams2018], Theorem 1.3 (MIT CSAIL full version, Section 1.1, p. 3
and Section 5, p. 17): for every `κ`, some language in nondeterministic quasi-polynomial time
(`NQuasiP`, written `NQP` in the paper) has no constant-depth `ACC⁰[m]` circuits with a bottom layer
of arbitrary real-weight linear threshold gates (`RealAccThrCircuit`) of quasi-polynomial size
`2 ^ (c * (log₂ n + 1) ^ κ)` (taking `κ = k + 1` rules out size `n ^ (log₂ n) ^ k`). A single
language in `NQuasiP` fails for every modulus `m : ℕ`, top depth `d`, and constant `c`
simultaneously; taking `κ = 1` gives the polynomial-size separation `NQuasiP ⊄ ACC⁰ ∘ THR`
(`not_forall_NQuasiP_mem_ACC0Thr`, against canonical `Cslib.Circuits.Boolean.ACC0Thr`).

The proof composes three components:

1. **Faster-than-brute-force `ACC⁰[m] ∘ THR` satisfiability (`exists_accThrSAT_decider`, the
   decision (`SAT`) form after [Williams2014Thr], Theorem 1.2, *Theory of Computing* 14(17):1–25,
   2018, p. 3 and Section 2.1, pp. 10–11; Theorem 1.2 proves `#SAT` counting, while decision `SAT`
   suffices for [MurrayWilliams2018], Theorem 1.3)**: for every modulus `m : ℕ` (including `m = 0`,
   where `MOD_0 = OR`) and top-depth bound `d + 3`, decides satisfiability of single-output
   integer-weight `AccThrCircuit` instances of encoding length `≤ 2 ^ (n ^ ε)` in time
   `O(2 ^ (n - c₀ * n ^ δ))` on native multi-tape Turing machines.
2. **Non-composing witness verification and hard-formula transfer
   (`exists_hard_formula_deMorgan_of_accThrSAT`)**: if `circuitEvalLanguage` has quasi-polynomial
   `RealAccThrCircuit` circuits of top depth `≤ d`, then some language `H ∈ NTIME (2 ^ n)` has a
   quasilinear succinct 3-CNF reduction `R` whose formulas at arbitrarily large `x ∈ H` admit no
   satisfying De Morgan witness circuit of size `c * 2 ^ Nat.nthRoot r |x|`.
3. **De Morgan simulation and quasi-polynomial easy-witness lemma**: every `RealAccThrCircuit` of
   size `≤ 2 ^ (c * (log₂ n + 1) ^ κ)` is simulated by a fan-in-two De Morgan circuit of size
   `≤ 2 ^ ((3 * c + 2 * m + 20) * (log₂ n + 1) ^ (κ + 1))`
   (`RealAccThrCircuit.exists_deMorgan_simulation`, discretizing real weights to `(n + 1)!` via
   `RealAccThrCircuit.exists_intLTF_equiv`). Feeding this uniform exponent `κ + 1` into
   `Cslib.Complexity.EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE` produces
   subexponential De Morgan witness circuits for every `x ∈ H`, contradicting the hard-formula
   transfer.

## Source mapping ([MurrayWilliams2018], Theorem 1.3)

Verified against Murray and Williams's MIT CSAIL full version (Section 1.1, p. 3, and Section 5,
p. 17):

* **Complexity class and encoding (`NQuasiP encBits`)**: `Cslib.Complexity.NQuasiP encBits` is
  `⋃ k, NTIME encBits (fun n => 2 ^ (Nat.log 2 n + 1) ^ k)` on native multi-tape Turing machines
  over bit strings (`encBits`). The paper writes `NQP` (in this library `Cslib.Complexity.NQP` is
  the quantum class).
* **Quantifiers and unrestricted modulus**: for every fixed quasi-polynomial exponent `κ : ℕ`,
  `not_forall_NQuasiP_quasiPoly_ACC0Thr κ` proves
  `¬ ∀ L ∈ NQuasiP encBits, ∃ m d c, ∀ n, ∃ C, ...` — a single language `L ∈ NQuasiP encBits`
  (depending only on `κ`) lacks circuits for every modulus `m : ℕ`, top-depth bound `d`, and size
  constant `c` simultaneously (strictly stronger than fixing `m` and `d` before `L`). Modulus
  `m : ℕ` is unrestricted: `m ≥ 2` is the modular-gate case, while `m = 0` (`MOD_0 = OR`) and
  `m = 1` (`MOD_1 = false`) cover `AC⁰ ∘ THR`.
* **Circuit model, weights, depth, and size**: `RealAccThrCircuit n 1` has a bottom layer of
  `C.bottomCount` arbitrary real-weight linear threshold gates (`RealLTF n`, `≥` tie acceptance,
  equivalent on `{0, 1} ^ n` to strict `>` and `(n + 1)!`-bounded integer weights) feeding a top
  `Unbounded.extSignature` circuit (`NOT`, unbounded fan-in `AND`/`OR`, and `MOD_m` gates where
  `modGate m` accepts when `m` does not divide the input sum). `C.topDepth = C.top.depth` counts the
  depth of the top `ACC⁰[m]` circuit excluding the single bottom `THR` layer (equivalent across
  `∀ d` up to constant depth/size), and `C.size = C.bottomCount + C.top.size` counts total gates
  rather than wires (strictly stronger as a lower bound).
* **Quasi-polynomial size bound and slice quantifier**: `C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ)`
  (taking `κ = k + 1` rules out size `n ^ (log₂ n) ^ k`, and `κ = 1` yields the polynomial-size
  corollary against `Cslib.Circuits.Boolean.ACC0Thr`). Quantifying `∀ n` vs. sufficiently large `n`
  is equivalent because finite slices admit finite `RealAccThrCircuit`s, so failure holds infinitely
  often.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_quasiPoly_ACC0Thr`: [MurrayWilliams2018],
  Theorem 1.3 (MIT CSAIL full version, Section 1.1, p. 3 and Section 5, p. 17) — for every `κ`,
  some language in `NQuasiP encBits` has no constant-depth `ACC⁰[m] ∘ THR` circuits
  (`RealAccThrCircuit`, arbitrary real weights) of size `2 ^ (c * (log₂ n + 1) ^ κ)` for any `m`,
  `d`, `c`.
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr`: **`NQuasiP ⊄ ACC⁰ ∘ THR`**,
  the polynomial-size case (`κ = 1`) against `Cslib.Circuits.Boolean.ACC0Thr`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, MIT CSAIL full version, Theorem 1.3 (Section 1.1, p. 3;
  Section 5, p. 17)][MurrayWilliams2018]
* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theory of Computing 14(17):1–25, 2018, Theorem 1.2 (p. 3) and Section 2.1 (pp. 10–11)]
  [Williams2014Thr]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [S. Muroga, *Threshold Logic and Its Applications*, §9.3.2][Muroga1971]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### Quasi-polynomial De Morgan simulation envelope -/

/-- The size bound of `RealAccThrCircuit.exists_deMorgan_simulation` for a circuit of size at most
`2 ^ (c * (log₂ n + 1) ^ κ)` is at most `2 ^ ((3 * c + 2 * m + 20) * (log₂ n + 1) ^ (κ + 1))`. -/
private theorem thrSimulation_size_le {n m_out c κ m : ℕ} (C : RealAccThrCircuit n m_out)
    (hS : C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ)) :
    C.bottomCount * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) +
        C.top.size * (70 * (max m 1 * C.size + 1) ^ 2) ≤
      2 ^ ((3 * c + 2 * m + 20) * (Nat.log 2 n + 1) ^ (κ + 1)) := by
  set u := Nat.log 2 n + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  have hlog : Nat.log 2 (n + 2) + 1 ≤ 2 ^ (u + 1) := by
    have := log_add_two_le n
    have : u ≤ 2 ^ u := Nat.lt_two_pow_self.le
    rw [pow_succ]
    omega
  have hbot : C.bottomCount * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) ≤
      2 ^ (c * u ^ κ + 5 * u + 14) := by
    have h := Nat.mul_le_mul ((Nat.le_add_right _ _).trans hS)
      (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 3430 ≤ 2 ^ 12)
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n) 3))
        (Nat.pow_le_pow_left hlog 2))
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add] at h
    exact h.trans_eq (congrArg (2 ^ ·) (by omega))
  have htop : C.top.size * (70 * (max m 1 * C.size + 1) ^ 2) ≤
      2 ^ (3 * (c * u ^ κ) + 2 * m + 9) := by
    have hbase : max m 1 * C.size + 1 ≤ 2 ^ (m + c * u ^ κ + 1) := by
      have := (Nat.mul_le_mul (max_le Nat.lt_two_pow_self.le Nat.one_le_two_pow) hS).trans_eq
        (pow_add 2 m (c * u ^ κ)).symm
      have : 1 ≤ 2 ^ (m + c * u ^ κ) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h := Nat.mul_le_mul ((Nat.le_add_left _ _).trans hS)
      (Nat.mul_le_mul (by norm_num : 70 ≤ 2 ^ 7) (Nat.pow_le_pow_left hbase 2))
    rw [← pow_mul, ← pow_add, ← pow_add] at h
    exact h.trans_eq (congrArg (2 ^ ·) (by ring))
  set E := 3 * (c * u ^ κ) + 5 * u + 2 * m + 14
  have h1 := hbot.trans (Nat.pow_le_pow_right (by norm_num) (by omega : c * u ^ κ + 5 * u + 14 ≤ E))
  have h2 := htop.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : 3 * (c * u ^ κ) + 2 * m + 9 ≤ E))
  have hE : E + 1 ≤ (3 * c + 2 * m + 20) * u ^ (κ + 1) := by
    have hu1 : u ≤ u ^ (κ + 1) := Nat.le_self_pow (Nat.succ_ne_zero κ) u
    have hc : c * u ^ κ ≤ c * u ^ (κ + 1) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_right hu (Nat.le_succ κ))
    have hm' : m ≤ m * u ^ (κ + 1) := Nat.le_mul_of_pos_right m (Nat.one_le_pow _ _ hu)
    dsimp only [E]
    nlinarith [Nat.one_le_pow (κ + 1) u hu]
  have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hE
  rw [pow_succ 2 E] at hpow
  omega

/-! ### Main lower bounds ([MurrayWilliams2018], Theorem 1.3) -/

/-- **[MurrayWilliams2018], Theorem 1.3** (MIT CSAIL full version, Section 1.1, p. 3 and Section 5,
p. 17): for every exponent `κ : ℕ`, some language in nondeterministic quasi-polynomial time
(`NQuasiP encBits`, written `NQP` in the paper) has, for no modulus `m : ℕ`, top-depth bound
`d : ℕ`, and size constant `c : ℕ`, nonuniform `ACC⁰[m] ∘ THR` circuits (`RealAccThrCircuit n 1`,
with arbitrary real-weight linear threshold gates `RealLTF` at the bottom and unbounded fan-in
`NOT`/`AND`/`OR`/`MOD_m` gates above) of top depth `C.topDepth ≤ d` and total gate count
`C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ)`. Taking `κ = k + 1` rules out size `n ^ (log₂ n) ^ k`.

Modulus `m` is unrestricted: `m ≥ 2` is the modular-gate case of [MurrayWilliams2018], Theorem 1.3,
while `m = 0` (`MOD_0 = OR`) and `m = 1` (`MOD_1 = false`) give the same lower bound for
`AC⁰ ∘ THR`. -/
theorem not_forall_NQuasiP_quasiPoly_ACC0Thr (κ : ℕ) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ m d c : ℕ, ∀ n, ∃ C : RealAccThrCircuit n 1,
        (∀ x, C.eval m x = single (L.slice n) x) ∧
        C.topDepth ≤ d ∧ C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ) := by
  intro hall
  obtain ⟨m, d, c, hEval⟩ := hall circuitEvalLanguage
    (P_subset_NQuasiP circuitEvalLanguage_mem_P)
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan_of_accThrSAT
    (exists_accThrSAT_decider m (d + 3))
    (.of_le_two_pow_log_succ (c := c) (k := κ) fun _ => le_rfl) hEval
  obtain ⟨c', hc⟩ := EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE (κ := κ + 1)
    (fun L hL => by
      obtain ⟨m, _, c, h⟩ := hall L hL
      refine ⟨3 * c + 2 * m + 20, fun n => ?_⟩
      obtain ⟨C, hC, -, hsize⟩ := h n
      obtain ⟨D, hD, hDsize, -⟩ := C.exists_deMorgan_simulation m
      exact (complexity_le_of_computes D fun v => (congrFun hD v).trans (hC v)).trans
        (hDsize.trans (thrSimulation_size_le C hsize))) R hr
  obtain ⟨x, hxH, -, hno⟩ := hhard c' 0
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  exact Bool.noConfusion (hCsat.symm.trans (hno C hCs))

/-- **`NQuasiP ⊄ ACC⁰ ∘ THR`**: the polynomial-size case (`κ = 1`) of
`not_forall_NQuasiP_quasiPoly_ACC0Thr` ([MurrayWilliams2018], Theorem 1.3, MIT CSAIL full version,
Section 1.1, p. 3 and Section 5, p. 17), stated against `Cslib.Circuits.Boolean.ACC0Thr`. -/
theorem not_forall_NQuasiP_mem_ACC0Thr :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr := by
  intro hall
  refine not_forall_NQuasiP_quasiPoly_ACC0Thr 1 fun L hL => ?_
  obtain ⟨m, -, hLm⟩ := mem_ACC0Thr_iff.1 (hall L hL)
  obtain ⟨d, s, hs, h⟩ := hLm
  obtain ⟨c, hc⟩ := hs.exists_le_two_pow_log
  refine ⟨m, d, 2 * c, fun n => ?_⟩
  obtain ⟨C, hC, hd, hsize⟩ := h n
  refine ⟨C, fun x => funext fun o => by rw [Subsingleton.elim o 0, single_apply, hC x],
    hd, (hsize.trans (hc n)).trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  have hlog := Nat.mul_le_mul_left c (log_add_two_le n)
  rw [pow_one]
  nlinarith

/-! ### Non-vacuity and real-weight threshold witnesses -/

/-- Non-vacuity check: `ACC0Thr` contains `majority` (`majority_mem_ACC0Thr`), `NQuasiP encBits`
contains `circuitEvalLanguage`, and a concrete non-integer real-weight `RealAccThrCircuit` over
`MOD_2` exhibits both accepting and rejecting inputs with `topDepth = 1` and `size = 3`. -/
private example :
    Language.ofSlices majority ∈ ACC0Thr ∧
      (let g₀ : RealLTF 2 := ⟨![(-3 / 2 : ℝ), 5 / 2], 1⟩
       let g₁ : RealLTF 2 := ⟨![(5 / 2 : ℝ), -3 / 2], 1⟩
       let C : RealAccThrCircuit 2 1 := ⟨2, ![g₀, g₁], Circuit.oneGate (.gate 2) id⟩
       C.eval 2 ![true, false] 0 = true ∧ C.eval 2 ![true, true] 0 = false ∧
         C.topDepth = 1 ∧ C.size = 3) ∧
      (circuitEvalLanguage : Set (List Bool)) ∈ NQuasiP encBits := by
  refine ⟨majority_mem_ACC0Thr, ?_, P_subset_NQuasiP circuitEvalLanguage_mem_P⟩
  dsimp only
  let g₀ : RealLTF 2 := ⟨![(-3 / 2 : ℝ), 5 / 2], 1⟩
  let g₁ : RealLTF 2 := ⟨![(5 / 2 : ℝ), -3 / 2], 1⟩
  have hv1 : (fun j : Fin 2 => (![g₀, g₁] j).eval ![true, false]) = ![false, true] :=
    funext fun
      | ⟨0, _⟩ => by
          simp [g₀, RealLTF.eval, Fin.sum_univ_two]
          norm_num
      | ⟨1, _⟩ => by
          simp [g₁, RealLTF.eval, Fin.sum_univ_two]
          norm_num
  have hv2 : (fun j : Fin 2 => (![g₀, g₁] j).eval ![true, true]) = ![true, true] :=
    funext fun
      | ⟨0, _⟩ => by
          simp [g₀, RealLTF.eval, Fin.sum_univ_two]
          norm_num
      | ⟨1, _⟩ => by
          simp [g₁, RealLTF.eval, Fin.sum_univ_two]
          norm_num
  refine ⟨?_, ?_, Circuit.depth_oneGate _ _, by simp [RealAccThrCircuit.size]⟩
  · rw [RealAccThrCircuit.eval, Circuit.eval_oneGate, Unbounded.extInterpretation_gate]
    change modGate 2 2 (fun j => (![g₀, g₁] j).eval ![true, false]) = true
    rw [hv1]
    decide
  · rw [RealAccThrCircuit.eval, Circuit.eval_oneGate, Unbounded.extInterpretation_gate]
    change modGate 2 2 (fun j => (![g₀, g₁] j).eval ![true, true]) = false
    rw [hv2]
    decide

end Cslib.Circuits.Boolean.SymAnd
