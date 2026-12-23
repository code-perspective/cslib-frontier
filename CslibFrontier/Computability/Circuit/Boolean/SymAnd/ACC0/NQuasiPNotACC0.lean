/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.EasyWitnessLemma

/-!
# `NQuasiP` lacks fixed-exponent quasi-polynomial-size `ACC⁰` circuits

This module proves the fixed-exponent quasi-polynomial lower bound for `NQuasiP` against `AC[m]`
circuits without a bottom layer of linear threshold gates: for each fixed exponent `κ`, a single
language in `NQuasiP` fails for every depth, modulus, and size constant. The full theorem of
[MurrayWilliams2018], Theorem 1.3 (ruling out fixed-exponent quasi-polynomial-size constant-depth
`AC[m]` circuits over a bottom layer of arbitrary real-weight linear threshold gates,
`ACC⁰ ∘ THR`) is proved in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`.

As for `NEXP ⊄ ACC⁰` ([Williams2014], Theorem 1.1;
`Cslib.Circuits.Boolean.SymAnd.not_forall_NTIME_two_pow_mem_ACC0`), the lower bound follows from an
easy-witness lemma for the formulas of quasilinear succinct reductions of problems in
`NTIME (2 ^ n)`. If `NQuasiP` had such circuits, then circuit evaluation, a problem in `P`, would
have them at some depth `d` and modulus `m`, and every problem in `NQuasiP` would have De Morgan
circuits of quasi-polynomial size, with one exponent for all problems
(`Cslib.Circuits.Boolean.Unbounded.exists_deMorgan_simulation_modGate`). The latter gives
*subexponential* witness circuits for the formulas, of size `c * 2 ^ Nat.nthRoot r n` for every
`r > 0` (`Cslib.Complexity.EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE`, after
[MurrayWilliams2018], Lemmas 1.3 and 4.1); the former makes such witnesses impossible
(`Cslib.Circuits.Boolean.SymAnd.exists_hard_formula_deMorgan`).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_quasiPoly_ACC0`: for every `κ`, some language
  in `NQuasiP` has no constant-depth circuits with `MOD_m` gates of size `2 ^ (c (log₂ n + 1) ^ κ)`
  (the paper writes `NQP` for `NQuasiP`).
* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0`: `NQuasiP ⊄ ACC⁰`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 1.1]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-- The size of the De Morgan simulation of a `MOD_m` circuit of size at most
`2 ^ (c (log₂ n + 1) ^ κ)` is at most `2 ^ ((3 c + 2 m + 13) (log₂ n + 1) ^ (κ + 1))`. -/
private theorem simulation_size_le {n S c κ m : ℕ} (hS : S ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ)) :
    S * (70 * (max m 1 * (n + S) + 1) ^ 2) ≤
      2 ^ ((3 * c + 2 * m + 13) * (Nat.log 2 n + 1) ^ (κ + 1)) := by
  have hu : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _
  have hn : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h1 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ (κ + 1) := Nat.le_self_pow (by omega) _
  have h2 : (Nat.log 2 n + 1) ^ κ ≤ (Nat.log 2 n + 1) ^ (κ + 1) :=
    Nat.pow_le_pow_right hu (Nat.le_succ _)
  have h3 : 1 ≤ (Nat.log 2 n + 1) ^ (κ + 1) := Nat.one_le_pow _ _ hu
  generalize Nat.log 2 n + 1 = u at hS hn h1 h2 h3 ⊢
  have hm : max m 1 ≤ 2 ^ m := max_le Nat.lt_two_pow_self.le Nat.one_le_two_pow
  have hsum : n + S ≤ 2 ^ (u + c * u ^ κ + 1) := by
    have ha : n ≤ 2 ^ (u + c * u ^ κ) :=
      hn.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have hb : S ≤ 2 ^ (u + c * u ^ κ) :=
      hS.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
    rw [pow_succ]
    omega
  have hbase : max m 1 * (n + S) + 1 ≤ 2 ^ (m + u + c * u ^ κ + 2) := by
    have h := Nat.mul_le_mul hm hsum
    rw [← pow_add] at h
    rw [show m + u + c * u ^ κ + 2 = m + (u + c * u ^ κ + 1) + 1 by omega, pow_succ]
    have := Nat.one_le_two_pow (n := m + (u + c * u ^ κ + 1))
    omega
  calc S * (70 * (max m 1 * (n + S) + 1) ^ 2)
      ≤ 2 ^ (c * u ^ κ) * (2 ^ 7 * (2 ^ (m + u + c * u ^ κ + 2)) ^ 2) :=
        Nat.mul_le_mul hS (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hbase 2))
    _ = 2 ^ (c * u ^ κ + (7 + (m + u + c * u ^ κ + 2) * 2)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((3 * c + 2 * m + 13) * u ^ (κ + 1)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hc := Nat.mul_le_mul_left c h2
        have hm' := Nat.mul_le_mul_left m h3
        rw [Nat.mul_one] at hm'
        have e : (3 * c + 2 * m + 13) * u ^ (κ + 1) =
            3 * (c * u ^ (κ + 1)) + 2 * (m * u ^ (κ + 1)) + 13 * u ^ (κ + 1) := by ring
        omega

/-- **Quasi-polynomial lower bound for `NQuasiP` against `AC⁰[m]`**: for every `κ`, some language
in nondeterministic quasi-polynomial time has, for no modulus `m ≥ 2`, depth `d` and constant `c`,
circuits of depth `d` and size `2 ^ (c (log₂ n + 1) ^ κ)` over negation, unbounded fan-in
conjunction and disjunction, and `MOD_m` gates. Taking `κ = k + 1` excludes size
`n ^ (log₂ n) ^ k`. For the full theorem of [MurrayWilliams2018], Theorem 1.3, which also allows a
bottom layer of arbitrary real-weight linear threshold gates, see
`not_forall_NQuasiP_quasiPoly_ACC0Thr` in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`. -/
theorem not_forall_NQuasiP_quasiPoly_ACC0 (κ : ℕ) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ m d c : ℕ, 2 ≤ m ∧ ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ κ) := by
  intro hall
  -- circuits for circuit evaluation give formulas without small witnesses
  obtain ⟨m, d, c, hm, hEval⟩ := hall circuitEvalLanguage
    (P_subset_NQuasiP circuitEvalLanguage_mem_P)
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan (by omega)
    (s := fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ κ))
    (.of_le_two_pow_log_succ (c := c) (k := κ) fun _ => le_rfl) hEval
  -- De Morgan circuits for all of `NQuasiP` give small witnesses
  obtain ⟨c', hc⟩ := EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_SIZE (κ := κ + 1)
    (fun L hL => by
      obtain ⟨m, d, c, -, h⟩ := hall L hL
      refine ⟨3 * c + 2 * m + 13, fun n => ?_⟩
      obtain ⟨C, hC, -, hsize⟩ := h n
      obtain ⟨D, hD, hDsize, -⟩ := Unbounded.exists_deMorgan_simulation_modGate m C
      have hDC : D.Computes interpretation (single (L.slice n)) := fun v =>
        (congrFun hD v).trans (hC v)
      exact (complexity_le_of_computes D hDC).trans (hDsize.trans (simulation_size_le hsize))) R hr
  obtain ⟨x, hxH, -, hno⟩ := hhard c' 0
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  have hfalse := hno C hCs
  rw [hCsat] at hfalse
  exact Bool.noConfusion hfalse

/-- **`NQuasiP ⊄ ACC⁰`**, the case of polynomial size of
`not_forall_NQuasiP_quasiPoly_ACC0`. For the strengthening to `ACC⁰ ∘ THR`, see
`not_forall_NQuasiP_mem_ACC0Thr` in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`. -/
theorem not_forall_NQuasiP_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0 := by
  intro hall
  refine not_forall_NQuasiP_quasiPoly_ACC0 1 fun L hL => ?_
  obtain ⟨m, hm, hLm⟩ := mem_ACC0_iff.1 (hall L hL)
  obtain ⟨d, s, hs, h⟩ := ConstDepth.mem_iff.1 hLm
  obtain ⟨c, hc⟩ := hs.exists_le_two_pow_log
  refine ⟨m, d, 2 * c, hm, fun n => ?_⟩
  obtain ⟨C, hC, hd, hsize⟩ := h n
  have hlog := log_add_two_le n
  have hexp : c * Nat.log 2 (n + 2) + c ≤ 2 * c * (Nat.log 2 n + 1) ^ 1 := by
    rw [pow_one]
    nlinarith [Nat.mul_le_mul_left c hlog]
  exact ⟨C, hC, hd, hsize.trans ((hc n).trans (Nat.pow_le_pow_right (by norm_num) hexp))⟩

end Cslib.Circuits.Boolean.SymAnd
