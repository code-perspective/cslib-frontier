/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.Slice
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Predicates
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Combinatorial
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Estimator
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.EvaluationTime
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-preserving BFNW reconstruction and `TC⁰` / De Morgan transfer drivers (internal)

Defines the private De Morgan-extending gate-basis interface `BFNWBasis` (deriving constants,
negation, conditional negation, input substitution, and 2-input XOR generically via a
meaning-preserving homomorphism `hom : Boolean.signature.Hom σ`), proves the four-stage
depth-preserving BFNW reconstruction (`exists_bfnw_circuit_of_breaks_bfnw`), instantiates it for
`dmBasis` (De Morgan) and `tc0Basis` (`TC⁰`), and exports the contradiction drivers
`exists_tc0_det_capp_at_of_not_recon` and `exists_dm_det_capp_at_of_not_recon`.
-/

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity.DepthPreservingBFNW.Internal

open Filter Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Code Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

/-! ### Basis-parametric gate interface extending De Morgan -/

/-- Gate-basis interface extending the De Morgan basis (`hom : Boolean.signature.Hom σ`) with
basis-specific `ofDependsOn`, `strictMaj`, and `parityCirc` primitives and monotone depth/size
envelopes. Constants, negation, conditional negation, substitution, and 2-input XOR are derived
uniformly from `hom`. -/
structure BFNWBasis (σ : Signature) (I : Interpretation σ Bool) where
  hom : Boolean.signature.Hom σ
  hom_preserves : hom.Preserves Boolean.interpretation I
  ofDependsOn : ∀ {n : ℕ}, BooleanFunction n → Finset (Fin n) → Circuit σ n 1
  depOfDependsOn : ℕ → ℕ
  szOfDependsOn : ℕ → ℕ
  depOfDependsOn_mono : Monotone depOfDependsOn
  depOfDependsOn_ge_one : ∀ a, 1 ≤ depOfDependsOn a
  szOfDependsOn_mono : Monotone szOfDependsOn
  szOfDependsOn_ge_one : ∀ a, 1 ≤ szOfDependsOn a
  eval_ofDependsOn : ∀ {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)},
    DependsOn f (s : Set (Fin n)) → ∀ x, (ofDependsOn f s).eval I x 0 = f x
  depth_ofDependsOn_le : ∀ {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)),
    (ofDependsOn f s).depth ≤ depOfDependsOn #s
  size_ofDependsOn_le : ∀ {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)),
    (ofDependsOn f s).size ≤ szOfDependsOn #s
  strictMaj : ∀ j : ℕ, Circuit σ j 1
  depStrictMaj : ℕ → ℕ
  szStrictMaj : ℕ → ℕ
  depStrictMaj_mono : Monotone depStrictMaj
  szStrictMaj_mono : Monotone szStrictMaj
  eval_strictMaj : ∀ (j : ℕ) (v : BitString j), (strictMaj j).eval I v 0 = strictMajority j v
  depth_strictMaj_le : ∀ j, (strictMaj j).depth ≤ depStrictMaj j
  size_strictMaj_le : ∀ j, (strictMaj j).size ≤ szStrictMaj j
  parityCirc : ∀ N : ℕ, Circuit σ N 1
  depParity : ℕ → ℕ
  szParity : ℕ → ℕ
  depParity_mono : Monotone depParity
  szParity_mono : Monotone szParity
  eval_parityCirc : ∀ (N : ℕ) (v : BitString N), (parityCirc N).eval I v 0 = parity N v
  depth_parityCirc_le : ∀ N, (parityCirc N).depth ≤ depParity N
  size_parityCirc_le : ∀ N, (parityCirc N).size ≤ szParity N

namespace BFNWBasis

variable {σ : Signature} {I : Interpretation σ Bool} (B : BFNWBasis σ I)

def constCircuit {n : ℕ} (b : Bool) : Circuit σ n 1 :=
  (Formula.const b).toCircuit.mapOp B.hom

theorem eval_constCircuit {n : ℕ} (b : Bool) (x : BitString n) :
    (B.constCircuit b).eval I x 0 = b := by
  have := B.hom_preserves
  exact congrFun (Circuit.eval_mapOp (I := Boolean.interpretation) (J := I) (φ := B.hom) _ x) 0

theorem depth_constCircuit_le {n : ℕ} (b : Bool) : (B.constCircuit (n := n) b).depth ≤ 1 := by
  circuit_bound [constCircuit]

theorem size_constCircuit_le {n : ℕ} (b : Bool) : (B.constCircuit (n := n) b).size ≤ 1 := by
  simp [constCircuit]

def condNot {n : ℕ} (b : Bool) (C : Circuit σ n 1) : Circuit σ n 1 :=
  if b then ((Circuit.oneGate (σ := Boolean.signature) .not id).mapOp B.hom).comp C else C

theorem eval_condNot {n : ℕ} (b : Bool) (C : Circuit σ n 1) (x : BitString n) :
    (B.condNot b C).eval I x 0 = (C.eval I x 0 ^^ b) := by
  have := B.hom_preserves
  cases b
  · simp [condNot]
  · simp only [condNot, ↓reduceIte, Circuit.eval_comp, Bool.xor_true]
    exact congrFun (Circuit.eval_mapOp (I := Boolean.interpretation) (J := I) (φ := B.hom)
      (Circuit.oneGate (σ := Boolean.signature) .not id) (C.eval I x)) 0

theorem depth_condNot_le {n : ℕ} (b : Bool) (C : Circuit σ n 1) :
    (B.condNot b C).depth ≤ C.depth + 1 := by
  cases b <;> circuit_bound [condNot]

theorem size_condNot_le {n : ℕ} (b : Bool) (C : Circuit σ n 1) :
    (B.condNot b C).size ≤ C.size + 1 := by
  cases b <;> simp [condNot]

def subCircuit {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) : Circuit σ n m :=
  (substituteCircuit ρ).mapOp B.hom

theorem eval_subCircuit {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) (x : BitString n) :
    (B.subCircuit ρ).eval I x = substitute ρ x := by
  have := B.hom_preserves
  simpa only [subCircuit, eval_substituteCircuit] using
    Circuit.eval_mapOp (I := Boolean.interpretation) (J := I) (φ := B.hom) (substituteCircuit ρ) x

theorem depth_subCircuit_le {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) :
    (B.subCircuit ρ).depth ≤ 1 := by
  simpa only [subCircuit, Circuit.depth_mapOp] using depth_substituteCircuit_le ρ

theorem size_subCircuit_le {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) :
    (B.subCircuit ρ).size ≤ 2 := by
  simp only [subCircuit, Circuit.size_mapOp, size_substituteCircuit, le_refl]

def xor2 : Circuit σ (1 + 1) 1 :=
  (Formula.xor (.input 0) (.input 1)).toCircuit.mapOp B.hom

theorem eval_xor2 (u v : BitString 1) :
    B.xor2.eval I (Fin.append u v) 0 = (u 0 ^^ v 0) := by
  have := B.hom_preserves
  rw [xor2, congrFun (Circuit.eval_mapOp (I := Boolean.interpretation) (J := I) (φ := B.hom) _ _) 0,
    Formula.eval_toCircuit, Formula.eval_xor, Formula.eval_input, Formula.eval_input]
  exact congrArg₂ (· ^^ ·) (Fin.append_left u v 0) (Fin.append_right u v 0)

theorem depth_xor2_le : B.xor2.depth ≤ 3 := by circuit_bound [xor2]

theorem size_xor2_le : B.xor2.size ≤ 5 := by simp [xor2]

def reconSize (K m S : ℕ) : ℕ :=
  let T_hc := bfnwTHc K m
  let S₃ := S + m * B.szOfDependsOn (bfnwA m) + 1
  let S₂ := T_hc * (S₃ + 3) + B.szStrictMaj T_hc
  (4 * K + 3) *
    ((bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * S₂ + 9) + bfnwU K * bfnwW K) +
      B.szParity ((bfnwD K + 1) * bfnwW K)) + B.szStrictMaj (4 * K + 3)

def reconDepthAdd (K m : ℕ) : ℕ :=
  (B.depOfDependsOn (bfnwA m) + 1) + (B.depStrictMaj (bfnwTHc K m) + 2) + 5 +
    B.depParity ((bfnwD K + 1) * bfnwW K) + B.depStrictMaj (4 * K + 3)

theorem reconSize_mono {K m S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    B.reconSize K m S₁ ≤ B.reconSize K m S₂ := by
  dsimp only [reconSize]
  gcongr

theorem polynomiallyBounded_reconSize (E d : ℕ)
    (hDep : ∀ a, B.szOfDependsOn a ≤ 100 * (2 ^ a + 2) ^ 4)
    (hMaj : PolynomiallyBounded B.szStrictMaj)
    (hPar : PolynomiallyBounded B.szParity) :
    PolynomiallyBounded fun K => B.reconSize K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d) := by
  have h2A : PolynomiallyBounded fun K => 2 ^ bfnwA ((K + 2) ^ E) :=
    (show PolynomiallyBounded (fun K => 2 * (K + 2) ^ E) by fun_prop).mono_of_le fun K => by
      dsimp only [bfnwA]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  have hDepK : PolynomiallyBounded fun K => B.szOfDependsOn (bfnwA ((K + 2) ^ E)) :=
    (show PolynomiallyBounded (fun K => 100 * (2 ^ bfnwA ((K + 2) ^ E) + 2) ^ 4)
      by fun_prop).mono_of_le fun K => hDep _
  have hU : PolynomiallyBounded bfnwU :=
    (show PolynomiallyBounded (fun K => K + 1) by fun_prop).mono_of_le bfnwU_le
  have hD : PolynomiallyBounded bfnwD :=
    (show PolynomiallyBounded (fun K => 2 * (K + 2) ^ 2) by fun_prop).mono_of_le bfnwD_le
  have hW : PolynomiallyBounded bfnwW :=
    (show PolynomiallyBounded (fun K => 4 * (K + 2)) by fun_prop).mono_of_le bfnwW_le
  dsimp only [reconSize, bfnwTHc, bfnwNDelta]
  fun_prop

theorem exists_circuit_lt {K K₀ : ℕ} (hK : K ≤ K₀) (f : BooleanFunction K) :
    ∃ C : Circuit σ K 1,
      C.Computes I (single f) ∧ C.depth ≤ B.depOfDependsOn K ∧ C.size ≤ B.szOfDependsOn K₀ := by
  refine ⟨B.ofDependsOn f univ, fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, single_apply]
    exact B.eval_ofDependsOn (fun _ _ h => congrArg _ (funext fun i => h i (mem_univ i))) x
  · simpa only [card_univ, Fintype.card_fin] using B.depth_ofDependsOn_le f univ
  · exact (B.size_ofDependsOn_le f univ).trans
      (by simpa only [card_univ, Fintype.card_fin] using B.szOfDependsOn_mono hK)

end BFNWBasis

/-! ### Four-stage basis-parametric BFNW reconstruction -/

theorem exists_bfnw_stage1_nw_predictor {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m : ℕ} (hm : 1 ≤ m)
    (f : BooleanFunction K) (C : Circuit σ m 1)
    (hbreak : (1 : ℝ) / 12 <
      |(#{z : BitString (bfnwSeed K m) |
          C.eval I
            (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
              (bfnw_greedy_length_ge K m)) (bfnwHardFn K m f) z) 0 = true} : ℝ) /
          2 ^ bfnwSeed K m -
        (C.satCount I : ℝ) / 2 ^ m|) :
    ∃ C₃ : Circuit σ (bfnwNg K m) 1,
      C₃.depth ≤ C.depth + (B.depOfDependsOn (bfnwA m) + 1) ∧
      C₃.size ≤ C.size + m * B.szOfDependsOn (bfnwA m) + 1 ∧
      1 / 2 + (1 / 12 : ℝ) / m ≤
        (#{x | C₃.eval I x 0 = bfnwHardFn K m f x} : ℝ) / 2 ^ bfnwNg K m := by
  classical
  set Des := Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m (bfnw_greedy_length_ge K m)
  let test : BooleanFunction m := fun r => C.eval I r 0
  obtain ⟨negC, hnegC⟩ := exists_sign_nw_break Des (bfnwHardFn K m f) test hbreak
  obtain ⟨i, s, bit, rbit, u, hs, hbit, hagree⟩ :=
    exists_dependsOn_half_add_div_le_card_nextBitGuess_eq Des (bfnwHardFn K m f)
      (fun r => if negC then !test r else test r) hm hnegC
  let argCirc : Fin m → Circuit σ (bfnwNg K m) 1 := fun j =>
    if hj : (j : ℕ) < i then B.ofDependsOn (bit ⟨j, hj⟩) (s ⟨j, hj⟩)
    else B.constCircuit (if j = i then rbit else u j)
  let rawC₃ : Circuit σ (bfnwNg K m) 1 := C.comp (Circuit.pi argCirc)
  let C₃ : Circuit σ (bfnwNg K m) 1 := B.condNot (negC ^^ !rbit) rawC₃
  have hC₃_eval (x : BitString (bfnwNg K m)) :
      C₃.eval I x 0 =
        nextBitGuess (fun r => if negC then !test r else test r) i rbit u (fun j => bit j x) := by
    have hraw : rawC₃.eval I x 0 =
        C.eval I (fun j => if hj : (j : ℕ) < i then bit ⟨j, hj⟩ x else
          if j = i then rbit else u j) 0 := by
      simp only [rawC₃, Circuit.eval_comp, Circuit.eval_pi]
      refine congrArg (fun v => C.eval I v 0) (funext fun j => ?_)
      dsimp only [argCirc]
      by_cases hj : (j : ℕ) < i
      · simp only [hj, ↓reduceDIte]
        exact B.eval_ofDependsOn (hbit ⟨j, hj⟩) x
      · simp only [hj, ↓reduceDIte]
        exact B.eval_constCircuit _ x
    rw [B.eval_condNot, hraw, nextBitGuess]
    dsimp only [test]
    cases negC <;> cases rbit <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases C.eval I _ 0 <;> rfl
  have harg_dep (j : Fin m) : (argCirc j).depth ≤ B.depOfDependsOn (bfnwA m) := by
    dsimp only [argCirc]
    by_cases hj : (j : ℕ) < i
    · simp only [hj, ↓reduceDIte]
      exact (B.depth_ofDependsOn_le _ _).trans (B.depOfDependsOn_mono (hs ⟨j, hj⟩))
    · simp only [hj, ↓reduceDIte]
      exact (B.depth_constCircuit_le _).trans (B.depOfDependsOn_ge_one _)
  have harg_sz (j : Fin m) : (argCirc j).size ≤ B.szOfDependsOn (bfnwA m) := by
    dsimp only [argCirc]
    by_cases hj : (j : ℕ) < i
    · simp only [hj, ↓reduceDIte]
      exact (B.size_ofDependsOn_le _ _).trans (B.szOfDependsOn_mono (hs ⟨j, hj⟩))
    · simp only [hj, ↓reduceDIte]
      exact (B.size_constCircuit_le _).trans (B.szOfDependsOn_ge_one _)
  have hraw_dep : rawC₃.depth ≤ C.depth + B.depOfDependsOn (bfnwA m) := by circuit_bound [rawC₃]
  have hraw_sz : rawC₃.size ≤ C.size + m * B.szOfDependsOn (bfnwA m) := by circuit_bound [rawC₃]
  exact ⟨C₃, (B.depth_condNot_le _ _).trans (by omega), (B.size_condNot_le _ _).trans (by omega),
    by simpa only [hC₃_eval] using hagree⟩

theorem exists_bfnw_stage2_xor_hardcore {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m : ℕ} (hm : 1 ≤ m)
    (f : BooleanFunction K) (C₃ : Circuit σ (bfnwNg K m) 1)
    (hC₃_ag : 1 / 2 + (1 / 12 : ℝ) / m ≤
      (#{x | C₃.eval I x 0 = bfnwHardFn K m f x} : ℝ) / 2 ^ bfnwNg K m) :
    ∃ C₂ : Circuit σ (bfnwN0 K) 1,
      C₂.depth ≤ C₃.depth + (B.depStrictMaj (bfnwTHc K m) + 2) ∧
      C₂.size ≤ bfnwTHc K m * (C₃.size + 3) + B.szStrictMaj (bfnwTHc K m) ∧
      (#{y : BitString (bfnwN0 K) | C₂.eval I y 0 ≠ bfnwG0 K f y} : ℝ) ≤
        (1 / (bfnwNDelta K : ℝ)) * 2 ^ bfnwN0 K := by
  classical
  have hNδ1 : 1 ≤ bfnwNDelta K := bfnwNDelta_pos K
  set δ : ℝ := 1 / (bfnwNDelta K : ℝ)
  set ε : ℝ := 1 / (24 * (m : ℝ))
  have hT_cond : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * bfnwTHc K m := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (bfnwNDelta K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only [ε, δ, bfnwTHc]
    push_cast
    field_simp
    nlinarith
  have hC₃_strict : (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ bfnwT K m) * 2 ^ (bfnwT K m * bfnwN0 K) <
      (#{x : BitString (bfnwT K m * bfnwN0 K) |
        C₃.eval I x 0 = xorPower (bfnwG0 K f) (bfnwT K m) x} : ℝ) :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ bfnwNg K m)).1 <|
      (bfnw_xor_gap_lt hNδ1 hm).trans_le
        ((show (1 / 2 : ℝ) + 1 / (12 * m) = 1 / 2 + (1 / 12) / m by ring) ▸ hC₃_ag)
  obtain ⟨j_hc, idx, fill, flip, hj_lt, hC₂_err⟩ :=
    exists_strictMajority_singleBlock_err_lt (bfnwG0 K f) (fun x => C₃.eval I x 0)
      (by positivity) (by positivity)
      ((div_le_iff₀ (by positivity)).2 (by cast_linarith [hm])) hT_cond hC₃_strict
  let singleBlockSub (l : Fin j_hc) : Fin (bfnwNg K m) → Fin (bfnwN0 K) ⊕ Bool := fun pos =>
    let p := finProdFinEquiv.symm pos
    if p.1 = idx l then .inl p.2 else .inr (fill l p.1 p.2)
  let copyC₃ (l : Fin j_hc) : Circuit σ (bfnwN0 K) 1 :=
    B.condNot (flip l) (C₃.comp (B.subCircuit (singleBlockSub l)))
  let C₂ : Circuit σ (bfnwN0 K) 1 := (B.strictMaj j_hc).comp (Circuit.pi copyC₃)
  have hC₂_eval (y : BitString (bfnwN0 K)) :
      C₂.eval I y 0 = strictMajority j_hc fun l =>
        C₃.eval I (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) 0 ^^
          flip l := by
    rw [show C₂ = (B.strictMaj j_hc).comp (Circuit.pi copyC₃) from rfl, Circuit.eval_comp,
      B.eval_strictMaj]
    refine congrArg (strictMajority j_hc) (funext fun l => ?_)
    have hsub : substitute (singleBlockSub l) y =
        BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y) := funext fun pos => by
      rw [show BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y) pos =
          Function.update (fill l) (idx l) y (finProdFinEquiv.symm pos).1
            (finProdFinEquiv.symm pos).2 from BitString.blocksEquiv_symm_apply _ pos]
      simp only [substitute, singleBlockSub]
      split_ifs with hpi
      · simp only [Sum.elim_inl, hpi, Function.update_self]
      · simp only [Sum.elim_inr, id_eq, Function.update_of_ne hpi]
    simp only [Circuit.eval_pi, copyC₃, B.eval_condNot, Circuit.eval_comp, B.eval_subCircuit, hsub]
  have hcopy_dep (l : Fin j_hc) : (copyC₃ l).depth ≤ C₃.depth + 2 :=
    (B.depth_condNot_le _ _).trans <| Nat.add_le_add_right
      ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (B.depth_subCircuit_le _) _)) 1
  have hcopy_sz (l : Fin j_hc) : (copyC₃ l).size ≤ C₃.size + 3 := by
    have h1 := B.size_subCircuit_le (singleBlockSub l)
    have h2 := B.size_condNot_le (flip l) (C₃.comp (B.subCircuit (singleBlockSub l)))
    have h3 := Circuit.size_comp C₃ (B.subCircuit (singleBlockSub l))
    dsimp only [copyC₃]
    omega
  have hmaj_dep := (B.depth_strictMaj_le j_hc).trans (B.depStrictMaj_mono hj_lt.le)
  have hmaj_sz := (B.size_strictMaj_le j_hc).trans (B.szStrictMaj_mono hj_lt.le)
  refine ⟨C₂, by circuit_bound [C₂], ?_, by simpa only [hC₂_eval] using hC₂_err.le⟩
  have hsz_j : C₂.size ≤ j_hc * (C₃.size + 3) + B.szStrictMaj (bfnwTHc K m) := by circuit_bound [C₂]
  have hmul := Nat.mul_le_mul_right (C₃.size + 3) hj_lt.le
  omega

theorem exists_bfnw_stage3_hadamard {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (f : BooleanFunction K) (C₂ : Circuit σ (bfnwN0 K) 1)
    (hC₂_err : (#{y : BitString (bfnwN0 K) | C₂.eval I y 0 ≠ bfnwG0 K f y} : ℝ) ≤
      (1 / (bfnwNDelta K : ℝ)) * 2 ^ bfnwN0 K) :
    ∃ (C₁_circ : Circuit σ (bfnwU K * bfnwW K) (bfnwW K))
      (C₁_fn : (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K)),
      (∀ x j, C₁_circ.eval I
        (BitString.pointBits (BinaryField.equivBits (bfnwW_ne_zero K)).toEquiv x) j =
        BinaryField.equivBits (bfnwW_ne_zero K) (C₁_fn x) j) ∧
      C₁_circ.depth ≤ C₂.depth + 4 ∧
      C₁_circ.size ≤ bfnwW K * (2 * C₂.size + 9) ∧
      6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ bfnwQ K f x} ≤
        Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) := by
  classical
  set hw := bfnwW_ne_zero K
  set enc := (BinaryField.equivBits hw).toEquiv
  obtain ⟨s₀, hs₀⟩ :=
    exists_mask_card_hadamardDecode_ne_le hw (bfnwQ K f) (fun y => C₂.eval I y 0) hC₂_err
  let maskSub (s : BitString (bfnwW K)) : Fin (bfnwN0 K) → Fin (bfnwU K * bfnwW K) ⊕ Bool :=
    Fin.addCases Sum.inl (fun j => Sum.inr (s j))
  let maskC (s : BitString (bfnwW K)) : Circuit σ (bfnwU K * bfnwW K) 1 :=
    C₂.comp (B.subCircuit (maskSub s))
  let C₁_circ : Circuit σ (bfnwU K * bfnwW K) (bfnwW K) :=
    Circuit.pi fun j : Fin (bfnwW K) => B.xor2.comp ((maskC s₀).append (maskC (flipBit j s₀)))
  let C₁_fn : (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K) := fun x =>
    enc.symm fun j =>
      C₂.eval I (Fin.append (BitString.pointBits enc x) s₀) 0 ^^
      C₂.eval I (Fin.append (BitString.pointBits enc x) (flipBit j s₀)) 0
  have hmaskSub_eval (s : BitString (bfnwW K)) (x : BitString (bfnwU K * bfnwW K)) :
      substitute (maskSub s) x = Fin.append x s :=
    funext <| Fin.addCases
      (fun i => by
        simp only [substitute, maskSub, Fin.addCases_left, Sum.elim_inl, Fin.append_left])
      (fun j => by
        simp only [substitute, maskSub, Fin.addCases_right, Sum.elim_inr, id_eq, Fin.append_right])
  have hC₁_eval (x : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwW K)) :
      C₁_circ.eval I (BitString.pointBits enc x) j = enc (C₁_fn x) j := by
    simp only [C₁_circ, C₁_fn, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_append,
      B.eval_xor2, maskC, B.eval_subCircuit, hmaskSub_eval, Equiv.apply_symm_apply]
  have hmask_d (s : BitString (bfnwW K)) : (maskC s).depth ≤ C₂.depth + 1 := by
    have := B.depth_subCircuit_le (maskSub s)
    circuit_bound [maskC]
  have hmask_s (s : BitString (bfnwW K)) : (maskC s).size ≤ C₂.size + 2 := by
    have := B.size_subCircuit_le (maskSub s)
    circuit_bound [maskC]
  have hxor_d := B.depth_xor2_le
  have hxor_s := B.size_xor2_le
  have hC₁_err_nat : 6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ bfnwQ K f x} ≤
      Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) := by
    have hcoef : 2 * (bfnwW K : ℝ) * (1 / (bfnwNDelta K : ℝ)) = 1 / (6 * ((bfnwD K : ℝ) + 1)) := by
      have hwR : (bfnwW K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw
      have hdR : ((bfnwD K : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [bfnwNDelta]
      push_cast
      field_simp
      ring
    rw [hcoef] at hs₀
    exact_mod_cast (by rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at hs₀ :
      6 * ((bfnwD K : ℝ) + 1) * (#{x | C₁_fn x ≠ bfnwQ K f x} : ℝ) ≤
        (Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) : ℝ))
  exact ⟨C₁_circ, C₁_fn, hC₁_eval, by circuit_bound [C₁_circ], by circuit_bound [C₁_circ],
    hC₁_err_nat⟩

noncomputable def bfnwGridPt (K : ℕ) (z : BitString K) :
    Fin (bfnwU K) → BinaryField (bfnwW K) :=
  fun i => BinaryField.embed (bfnwW_ne_zero K) (bfnwB_le_bfnwW K)
    (BitString.block (fun p : Fin (bfnwU K * bfnwB K) =>
      if hp : p.val < K then z ⟨p.val, hp⟩ else false) i)

theorem exists_lagrange_directions {K : ℕ} (f : BooleanFunction K)
    (C₁_fn : (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K))
    (ν : Fin (bfnwD K + 1) ↪ BinaryField (bfnwW K)) (hν : ∀ j, ν j ≠ 0)
    (hC₁_err_nat : 6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ bfnwQ K f x} ≤
      Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K))) :
    ∃ V_dir : Fin (4 * K + 3) → (Fin (bfnwU K) → BinaryField (bfnwW K)), ∀ z : BitString K,
      strictMajority (4 * K + 3) (fun i =>
        BinaryField.equivBits (bfnwW_ne_zero K) (lagrangeDecode ν C₁_fn (bfnwGridPt K z) (V_dir i))
          ⟨0, Nat.pos_of_ne_zero (bfnwW_ne_zero K)⟩) = f z := by
  classical
  set hw := bfnwW_ne_zero K
  have hgrid_val (z : BitString K) :
      BinaryField.equivBits hw (bfnwQ K f (bfnwGridPt K z)) ⟨0, Nat.pos_of_ne_zero hw⟩ = f z := by
    have htb := truthTableExtension_block (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
      (fun p : Fin (bfnwU K * bfnwB K) => if hp : p.val < K then z ⟨p.val, hp⟩ else false)
    rw [show padSlice K f (fun p : Fin (bfnwU K * bfnwB K) =>
        if hp : p.val < K then z ⟨p.val, hp⟩ else false) = f z from
      congrArg f (funext fun i => by simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta])]
      at htb
    unfold bfnwQ bfnwGridPt
    rw [htb, BinaryField.equivBits_ite_one_zero hw]
  obtain ⟨V_dir, hV⟩ := exists_forall_strictMajority_eq (univ : Finset (BitString K))
    (fun z v => BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (bfnwGridPt K z) v)
      ⟨0, Nat.pos_of_ne_zero hw⟩)
    f (by rw [card_univ, BitString.card]) fun z _ => by
      have hsub : #{v | BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (bfnwGridPt K z) v)
          ⟨0, Nat.pos_of_ne_zero hw⟩ ≠ f z} ≤
          #{v | lagrangeDecode ν C₁_fn (bfnwGridPt K z) v ≠ bfnwQ K f (bfnwGridPt K z)} :=
        card_le_card fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact fun heq => hv (by rw [heq, hgrid_val z])
      have hlag := card_lagrangeDecode_ne_le ν hν
        (truthTableExtension_mem_reedMuller
          (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f))
        C₁_fn (bfnwGridPt K z)
      exact ((Nat.mul_le_mul_left 6 (hsub.trans hlag)).trans_eq
        (mul_assoc 6 (bfnwD K + 1) _).symm).trans hC₁_err_nat
  exact ⟨V_dir, fun z => hV z (mem_univ z)⟩

noncomputable def bfnwAffineShiftWire {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (c : Fin (bfnwU K) → BinaryField (bfnwW K))
    (pos : Fin (bfnwU K * bfnwW K)) : Circuit σ K 1 :=
  let ib := finProdFinEquiv.symm pos
  let cbit : Bool := BinaryField.equivBits (bfnwW_ne_zero K) (c ib.1) ib.2
  if ib.2.val < bfnwB K then
    let idx_ub : ℕ := ib.1.val * bfnwB K + ib.2.val
    if hk : idx_ub < K then B.condNot cbit (Circuit.wiring σ fun _ => ⟨idx_ub, hk⟩)
    else B.constCircuit cbit
  else B.constCircuit cbit

noncomputable def bfnwAffineShiftCirc {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (c : Fin (bfnwU K) → BinaryField (bfnwW K)) :
    Circuit σ K (bfnwU K * bfnwW K) :=
  Circuit.pi (bfnwAffineShiftWire B c)

theorem eval_bfnwAffineShiftCirc {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (c : Fin (bfnwU K) → BinaryField (bfnwW K)) (z : BitString K) :
    (bfnwAffineShiftCirc B c).eval I z =
      BitString.pointBits (BinaryField.equivBits (bfnwW_ne_zero K)).toEquiv
        (bfnwGridPt K z + c) := by
  funext pos
  rw [bfnwAffineShiftCirc, Circuit.eval_pi]
  set ib := finProdFinEquiv.symm pos with hib
  have hpt : BitString.pointBits (BinaryField.equivBits (bfnwW_ne_zero K)).toEquiv
      (bfnwGridPt K z + c) pos =
      (BinaryField.equivBits (bfnwW_ne_zero K) (bfnwGridPt K z ib.1) ib.2 ^^
        BinaryField.equivBits (bfnwW_ne_zero K) (c ib.1) ib.2) := by
    simp only [BitString.pointBits, BitString.blocksEquiv_symm_apply, Function.comp_apply]
    change (BinaryField.equivBits (bfnwW_ne_zero K) ((bfnwGridPt K z + c) ib.1)) ib.2 = _
    rw [Pi.add_apply, map_add]
    rfl
  have hgrid_bit : BinaryField.equivBits (bfnwW_ne_zero K) (bfnwGridPt K z ib.1) ib.2 =
      if ib.2.val < bfnwB K then
        if hk : ib.1.val * bfnwB K + ib.2.val < K then z ⟨ib.1.val * bfnwB K + ib.2.val, hk⟩
        else false
      else false := by
    rw [bfnwGridPt, BinaryField.embed_apply, AddEquiv.apply_symm_apply]
    by_cases hb : ib.2.val < bfnwB K
    · simp only [hb, ↓reduceDIte, ↓reduceIte, BitString.block_apply, finProdFinEquiv_apply_val,
        show ib.2.val + bfnwB K * ib.1.val = ib.1.val * bfnwB K + ib.2.val by ring]
    · simp only [hb, ↓reduceDIte, ↓reduceIte]
  rw [hpt, hgrid_bit]
  dsimp only [bfnwAffineShiftWire]
  simp only [← hib]
  split_ifs <;>
    simp only [B.eval_condNot, Circuit.eval_wiring, Function.comp_apply, B.eval_constCircuit,
      Bool.false_xor]

theorem depth_bfnwAffineShiftCirc_le {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (c : Fin (bfnwU K) → BinaryField (bfnwW K)) :
    (bfnwAffineShiftCirc B c).depth ≤ 1 := Circuit.depth_pi_le _ fun pos => by
  dsimp only [bfnwAffineShiftWire]
  split_ifs
  · exact (B.depth_condNot_le _ _).trans (by rw [Circuit.depth_wiring])
  · exact B.depth_constCircuit_le _
  · exact B.depth_constCircuit_le _

theorem size_bfnwAffineShiftCirc_le {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (c : Fin (bfnwU K) → BinaryField (bfnwW K)) :
    (bfnwAffineShiftCirc B c).size ≤ bfnwU K * bfnwW K := by
  have hw_sz (pos : Fin (bfnwU K * bfnwW K)) : (bfnwAffineShiftWire B c pos).size ≤ 1 := by
    dsimp only [bfnwAffineShiftWire]
    split_ifs
    · exact (B.size_condNot_le _ _).trans (by rw [Circuit.size_wiring])
    · exact B.size_constCircuit_le _
    · exact B.size_constCircuit_le _
  circuit_bound [bfnwAffineShiftCirc]

theorem exists_bfnw_stage4_lagrange_majority {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (f : BooleanFunction K)
    (C₁_circ : Circuit σ (bfnwU K * bfnwW K) (bfnwW K))
    (C₁_fn : (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K))
    (hC₁_eval : ∀ x j, C₁_circ.eval I
      (BitString.pointBits (BinaryField.equivBits (bfnwW_ne_zero K)).toEquiv x) j =
      BinaryField.equivBits (bfnwW_ne_zero K) (C₁_fn x) j)
    (hC₁_err_nat : 6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ bfnwQ K f x} ≤
      Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K))) :
    ∃ Cf : Circuit σ K 1,
      Cf.Computes I (single f) ∧
      Cf.depth ≤ C₁_circ.depth + 1 + B.depParity ((bfnwD K + 1) * bfnwW K) +
        B.depStrictMaj (4 * K + 3) ∧
      Cf.size ≤ (4 * K + 3) *
        ((bfnwD K + 1) * bfnwW K * (C₁_circ.size + bfnwU K * bfnwW K) +
          B.szParity ((bfnwD K + 1) * bfnwW K)) + B.szStrictMaj (4 * K + 3) := by
  classical
  set hw := bfnwW_ne_zero K
  have hcard_F : bfnwD K + 2 ≤ Fintype.card (BinaryField (bfnwW K)) :=
    (bfnwD_add_two_le_two_pow_w K).trans_eq (BinaryField.card hw).symm
  let ν : Fin (bfnwD K + 1) ↪ BinaryField (bfnwW K) := nonzeroNodes hcard_F
  obtain ⟨V_dir, hV_dir⟩ :=
    exists_lagrange_directions f C₁_fn ν (nonzeroNodes_ne_zero hcard_F) hC₁_err_nat
  let activeSet : Finset (Fin (bfnwD K + 1) × Fin (bfnwW K)) :=
    univ.filter fun jl =>
      BinaryField.equivBits hw (lagrangeWeight ν jl.1 * BinaryField.basis hw jl.2)
        ⟨0, Nat.pos_of_ne_zero hw⟩ = true
  let activePairs := activeSet.toList
  have hact_len : activePairs.length ≤ (bfnwD K + 1) * bfnwW K := by
    simpa only [activePairs, Finset.length_toList, Fintype.card_prod, Fintype.card_fin] using
      card_le_univ activeSet
  let dirTrial (i : Fin (4 * K + 3)) : Circuit σ K 1 :=
    let evalAll : Circuit σ K ((bfnwD K + 1) * bfnwW K) :=
      Circuit.pi fun pos : Fin ((bfnwD K + 1) * bfnwW K) =>
        let jl := finProdFinEquiv.symm pos
        (Circuit.wiring σ fun _ : Fin 1 => jl.2).comp
          (C₁_circ.comp (bfnwAffineShiftCirc B (ν jl.1 • V_dir i)))
    (B.parityCirc activePairs.length).comp
      ((Circuit.wiring σ fun idx : Fin activePairs.length =>
        finProdFinEquiv activePairs[idx.val]).comp evalAll)
  let Cf : Circuit σ K 1 := (B.strictMaj (4 * K + 3)).comp (Circuit.pi dirTrial)
  have hdir_eval (i : Fin (4 * K + 3)) (z : BitString K) :
      (dirTrial i).eval I z 0 =
        BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (bfnwGridPt K z) (V_dir i))
          ⟨0, Nat.pos_of_ne_zero hw⟩ := by
    rw [lagrangeDecode, BinaryField.equivBits_sum_mul_eq_parityOn hw]
    dsimp only [dirTrial]
    rw [Circuit.eval_comp, B.eval_parityCirc, parity, parityOn_eq_sum, parityOn_eq_sum]
    symm
    change ∑ jl ∈ activeSet, _ = _
    rw [← Finset.toList_toFinset activeSet, List.sum_toFinset _ (Finset.nodup_toList activeSet),
      ← Fin.sum_univ_fun_getElem activePairs]
    refine sum_congr rfl fun idx _ => ?_
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_pi, Function.comp_apply,
      Equiv.symm_apply_apply, eval_bfnwAffineShiftCirc]
    exact (hC₁_eval _ _).symm
  have hshift_dep (i : Fin (4 * K + 3)) (j : Fin (bfnwD K + 1)) :=
    depth_bfnwAffineShiftCirc_le B (ν j • V_dir i)
  have hshift_sz (i : Fin (4 * K + 3)) (j : Fin (bfnwD K + 1)) :=
    size_bfnwAffineShiftCirc_le B (ν j • V_dir i)
  have hpar_d := (B.depth_parityCirc_le activePairs.length).trans (B.depParity_mono hact_len)
  have hpar_s := (B.size_parityCirc_le activePairs.length).trans (B.szParity_mono hact_len)
  have hmaj_d := B.depth_strictMaj_le (4 * K + 3)
  have hmaj_s := B.size_strictMaj_le (4 * K + 3)
  refine ⟨Cf, fun z => funext fun o => ?_, by circuit_bound [Cf, dirTrial],
    by circuit_bound [Cf, dirTrial]⟩
  rw [Subsingleton.elim o 0, single_apply]
  dsimp only [Cf]
  rw [Circuit.eval_comp, B.eval_strictMaj,
    show (Circuit.pi dirTrial).eval I z = _ from (Circuit.eval_pi dirTrial z).trans
      (funext fun i => hdir_eval i z)]
  exact hV_dir z

theorem exists_bfnw_circuit_of_breaks_bfnw {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction K) (C : Circuit σ m 1)
    (hbreak : (1 : ℝ) / 12 <
      |(#{z : BitString (bfnwSeed K m) |
          C.eval I
            (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
              (bfnw_greedy_length_ge K m)) (bfnwHardFn K m f) z) 0 = true} : ℝ) /
          2 ^ bfnwSeed K m -
        (C.satCount I : ℝ) / 2 ^ m|) :
    ∃ Cf : Circuit σ K 1,
      Cf.Computes I (single f) ∧
      Cf.depth ≤ C.depth + B.reconDepthAdd K m ∧
      Cf.size ≤ B.reconSize K m C.size := by
  obtain ⟨C₃, hC₃_d, hC₃_s, hC₃_ag⟩ := exists_bfnw_stage1_nw_predictor B hm f C hbreak
  obtain ⟨C₂, hC₂_d, hC₂_s, hC₂_err⟩ := exists_bfnw_stage2_xor_hardcore B hm f C₃ hC₃_ag
  obtain ⟨C₁_circ, C₁_fn, hC₁_ev, hC₁_d, hC₁_s, hC₁_err⟩ :=
    exists_bfnw_stage3_hadamard B f C₂ hC₂_err
  obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ :=
    exists_bfnw_stage4_lagrange_majority B f C₁_circ C₁_fn hC₁_ev hC₁_err
  refine ⟨Cf, hCf_c, ?_, hCf_s.trans ?_⟩
  · dsimp only [BFNWBasis.reconDepthAdd]
    omega
  · have hC₂_s' : C₂.size ≤ bfnwTHc K m * (C.size + m * B.szOfDependsOn (bfnwA m) + 1 + 3) +
        B.szStrictMaj (bfnwTHc K m) := hC₂_s.trans (by gcongr)
    have hC₁_s' : C₁_circ.size ≤ bfnwW K * (2 * (bfnwTHc K m *
        (C.size + m * B.szOfDependsOn (bfnwA m) + 1 + 3) +
        B.szStrictMaj (bfnwTHc K m)) + 9) := hC₁_s.trans (by gcongr)
    dsimp only [BFNWBasis.reconSize]
    gcongr

/-! ### Shared truth-table DNF helper and `dmBasis` / `tc0Basis` instantiations -/

noncomputable def dependsOnActive {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    List (Fin #s → Bool) :=
  open Classical in
  (BitString.enum #s).filter fun v =>
    f fun k => if hk : k ∈ s then v (s.equivFin ⟨k, hk⟩) else false

theorem length_dependsOnActive_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (dependsOnActive f s).length ≤ 2 ^ #s := by
  classical
  exact (List.length_filter_le _ _).trans (by rw [BitString.length_enum])

theorem exists_mem_dependsOnActive_iff {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)}
    (hf : DependsOn f (s : Set (Fin n))) (x : BitString n) :
    (∃ v ∈ dependsOnActive f s, ∀ j : Fin #s, x (s.equivFin.symm j).val = v j) ↔ f x = true := by
  classical
  dsimp only [dependsOnActive]
  set e := s.equivFin
  constructor
  · rintro ⟨v, hv_mem, hveq⟩
    have hfx : f (fun k => if hk : k ∈ s then v (e ⟨k, hk⟩) else false) = f x :=
      hf fun k hk => by
        have hkm : k ∈ s := Finset.mem_coe.1 hk
        simp only [hkm, ↓reduceDIte]
        simpa only [Equiv.symm_apply_apply] using (hveq (e ⟨k, hkm⟩)).symm
    exact hfx ▸ (List.mem_filter.1 hv_mem).2
  · intro hfx
    let vx : Fin #s → Bool := fun j => x (e.symm j).val
    have hvx_eq : f (fun k => if hk : k ∈ s then vx (e ⟨k, hk⟩) else false) = f x :=
      hf fun k hk => by
        have hkm : k ∈ s := Finset.mem_coe.1 hk
        simp only [hkm, ↓reduceDIte, vx, Equiv.symm_apply_apply]
    exact ⟨vx, List.mem_filter.2 ⟨BitString.mem_enum #s vx, hvx_eq.trans hfx⟩, fun _ => rfl⟩

theorem deMorgan_sim_size_bound (k : ℕ) :
    4 + k + 40 * k * Nat.clog 2 (k + 1) +
      Nat.clog 2 (k + 1) * (20 * Nat.clog 2 (k + 1) + 6) ≤ 100 * (k + 2) ^ 2 := by
  have hcl : Nat.clog 2 (k + 1) ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  nlinarith

noncomputable def tc0OfDependsOn {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    Circuit Unbounded.extSignature n 1 :=
  let e := s.equivFin
  let active := dependsOnActive f s
  let minterm (v : Fin #s → Bool) : Circuit Unbounded.extSignature n 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
      (Circuit.pi fun j : Fin #s =>
        if v j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
        else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => (e.symm j).val)
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or active.length)) id).comp
    (Circuit.pi fun idx : Fin active.length => minterm active[idx.val])

theorem eval_tc0OfDependsOn {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)}
    (hf : DependsOn f (s : Set (Fin n))) (x : BitString n) :
    (tc0OfDependsOn f s).eval (Unbounded.extInterpretation majority) x 0 = f x := by
  dsimp only [tc0OfDependsOn]
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [id_eq, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_oneGate,
    Unbounded.extInterpretation_ac, Unbounded.interpretation_and, decide_eq_true_eq]
  rw [← exists_mem_dependsOnActive_iff hf x]
  have hlit (v : Fin #s → Bool) (j : Fin #s) :
      (if v j = true then Circuit.wiring Unbounded.extSignature fun _ => (s.equivFin.symm j).val
        else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not)
          fun _ => (s.equivFin.symm j).val).eval (Unbounded.extInterpretation majority) x 0 =
        true ↔ x (s.equivFin.symm j).val = v j := by
    cases hv : v j
    · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not, Bool.not_eq_true']
    · simp only [↓reduceIte, Circuit.eval_wiring, Function.comp_apply]
  simp_rw [hlit]
  exact ⟨fun ⟨idx, hidx⟩ => ⟨(dependsOnActive f s)[idx.val], List.getElem_mem idx.isLt, hidx⟩,
    fun ⟨v, hv, hveq⟩ =>
      let ⟨idx, hlt, heq⟩ := List.getElem_of_mem hv
      ⟨⟨idx, hlt⟩, heq ▸ hveq⟩⟩

theorem fanInAtMost_tc0OfDependsOn {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (tc0OfDependsOn f s).FanInAtMost (2 ^ #s) := by
  have h1 : 1 ≤ 2 ^ #s := Nat.one_le_two_pow
  have hs : #s ≤ 2 ^ #s := Nat.lt_two_pow_self.le
  refine Circuit.FanInAtMost.comp (by simp [length_dependsOnActive_le])
    (Circuit.fanInAtMost_pi fun _ => Circuit.FanInAtMost.comp (by simp [hs])
      (Circuit.fanInAtMost_pi fun _ => ?_))
  split_ifs <;> simp [h1]

noncomputable def tc0Basis :
    BFNWBasis Unbounded.extSignature (Unbounded.extInterpretation majority) where
  hom := Unbounded.toExt.comp Unbounded.deMorganToUnbounded
  hom_preserves := Signature.Hom.Preserves.comp (Unbounded.preserves_toExt majority)
    Unbounded.preserves_deMorganToUnbounded
  ofDependsOn := tc0OfDependsOn
  depOfDependsOn := fun _ => 3
  szOfDependsOn := fun a => 2 ^ a * (a + 1) + 1
  depOfDependsOn_mono := fun _ _ _ => le_rfl
  depOfDependsOn_ge_one := fun _ => by decide
  szOfDependsOn_mono := fun _ _ h => Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos h) (by omega)) 1
  szOfDependsOn_ge_one := fun _ => by omega
  eval_ofDependsOn := eval_tc0OfDependsOn
  depth_ofDependsOn_le := fun _ _ => by circuit_bound [tc0OfDependsOn]
  size_ofDependsOn_le := fun f s =>
    (by circuit_bound [tc0OfDependsOn] :
      (tc0OfDependsOn f s).size ≤ (dependsOnActive f s).length * (#s + 1) + 1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (#s + 1) (length_dependsOnActive_le f s)) 1)
  strictMaj := fun j => Threshold.majorityCircuit (.threshold j (j / 2 + 1))
  depStrictMaj := fun _ => 2
  szStrictMaj := fun _ => 3
  depStrictMaj_mono := fun _ _ _ => le_rfl
  szStrictMaj_mono := fun _ _ _ => le_rfl
  eval_strictMaj := fun j v =>
    congrFun (Threshold.computes_majorityCircuit (.threshold j (j / 2 + 1)) v) 0
  depth_strictMaj_le := fun _ => Threshold.depth_majorityCircuit_le _
  size_strictMaj_le := fun _ => Threshold.size_majorityCircuit_le _
  parityCirc := fun N => (Threshold.parityCircuit N).simulate Threshold.majorityCircuit
  depParity := fun _ => 6
  szParity := fun N => 6 * N + 3
  depParity_mono := fun _ _ _ => le_rfl
  szParity_mono := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 3
  eval_parityCirc := fun N v => by
    rw [congrFun (Circuit.eval_simulate _ _ Threshold.computes_majorityCircuit) v]
    exact congrFun (Threshold.computes_parityCircuit v) 0
  depth_parityCirc_le := fun N =>
    (Circuit.depth_simulate_le _ _).trans
      (((Threshold.parityCircuit N).depthWith_le_mul_depth fun _ =>
        Threshold.depth_majorityCircuit_le _).trans
        (Nat.mul_le_mul_left 2 Threshold.depth_parityCircuit_le))
  size_parityCirc_le := fun N => by
    have h1 := (Circuit.size_simulate _ _).trans_le
      ((Threshold.parityCircuit N).program.cost_le_mul Threshold.size_majorityCircuit_le)
    rw [Threshold.size_parityCircuit] at h1
    omega

theorem fanInAtMost_parityCircuit (N : ℕ) :
    (Threshold.parityCircuit N).FanInAtMost ((N + 1) ^ 2) :=
  (Circuit.fanInAtMost_totalFanIn _).mono
    ((Threshold.totalFanIn_parityCircuit_le N).trans (by nlinarith))

theorem depth_dmOfDependsOn_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost (tc0OfDependsOn f s)
      (fanInAtMost_tc0OfDependsOn f s)).choose.depth ≤ 69 * #s + 75 := by
  have hspec := (Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost (tc0OfDependsOn f s)
    (fanInAtMost_tc0OfDependsOn f s)).choose_spec
  have hcl : Nat.clog 2 (2 ^ #s + 1) ≤ #s + 1 := Nat.clog_le_of_le_pow <| by
    have h1 : 1 ≤ 2 ^ #s := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  have hdep : (tc0OfDependsOn f s).depth ≤ 3 := tc0Basis.depth_ofDependsOn_le f s
  have hmul := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 23 hcl) 2) hdep
  exact hspec.2.2.trans (hmul.trans_eq (by ring))

noncomputable def dmBasis : BFNWBasis Boolean.signature Boolean.interpretation where
  hom := Signature.Hom.id _
  hom_preserves := ⟨fun _ _ => rfl⟩
  ofDependsOn := fun f s =>
    (Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost (tc0OfDependsOn f s)
      (fanInAtMost_tc0OfDependsOn f s)).choose
  depOfDependsOn := fun a => 69 * a + 75
  szOfDependsOn := fun a => (2 ^ a * (a + 1) + 1) * (100 * (2 ^ a + 2) ^ 2)
  depOfDependsOn_mono := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 69 h) 75
  depOfDependsOn_ge_one := fun _ => Nat.le_add_left 1 _
  szOfDependsOn_mono := fun _ _ h => by
    dsimp only
    gcongr
  szOfDependsOn_ge_one := fun _ => Nat.mul_pos (Nat.succ_pos _) (by positivity)
  eval_ofDependsOn := fun {_} {f} {s} hf x =>
    (congrFun (congrFun (Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost
      (tc0OfDependsOn f s) (fanInAtMost_tc0OfDependsOn f s)).choose_spec.1 x) 0).trans
      (eval_tc0OfDependsOn hf x)
  depth_ofDependsOn_le := depth_dmOfDependsOn_le
  size_ofDependsOn_le := fun f s =>
    (Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost (tc0OfDependsOn f s)
      (fanInAtMost_tc0OfDependsOn f s)).choose_spec.2.1.trans
      (Nat.mul_le_mul (tc0Basis.size_ofDependsOn_le f s) (deMorgan_sim_size_bound (2 ^ #s)))
  strictMaj := fun j => thresholdDeMorganCircuit j (j / 2 + 1)
  depStrictMaj := fun j => 2 + 23 * Nat.clog 2 (j + 2)
  szStrictMaj := fun j => 100 * (j + 2) ^ 2
  depStrictMaj_mono := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left 23 (Nat.clog_mono_right 2 (by omega))) 2
  szStrictMaj_mono := fun _ _ h => Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 2)
  eval_strictMaj := fun j v => congrFun (computes_thresholdDeMorganCircuit j (j / 2 + 1) v) 0
  depth_strictMaj_le := fun j =>
    (depth_thresholdDeMorganCircuit_le j (j / 2 + 1)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 23 (Nat.clog_mono_right 2 (by omega))) 2)
  size_strictMaj_le := fun j =>
    (size_thresholdDeMorganCircuit_le j (j / 2 + 1)).trans (deMorgan_sim_size_bound j)
  parityCirc := fun N =>
    (Threshold.exists_deMorgan_simulation_of_fanInAtMost (Threshold.parityCircuit N)
      (fanInAtMost_parityCircuit N)).choose
  depParity := fun N => 6 + 69 * Nat.clog 2 ((N + 1) ^ 2 + 1)
  szParity := fun N => (2 * N + 1) * (100 * ((N + 1) ^ 2 + 2) ^ 2)
  depParity_mono := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left 69
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1))) 6
  szParity_mono := fun _ _ h => by
    dsimp only
    gcongr
  eval_parityCirc := fun N v =>
    (congrFun (congrFun (Threshold.exists_deMorgan_simulation_of_fanInAtMost
      (Threshold.parityCircuit N) (fanInAtMost_parityCircuit N)).choose_spec.1 v) 0).trans
      (congrFun (Threshold.computes_parityCircuit v) 0)
  depth_parityCirc_le := fun N =>
    (Threshold.exists_deMorgan_simulation_of_fanInAtMost (Threshold.parityCircuit N)
      (fanInAtMost_parityCircuit N)).choose_spec.2.2.trans
      ((Nat.mul_le_mul_left _ Threshold.depth_parityCircuit_le).trans_eq (by ring))
  size_parityCirc_le := fun N =>
    (Threshold.exists_deMorgan_simulation_of_fanInAtMost (Threshold.parityCircuit N)
      (fanInAtMost_parityCircuit N)).choose_spec.2.1.trans
      (Nat.mul_le_mul
        ((Threshold.size_parityCircuit (n := N)).trans_le (by omega))
        (deMorgan_sim_size_bound _))

/-! ### Shared contradiction drivers for `TC⁰` and De Morgan (`NCᵏ` / `P/poly`) -/

theorem exists_bfnw_det_capp_at_of_not_recon {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {encOp : σ.Op ↪ List Bool}
    {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    {C_enc d_enc : ℕ}
    (hclen : ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C_enc * (m + 1) ^ d_enc)
    (hevalC : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × List Bool =>
        p.1.2.eval I (BitString.ofList p.1.1 p.2) 0)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    {L : Language Bool} (hL_EXP : (L : Set (List Bool)) ∈ EXP encBits)
    (hno_recon : ∀ (E K₀ : ℕ), 1 ≤ E →
      ¬ ∀ K ≥ K₀, ∃ (c : Circuit σ ((K + 2) ^ E) 1) (Cf : Circuit σ K 1),
        P_adm ((K + 2) ^ E) c ∧
        Cf.Computes I (single (L.slice K)) ∧
        Cf.depth ≤ c.depth + B.reconDepthAdd K ((K + 2) ^ E) ∧
        Cf.size ≤ B.reconSize K ((K + 2) ^ E) c.size) :
    HasIOSubexpDetCAPPAt I encOp P_adm := by
  obtain ⟨c_E, hL_DTIME⟩ := mem_EXP_iff.1 hL_EXP
  intro r hr
  let E := r * (max c_E 13 + 1)
  have hE1 : 1 ≤ E := Nat.mul_pos hr (Nat.succ_pos _)
  let evalC : (Σ n, Circuit σ n 1) → List Bool → Bool :=
    fun c x => c.2.eval I (BitString.ofList c.1 x) 0
  obtain ⟨est, T, S, K_time, hO, htime, hspec⟩ :=
    exists_bfnw_det_estimator (I := I) (encOp := encOp) (evalC := evalC) hevalC
      (fun c y => by simp only [evalC, BitString.ofList_ofFn]) hL_DTIME
      (r := r) (d_enc := d_enc) (C_enc := C_enc) hr
  refine ⟨est, T, S, 1, hO,
    (eventually_ge_atTop ((K_time + 2) ^ E)).mono fun m hm c hc => by
      have := htime m hm c (hclen m c hc)
      omega, ?_⟩
  rw [frequently_atTop]
  intro M₀
  by_contra hnone
  push Not at hnone
  refine hno_recon E (max K_time M₀) hE1 fun K hK => ?_
  let m := (K + 2) ^ E
  have hm_ge : M₀ ≤ m :=
    ((le_max_right K_time M₀).trans hK).trans
      ((Nat.le_add_right K 2).trans (Nat.le_self_pow (by omega : E ≠ 0) (K + 2)))
  obtain ⟨c, hc_adm, hltQ⟩ := hnone m hm_ge
  have hest_eq := hspec K m ((le_max_left K_time M₀).trans hK) rfl c
  have hltR : ((1 : ℚ) / 12 : ℝ) <
      ((|est ⟨m, c⟩ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| : ℚ) : ℝ) := by exact_mod_cast hltQ
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] at hltR
  rw [hest_eq] at hltR
  obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ :=
    exists_bfnw_circuit_of_breaks_bfnw B (Nat.one_le_pow _ _ (by omega)) (L.slice K) c hltR
  exact ⟨c, Cf, hc_adm, hCf_c, hCf_d, hCf_s⟩

public section

/-- `TC⁰` contradiction driver: if no polynomial-size, additive-depth-`21` `TC⁰` family computes
all slices of `L ∈ EXP`, then any fan-in- and size-bounded `TC⁰` class admits zero-advice
deterministic infinitely-often subexponential `±1/12`-`CAPP`. -/
theorem exists_tc0_det_capp_at_of_not_recon {d : ℕ}
    {P_adm : ∀ m : ℕ, Circuit Unbounded.extSignature m 1 → Prop}
    (hsz : ∀ m (c : Circuit Unbounded.extSignature m 1), P_adm m c → c.size ≤ (m + 1) ^ d)
    (hfan : ∀ m (c : Circuit Unbounded.extSignature m 1), P_adm m c → c.FanInAtMost ((m + 1) ^ d))
    {L : Language Bool} (hL_EXP : (L : Set (List Bool)) ∈ EXP encBits)
    (hno_recon : ∀ (E K₀ : ℕ) (S_tc0 : ℕ → ℕ), 1 ≤ E → PolynomiallyBounded S_tc0 →
      ¬ ∀ K, (K₀ ≤ K → ∃ (c : Circuit Unbounded.extSignature ((K + 2) ^ E) 1)
          (Cf : Circuit Unbounded.extSignature K 1),
          P_adm ((K + 2) ^ E) c ∧
          Cf.Computes (Unbounded.extInterpretation majority) (single (L.slice K)) ∧
          Cf.depth ≤ c.depth + 21 ∧ Cf.size ≤ S_tc0 K) ∧
        (K ≤ K₀ → ∃ Cf : Circuit Unbounded.extSignature K 1,
          Cf.Computes (Unbounded.extInterpretation majority) (single (L.slice K)) ∧
          Cf.depth ≤ 3 ∧ Cf.size ≤ S_tc0 K)) :
    HasIOSubexpDetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp P_adm := by
  refine exists_bfnw_det_capp_at_of_not_recon tc0Basis (C_enc := 600) (d_enc := 3 * d + 2)
    (fun m c hc => length_encExtCircuit_le_poly c (hsz m c hc) (hfan m c hc))
    (Unbounded.computableInPolyTime_evalExtMajorityCircuit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _))
    hL_EXP fun E K₀ hE hrecon => ?_
  let S_tc0 (K : ℕ) : ℕ :=
    tc0Basis.reconSize K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d) + tc0Basis.szOfDependsOn K₀
  have hS_poly : PolynomiallyBounded S_tc0 :=
    (tc0Basis.polynomiallyBounded_reconSize E d
      (fun a => by
        have ha : a + 1 ≤ 2 ^ a + 1 := Nat.add_le_add_right Nat.lt_two_pow_self.le 1
        dsimp only [tc0Basis]
        nlinarith [Nat.pow_le_pow_right (by omega : 1 ≤ 2 ^ a + 2) (by decide : 2 ≤ 4)])
      (by fun_prop : PolynomiallyBounded fun _ => 3)
      (by fun_prop : PolynomiallyBounded fun N => 6 * N + 3)).add (PolynomiallyBounded.const _)
  refine hno_recon E K₀ S_tc0 hE hS_poly fun K => ⟨fun hK => ?_, fun hK => ?_⟩
  · obtain ⟨c, Cf, hc_adm, hCf_c, hCf_d, hCf_s⟩ := hrecon K hK
    exact ⟨c, Cf, hc_adm, hCf_c, hCf_d,
      (hCf_s.trans (tc0Basis.reconSize_mono (hsz _ c hc_adm))).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ := tc0Basis.exists_circuit_lt hK (L.slice K)
    exact ⟨Cf, hCf_c, hCf_d, hCf_s.trans (Nat.le_add_left _ _)⟩

/-- De Morgan contradiction driver shared by `NCᵏ` and `P/poly`: bundles the polynomial size
envelope, `O(log K)` additive depth overhead at `m = (K + 2) ^ E`, and small-`K` truth-table
circuits. -/
theorem exists_dm_det_capp_at_of_not_recon {d : ℕ}
    {P_adm : ∀ m : ℕ, Circuit Boolean.signature m 1 → Prop}
    (hsz : ∀ m (c : Circuit Boolean.signature m 1), P_adm m c → c.size ≤ (m + 1) ^ d)
    {L : Language Bool} (hL_EXP : (L : Set (List Bool)) ∈ EXP encBits)
    (hno_recon : ∀ (E K₀ c_add e_m : ℕ) (S_dm : ℕ → ℕ), 1 ≤ E → PolynomiallyBounded S_dm →
      (∀ K, Nat.log 2 ((K + 2) ^ E) + 1 ≤ (e_m + 1) * (Nat.log 2 K + 1)) →
      ¬ ∀ K, (K₀ ≤ K → ∃ (c : Circuit Boolean.signature ((K + 2) ^ E) 1)
          (Cf : Circuit Boolean.signature K 1),
          P_adm ((K + 2) ^ E) c ∧
          Cf.Computes Boolean.interpretation (single (L.slice K)) ∧
          Cf.depth ≤ c.depth + c_add * (Nat.log 2 K + 1) ∧ Cf.size ≤ S_dm K) ∧
        (K ≤ K₀ → ∃ Cf : Circuit Boolean.signature K 1,
          Cf.Computes Boolean.interpretation (single (L.slice K)) ∧
          Cf.depth ≤ 69 * K₀ + 75 ∧ Cf.size ≤ S_dm K)) :
    HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp P_adm := by
  refine exists_bfnw_det_capp_at_of_not_recon dmBasis (C_enc := 600) (d_enc := 2 * d + 2)
    (fun m c hc => length_encBooleanCircuit_le_poly c (hsz m c hc))
    (Boolean.computableInPolyTime_evalCircuit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _))
    hL_EXP fun E K₀ hE hrecon => ?_
  obtain ⟨e_log, he_log⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (show PolynomiallyBounded (fun K =>
      3 * (24 * (K + 2) ^ E) ^ 2 * (144 * (K + 2) ^ 3) ^ 2 +
        (12 * (K + 2) ^ 3 + 1) ^ 2 + (K + 2) ^ E + 4 * K + 6) by fun_prop)
  let c_add := 184 * e_log + 200
  let S_dm (K : ℕ) : ℕ :=
    dmBasis.reconSize K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d) + dmBasis.szOfDependsOn K₀
  have hS_poly : PolynomiallyBounded S_dm :=
    (dmBasis.polynomiallyBounded_reconSize E d
      (fun a => by
        have h1 : 2 ^ a * (a + 1) + 1 ≤ (2 ^ a + 2) ^ 2 := by
          have ha : a + 1 ≤ 2 ^ a + 1 := Nat.add_le_add_right Nat.lt_two_pow_self.le 1
          nlinarith
        have hmul := Nat.mul_le_mul_right (100 * (2 ^ a + 2) ^ 2) h1
        dsimp only [dmBasis]
        nlinarith [show (2 ^ a + 2) ^ 2 * (100 * (2 ^ a + 2) ^ 2) = 100 * (2 ^ a + 2) ^ 4 by ring])
      (by fun_prop : PolynomiallyBounded fun j => 100 * (j + 2) ^ 2)
      (by fun_prop : PolynomiallyBounded fun N =>
        (2 * N + 1) * (100 * ((N + 1) ^ 2 + 2) ^ 2))).add (PolynomiallyBounded.const _)
  have hcl_of (K : ℕ) {x : ℕ}
      (hx : x ≤ 3 * (24 * (K + 2) ^ E) ^ 2 * (144 * (K + 2) ^ 3) ^ 2 +
        (12 * (K + 2) ^ 3 + 1) ^ 2 + (K + 2) ^ E + 4 * K + 6) :
      Nat.clog 2 x ≤ e_log * (Nat.log 2 K + 1) :=
    (Nat.clog_mono_right 2 hx).trans (he_log K)
  have hlm (K : ℕ) : Nat.log 2 ((K + 2) ^ E) + 1 ≤ (e_log + 1) * (Nat.log 2 K + 1) := by
    have h1 := (Nat.log_le_clog 2 ((K + 2) ^ E)).trans (hcl_of K (by omega))
    rw [Nat.add_mul, one_mul]
    omega
  refine hno_recon E K₀ c_add e_log S_dm hE hS_poly hlm fun K => ⟨fun hK => ?_, fun hK => ?_⟩
  · obtain ⟨c, Cf, hc_adm, hCf_c, hCf_d, hCf_s⟩ := hrecon K hK
    let m := (K + 2) ^ E
    have hcl_T : Nat.clog 2 (bfnwTHc K m + 2) ≤ e_log * (Nat.log 2 K + 1) := hcl_of K <| by
      have h1 := Nat.mul_le_mul_left (3 * (24 * m) ^ 2) (Nat.pow_le_pow_left (bfnwNDelta_le K) 2)
      dsimp only [bfnwTHc, m] at h1 ⊢
      omega
    have hDW : ((bfnwD K + 1) * bfnwW K + 1) ^ 2 ≤ (12 * (K + 2) ^ 3 + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right
        ((Nat.mul_le_mul (bfnwD_add_one_le K) (bfnwW_le K)).trans_eq (by ring)) 1) 2
    have hcl_DW : Nat.clog 2 (((bfnwD K + 1) * bfnwW K + 1) ^ 2 + 1) ≤
        e_log * (Nat.log 2 K + 1) := hcl_of K (by omega)
    have hcl_4K : Nat.clog 2 (4 * K + 3 + 2) ≤ e_log * (Nat.log 2 K + 1) :=
      hcl_of K (by omega)
    have hadd : dmBasis.reconDepthAdd K m ≤ c_add * (Nat.log 2 K + 1) := by
      have hlmK := hlm K
      rw [Nat.add_mul, one_mul] at hlmK
      dsimp only [BFNWBasis.reconDepthAdd, dmBasis, bfnwA, c_add, m] at hcl_T ⊢
      rw [show (184 * e_log + 200) * (Nat.log 2 K + 1) =
        184 * (e_log * (Nat.log 2 K + 1)) + 200 * (Nat.log 2 K + 1) by ring]
      omega
    exact ⟨c, Cf, hc_adm, hCf_c, hCf_d.trans (Nat.add_le_add_left hadd _),
      (hCf_s.trans (dmBasis.reconSize_mono (hsz _ c hc_adm))).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ := dmBasis.exists_circuit_lt hK (L.slice K)
    dsimp only [dmBasis] at hCf_d
    exact ⟨Cf, hCf_c, by omega, hCf_s.trans (Nat.le_add_left _ _)⟩

end

end Cslib.Complexity.DepthPreservingBFNW.Internal
