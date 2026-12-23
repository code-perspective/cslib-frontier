/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Tactic.LinarithCast

/-!
# Golden-ratio all-depth threshold circuits for parity

This module formalizes the recursive all-depth threshold circuit upper bound for parity of Paturi
and Saks ([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; conference version
[PaturiSaks1990], Section 2, Theorem 1, p. 399), achieving
`O(D * m ^ (1 + 1 / (F_{D+1} - 1)))` wires at threshold depth `D`, where `F_k = Nat.fib k` is the
`k`-th Fibonacci number (`1 / (F_{D+1} - 1) ≤ 4 * φ ^ (-D)` with `φ = Real.goldenRatio`).
The matching superlinear wire lower bound `n ^ (1 + c * θ ^ (-d))` for bounded-depth threshold
circuits computing parity is proved by Impagliazzo, Paturi, and Saks ([ImpagliazzoPaturiSaks1997]);
the companion Fibonacci schedule linear program achieving the same excess exponent
`1 / (F_{D+1} - 1)` is analyzed in
`CslibFrontier/Computability/Circuit/Boolean/Threshold/ToeplitzScheduleLP.lean`.

## Construction overview

For every `D ≥ 2` and `m : ℕ`, we recursively build a single shared **zero-internal-`NOT`**
positive-threshold network on `2 * m` dual-rail input wires `(x, !x)` (`AltFormula.literals x`)
producing:

* `K` dual pairs `(a_u, na_u)` at depth `≤ D - 1` with `na_u = !a_u` and
  `weight a = 2 * T + (parity m x).toNat` (with `2 * T + 1 ≤ K` for `m ≥ 1`), and
* explicit dual parity wires `(p, np)` at depth `≤ D` with `p = parity m x` and `np = !parity m x`.

At depth `D ≥ 3`, partitioning `m` inputs into `R = m ⌈/⌉ b` blocks of size at most
`b = max 1 ⌊m ^ β_D⌋₊` (`β_D = (F_D - 1) / (F_{D+1} - 1)`), running depth `D - 1` once per block,
and feeding the combined linear wires (at depth `≤ D - 2`) into `2 * (R / 2)` global threshold
gates (at depth `≤ D - 1`) yields the exact Fibonacci wire recurrence
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` with no `2 ^ D` blowup.

Composing this network with a Layer-0 negation layer yields
`Threshold.exists_goldenRatio_parity_circuit`, while compiling the zero-`NOT` dual-rail network into
`WeightedThreshold.signature` using `±1` input weights eliminates Layer-0 negations and yields exact
depth `≤ D` in `WeightedThreshold.exists_goldenRatio_parity_circuit`.

## Mapping to Paturi–Saks Theorem 1

Compared with [PaturiSaks1994], Section 3, Theorem 1 (p. 260; [PaturiSaks1990], Section 2,
Theorem 1, p. 399), which states that for `d ≥ 2` and `d = O(log log n)` there exists a depth-`d`
threshold circuit with `O(n ^ (1 + 1 / Θ(φ ^ d)))` edges, `O(n)` nodes, and `O(log n)`-bit integer
weights computing parity:

* **Depth and input range:** both Lean theorems hold for all `D ≥ 2` (and `m ≥ 1` for unweighted
  `Threshold`, or all `m : ℕ` for `WeightedThreshold`), without a `D = O(log log m)` cutoff.
* **Wire bound and exponent:** the Lean statements give explicit constants `67 * D` (`Threshold`)
  and `66 * D` (`WeightedThreshold`) with the exact Fibonacci excess exponent `1 / (F_{D+1} - 1)`
  (bounded by `4 * Real.goldenRatio ^ (-D)` in `inv_fib_sub_one_le_goldenRatio_pow`), retaining an
  explicit factor of `D` rather than absorbing it into `O(·)`.
* **Gate and weight conventions:** `Threshold.signature` uses unweighted positive threshold gates
  with Layer-0 negations (`depthWith thresholdCost ≤ D`, unweighted `depth ≤ D + 1`, `totalFanIn`),
  and `WeightedThreshold.signature` uses `≥ threshold` gates (the constructed circuit has `±1`
  syntactic slot weights and integer thresholds with `|t| ≤ arity + 1`, with exact `depth ≤ D`,
  `totalFanIn` and active `wireCount` bounded by `66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and
  `size ≤ totalFanIn + 2`; note that parallel wires duplicated on `nbWire`/`bWire` merge to
  aggregated `lineWeight = 2` in `wireCount`), whereas Paturi–Saks uses strict `> 0`
  integer-weighted gates with a constant-`1` source node and `O(log n)`-bit weights.
* **Node/gate count:** `Threshold.exists_goldenRatio_parity_circuit` certifies
  `C.size ≤ C.totalFanIn` and `WeightedThreshold.exists_goldenRatio_parity_circuit` certifies
  `C.size ≤ C.totalFanIn + 2` without a separate `O(m)` node-count conjunct.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2` and
  `m ≥ 1`, a `Threshold.signature` circuit computing `parity m` with threshold depth `≤ D`,
  unweighted depth `≤ D + 1`, `totalFanIn ≤ 67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and
  `size ≤ totalFanIn`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2`
  and `m : ℕ`, a `WeightedThreshold.signature` circuit computing `parity m` with exact depth `≤ D`,
  `totalFanIn` and `wireCount` at most `66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`,
  `size ≤ totalFanIn + 2`, `±1` per-slot weights, and integer thresholds bounded by `arity + 1`.
* `Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow`: quantitative comparison of the
  Fibonacci excess exponent `1 / (F_{D+1} - 1)` with `4 * Real.goldenRatio ^ (-D)`.

## References

* [R. Paturi, M. E. Saks, *Approximating Threshold Circuits by Rational Functions*, Section 3,
  Theorem 1, pp. 260–262][PaturiSaks1994]
* [R. Paturi, M. E. Saks, *On Threshold Circuits for Parity*, Section 2, Theorem 1,
  p. 399][PaturiSaks1990]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997] (matching lower bound context)
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-! ### Fibonacci helpers -/

section FibonacciHelpers

private theorem fib_sub_one_pos {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℝ) < (Nat.fib n : ℝ) - 1 := by
  have h : 2 ≤ Nat.fib n := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono hn)
  cast_linarith

end FibonacciHelpers

namespace Threshold

/-! ### Block-partition helpers -/

section BlockPartitionHelpers

/-- Size of block `q` when partitioning `m` coordinates into contiguous blocks of width `b`. -/
private def blockSizeAt (m b q : ℕ) : ℕ :=
  min b (m - q * b)

private theorem block_index_lt {m b q j : ℕ} (hj : j < blockSizeAt m b q) :
    q * b + j < m :=
  Nat.add_lt_of_lt_sub' (lt_of_lt_of_le hj (min_le_right _ _))

private theorem blockSizeAt_pos {m b q : ℕ} (hb : 1 ≤ b) (hq : q < m ⌈/⌉ b) :
    1 ≤ blockSizeAt m b q := by
  have : ¬ m ≤ q * b := fun h => Nat.not_le_of_gt hq ((Nat.ceilDiv_le_iff (by omega)).mpr h)
  exact Nat.le_min.mpr ⟨hb, by omega⟩

private theorem sum_range_blockSizeAt_eq {M : Type*} [AddCommMonoid M] (m b k : ℕ) (f : ℕ → M) :
    ∑ q ∈ range k, ∑ j ∈ range (blockSizeAt m b q), f (q * b + j) =
      ∑ i ∈ range (min m (k * b)), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases le_or_gt (k * b) m with h | h
    · rw [min_eq_right h, ← sum_range_add]
      congr 2
      unfold blockSizeAt
      rw [Nat.succ_mul]
      omega
    · rw [show blockSizeAt m b k = 0 by simp [blockSizeAt, Nat.sub_eq_zero_of_le h.le],
        range_zero, sum_empty, add_zero, min_eq_left h.le,
        min_eq_left (le_trans h.le (Nat.mul_le_mul_right b (Nat.le_succ k)))]

end BlockPartitionHelpers

/-! ### Bit-string weight, parity, and dual-threshold identities -/

section DualThresholdMath

/-- Dual threshold identity: for complementary bit strings `na = !a`, `Th^K_{K + 1 - c}(na)` is
exactly `!Th^K_c(a)` for every cutoff `c : ℕ`. -/
private theorem threshold_dual {K c : ℕ} {a na : BitString K}
    (hdual : ∀ u : Fin K, na u = !a u) :
    Cslib.threshold K (K + 1 - c) na = !Cslib.threshold K c a := by
  have hw : weight na = K - weight a := by simpa [funext hdual] using weight_not a
  have := weight_le_length a
  rw [Cslib.threshold_apply, Cslib.threshold_apply, hw, Bool.eq_iff_iff, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Core linearization identity: given `a` with `weight a = 2 * S + weight p` and `T = R / 2`,
replacing `a` by `p` plus two copies of `nb_j = !Th^K_{2 * (S + j + 1)}(a)` yields a string of
weight `2 * T + (parity R p).toNat`. -/
private theorem weight_linearized_parity {K R S : ℕ} {a na : BitString K} {p : BitString R}
    (hdual : ∀ u, na u = !a u) (hwa : weight a = 2 * S + weight p) :
    let T := R / 2
    let nb : BitString T :=
      fun j => Cslib.threshold K (K + 1 - 2 * (S + j.val + 1)) na
    weight (Fin.append p (Fin.append nb nb)) = 2 * T + (parity R p).toNat := by
  intro T nb
  have hle : weight p / 2 ≤ T := Nat.div_le_div_right (weight_le_length p)
  have hnb : nb = fun j : Fin T => !decide (2 * (j.val + 1) ≤ weight p) := funext fun j => by
    dsimp only [nb]
    rw [threshold_dual hdual, Cslib.threshold_apply, hwa]
    exact congrArg (!·) (decide_eq_decide.mpr (by omega))
  have hweven : weight (fun j : Fin T => decide (2 * (j.val + 1) ≤ weight p)) = weight p / 2 := by
    refine (Finset.card_nbij (s := univ) (Fin.castLE hle) (fun j _ => ?_)
      (Fin.castLE_injective hle).injOn fun j hj => ?_).symm.trans (Finset.card_fin _)
    · have : (Fin.castLE hle j).val < weight p / 2 := j.isLt
      exact mem_filter.2 ⟨mem_univ _, decide_eq_true (by omega)⟩
    · have := of_decide_eq_true (mem_filter.1 hj).2
      exact ⟨⟨j.val, by omega⟩, mem_univ _, rfl⟩
  rw [weight_append, weight_append, hnb, weight_not, Fintype.card_fin, hweven,
    parity_eq_decide_weight]
  by_cases hmod : weight p % 2 = 1 <;> simp [hmod] <;> omega

/-- Parity of `m` bits splits across a contiguous partition into `m ⌈/⌉ b` blocks of width
at most `b`. -/
private theorem parity_eq_parity_blocks {m b : ℕ} (hb : 1 ≤ b) (x : BitString m) :
    parity m x =
      parity (m ⌈/⌉ b) fun q =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩ := by
  let f (i : ℕ) : Bool := if h : i < m then x ⟨i, h⟩ else false
  have h1 : ∀ (k : ℕ) (g : Fin k → ℕ) (hg : ∀ j, g j < m),
      ∑ j : Fin k, x ⟨g j, hg j⟩ = ∑ j : Fin k, f (g j) :=
    fun _ _ hg => sum_congr rfl fun j _ => by simp only [f, hg j, ↓reduceDIte]
  simp only [parity, parityOn_eq_sum]
  rw [h1 _ Fin.val Fin.isLt, Fin.sum_univ_eq_sum_range f]
  have hsum := sum_range_blockSizeAt_eq m b (m ⌈/⌉ b) f
  rw [min_eq_left (Nat.le_ceilDiv_mul (a := m) (by omega : 0 < b))] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun q _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, h1]

end DualThresholdMath

/-! ### Parallel gate-layer helper on `Program` -/

section AppendLayer

open Cslib.Circuits

/-- Append `k` parallel gates, each reading only wires from `p`, to `p : Program σ n g`. -/
private def appendLayer {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    {k : ℕ} → (Fin k → Line σ n g) → Program σ n (g + k)
  | 0, _ => p
  | k + 1, lines =>
      (appendLayer p (fun j => lines j.castSucc)).gate
        ((lines (Fin.last k)).mapWires (Wire.castAdd k))

private theorem trace_appendLayer_castAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (w : Wire n g) :
    (appendLayer p lines).trace I x (w.castAdd k) = p.trace I x w := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w <;> exact (Program.trace_gate_castSucc _ _ I x _).trans (ih fun j => lines j.castSucc)

private theorem trace_appendLayer_natAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (j : Fin k) :
    (appendLayer p lines).trace I x (.gate (Fin.natAdd g j)) =
      I (lines j).op (fun a => p.trace I x ((lines j).wires a)) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine (Program.trace_gate_last _ _ I x).trans ?_
      exact congrArg (I _) (funext fun a => trace_appendLayer_castAdd p _ I x _)
    · exact (Program.trace_gate_castSucc _ _ I x (.gate (Fin.natAdd g j))).trans (ih _ j)

private theorem wireDepths_appendLayer_castAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (w : Wire n g) :
    (appendLayer p lines).wireDepths (w.castAdd k) = p.wireDepths w :=
  trace_appendLayer_castAdd p lines (depthInterpretation fun _ => 1) (fun _ => 0) w

private theorem wireDepths_appendLayer_natAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (j : Fin k) :
    (appendLayer p lines).wireDepths (.gate (Fin.natAdd g j)) =
      (lines j).depth p.wireDepths :=
  trace_appendLayer_natAdd p lines (depthInterpretation fun _ => 1) (fun _ => 0) j

private theorem cost_appendLayer {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (cost : σ.Op → ℕ) :
    (appendLayer p lines).cost cost = p.cost cost + ∑ j : Fin k, cost (lines j).op := by
  induction k with
  | zero => simp [appendLayer]
  | succ k ih =>
    rw [appendLayer, Program.cost_gate, ih, Fin.sum_univ_castSucc, Line.mapWires_op, Nat.add_assoc]

private theorem forall_op_appendLayer {σ : Signature} {n g k : ℕ} {P : σ.Op → Prop}
    (p : Program σ n g) (lines : Fin k → Line σ n g)
    (hp : ∀ i, P (p.lines i).op) (hl : ∀ j, P (lines j).op) (i : Fin (g + k)) :
    P ((appendLayer p lines).lines i).op := by
  induction k with
  | zero => exact hp i
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      change P (((appendLayer p fun j => lines j.castSucc).gate
        ((lines (Fin.last k)).mapWires (Wire.castAdd k))).lines (Fin.last (g + k))).op
      rw [Program.lines_gate_last, Line.mapWires_op, Line.mapWires_op]
      exact hl (Fin.last k)
    | cast i =>
      rw [appendLayer, Program.lines_gate_castSucc, Line.mapWires_op]
      exact ih (fun j => lines j.castSucc) (fun j => hl j.castSucc) i

end AppendLayer

/-! ### Zero-internal-`NOT` dual-rail positive-threshold parity network -/

open Cslib.Circuits

/-- Cost assigning `1` to negation gates and `0` to positive threshold gates. -/
private def notCost : Op → ℕ
  | .not => 1
  | .threshold _ _ => 0

/-- A single shared zero-`NOT` positive-threshold network on `m + m` dual-rail inputs `(x, !x)`,
outputting both a depth-`(D - 1)` dual linear representation (`linPos`, `linNeg`) and a depth-`D`
dual parity pair (`parPos`, `parNeg`). -/
private structure DualParityNet (m : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) size
  linNeg : Fin linCount → Wire (m + m) size
  parPos : Wire (m + m) size
  parNeg : Wire (m + m) size

/-- Extract the single-output parity circuit on `m + m` dual-rail inputs from a `DualParityNet`. -/
private def DualParityNet.toParityCircuit {m : ℕ} (net : DualParityNet m) :
    Circuit signature (m + m) 1 :=
  ⟨net.program, fun _ => net.parPos⟩

/-- Intermediate parallel bundle of `R` block sub-networks sharing one program on `m + m` inputs. -/
private structure BlockBundle (m R : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) size
  linNeg : Fin linCount → Wire (m + m) size
  parPos : Fin R → Wire (m + m) size
  parNeg : Fin R → Wire (m + m) size

/-- Global middle threshold layer added when closing a `BlockBundle m R`. -/
private def BlockBundle.midLines {m R : ℕ} (B : BlockBundle m R) :
    Fin (R / 2 + R / 2) → Line signature (m + m) B.size :=
  Fin.append
    (fun j : Fin (R / 2) => ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩)
    (fun j : Fin (R / 2) =>
      ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩)

private def BlockBundle.p1 {m R : ℕ} (B : BlockBundle m R) :
    Program signature (m + m) (B.size + (R / 2 + R / 2)) :=
  appendLayer B.program B.midLines

private def BlockBundle.bWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.castAdd (R / 2) j))

private def BlockBundle.nbWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.natAdd (R / 2) j))

private def BlockBundle.linPos1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parPos q).castAdd (R / 2 + R / 2)) (Fin.append B.nbWire B.nbWire)

private def BlockBundle.linNeg1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parNeg q).castAdd (R / 2 + R / 2)) (Fin.append B.bWire B.bWire)

private def BlockBundle.topLines {m R : ℕ} (B : BlockBundle m R) :
    Fin 2 → Line signature (m + m) (B.size + (R / 2 + R / 2)) :=
  ![⟨.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1), B.linPos1⟩,
    ⟨.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) + 1 - (2 * (R / 2) + 1)), B.linNeg1⟩]

/-- Close a `BlockBundle m R` into a `DualParityNet m` by adding `2 * (R / 2)` global threshold
gates at depth `≤ d + 1` and `2` top parity gates at depth `≤ d + 2`. -/
private def closeBundle {m R : ℕ} (B : BlockBundle m R) : DualParityNet m where
  size := B.size + (R / 2 + R / 2) + 2
  program := appendLayer B.p1 B.topLines
  linCount := R + (R / 2 + R / 2)
  offset := R / 2
  linPos u := (B.linPos1 u).castAdd 2
  linNeg u := (B.linNeg1 u).castAdd 2
  parPos := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 0)
  parNeg := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 1)

/-- Trivial zero-gate `BlockBundle m m` viewing each input bit as a size-1 block (depth-2 base). -/
private def inputBundle (m : ℕ) : BlockBundle m m where
  size := 0
  program := .empty
  linCount := m
  offset := 0
  linPos i := .input (Fin.castAdd m i)
  linNeg i := .input (Fin.natAdd m i)
  parPos i := .input (Fin.castAdd m i)
  parNeg i := .input (Fin.natAdd m i)

/-- Empty bundle with `0` blocks. -/
private def emptyBundle (m : ℕ) : BlockBundle m 0 where
  size := 0
  program := .empty
  linCount := 0
  offset := 0
  linPos := Fin.elim0
  linNeg := Fin.elim0
  parPos := Fin.elim0
  parNeg := Fin.elim0

/-- Dual-rail input feed wiring `k` embedded coordinates of `Fin m` into a `BlockBundle m r`. -/
private def blockFeed {m r k : ℕ} (B : BlockBundle m r) (emb : Fin k → Fin m) :
    Fin (k + k) → Wire (m + m) B.size :=
  fun i => .input (Fin.addCases (fun j => Fin.castAdd m (emb j))
    (fun j => Fin.natAdd m (emb j)) i)

/-- Append one block sub-network `N : DualParityNet k` reading coordinates via `emb : Fin k → Fin m`
into a `BlockBundle m r`. -/
private def mergeBlockStep {m r k : ℕ} (B : BlockBundle m r) (N : DualParityNet k)
    (emb : Fin k → Fin m) : BlockBundle m (r + 1) where
  size := B.size + N.size
  program := B.program.append (blockFeed B emb) N.program
  linCount := B.linCount + N.linCount
  offset := B.offset + N.offset
  linPos := Fin.append (fun u => (B.linPos u).castAdd N.size)
    (fun v => Program.appendedWire (blockFeed B emb) (N.linPos v))
  linNeg := Fin.append (fun u => (B.linNeg u).castAdd N.size)
    (fun v => Program.appendedWire (blockFeed B emb) (N.linNeg v))
  parPos := Fin.snoc (fun q => (B.parPos q).castAdd N.size)
    (Program.appendedWire (blockFeed B emb) N.parPos)
  parNeg := Fin.snoc (fun q => (B.parNeg q).castAdd N.size)
    (Program.appendedWire (blockFeed B emb) N.parNeg)

/-- Build the parallel bundle of the first `k` contiguous blocks of width `b` out of `m` bits,
calling `subNet (blockSizeAt m b q)` on each block `q < k`. -/
private def buildBlockBundlePrefix (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s) :
    (k : ℕ) → (k ≤ m ⌈/⌉ b) → BlockBundle m k
  | 0, _ => emptyBundle m
  | k + 1, hk =>
      mergeBlockStep (buildBlockBundlePrefix m b subNet k (by omega))
        (subNet (blockSizeAt m b k)) (fun j => ⟨k * b + j.val, block_index_lt j.isLt⟩)

/-- Computable parametric recursive zero-`NOT` dual-rail parity network: at depth `D = d + 3`,
partitions `m` bits into blocks of width `max 1 (blockSize (d + 3) m)`. -/
private def goldenRatioNetOfBlocks (blockSize : ℕ → ℕ → ℕ) : (D m : ℕ) → DualParityNet m
  | 0, m => closeBundle (inputBundle m)
  | 1, m => closeBundle (inputBundle m)
  | 2, m => closeBundle (inputBundle m)
  | d + 3, m =>
      let b := max 1 (blockSize (d + 3) m)
      closeBundle (buildBlockBundlePrefix m b
        (fun s => goldenRatioNetOfBlocks blockSize (d + 2) s) (m ⌈/⌉ b) le_rfl)

/-! ### Invariants of `closeBundle`, `mergeBlockStep`, and `goldenRatioNetOfBlocks` -/

/-- Semantic, depth, and structural invariant for a `BlockBundle m R` at linear depth `d`. -/
private structure BundleInv {m R : ℕ} (B : BlockBundle m R) (d : ℕ)
    (blockPar : BitString m → BitString R) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin B.linCount),
    B.program.trace interpretation (AltFormula.literals x) (B.linNeg u) =
      !B.program.trace interpretation (AltFormula.literals x) (B.linPos u)
  par_pos : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parPos q) = blockPar x q
  par_neg : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parNeg q) = !blockPar x q
  lin_weight : ∀ x : BitString m,
    weight (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u)) =
      2 * B.offset + weight (blockPar x)
  lin_depth : ∀ u : Fin B.linCount,
    B.program.wireDepths (B.linPos u) ≤ d ∧ B.program.wireDepths (B.linNeg u) ≤ d
  par_depth : ∀ q : Fin R,
    B.program.wireDepths (B.parPos q) ≤ d + 1 ∧ B.program.wireDepths (B.parNeg q) ≤ d + 1
  no_not : B.program.cost notCost = 0
  size_le_fanIn : B.size ≤ B.program.cost Op.arity
  offset_bound : 2 * B.offset + R ≤ B.linCount
  thresh_bound : ∀ g, ∃ r j, (B.program.lines g).op = .threshold r j ∧ j ≤ r + 1

/-- Semantic, depth, and structural invariant for a `DualParityNet m` at parity depth `D ≥ 2`. -/
private structure NetInv {m : ℕ} (N : DualParityNet m) (D : ℕ) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin N.linCount),
    N.program.trace interpretation (AltFormula.literals x) (N.linNeg u) =
      !N.program.trace interpretation (AltFormula.literals x) (N.linPos u)
  lin_weight : ∀ x : BitString m,
    weight (fun u => N.program.trace interpretation (AltFormula.literals x) (N.linPos u)) =
      2 * N.offset + (parity m x).toNat
  par_pos : ∀ x : BitString m,
    N.program.trace interpretation (AltFormula.literals x) N.parPos = parity m x
  par_neg : ∀ x : BitString m,
    N.program.trace interpretation (AltFormula.literals x) N.parNeg = !parity m x
  lin_depth : ∀ u : Fin N.linCount,
    N.program.wireDepths (N.linPos u) ≤ D - 1 ∧ N.program.wireDepths (N.linNeg u) ≤ D - 1
  par_depth :
    N.program.wireDepths N.parPos ≤ D ∧ N.program.wireDepths N.parNeg ≤ D
  no_not : N.program.cost notCost = 0
  size_le_fanIn : 1 ≤ m → N.size ≤ N.program.cost Op.arity
  size_le_fanIn_add_two : N.size ≤ N.program.cost Op.arity + 2
  offset_bound : 1 ≤ m → 2 * N.offset + 1 ≤ N.linCount
  thresh_bound : ∀ g, ∃ r j, (N.program.lines g).op = .threshold r j ∧ j ≤ r + 1
  parPos_isGate : ∃ g : Fin N.size, N.parPos = .gate g

private theorem closeBundle_cost {m R : ℕ} (B : BlockBundle m R) (c : Op → ℕ) :
    (closeBundle B).program.cost c =
      B.program.cost c +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (2 * (B.offset + j.val + 1)))) +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)))) +
      c (.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1)) +
      c (.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) + 1 - (2 * (R / 2) + 1))) := by
  dsimp only [closeBundle, BlockBundle.p1, BlockBundle.midLines, BlockBundle.topLines]
  rw [cost_appendLayer, cost_appendLayer, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem closeBundle_fanIn {m R : ℕ} (B : BlockBundle m R) :
    (closeBundle B).program.cost Op.arity =
      B.program.cost Op.arity + 2 * (R / 2) * B.linCount + 2 * (R + 2 * (R / 2)) := by
  rw [closeBundle_cost]
  simp only [Op.arity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem closeBundle_inv {m R d : ℕ} (hR : 1 ≤ m → 1 ≤ R) (B : BlockBundle m R)
    (blockPar : BitString m → BitString R)
    (hB : BundleInv B d blockPar)
    (hpar : ∀ x : BitString m, parity R (blockPar x) = parity m x) :
    NetInv (closeBundle B) (d + 2) := by
  have hb (x : BitString m) (j : Fin (R / 2)) :
      B.p1.trace interpretation (AltFormula.literals x) (B.bWire j) =
        Cslib.threshold B.linCount (2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u)) := by
    rw [BlockBundle.p1, BlockBundle.bWire, trace_appendLayer_natAdd, BlockBundle.midLines,
      Fin.append_left]
    rfl
  have hnb (x : BitString m) (j : Fin (R / 2)) :
      B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j) =
        Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1))
          (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linNeg u)) := by
    rw [BlockBundle.p1, BlockBundle.nbWire, trace_appendLayer_natAdd, BlockBundle.midLines,
      Fin.append_right]
    rfl
  have hnb_eq (x : BitString m) (j : Fin (R / 2)) :
      B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j) =
        !B.p1.trace interpretation (AltFormula.literals x) (B.bWire j) := by
    rw [hnb, hb, threshold_dual (hB.lin_dual x)]
  have hlin1_dual (x : BitString m) (u : Fin (R + (R / 2 + R / 2))) :
      B.p1.trace interpretation (AltFormula.literals x) (B.linNeg1 u) =
        !B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u) := by
    induction u using Fin.addCases with
    | left q => simp only [BlockBundle.linNeg1, BlockBundle.linPos1, BlockBundle.p1,
        Fin.append_left, trace_appendLayer_castAdd, hB.par_neg, hB.par_pos]
    | right u => induction u using Fin.addCases <;>
        simp only [BlockBundle.linNeg1, BlockBundle.linPos1, Fin.append_right, Fin.append_left,
          hnb_eq, Bool.not_not]
  have hlin1_weight (x : BitString m) :
      weight (fun u => B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u)) =
        2 * (R / 2) + (parity m x).toNat := by
    have hleft : (fun q => B.p1.trace interpretation (AltFormula.literals x)
        ((B.parPos q).castAdd (R / 2 + R / 2))) = blockPar x :=
      funext fun q => (trace_appendLayer_castAdd _ _ _ _ _).trans (hB.par_pos x q)
    change weight (B.p1.trace interpretation (AltFormula.literals x) ∘ B.linPos1) = _
    rw [BlockBundle.linPos1, Fin.comp_append, Fin.comp_append]
    simpa only [Function.comp_def, hleft, hnb, hpar x] using
      weight_linearized_parity (hB.lin_dual x) (hB.lin_weight x)
  have hlin1_depth (u : Fin (R + (R / 2 + R / 2))) :
      B.p1.wireDepths (B.linPos1 u) ≤ d + 1 ∧ B.p1.wireDepths (B.linNeg1 u) ≤ d + 1 := by
    induction u using Fin.addCases with
    | left q => simpa only [BlockBundle.linPos1, BlockBundle.linNeg1, BlockBundle.p1,
        Fin.append_left, wireDepths_appendLayer_castAdd] using hB.par_depth q
    | right u =>
      induction u using Fin.addCases <;>
        simp only [BlockBundle.linPos1, BlockBundle.linNeg1, BlockBundle.p1, BlockBundle.bWire,
          BlockBundle.nbWire, BlockBundle.midLines, Fin.append_right, Fin.append_left,
          wireDepths_appendLayer_natAdd, Line.depth_le_add_one_iff] <;>
        exact ⟨fun a => (hB.lin_depth a).2, fun a => (hB.lin_depth a).1⟩
  have hfan := closeBundle_fanIn B
  have hsize := hB.size_le_fanIn
  dsimp only [closeBundle] at hfan
  exact
    { lin_dual := fun x u => by
        simpa only [closeBundle, trace_appendLayer_castAdd] using hlin1_dual x u
      lin_weight := fun x =>
        (congrArg weight (funext fun u =>
          trace_appendLayer_castAdd B.p1 B.topLines _ _ (B.linPos1 u))).trans (hlin1_weight x)
      par_pos := fun x => by
        simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_zero, interpretation_threshold, Cslib.threshold_apply, hlin1_weight]
        cases parity m x <;> simp
      par_neg := fun x => by
        simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_one, Matrix.cons_val_zero, interpretation_threshold]
        rw [threshold_dual (hlin1_dual x), Cslib.threshold_apply, hlin1_weight x]
        cases parity m x <;> simp
      lin_depth := fun u =>
        ⟨(wireDepths_appendLayer_castAdd ..).trans_le (hlin1_depth u).1,
         (wireDepths_appendLayer_castAdd ..).trans_le (hlin1_depth u).2⟩
      par_depth := by
        simp only [closeBundle, wireDepths_appendLayer_natAdd, BlockBundle.topLines,
          Matrix.cons_val_zero, Matrix.cons_val_one, Line.depth_le_add_one_iff]
        exact ⟨fun a => (hlin1_depth a).1, fun a => (hlin1_depth a).2⟩
      no_not := by simp [closeBundle_cost, hB.no_not, notCost]
      size_le_fanIn := fun hm => by
        have := hR hm
        dsimp only [closeBundle]; omega
      size_le_fanIn_add_two := by dsimp only [closeBundle]; omega
      offset_bound := fun hm => by
        have := hR hm
        dsimp only [closeBundle]; omega
      thresh_bound := forall_op_appendLayer
        (P := fun op : Op => ∃ r j, op = .threshold r j ∧ j ≤ r + 1) B.p1 B.topLines
        (forall_op_appendLayer (P := fun op : Op => ∃ r j, op = .threshold r j ∧ j ≤ r + 1)
          B.program B.midLines hB.thresh_bound fun j =>
          Fin.addCases
            (fun j => ⟨B.linCount, 2 * (B.offset + j.val + 1),
              congrArg Line.op (Fin.append_left ..),
              by linarith [hB.offset_bound, j.isLt, Nat.mul_div_le R 2]⟩)
            (fun j => ⟨B.linCount, B.linCount + 1 - 2 * (B.offset + j.val + 1),
              congrArg Line.op (Fin.append_right ..), by omega⟩) j)
        (fun j => by
          dsimp only [BlockBundle.topLines]
          fin_cases j <;> exact ⟨_, _, rfl, by omega⟩)
      parPos_isGate := ⟨Fin.natAdd (B.size + (R / 2 + R / 2)) 0, rfl⟩ }

private theorem inputBundle_inv (m : ℕ) :
    BundleInv (inputBundle m) 0 (fun x => x) where
  lin_dual x u :=
    (Fin.append_right x (fun i => !x i) u).trans
      (congrArg (!·) (Fin.append_left x (fun i => !x i) u).symm)
  par_pos x q := Fin.append_left x (fun i => !x i) q
  par_neg x q := Fin.append_right x (fun i => !x i) q
  lin_weight x := by
    change weight (fun u : Fin m => AltFormula.literals x (Fin.castAdd m u)) = 2 * 0 + weight x
    rw [Nat.mul_zero, Nat.zero_add]
    exact congrArg weight (funext fun u => Fin.append_left x (fun i => !x i) u)
  lin_depth _ := ⟨le_rfl, le_rfl⟩
  par_depth _ := ⟨Nat.zero_le 1, Nat.zero_le 1⟩
  no_not := rfl
  size_le_fanIn := le_rfl
  offset_bound := by simp [inputBundle]
  thresh_bound g := g.elim0

private theorem emptyBundle_inv (m d : ℕ) :
    BundleInv (emptyBundle m) d (fun _ => Fin.elim0) where
  lin_dual _ u := u.elim0
  par_pos _ q := q.elim0
  par_neg _ q := q.elim0
  lin_weight _ := by
    dsimp only [emptyBundle]
    rw [Nat.mul_zero, Nat.zero_add]
    exact congrArg weight (funext fun u => u.elim0)
  lin_depth u := u.elim0
  par_depth q := q.elim0
  no_not := rfl
  size_le_fanIn := le_rfl
  offset_bound := le_rfl
  thresh_bound g := g.elim0

private theorem mergeBlockStep_inv {m r k d : ℕ} (hk : 1 ≤ k) (B : BlockBundle m r)
    (N : DualParityNet k) (emb : Fin k → Fin m) (blockPar : BitString m → BitString r)
    (hB : BundleInv B d blockPar) (hN : NetInv N (d + 1)) :
    BundleInv (mergeBlockStep B N emb) d
      (fun x => Fin.snoc (blockPar x) (parity k (x ∘ emb))) := by
  have htrace_N (x : BitString m) (w : Wire (k + k) N.size) :
      (B.program.append (blockFeed B emb) N.program).trace interpretation (AltFormula.literals x)
          (Program.appendedWire (blockFeed B emb) w) =
        N.program.trace interpretation (AltFormula.literals (x ∘ emb)) w := by
    rw [Program.trace_append_appendedWire]
    congr 1
    funext i
    induction i using Fin.addCases <;>
      simp only [blockFeed, Fin.addCases_left, Fin.addCases_right, Program.trace, Wire.elim_input,
        AltFormula.literals, Fin.append_left, Fin.append_right, Function.comp_apply]
  have hdepth_N (w : Wire (k + k) N.size) :
      (B.program.append (blockFeed B emb) N.program).wireDepths
          (Program.appendedWire (blockFeed B emb) w) ≤ N.program.wireDepths w := by
    simpa only [Nat.add_zero] using
      Program.wireDepths_append_appendedWire_le B.program (blockFeed B emb) (D := 0)
        (fun _ => le_rfl) N.program w
  exact
    { lin_dual := fun x u => by
        induction u using Fin.addCases <;>
          simp only [mergeBlockStep, Fin.append_left, Fin.append_right,
            Program.trace_append_castAdd, htrace_N, hB.lin_dual, hN.lin_dual]
      par_pos := fun x q => by
        induction q using Fin.lastCases <;>
          simp only [mergeBlockStep, Fin.snoc_last, Fin.snoc_castSucc,
            Program.trace_append_castAdd, htrace_N, hB.par_pos, hN.par_pos]
      par_neg := fun x q => by
        induction q using Fin.lastCases <;>
          simp only [mergeBlockStep, Fin.snoc_last, Fin.snoc_castSucc,
            Program.trace_append_castAdd, htrace_N, hB.par_neg, hN.par_neg]
      lin_weight := fun x => by
        change weight (fun u : Fin (B.linCount + N.linCount) =>
            (B.program.append (blockFeed B emb) N.program).trace interpretation
              (AltFormula.literals x) (Fin.append (fun u => (B.linPos u).castAdd N.size)
                (fun v => Program.appendedWire (blockFeed B emb) (N.linPos v)) u)) =
          2 * (B.offset + N.offset) + weight (Fin.snoc (blockPar x) (parity k (x ∘ emb)))
        rw [weight_eq_sum_toNat, Fin.sum_univ_add (a := B.linCount) (b := N.linCount)]
        simp only [Fin.append_left, Fin.append_right, Program.trace_append_castAdd, htrace_N,
          ← weight_eq_sum_toNat, hB.lin_weight, hN.lin_weight, weight_snoc]
        omega
      lin_depth := fun u => by
        induction u using Fin.addCases with
        | left u => simpa only [mergeBlockStep, Fin.append_left,
            Program.wireDepths_append_castAdd] using hB.lin_depth u
        | right v =>
          simp only [mergeBlockStep, Fin.append_right]
          exact ⟨(hdepth_N _).trans (hN.lin_depth v).1, (hdepth_N _).trans (hN.lin_depth v).2⟩
      par_depth := fun q => by
        induction q using Fin.lastCases with
        | last =>
          simp only [mergeBlockStep, Fin.snoc_last]
          exact ⟨(hdepth_N _).trans hN.par_depth.1, (hdepth_N _).trans hN.par_depth.2⟩
        | cast q => simpa only [mergeBlockStep, Fin.snoc_castSucc,
            Program.wireDepths_append_castAdd] using hB.par_depth q
      no_not := by simp only [mergeBlockStep, Program.cost_append, hB.no_not, hN.no_not]
      size_le_fanIn := by
        simpa only [mergeBlockStep, Program.cost_append] using
          Nat.add_le_add hB.size_le_fanIn (hN.size_le_fanIn hk)
      offset_bound := by
        have := hB.offset_bound
        have := hN.offset_bound hk
        dsimp only [mergeBlockStep]
        omega
      thresh_bound := fun g => by
        induction g using Fin.addCases <;>
          simp only [mergeBlockStep, Program.lines_append_castAdd, Program.lines_append_natAdd,
            Line.mapWires_op, hB.thresh_bound, hN.thresh_bound] }

private theorem buildBlockBundlePrefix_linCount (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s) :
    ∀ (k : ℕ) (hk : k ≤ m ⌈/⌉ b),
      (buildBlockBundlePrefix m b subNet k hk).linCount =
        ∑ q ∈ range k, (subNet (blockSizeAt m b q)).linCount
  | 0, _ => rfl
  | k + 1, hk =>
      (congrArg (· + _) (buildBlockBundlePrefix_linCount m b subNet k (by omega))).trans
        (sum_range_succ _ k).symm

private theorem buildBlockBundlePrefix_cost (m b : ℕ) (subNet : ∀ s : ℕ, DualParityNet s)
    (c : signature.Op → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m ⌈/⌉ b),
      (buildBlockBundlePrefix m b subNet k hk).program.cost c =
        ∑ q ∈ range k, (subNet (blockSizeAt m b q)).program.cost c
  | 0, _ => rfl
  | k + 1, hk =>
      (Program.cost_append (σ := signature) _ _ _ c).trans <|
        (congrArg (· + _) (buildBlockBundlePrefix_cost m b subNet c k (by omega))).trans
          (sum_range_succ _ k).symm

private theorem buildBlockBundlePrefix_inv {m b d : ℕ} (hb : 1 ≤ b)
    (subNet : ∀ s : ℕ, DualParityNet s) (hsub : ∀ s : ℕ, NetInv (subNet s) (d + 1)) :
    ∀ (k : ℕ) (hk : k ≤ m ⌈/⌉ b),
      BundleInv (buildBlockBundlePrefix m b subNet k hk) d
        (fun x q => parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩)
  | 0, _ => by
      dsimp only [buildBlockBundlePrefix]
      convert emptyBundle_inv m d using 1
  | k + 1, hk => by
      dsimp only [buildBlockBundlePrefix]
      convert mergeBlockStep_inv (blockSizeAt_pos (m := m) (q := k) hb (by omega)) _ _ _ _
        (buildBlockBundlePrefix_inv (m := m) (b := b) hb subNet hsub k (by omega)) (hsub _) using 1
      funext x q
      induction q using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> rfl

private theorem goldenRatioNetOfBlocks_inv (blockSize : ℕ → ℕ → ℕ) :
    ∀ (D m : ℕ), NetInv (goldenRatioNetOfBlocks blockSize D m) (max 2 D)
  | 0, m | 1, m | 2, m =>
      closeBundle_inv (d := 0) id (inputBundle m) id (inputBundle_inv m) (fun _ => rfl)
  | d + 3, m => by
      set b := max 1 (blockSize (d + 3) m)
      have hb : 1 ≤ b := le_max_left _ _
      have hR : 1 ≤ m → 1 ≤ m ⌈/⌉ b := fun hm =>
        Nat.pos_of_mul_pos_right (lt_of_lt_of_le hm (Nat.le_ceilDiv_mul (by omega)))
      have hB := buildBlockBundlePrefix_inv (d := d + 1) hb _
        (fun s => by simpa only [Nat.max_eq_right (by omega : 2 ≤ d + 2)] using
          goldenRatioNetOfBlocks_inv blockSize (d + 2) s) (m ⌈/⌉ b) le_rfl
      rw [show max 2 (d + 3) = d + 1 + 2 by omega]
      exact closeBundle_inv (d := d + 1) hR _ _ hB fun x => (parity_eq_parity_blocks hb x).symm

private theorem goldenRatioNetOfBlocks_fanIn_succ (blockSize : ℕ → ℕ → ℕ) (d m : ℕ) :
    let b := max 1 (blockSize (d + 3) m)
    let R := m ⌈/⌉ b
    (goldenRatioNetOfBlocks blockSize (d + 3) m).program.cost Op.arity =
      (∑ q ∈ range R,
        (goldenRatioNetOfBlocks blockSize (d + 2) (blockSizeAt m b q)).program.cost Op.arity) +
      2 * (R / 2) *
        (∑ q ∈ range R, (goldenRatioNetOfBlocks blockSize (d + 2) (blockSizeAt m b q)).linCount) +
      2 * (R + 2 * (R / 2)) := by
  simp only [goldenRatioNetOfBlocks, closeBundle_fanIn, buildBlockBundlePrefix_cost,
    buildBlockBundlePrefix_linCount]

private theorem depth_goldenRatioNetOfBlocks_toParityCircuit_le (blockSize : ℕ → ℕ → ℕ)
    {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    (goldenRatioNetOfBlocks blockSize D m).toParityCircuit.depth ≤ D :=
  (Circuit.depth_le_iff _).2 fun _ =>
    (goldenRatioNetOfBlocks_inv blockSize D m).par_depth.1.trans_eq (Nat.max_eq_right hD)

/-! ### Optimal Fibonacci block-size schedule and exact wire recurrence -/

/-- Block-size exponent `β_D = (F_D - 1) / (F_{D+1} - 1)` for depth `D ≥ 3`. -/
private noncomputable def fibBeta (D : ℕ) : ℝ :=
  ((Nat.fib D : ℝ) - 1) / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Linear-width exponent `κ_D = F_{D-1} / (F_{D+1} - 1)`. -/
private noncomputable def fibKappa (D : ℕ) : ℝ :=
  (Nat.fib (D - 1) : ℝ) / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Excess wire exponent `ε_D = 1 / (F_{D+1} - 1)`. -/
private noncomputable def fibEps (D : ℕ) : ℝ :=
  1 / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Optimal Fibonacci block-size schedule `b = max 1 ⌊m ^ β_D⌋₊`. -/
private noncomputable def fibBlockSize (D m : ℕ) : ℕ :=
  max 1 ⌊(m : ℝ) ^ fibBeta D⌋₊

private theorem fibKappa_two : fibKappa 2 = 1 := by
  norm_num [fibKappa, Nat.fib_add_two]

private theorem fibEps_two : fibEps 2 = 1 := by
  norm_num [fibEps, Nat.fib_add_two]

private theorem fibBeta_nonneg {D : ℕ} (hD : 3 ≤ D) : 0 ≤ fibBeta D :=
  div_nonneg (fib_sub_one_pos hD).le (fib_sub_one_pos (by omega)).le

private theorem fibKappa_nonneg {D : ℕ} (hD : 2 ≤ D) : 0 ≤ fibKappa D :=
  div_nonneg (Nat.cast_nonneg _) (fib_sub_one_pos (by omega)).le

private theorem fibEps_nonneg {D : ℕ} (hD : 2 ≤ D) : 0 ≤ fibEps D :=
  div_nonneg zero_le_one (fib_sub_one_pos (by omega)).le

private theorem one_sub_fibBeta {D : ℕ} (hD : 3 ≤ D) :
    1 - fibBeta D = fibKappa D := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 3 := ⟨D - 3, by omega⟩
  have hfib : (Nat.fib (k + 3 + 1) : ℝ) = Nat.fib (k + 3 - 1) + Nat.fib (k + 3) := by
    exact_mod_cast Nat.fib_add_two (n := k + 2)
  rw [fibBeta, fibKappa, one_sub_div (fib_sub_one_pos (by omega)).ne', hfib]
  ring

private theorem fibBeta_mul_fibEps (k : ℕ) :
    fibBeta (k + 3) * fibEps (k + 2) = fibEps (k + 3) := by
  rw [fibBeta, fibEps, fibEps, mul_comm, div_mul_div_cancel₀ (fib_sub_one_pos (by omega)).ne']

private theorem two_mul_one_sub_fibBeta_add_mul_fibKappa (k : ℕ) :
    2 * (1 - fibBeta (k + 3)) + fibBeta (k + 3) * fibKappa (k + 2) = 1 + fibEps (k + 3) := by
  have h1 : (Nat.fib (k + 3) : ℝ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := k + 1)
  have h2 : (Nat.fib (k + 4) : ℝ) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
    exact_mod_cast Nat.fib_add_two (n := k + 2)
  rw [one_sub_fibBeta (by omega), fibBeta, fibKappa, fibKappa, fibEps,
    show k + 3 - 1 = k + 2 from rfl, show k + 2 - 1 = k + 1 from rfl,
    show k + 2 + 1 = k + 3 from rfl, show k + 3 + 1 = k + 4 from rfl,
    mul_div_assoc', mul_comm (((Nat.fib (k + 3) : ℝ) - 1) / _),
    div_mul_div_cancel₀ (fib_sub_one_pos (by omega)).ne', ← add_div,
    one_add_div (fib_sub_one_pos (by omega)).ne']
  congr 1
  linarith

private theorem fibBlockSize_bounds {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    1 ≤ fibBlockSize D m ∧
      (fibBlockSize D m : ℝ) ≤ (m : ℝ) ^ fibBeta D ∧
      (m : ℝ) ^ fibBeta D ≤ 2 * (fibBlockSize D m : ℝ) := by
  have hf : 1 ≤ ⌊(m : ℝ) ^ fibBeta D⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hm) (fibBeta_nonneg hD))
  have hbeq : fibBlockSize D m = ⌊(m : ℝ) ^ fibBeta D⌋₊ := max_eq_right hf
  refine ⟨hbeq ▸ hf, hbeq ▸ Nat.floor_le (by positivity), ?_⟩
  rw [hbeq]
  cast_linarith [Nat.lt_floor_add_one ((m : ℝ) ^ fibBeta D), hf]

private theorem blockSizeAt_rpow_le {m b q : ℕ} {β e : ℝ}
    (hb_le : (b : ℝ) ≤ (m : ℝ) ^ β) (he : 0 ≤ e) :
    (blockSizeAt m b q : ℝ) ^ e ≤ (m : ℝ) ^ (β * e) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.2 (min_le_left _ _)).trans hb_le) he

private theorem ceilDiv_fibBlockSize_le {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    ((m ⌈/⌉ fibBlockSize D m : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa D := by
  obtain ⟨hb1, _, hpow⟩ := fibBlockSize_bounds hD hm
  set b := fibBlockSize D m
  have hmb : (m : ℝ) ≤ 2 * (m : ℝ) ^ fibKappa D * (b : ℝ) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 - fibBeta D) * (m : ℝ) ^ fibBeta D := by
            rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      _ ≤ (m : ℝ) ^ fibKappa D * (2 * (b : ℝ)) :=
            one_sub_fibBeta hD ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * (m : ℝ) ^ fibKappa D * (b : ℝ) := by ring
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ fibKappa D :=
    Real.one_le_rpow (by exact_mod_cast hm) (fibKappa_nonneg (by omega))
  have hR : ((m ⌈/⌉ b : ℕ) : ℝ) * b ≤ m + b := by
    exact_mod_cast (Nat.ceilDiv_mul_lt (a := m) (by omega : 0 < b)).le
  exact le_of_mul_le_mul_right (by nlinarith) (by positivity : (0 : ℝ) < b)

/-- Non-inductive linear-layer width bound `linCount ≤ 6 * m ^ κ_D` for all `D ≥ 2`, `m ≥ 1`. -/
private theorem linCount_goldenRatioNet_le {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ((goldenRatioNetOfBlocks fibBlockSize D m).linCount : ℝ) ≤ 6 * (m : ℝ) ^ fibKappa D := by
  match D with
  | 0 | 1 => omega
  | 2 =>
    simp only [goldenRatioNetOfBlocks, closeBundle, inputBundle, fibKappa_two, Real.rpow_one]
    cast_linarith [Nat.div_mul_le_self m 2]
  | d + 3 =>
    have hR := ceilDiv_fibBlockSize_le (D := d + 3) (by omega) hm
    simp only [goldenRatioNetOfBlocks, closeBundle,
      max_eq_right (fibBlockSize_bounds (D := d + 3) (by omega) hm).1]
    cast_linarith [Nat.div_mul_le_self (m ⌈/⌉ fibBlockSize (d + 3) m) 2]

/-- Wire count upper bound for `goldenRatioNetOfBlocks fibBlockSize`:
`W(D, m) ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1))` for all `D ≥ 2` and `m ≥ 1`. -/
private theorem totalFanIn_goldenRatioNet_le {D : ℕ} (hD : 2 ≤ D) :
    ∀ {m : ℕ}, 1 ≤ m →
      ((goldenRatioNetOfBlocks fibBlockSize D m).program.cost Op.arity : ℝ) ≤
        66 * (D : ℝ) * (m : ℝ) ^ (1 + fibEps D) := by
  induction D, hD using Nat.le_induction with
  | base =>
    intro m hm
    rw [fibEps_two, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hfan : (goldenRatioNetOfBlocks fibBlockSize 2 m).program.cost Op.arity =
        2 * (m / 2) * m + 2 * (m + 2 * (m / 2)) := by
      simpa [goldenRatioNetOfBlocks, inputBundle] using closeBundle_fanIn (inputBundle m)
    rw [hfan]
    have := Nat.div_mul_le_self m 2
    cast_nlinarith
  | succ d hd ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    obtain ⟨hb1, hb_le, _⟩ := fibBlockSize_bounds (D := k + 3) (by omega) hm
    have hfan := goldenRatioNetOfBlocks_fanIn_succ fibBlockSize k m
    dsimp only at hfan
    rw [max_eq_right hb1] at hfan
    set b := fibBlockSize (k + 3) m
    set R := m ⌈/⌉ b
    set subNet := goldenRatioNetOfBlocks fibBlockSize (k + 2)
    have hR_bound : (R : ℝ) ≤ 3 * (m : ℝ) ^ fibKappa (k + 3) :=
      ceilDiv_fibBlockSize_le (D := k + 3) (by omega) hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have h2T : 2 * ((R / 2 : ℕ) : ℝ) ≤ R := by cast_linarith [Nat.div_mul_le_self R 2]
    have hterm1 : ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).program.cost Op.arity : ℝ) ≤
        66 * ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps (k + 3)) := by
      have hsum_mq : ∑ q ∈ range R, (blockSizeAt m b q : ℝ) = m := by
        exact_mod_cast (show ∑ q ∈ range R, blockSizeAt m b q = m by
          simpa [min_eq_left (show m ≤ R * b from Nat.le_ceilDiv_mul (by omega))] using
            sum_range_blockSizeAt_eq m b R (fun _ => (1 : ℕ)))
      calc _ ≤ ∑ q ∈ range R,
              66 * ((k + 2 : ℕ) : ℝ) * (blockSizeAt m b q : ℝ) * (m : ℝ) ^ fibEps (k + 3) :=
            Finset.sum_le_sum fun q hq => by
              have hpos := blockSizeAt_pos hb1 (mem_range.mp hq)
              have hih := ih hpos
              rw [Real.rpow_add (by positivity : (0 : ℝ) < _), Real.rpow_one] at hih
              have hpow : (blockSizeAt m b q : ℝ) ^ fibEps (k + 2) ≤ (m : ℝ) ^ fibEps (k + 3) := by
                simpa only [fibBeta_mul_fibEps k] using
                  blockSizeAt_rpow_le (q := q) hb_le (fibEps_nonneg hd)
              nlinarith [mul_le_mul_of_nonneg_left hpow
                (by positivity : (0 : ℝ) ≤ 66 * ((k + 2 : ℕ) : ℝ) * blockSizeAt m b q)]
        _ = 66 * ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (1 + fibEps (k + 3)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_mq, Real.rpow_add hm0, Real.rpow_one]
            ring
    have hterm2 : 2 * ((R / 2 : ℕ) : ℝ) *
          ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ) ≤
        54 * (m : ℝ) ^ (1 + fibEps (k + 3)) := by
      have hsumK : ∑ q ∈ range R, ((subNet (blockSizeAt m b q)).linCount : ℝ) ≤
          R * (6 * (m : ℝ) ^ (fibBeta (k + 3) * fibKappa (k + 2))) := by
        simpa only [Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (range R) _ _ fun q hq =>
            (linCount_goldenRatioNet_le hd (blockSizeAt_pos hb1 (mem_range.mp hq))).trans
              (mul_le_mul_of_nonneg_left
                (blockSizeAt_rpow_le (q := q) hb_le (fibKappa_nonneg hd)) (by norm_num))
      calc _ ≤ (3 * (m : ℝ) ^ fibKappa (k + 3)) * ((3 * (m : ℝ) ^ fibKappa (k + 3)) *
              (6 * (m : ℝ) ^ (fibBeta (k + 3) * fibKappa (k + 2)))) :=
            mul_le_mul (h2T.trans hR_bound)
              (hsumK.trans (mul_le_mul_of_nonneg_right hR_bound (by positivity)))
              (by positivity) (by positivity)
        _ = 54 * ((m : ℝ) ^ (1 - fibBeta (k + 3)) * (m : ℝ) ^ (1 - fibBeta (k + 3)) *
              (m : ℝ) ^ (fibBeta (k + 3) * fibKappa (k + 2))) := by
            rw [one_sub_fibBeta (by omega)]
            ring
        _ = 54 * (m : ℝ) ^ (1 + fibEps (k + 3)) := by
            rw [← Real.rpow_add hm0, ← Real.rpow_add hm0, ← two_mul,
              two_mul_one_sub_fibBeta_add_mul_fibKappa k]
    have hterm3 : 2 * ((R : ℝ) + 2 * ((R / 2 : ℕ) : ℝ)) ≤ 12 * (m : ℝ) ^ (1 + fibEps (k + 3)) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
        (show fibKappa (k + 3) ≤ 1 + fibEps (k + 3) by
          rw [← one_sub_fibBeta (by omega)]
          linarith [fibBeta_nonneg (D := k + 3) (by omega), fibEps_nonneg (D := k + 3) (by omega)])
      linarith
    have hfan' := congrArg (Nat.cast (R := ℝ)) hfan
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hfan'
    rw [show k + 2 + 1 = k + 3 from rfl, hfan',
      show ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 from Nat.cast_succ (k + 2)]
    linarith

/-- **Golden-ratio all-depth unweighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m ≥ 1`, there is a `Threshold.signature` circuit computing
`parity m` with threshold depth (`depthWith thresholdCost`) at most `D`, unweighted depth at most
`D + 1`, total incoming wire count (`Circuit.totalFanIn`) at most
`67 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, and gate count at most its total wire count.

Compared with Paturi–Saks Theorem 1, this formalization holds for all `D ≥ 2` (without a
`D = O(log log m)` cutoff), uses unweighted positive threshold gates with Layer-0 negations
(instead of `O(log m)`-bit integer weights), carries an explicit `67 * D` factor and exact
Fibonacci excess `1 / (F_{D+1} - 1)` (cf. `inv_fib_sub_one_le_goldenRatio_pow`), and certifies
`C.size ≤ C.totalFanIn` rather than a separate `O(m)` node bound. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depthWith thresholdCost ≤ D ∧
      C.depth ≤ D + 1 ∧
      (C.totalFanIn : ℝ) ≤
        67 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ C.totalFanIn := by
  let net := goldenRatioNetOfBlocks fibBlockSize D m
  let C := net.toParityCircuit.comp (dualInputCircuit m)
  have hinv := goldenRatioNetOfBlocks_inv fibBlockSize D m
  have hnet_d : net.toParityCircuit.depth ≤ D :=
    depth_goldenRatioNetOfBlocks_toParityCircuit_le fibBlockSize hD m
  have hfan : C.totalFanIn = m + net.program.cost Op.arity := by
    simp only [C, Circuit.totalFanIn_comp, totalFanIn_dualInputCircuit]
    rfl
  refine ⟨C, fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, dualInputCircuit, Circuit.eval_append,
      Circuit.eval_pi, single_apply]
    exact hinv.par_pos x
  · have hnet_dw :=
      (Circuit.depthWith_le_depth (σ := signature) thresholdCost_le_one _).trans hnet_d
    circuit_bound [C, depthWith_dualInputCircuit, hnet_dw]
  · circuit_bound [C, depth_dualInputCircuit_le, hnet_d]
  · rw [hfan, Nat.cast_add]
    have hnet := totalFanIn_goldenRatioNet_le hD hm
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ (1 + fibEps D) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hm : (1 : ℝ) ≤ m)
        (by linarith [fibEps_nonneg hD] : (1 : ℝ) ≤ 1 + fibEps D)
    have hpow_nn : (0 : ℝ) ≤ (m : ℝ) ^ (1 + fibEps D) := by positivity
    change (m : ℝ) + (net.program.cost Op.arity : ℝ) ≤ 67 * (D : ℝ) * (m : ℝ) ^ (1 + fibEps D)
    cast_nlinarith
  · rw [hfan]
    simpa only [C, DualParityNet.toParityCircuit, Circuit.size_comp, size_dualInputCircuit] using
      Nat.add_le_add_left (hinv.size_le_fanIn hm) m

end Threshold

/-! ### Signed-input compilation into `WeightedThreshold.signature` (exact depth `≤ D`) -/

namespace WeightedThreshold

open Cslib.Circuits

/-- Predicate testing whether a wire of a dual-rail `(m + m)`-input program reads a negated input
coordinate (`Fin.natAdd m i`, i.e. index `≥ m`). -/
private def isNegInput {m g : ℕ} : Wire (m + m) g → Bool
  | .input idx => Fin.addCases (fun _ => false) (fun _ => true) idx
  | .gate _ => false

/-- Collapse a dual-rail wire on `m + m` inputs `(x, !x)` onto its underlying `m`-input wire. -/
private def collapseWire {m g : ℕ} : Wire (m + m) g → Wire m g
  | .input idx => .input (Fin.addCases id id idx)
  | .gate k => .gate k

/-- Translate one `Threshold` line on `m + m` dual-rail inputs into a `WeightedThreshold` line on
`m` inputs, assigning weight `-1` (and shifting the threshold by `-1`) to negated input wires. -/
private def toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g) :
    Line signature m g :=
  match line with
  | ⟨.not, wires⟩ =>
      ⟨ofThresholdOp .not, fun a => collapseWire (wires a)⟩
  | ⟨.threshold r j, wires⟩ =>
      let negCount : ℕ := #{a : Fin r | isNegInput (wires a) = true}
      let op : Op :=
        { arity := r
          weight := fun a => if isNegInput (wires a) then (-1 : ℝ) else 1
          threshold := (j : ℝ) - (negCount : ℝ) }
      ⟨op, fun a => collapseWire (wires a)⟩

private def toWeightedSignedProgram {m : ℕ} :
    {g : ℕ} → Program Threshold.signature (m + m) g → Program signature m g
  | _, .empty => .empty
  | _, .gate p line => (toWeightedSignedProgram p).gate (toWeightedSignedLine line)

/-- Eliminate Layer-0 input negations from any zero-`.not` `Threshold` circuit on `m + m` dual-rail
inputs by compiling to `WeightedThreshold.signature` on `m` inputs with `±1` input weights. -/
private def toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    Circuit signature m k :=
  ⟨toWeightedSignedProgram c.program, fun o => collapseWire (c.outputs o)⟩

private theorem signed_term_eq {m g : ℕ} (x : BitString m) (z : Fin g → Bool)
    (w : Wire (m + m) g) :
    (if isNegInput w = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire w)).toNat : ℝ) =
      ((Wire.elim (AltFormula.literals x) z w).toNat : ℝ) -
        if isNegInput w = true then 1 else 0 := by
  cases w with
  | gate _ => simp [isNegInput, collapseWire]
  | input idx =>
    induction idx using Fin.addCases with
    | left i => simp [isNegInput, collapseWire, AltFormula.literals]
    | right i =>
      simp only [isNegInput, collapseWire, Fin.addCases_right, id_eq, ↓reduceIte,
        Wire.elim_input, AltFormula.literals, Fin.append_right]
      cases x i <;> norm_num

private theorem eval_toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g)
    (hnot : line.op ≠ .not) (x : BitString m) (z : Fin g → Bool) :
    (toWeightedSignedLine line).eval interpretation x z =
      line.eval Threshold.interpretation (AltFormula.literals x) z := by
  rcases line with ⟨_ | ⟨r, j⟩, wires⟩
  · exact (hnot rfl).elim
  · change decide ((j : ℝ) - (#{a : Fin r | isNegInput (wires a) = true} : ℝ) ≤
        ∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
          ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
      Cslib.threshold r j (fun a : Fin r => Wire.elim (AltFormula.literals x) z (wires a))
    simp only [Cslib.threshold_apply, signed_term_eq, Finset.sum_sub_distrib, Finset.sum_boole,
      weight_eq_sum_toNat, ← Nat.cast_sum]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, sub_le_sub_iff_right, Nat.cast_le]

private theorem eval_toWeightedSignedProgram {m : ℕ} {U : Type*}
    {I : Interpretation signature U} {J : Interpretation Threshold.signature U}
    {x : Fin m → U} {y : Fin (m + m) → U}
    (hstep : ∀ {k} (line : Line Threshold.signature (m + m) k) (z : Fin k → U),
      line.op ≠ .not → (toWeightedSignedLine line).eval I x z = line.eval J y z) :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g), p.cost Threshold.notCost = 0 →
      (toWeightedSignedProgram p).eval I x = p.eval J y
  | _, .empty, _ => funext fun k => k.elim0
  | _, .gate p line, hcost => by
    rw [Program.cost_gate] at hcost
    have hline : line.op ≠ .not := fun h => by simp [h, Threshold.notCost] at hcost
    have ih := eval_toWeightedSignedProgram hstep p (by omega)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [toWeightedSignedProgram, Program.eval_gate_last, Program.eval_gate_last, ih]
      exact hstep line _ hline
    | cast _ =>
      rw [toWeightedSignedProgram, Program.eval_gate_castSucc, Program.eval_gate_castSucc, ih]

private theorem cost_arity_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (toWeightedSignedProgram p).cost Op.arity = p.cost Threshold.Op.arity
  | _, .empty => rfl
  | _, .gate p ⟨.not, _⟩ => congrArg (· + 1) (cost_arity_toWeightedSignedProgram p)
  | _, .gate p ⟨.threshold r _, _⟩ => congrArg (· + r) (cost_arity_toWeightedSignedProgram p)

private theorem lines_toWeightedSignedProgram_spec {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (∀ i, ∃ r j, (p.lines i).op = .threshold r j ∧ j ≤ r + 1) →
      ∀ i,
        (∀ a, ((toWeightedSignedProgram p).lines i).op.weight a = 1 ∨
          ((toWeightedSignedProgram p).lines i).op.weight a = -1) ∧
        (∃ t : ℤ, ((toWeightedSignedProgram p).lines i).op.threshold = t ∧
          t.natAbs ≤ ((toWeightedSignedProgram p).lines i).op.arity + 1)
  | _, .empty, _, i => i.elim0
  | _, .gate p ⟨.not, _⟩, hspec, _ => by
    obtain ⟨_, _, hop, _⟩ := hspec (Fin.last _)
    simp [Program.lines_gate_last, Line.mapWires_op] at hop
  | _, .gate p ⟨.threshold r j, wires⟩, hspec, i => by
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨_, _, hop, hj⟩ := hspec (Fin.last _)
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      cases hop
      have hneg : #{a : Fin r | isNegInput (wires a) = true} ≤ r :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [toWeightedSignedProgram, Program.lines_gate_last]
      dsimp only [Line.mapWires, toWeightedSignedLine]
      refine ⟨fun a => by split_ifs <;> simp,
        ⟨(j : ℤ) - (#{a : Fin r | isNegInput (wires a) = true} : ℤ), ?_, by omega⟩⟩
      push_cast
      rfl
    | cast i =>
      rw [toWeightedSignedProgram, Program.lines_gate_castSucc]
      exact lines_toWeightedSignedProgram_spec p (fun k => by
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hspec k.castSucc) i

/-- **Golden-ratio all-depth weighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260–262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m : ℕ`, there is a `WeightedThreshold.signature` circuit computing
`parity m` with exact depth at most `D`, syntactic fan-in `totalFanIn` and active `wireCount` both
at most `66 * D * m ^ (1 + 1 / (F_{D+1} - 1))`, `size ≤ totalFanIn + 2`, syntactic per-slot weights
in `{-1, 1}`, and integer thresholds `t` with `|t| ≤ arity + 1`.

Compared with Paturi–Saks Theorem 1, this formalization holds for all `D ≥ 2` and `m : ℕ` (without
a `D = O(log log m)` cutoff), uses `±1` per-slot weights and integer thresholds under the
`≥ threshold` convention (parallel wires on duplicated `nbWire`/`bWire` slots merge to aggregated
`lineWeight = 2` in `wireCount`, instead of `O(log m)`-bit integer weights under strict `> 0`),
carries an explicit `66 * D` factor and exact Fibonacci excess `1 / (F_{D+1} - 1)` (cf.
`inv_fib_sub_one_le_goldenRatio_pow`), and certifies `size ≤ totalFanIn + 2` without a separate
`O(m)` node-count conjunct. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depth ≤ D ∧
      (C.totalFanIn : ℝ) ≤ 66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      (C.wireCount : ℝ) ≤ 66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ C.totalFanIn + 2 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1) := by
  have hinv := Threshold.goldenRatioNetOfBlocks_inv Threshold.fibBlockSize D m
  set net := Threshold.goldenRatioNetOfBlocks Threshold.fibBlockSize D m
  let C := toWeightedSigned net.toParityCircuit
  obtain ⟨g, hg⟩ := hinv.parPos_isGate
  have hfan_eq : C.totalFanIn = net.program.cost Threshold.Op.arity :=
    cost_arity_toWeightedSignedProgram net.program
  have hfan_le :
      (C.totalFanIn : ℝ) ≤ 66 * (D : ℝ) * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
    rw [hfan_eq]
    rcases eq_or_ne m 0 with rfl | hm0
    · suffices net.program.cost Threshold.Op.arity = 0 by
        rw [this, Nat.cast_zero]
        positivity
      suffices ∀ d, (Threshold.goldenRatioNetOfBlocks Threshold.fibBlockSize d 0).program.cost
          Threshold.Op.arity = 0 from this D
      rintro (_ | _ | _ | d) <;>
        simp [Threshold.goldenRatioNetOfBlocks, Threshold.closeBundle_fanIn,
          Threshold.inputBundle, Threshold.buildBlockBundlePrefix_cost,
          Threshold.buildBlockBundlePrefix_linCount]
    · exact Threshold.totalFanIn_goldenRatioNet_le hD (Nat.pos_of_ne_zero hm0)
  have hlines := lines_toWeightedSignedProgram_spec net.program hinv.thresh_bound
  refine ⟨C, fun x => funext fun o => ?_, ?_, hfan_le,
    (Nat.cast_le.mpr C.wireCount_le_cost_arity).trans hfan_le,
    hfan_eq.symm ▸ hinv.size_le_fanIn_add_two, fun g => (hlines g).1, fun g => (hlines g).2⟩
  · have heval := eval_toWeightedSignedProgram (fun l z h => eval_toWeightedSignedLine l h x z)
      net.program hinv.no_not
    rw [Subsingleton.elim o 0, single_apply, ← hinv.par_pos x]
    simp only [C, toWeightedSigned, Threshold.DualParityNet.toParityCircuit, Circuit.eval,
      Program.trace, Function.comp_apply, hg, collapseWire, Wire.elim_gate, heval]
  · have hdep : (toWeightedSignedProgram net.program).depths = net.program.depths :=
      eval_toWeightedSignedProgram (fun line z hne => by
        rcases line with ⟨_ | ⟨r, j⟩, wires⟩
        · exact (hne rfl).elim
        · have hw (a) : Wire.elim (fun _ => 0) z (collapseWire (wires a)) =
              Wire.elim (fun _ => 0) z (wires a) := by
            cases wires a <;> rfl
          simp only [toWeightedSignedLine, Line.eval, depthInterpretation, Function.comp_def,
            Threshold.signature, Threshold.Op.arity, hw])
        net.program hinv.no_not
    have hpar : net.program.depths g ≤ D := by
      simpa only [hg, Program.wireDepths_gateWire] using
        hinv.par_depth.1.trans_eq (Nat.max_eq_right hD)
    refine (Circuit.depth_le_iff _).2 fun _ => ?_
    simpa only [C, toWeightedSigned, Threshold.DualParityNet.toParityCircuit, Circuit.outputDepths,
      Program.wireDepths, Function.comp_apply, hg, collapseWire, Wire.elim_gate, hdep] using hpar

/-- Positive and negative witnesses for `WeightedThreshold.exists_goldenRatio_parity_circuit`:
at `D = 2, m = 2`, the existential certifies `±1` per-slot weights, bounded integer thresholds,
and `size ≤ totalFanIn + 2`; conversely, a rescaled gate with weight `2` fails the `±1` slot-weight
predicate, and two parallel `+1` slots on the same wire have aggregated `lineWeight = 2`. -/
private example :
    (∃ C : Circuit signature 2 1,
      C.Computes interpretation (single (parity 2)) ∧
      C.depth ≤ 2 ∧
      C.size ≤ C.totalFanIn + 2 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1)) ∧
    (¬ ∀ a : Fin 1, (⟨1, fun _ => (2 : ℝ), 1⟩ : Op).weight a = 1 ∨
      (⟨1, fun _ => (2 : ℝ), 1⟩ : Op).weight a = -1) ∧
    lineWeight (⟨⟨2, fun _ => (1 : ℝ), 1⟩, fun _ => .input 0⟩ : Line signature 1 0) (.input 0) =
      2 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hcomp, hdep, -, -, hsz, hw, ht⟩ :=
      exists_goldenRatio_parity_circuit (D := 2) (m := 2) le_rfl
    exact ⟨C, hcomp, hdep, hsz, hw, ht⟩
  · intro h
    rcases h 0 with h1 | h1 <;> norm_num at h1
  · dsimp only [lineWeight]
    norm_num [Fin.sum_univ_two]

end WeightedThreshold

/-! ### Golden-ratio comparison lemma -/

section GoldenRatioBounds

/-- Quantitative Fibonacci-to-golden-ratio excess bound: for all `D ≥ 2`,
`1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ))`. -/
theorem inv_fib_sub_one_le_goldenRatio_pow {D : ℕ} (hD : 2 ≤ D) :
    1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ)) := by
  have hfib_pos := fib_sub_one_pos (n := D + 1) (by omega)
  have hφ_pos := Real.goldenRatio_pos
  have hconj : -Real.goldenConj ≤ 1 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_lt_two]
  have hfib_le : Nat.fib D ≤ Nat.fib (D + 1) := Nat.fib_mono (Nat.le_succ D)
  have h2 : 2 ≤ Nat.fib (D + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  have hpow : Real.goldenRatio ^ D ≤ 4 * ((Nat.fib (D + 1) : ℝ) - 1) := by
    rw [← Real.fib_succ_sub_goldenConj_mul_fib D]
    cast_nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib D)]
  rw [Real.rpow_neg hφ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ hfib_pos (pow_pos hφ_pos D)]
  linarith

end GoldenRatioBounds

end Cslib.Circuits.Boolean
