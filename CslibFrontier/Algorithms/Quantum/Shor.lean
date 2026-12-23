/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Computability.Circuit.Quantum.SearchAmplify
public import Mathlib.NumberTheory.Divisors
import CslibFrontier.Algorithms.Quantum.KitaevRepeat
import CslibFrontier.Algorithms.Quantum.ShorSelect
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Shor's algorithm

**Shor's theorem**: a polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates factors integers with bounded error
(`Cslib.Quantum.exists_uniformCircuitFamily_factor`). On the binary numeral `x` (least
significant bit first) of a composite number `N`, the circuit leaves a divisor of `N` other than
`1` and `N` on the qubits `0, …, |x| - 1` with probability at least `2 / 3`.

The circuit for inputs of length `n` works on the register

`x | block 0 | … | block (k - 1) | n outputs | Bennett ancillas | 0 | encoding qubit`

with `k = 24 n` blocks of `W + n` qubits, and an idle qubit `0` that keeps the width positive.
It runs in five stages.

1. **Preparation**: CNOT and NOT gates start every block on `|0…0⟩|N⟩|0…0⟩|1⟩`.
2. **Order finding**: in every block, order finding with a random base from Hadamard gates
   (`Cslib.Quantum.exists_kitaevRepeat_factor`, with `m = 2 n` and `K = 800 (n + 3)`) finds a
   divisor of `N` other than `1` and `N` with probability at least `1 / (12 n)` when `N` is not
   a prime power. Some block of the `24 n` succeeds with probability at least
   `1 - e ^ (-2) ≥ 2 / 3`.
3. **Selection**: Bennett's reversible simulation (`Cslib.Quantum.exists_reversibleXorFamily_param`)
   of the polynomial-time selection `Cslib.Quantum.shorOutput` writes `x ⊕ d` on the output qubits.
   Here `d` is the first divisor among the integer roots of `N` and the candidates of all blocks.
   The roots find a factor of every prime power that is not prime.
4. **Output**: CNOT gates add the output qubits onto the input, which leaves `d` there.
5. **Real encoding**: the phase gates `S` of order finding become Hadamard, CNOT and
   Toffoli gates on one more qubit (`Cslib.Quantum.UniformPhaseCircuitFamily.realify`).

The proof follows the stages. Repeated order finding changes only its blocks
(`Cslib.Quantum.run_repeatCodes_apply_eq_zero`). So every outcome in its support still holds `x`
and zero output qubits, and the classical post-processing maps it to the selected divisor.

**Scope.** Step 5e of the Shor plan (issue 20506): factoring as a search problem, with an explicit
input encoding and success probability, and with no gate-approximation cost. The `BQP` decision
version is `Cslib.Complexity.FACTORING_mem_BQP`
(`CslibFrontier/Algorithms/Quantum/ShorDecision.lean`); discrete logarithms are a follow-up.
Registered as `shor-factoring`.

**Deviations from [Shor][Shor1997].** The circuit outputs one divisor other than `1` and `N`,
not a full factorization. Order finding uses Kitaev's phase estimation with the phase gate `S`,
compiled exactly into Hadamard, NOT, CNOT and Toffoli gates by Aharonov's real encoding, in place
of Shor's quantum Fourier transform with approximated rotations. The polynomial bound on the
circuit size is existential, not explicit. Inputs are binary numerals, least significant bit
first, and may end in `false` padding. The classical post-processing runs inside the circuit.

## Main definitions

* `Cslib.Quantum.factorOk`: the check of Shor's search, a nontrivial divisor.

## Main results

* `Cslib.Quantum.exists_uniformCircuitFamily_factor`: Shor's theorem.
* `Cslib.Quantum.exists_uniformCircuitFamily_factor_pow`: Shor's theorem with error
  `(1 / 3) ^ c |x|` for a polynomial-time `c`, by repeating the search
  (`Cslib.Quantum.UniformCircuitFamily.exists_searchAmplify`).

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5 (arXiv:quant-ph/9508027v2, pp. 15–19)
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002], §13.5
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

/-! ### Shor's circuit -/

/-- The input preparation for `k` blocks of `B` qubits from qubit `n` on: CNOT gates copy the `n`
input qubits onto the qubits `t, …, t + n - 1` of each block (the copy `r` for block `r / n` and
input qubit `r % n`), and NOT gates set qubit `t + 2 n` of each block. -/
private def shorPrepCodes (n B t k : ℕ) : List GateCode :=
  (List.range (k * n)).map (fun r => ⟨false, n + r / n * B + t + r % n, [r % n]⟩) ++
    GateCode.flipCodes ((List.range k).map fun j => n + j * B + t + 2 * n)

/-- The order-finding exponent list of Shor's circuit on inputs of length `n`. -/
private abbrev shorExps (n : ℕ) : List ℕ := kitaevExps (2 * n) (800 * (n + 3))

/-- The gates of one block of `W + n` qubits of Shor's circuit: the `t = 4 n · 800 (n + 3)`
control qubits, the modulus `N` on the `n` qubits after them, then the work register, and the
`n` qubits of the base after the first `W`. A random base from Hadamard gates on the qubits
`W, …, W + n - 1`, copied to the `n` qubits after the modulus, is followed by Kitaev's order
finding. -/
private def shorBlockCodes (C : ℕ × List ℕ → List GateCode) (W n : ℕ) : List PhaseGateCode :=
  (randomBaseCodes W (2 * n * 2 * (800 * (n + 3)) + n) n).map (⟨false, ·⟩) ++
    kitaevCodes (2 * n * 2 * (800 * (n + 3))) (kitaevMask (2 * n) (800 * (n + 3)))
      (C (n, shorExps n))

/-- **Shor's circuit** on inputs of length `n`, for block width `W`: prepare `k = 24 n` blocks of
`W + n` qubits after the input, run order finding with a random base in each, compute the
selected factor XOR the input with the classical codes `R` into the `n` qubits after the blocks,
and XOR those onto the input. -/
private def shorGates (C : ℕ × List ℕ → List GateCode) (W : ℕ) (R : List GateCode) (n : ℕ) :
    List PhaseGateCode :=
  (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n)).map (⟨false, ·⟩) ++
    repeatCodes (W + n) n (24 * n) (shorBlockCodes C W n) ++
    (R ++ (List.range n).map fun i => (⟨false, i, [n + 24 * n * (W + n) + i]⟩ : GateCode)).map
      (⟨false, ·⟩)

private theorem shorPrepCodes_polyTime {γ : Type} {enc : γ ↪ List Bool} {n B t k : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hB : ComputableInPolyTime B enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => shorPrepCodes (n a) (B a) (t a) (k a)) enc
      (encList encGateCode) := by
  polytime [shorPrepCodes, GateCode.flipCodes]

private theorem shorTail_polyTime {γ : Type} {enc : γ ↪ List Bool} {n o : γ → ℕ}
    {R : γ → List GateCode} (hn : ComputableInPolyTime n enc encUnary)
    (ho : ComputableInPolyTime o enc encUnary)
    (hR : ComputableInPolyTime R enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => (R a ++ (List.range (n a)).map fun i =>
      (⟨false, i, [o a + i]⟩ : GateCode)).map (⟨false, ·⟩ : GateCode → PhaseGateCode)) enc
      (encList encPhaseGateCode) := by
  polytime

open ComputableInPolyTime in
private theorem shorGates_polyTime {C : ℕ × List ℕ → List GateCode} {w : ℕ × List ℕ → ℕ}
    {R : ℕ → List GateCode}
    (hC : ComputableInPolyTime C (encProd encUnary (encList encNat)) (encList encGateCode))
    (hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary)
    (hR : ComputableInPolyTime R encUnary (encList encGateCode)) :
    ComputableInPolyTime (fun n => shorGates C (w (n, shorExps n)) (R n) n) encUnary
      (encList encPhaseGateCode) := by
  have hm : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by polytime
  have hK : ComputableInPolyTime (fun n => 800 * (n + 3)) encUnary encUnary := by polytime
  have ht := unary_mul' (unary_mul' hm (const 2)) hK
  have hk : ComputableInPolyTime (fun n => 24 * n) encUnary encUnary := by polytime
  have hblock : ComputableInPolyTime (fun n => shorBlockCodes C (w (n, shorExps n)) n) encUnary
      (encList encPhaseGateCode) := by
    have := computableInPolyTime_randomBaseCodes hW (unary_add' ht id') id'
    have := computableInPolyTime_kitaevCodes ht (computableInPolyTime_kitaevMask hm hK)
      (hC.comp (id'.prod (computableInPolyTime_kitaevExps hm hK)))
    polytime [shorBlockCodes]
  have := shorPrepCodes_polyTime id' (unary_add' hW id') ht hk
  have := computableInPolyTime_repeatCodes (unary_add' hW id') id' hk hblock
  have := shorTail_polyTime id' (unary_add' id' (unary_mul' hk (unary_add' hW id'))) hR
  polytime [shorGates]

/-! ### The input preparation -/

open GateCode

/-- Positions in distinct blocks, or distinct positions in one block, differ. -/
private theorem blockPos_inj {n B j j' a a' : ℕ} (ha : a < B) (ha' : a' < B)
    (h : n + j * B + a = n + j' * B + a') : j = j' ∧ a = a' :=
  Nat.mul_add_inj_right ha ha' (by omega)

private theorem blockPos_lt {n B j k a : ℕ} (hj : j < k) (ha : a < B) :
    n + j * B + a < n + k * B := by
  nlinarith

/-- The CNOT targets of the preparation lie in the blocks, its controls on the input. -/
private theorem shorPrep_lt {n B t k V r : ℕ} (htB : t + 2 * n < B) (hV : n + k * B ≤ V)
    (hr : r < k * n) : r % n < n ∧ r / n < k ∧ n + r / n * B + t + r % n < V := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hr
  have hlt := Nat.mod_lt r hn
  have hdiv := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr)
  have := blockPos_lt (n := n) (B := B) (a := t + r % n) hdiv (by omega)
  exact ⟨hlt, hdiv, by omega⟩

/-- **The input preparation**: started on the input `x` of length `n`, the preparation keeps the
qubits outside the blocks, and writes `x` on the qubits `t, …, t + n - 1` and a one on qubit
`t + 2 n` of each block, leaving its other qubits zero. -/
private theorem readBit_shorPrep {n B t k V : ℕ} (htB : t + 2 * n < B) (hV : n + k * B ≤ V)
    {x : List Bool} (hx : x.length = n) :
    (∀ q, (q < n ∨ n + k * B ≤ q) →
      readBit (classicalRun (shorPrepCodes n B t k) (inputState V x)) q =
        readBit (inputState V x) q) ∧
    ∀ j < k, ∀ a < B, readBit (classicalRun (shorPrepCodes n B t k) (inputState V x))
      (n + j * B + a) =
        if t ≤ a ∧ a < t + n then x.getD (a - t) false else decide (a = t + 2 * n) := by
  have hdiv {r : ℕ} (hr : r < k * n) : r / n < k ∧ r % n < n :=
    ⟨(shorPrep_lt htB hV hr).2.1, (shorPrep_lt htB hV hr).1⟩
  have hcopy := readBit_classicalRun_cnotCopy (m := V) (k := k * n)
    (fun r => n + r / n * B + t + r % n) (fun r => r % n)
    (fun r hr => (shorPrep_lt htB hV hr).2.2)
    (fun r hr r' hr' h => by
      have := (hdiv hr).2
      have := (hdiv hr').2
      have hj := blockPos_inj (n := n) (B := B) (j := r / n) (j' := r' / n) (a := t + r % n)
        (a' := t + r' % n) (by omega) (by omega) (by omega)
      have h1 := Nat.div_add_mod r n
      have h2 := Nat.div_add_mod r' n
      rw [hj.1] at h1
      omega)
    (fun r _ r' hr' => by have := (hdiv hr').2; omega) (inputState V x)
  dsimp only at hcopy
  have hflip := readBit_classicalRun_flipCodes (m := V)
    (S := (List.range k).map fun j => n + j * B + t + 2 * n)
    (List.nodup_range.map fun j j' h => (blockPos_inj (n := n) (B := B) (j := j) (j' := j')
      (a := t + 2 * n) (a' := t + 2 * n) htB htB (by omega)).1)
    (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      have := blockPos_lt (n := n) (B := B) (List.mem_range.mp hj) htB
      omega)
  have hx0 : ∀ q, n ≤ q → readBit (inputState V x) q = false := fun q hq =>
    readBit_inputState_of_le (by omega)
  simp only [shorPrepCodes, classicalRun_append, hflip, List.mem_map, List.mem_range]
  refine ⟨fun q hq => ?_, fun j hj a ha => ?_⟩
  · rw [hcopy.2 q fun r hr => by
      have := (hdiv hr).2
      have := blockPos_lt (n := n) (B := B) (a := t + r % n) (hdiv hr).1 (by omega)
      omega]
    rw [decide_eq_false, Bool.xor_false]
    rintro ⟨j, hj, h⟩
    have := blockPos_lt (n := n) (B := B) hj htB
    omega
  have hmem : (∃ j' < k, n + j' * B + t + 2 * n = n + j * B + a) ↔ a = t + 2 * n :=
    ⟨fun ⟨j', _, h⟩ => (blockPos_inj (n := n) (B := B) (j := j') (j' := j)
      (a := t + 2 * n) htB ha (by omega)).2.symm, fun h => ⟨j, hj, by omega⟩⟩
  by_cases hin : t ≤ a ∧ a < t + n
  · have hr : j * n + (a - t) < k * n := by
      have := Nat.mul_le_mul_right n hj
      rw [Nat.succ_mul] at this
      omega
    have hd : (j * n + (a - t)) / n = j ∧ (j * n + (a - t)) % n = a - t := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp
    have := hcopy.1 _ hr
    rw [hd.1, hd.2] at this
    rw [show n + j * B + a = n + j * B + t + (a - t) by omega, this, hx0 _ (by omega),
      readBit_inputState (by omega), show n + j * B + t + (a - t) = n + j * B + a by omega]
    simp [hmem, hin, show a ≠ t + 2 * n by omega]
  · rw [hcopy.2 _ fun r hr h => hin ?_, hx0 _ (by omega)]
    · simp [hmem, hin]
    · have := (hdiv hr).2
      have := blockPos_inj (n := n) (B := B) (j := j) (j' := r / n) (a := a) (a' := t + r % n)
        ha (by omega) (by omega)
      omega

/-- The start state of a block: zeros, `N` on the qubits `t, …, t + n - 1` and a one on qubit
`t + 2 n`. -/
private theorem readBit_blockInput {n t B N a : ℕ} (hn : 0 < n) (hB : t + 3 * n ≤ B) :
    readBit (inputState B (List.replicate t false ++ lowBits n N ++ lowBits n 0 ++ lowBits n 1)) a =
      if t ≤ a ∧ a < t + n then (lowBits n N).getD (a - t) false else decide (a = t + 2 * n) := by
  rw [readBit_inputState (by simp; omega), List.getD_eq_getElem?_getD]
  simp only [List.getElem?_append, List.length_append, List.length_replicate, length_lowBits]
  by_cases h1 : a < t
  · simp [h1, show a < t + n by omega, show a < t + n + n by omega, show ¬ t ≤ a by omega,
      show a ≠ t + 2 * n by omega]
  by_cases h2 : a < t + n
  · simp [h1, h2, show a < t + n + n by omega]
  by_cases h3 : a < t + n + n
  · simp [h2, h3, lowBits, List.getElem?_range (show a - (t + n) < n by omega),
      show a ≠ t + 2 * n by omega]
  obtain ⟨d, rfl⟩ : ∃ d, a = t + n + n + d := ⟨a - (t + n + n), by omega⟩
  by_cases h4 : d < n
  · rcases d with _ | d
    · simp [lowBits, List.getElem?_range h4, two_mul, Nat.add_assoc]
    · simp [h2, lowBits, List.getElem?_range h4, Nat.testBit_succ]
      omega
  · simp [h2, List.getElem?_eq_none (show (lowBits n 1).length ≤ d by simp; omega)]
    omega

/-! ### The run of Shor's circuit -/

private theorem isClassical_shorPrepCodes {n B t k V : ℕ} (htB : t + 2 * n < B)
    (hV : n + k * B ≤ V) : IsClassical V (shorPrepCodes n B t k) := by
  refine IsClassical.append.mpr ⟨isClassical_cnotCopy _ _ (fun r hr => ?_) (fun r hr => ?_)
    fun r hr => ?_, isClassical_flipCodes fun c hc => ?_⟩
  all_goals first
    | obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      have := blockPos_lt (n := n) (B := B) (List.mem_range.mp hj) htB
      omega
    | have hd := shorPrep_lt htB hV hr
      omega

private theorem isClassical_shorTail {W n V : ℕ} {R : List GateCode}
    (hV : n + 24 * n * (W + n) + n ≤ V) (hRcl : IsClassical V R) :
    IsClassical V (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩) :=
  IsClassical.append.mpr ⟨hRcl, isClassical_cnotCopy _ _ (fun i hi => by omega)
    (fun i hi => by omega) fun i hi => by omega⟩

/-- Shor's circuit is well formed. -/
private theorem wellFormed_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ}
    {R : List GateCode} {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R) : ∀ c ∈ shorGates C W R n, c.WellFormed V := by
  intro c hc
  simp only [shorGates, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [shorPrepCodes, GateCode.flipCodes] at hg
    · exact (isClassical_shorPrepCodes (by omega) (by omega) g hg).2
  · exact wellFormed_repeatCodes (by omega) hblk c hc
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact (isClassical_shorTail hV hRcl g hg).2

/-- **Shor's circuit runs in three stages**: the classical input preparation, the repeated order
finding, and the classical post-processing. -/
private theorem run_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ} {R : List GateCode}
    {n V : ℕ} (htW : 2 * n * 2 * (800 * (n + 3)) + 2 * n < W)
    (hV : n + 24 * n * (W + n) ≤ V) (X : Fin V → Bool) :
    Circuit.run (Circuit.ofPhaseCodes V (shorGates C W R n)) X =
      Circuit.eval (Circuit.ofCodes V
          (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩))
        (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
            (shorBlockCodes C W n)))
          (classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n)) X)) := by
  simp only [shorGates, Circuit.run, Circuit.ofPhaseCodes, List.filterMap_append,
    Circuit.eval_append]
  rw [← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes, ← Circuit.ofPhaseCodes,
    Circuit.ofPhaseCodes_map, Circuit.ofPhaseCodes_map,
    Circuit.eval_ofCodes_ket (isClassical_shorPrepCodes (by omega) hV)]

/-- Some block `j < 24 n` of the outcome `Y` of the repeated order finding finds a divisor of `N`
other than `1` and `N`: `gcd (x_j, N)` for its base `x_j`, or `orderFactor N x_j φ_j` for its
decoded phase `φ_j`. -/
private abbrev ShorBlockFinds (n W N : ℕ) {V : ℕ} (Y : Fin V → Bool) : Prop :=
  ∃ j < 24 * n,
    Nat.gcd (lsbValue (List.ofFn fun i : Fin n => readBit Y (n + j * (W + n) + (W + i)))) N ∈
      N.properDivisors.erase 1 ∨
    orderFactor N (lsbValue (List.ofFn fun i : Fin n => readBit Y (n + j * (W + n) + (W + i))))
        (phaseDecodeBits (2 * n) (800 * (n + 3)) (List.ofFn fun i : Fin (2 * n * 2 *
          (800 * (n + 3))) => readBit Y (n + j * (W + n) + i))) ∈
      N.properDivisors.erase 1

/-- The reversible classical codes `R` add `x ⊕ shorOutput (bits)` to the `n` zero qubits after
the measured bits `bits`, whose first `n` bits are `x`. -/
private abbrev ShorPostSpec (n W V : ℕ) (R : List GateCode) : Prop :=
  ∀ (b : BitString (n + 24 * n * (W + n))) (y : BitString n),
    (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
      ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
        (List.zipWith xor ((List.ofFn b).take n)
          (shorOutput n (2 * n) (800 * (n + 3)) W (24 * n) (List.ofFn b))))))

/-- **A successful block yields a factor**: an outcome `Y` of the repeated order finding on the
prepared input, in its support, is mapped by the post-processing to an outcome whose first `n`
bits are a divisor of `N` other than `1` and `N`, when `N` is a prime power that is not prime or
some block of `Y` finds one. -/
private theorem shorPost_mem {C : ℕ × List ℕ → List GateCode} {W : ℕ} {R : List GateCode}
    {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 2 * n < W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R)
    (hRrun : ShorPostSpec n W V R)
    {x : List Bool} (hx : x.length = n) (Y : Fin V → Bool)
    (hY : (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
      (shorBlockCodes C W n))) (classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3)))
        (24 * n)) (inputState V x))).ofLp Y ≠ 0)
    (h : IsPrimePow (lsbValue x) ∧ ¬ (lsbValue x).Prime ∨ ShorBlockFinds n W (lsbValue x) Y) :
    classicalRun (R ++ (List.range n).map fun i => ⟨false, i, [n + 24 * n * (W + n) + i]⟩) Y ∈
      univ.filter fun Z : Fin V → Bool =>
        lsbValue (List.ofFn fun i : Fin n => readBit Z i) ∈
          (lsbValue x).properDivisors.erase 1 := by
  have hprep := (readBit_shorPrep (n := n) (B := W + n) (t := 2 * n * 2 * (800 * (n + 3)))
    (k := 24 * n) (V := V) (by omega) (by omega) hx).1
  have hagree (q : ℕ) (hq : q < n ∨ n + 24 * n * (W + n) ≤ q) :
      readBit Y q = readBit (inputState V x) q := by
    rw [← hprep q hq]
    by_cases hqV : q < V
    · rw [readBit_of_lt _ hqV, readBit_of_lt _ hqV]
      by_contra hne
      exact hY (run_repeatCodes_apply_eq_zero (by omega) hblk _ Y ⟨q, hqV⟩ hq hne)
    · rw [readBit_of_le _ (not_lt.mp hqV), readBit_of_le _ (not_lt.mp hqV)]
  have hout := ofFn_readBit_classicalRun_xorCopy (ℓ := n + 24 * n * (W + n))
    (F := shorOutput n (2 * n) (800 * (n + 3)) W (24 * n)) (Nat.le_add_right _ _) hV hRcl
    (fun _ => length_shorOutput ..) hRrun Y fun q hq =>
      (hagree q (.inr hq)).trans (readBit_inputState_of_le (by omega))
  set bits := List.ofFn fun i : Fin (n + 24 * n * (W + n)) => readBit Y i
  have hYN : lsbValue (bits.take n) = lsbValue x := by
    rw [← List.drop_zero (l := bits), take_drop_ofFn_readBit (by omega)]
    congr 1
    refine List.ext_getElem (by simp [hx]) fun i hi hi' => ?_
    simp only [List.getElem_ofFn, Nat.zero_add, hagree i (.inl (by simpa using hi)),
      readBit_inputState (show x.length ≤ V by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  rw [mem_filter, hout, ← hYN]
  refine ⟨mem_univ _, lsbValue_shorOutput_mem ?_⟩
  rw [hYN]
  refine h.imp id fun ⟨j, hj, hj'⟩ => ⟨j, hj, ?_⟩
  have hj1 : (j + 1) * (W + n) ≤ 24 * n * (W + n) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hj1
  rw [take_drop_ofFn_readBit (a := n + j * (W + n) + W) (c := n) (by omega),
    take_drop_ofFn_readBit (a := n + j * (W + n)) (c := 2 * n * 2 * (800 * (n + 3))) (by omega)]
  simpa only [Nat.add_assoc] using hj'

/-- **Shor's circuit with phase gates finds a factor with probability at least `2 / 3`**, given
the guarantee of repeated order finding (`Cslib.Quantum.exists_kitaevRepeat_factor`) for its
blocks and the reversible classical post-processing `R`. -/
private theorem two_thirds_le_run_shorGates {C : ℕ × List ℕ → List GateCode} {W : ℕ}
    {R : List GateCode} {n V : ℕ} (hblk : ∀ c ∈ shorBlockCodes C W n, c.WellFormed (W + n))
    (htW : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ W) (hV : n + 24 * n * (W + n) + n ≤ V)
    (hRcl : IsClassical V R)
    (hRrun : ShorPostSpec n W V R)
    {x : List Bool} (hx : x.length = n) (hN : 1 < lsbValue x) (hp : ¬ (lsbValue x).Prime)
    (hrep : ¬ IsPrimePow (lsbValue x) → ∀ X : Fin V → Bool,
      (∀ j < 24 * n, ∀ i < W + n, readBit X (n + j * (W + n) + i) =
        readBit (inputState (W + n) (List.replicate (2 * n * 2 * (800 * (n + 3))) false ++
          lowBits n (lsbValue x) ++ lowBits n 0 ++ lowBits n 1)) i) →
      1 - (1 - 1 / (6 * (n : ℝ)) * (1 - 4 * ((2 * n : ℕ) : ℝ) *
          exp (-((800 * (n + 3) : ℕ) : ℝ) / 800))) ^ (24 * n) ≤
        measureProb (Circuit.run (Circuit.ofPhaseCodes V (repeatCodes (W + n) n (24 * n)
          (shorBlockCodes C W n))) X)
          (univ.filter fun Y => ShorBlockFinds n W (lsbValue x) Y)) :
    2 / 3 ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes V (shorGates C W R n))
      (inputState V x)) (univ.filter fun Y =>
        lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [List.length_eq_zero_iff.mp hx, lsbValue] at hN
    · exact hn
  have hT := isClassical_shorTail (W := W) hV hRcl
  rw [run_shorGates (by omega) (by omega)]
  set X₁ := classicalRun (shorPrepCodes n (W + n) (2 * n * 2 * (800 * (n + 3))) (24 * n))
    (inputState V x)
  by_cases hpp : IsPrimePow (lsbValue x)
  · have h1 := Circuit.measureProb_le_eval_ofCodes hT _ univ _
      fun Y hY _ => shorPost_mem hblk (by omega) hV hRcl hRrun hx Y hY (.inl ⟨hpp, hp⟩)
    rw [measureProb_univ, Circuit.norm_run, one_pow] at h1
    linarith
  refine (two_thirds_le_kitaevRepeat_bound hn).trans ((hrep hpp X₁ fun j hj i hi => ?_).trans
    (Circuit.measureProb_le_eval_ofCodes hT _ _ _ fun Y hY hG => shorPost_mem hblk (by omega) hV
      hRcl hRrun hx Y hY (.inr (by simpa using hG))))
  rw [(readBit_shorPrep (show _ < W + n by omega) (by omega) hx).2 j hj i hi,
    readBit_blockInput hn (by omega), ← hx, lowBits_lsbValue]

/-! ### The uniform family -/

/-- The classical post-processing of Shor's circuit on inputs of length `n`, for the block width
`w (n, shorExps n)`: the measured bits' first `n` bits XOR the selected factor. -/
private def shorPost (w : ℕ × List ℕ → ℕ) (q : ℕ × List Bool) : List Bool :=
  List.zipWith xor (q.2.take q.1)
    (shorOutput q.1 (2 * q.1) (800 * (q.1 + 3)) (w (q.1, shorExps q.1)) (24 * q.1) q.2)

private theorem shorPost_polyTime {w : ℕ × List ℕ → ℕ}
    (hw : ComputableInPolyTime w (encProd encUnary (encList encNat)) encUnary) :
    ComputableInPolyTime (shorPost w) (encProd encUnary encBits) encBits := by
  have hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary :=
    hw.comp (ComputableInPolyTime.id'.prod
      (computableInPolyTime_kitaevExps (by polytime) (by polytime)))
  have hout := shorOutput_polyTime (n := id) (m := fun n => 2 * n) (K := fun n => 800 * (n + 3))
    (k := fun n => 24 * n) ComputableInPolyTime.id' (by polytime) (by polytime) hW (by polytime)
  have htake : ComputableInPolyTime (fun q : ℕ × List Bool => q.2.take q.1)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _)
  unfold shorPost
  exact ComputableInPolyTime.bitsZipWithInput xor htake hout

/-- Reading the qubits of a register without its last one. -/
private theorem readBit_init {m : ℕ} (z : Fin (m + 1) → Bool) {i : ℕ} (hi : i < m) :
    readBit (Fin.init z) i = readBit z i := by
  rw [readBit_of_lt _ hi, readBit_of_lt _ (by omega)]
  rfl

/-- **Shor's theorem with phase gates**: a polynomial-time uniform family of quantum circuits
over the Hadamard, NOT, CNOT and Toffoli gates and the phase gate `S` finds, for every input `x`
that is the binary numeral (least significant bit first) of a composite number `N`, a divisor of
`N` other than `1` and `N` on its first `|x|` qubits with probability at least `2 / 3`. -/
private theorem exists_uniformPhaseCircuitFamily_factor :
    ∃ F : UniformPhaseCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofPhaseCodes (F.width x.length)
          (F.gates x.length)) (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨w, C, -, hw, hC, hwle, -, hcl, hrep⟩ := exists_kitaevRepeat_factor
  have hW : ComputableInPolyTime (fun n => w (n, shorExps n)) encUnary encUnary :=
    hw.comp (ComputableInPolyTime.id'.prod
      (computableInPolyTime_kitaevExps (by polytime) (by polytime)))
  have htW (n : ℕ) : 2 * n * 2 * (800 * (n + 3)) + 3 * n ≤ w (n, shorExps n) := by
    have := hwle n (shorExps n)
    rw [show (shorExps n).length = 2 * n * 2 * (800 * (n + 3)) by simp [kitaevExps]] at this
    omega
  have hℓ : ComputableInPolyTime (fun n => n + 24 * n * (w (n, shorExps n) + n)) encUnary
      encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.unary_mul'
      (by polytime) (ComputableInPolyTime.unary_add' hW ComputableInPolyTime.id'))
  obtain ⟨wR, R, -, hwR, hR, hwRle, -, hRcl, hRrun⟩ := exists_reversibleXorFamily_param
    (enc := encUnary) (m := id) (F := shorPost w) hℓ ComputableInPolyTime.id' (shorPost_polyTime hw)
  have hblk (n : ℕ) : ∀ c ∈ shorBlockCodes C (w (n, shorExps n)) n,
      c.WellFormed (w (n, shorExps n) + n) :=
    wellFormed_randomBase_kitaevCodes (by have := htW n; omega) _ fun g hg => (hcl _ g hg).2
  have hV (n : ℕ) : n + 24 * n * (w (n, shorExps n) + n) + n ≤ wR n + 1 := by
    have := hwRle n
    simp only [id] at this
    omega
  have hRcl' (n : ℕ) : IsClassical (wR n + 1) (R n) := (hRcl n).mono (Nat.le_succ _)
  let P : UniformPhaseCircuitFamily :=
    { width := fun n => wR n + 1
      gates := fun n => shorGates C (w (n, shorExps n)) (R n) n
      computableInPolyTime_width := by
        have := hwR
        fun_prop
      computableInPolyTime_gates := shorGates_polyTime hC hW hR
      le_width := fun n => by
        have := hV n
        omega
      width_pos := fun n => Nat.succ_pos _
      wellFormed := fun n => wellFormed_shorGates (hblk n) (htW n) (hV n) (hRcl' n) }
  refine ⟨P, fun x hN hp => ?_⟩
  set n := x.length
  refine two_thirds_le_run_shorGates (hblk n) (htW n) (hV n) (hRcl' n)
    (hRrun n (wR n + 1) (Nat.le_succ _)) rfl hN hp fun hpp X hX => ?_
  exact hrep n (2 * n) (800 * (n + 3)) _ le_rfl (by omega) _ hN hpp (lsbValue_lt x) (24 * n) n
    (wR n + 1) ((Nat.le_add_right _ _).trans (hV n)) X hX

/-- **Shor's theorem**: integer factoring is solved with bounded error in polynomial time on a
quantum computer. A polynomial-time uniform family of quantum circuits over the Hadamard, NOT,
CNOT and Toffoli gates finds, for every input `x` that is the binary numeral (least significant
bit first) of a composite number `N`, a divisor of `N` other than `1` and `N` on its first `|x|`
qubits with probability at least `2 / 3`. -/
theorem exists_uniformCircuitFamily_factor :
    ∃ F : UniformCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨P, hP⟩ := exists_uniformPhaseCircuitFamily_factor
  refine ⟨P.realify, fun x hN hp => ?_⟩
  set n := x.length
  have hS : (univ.filter fun Y : Fin (P.width n + 1) → Bool =>
      lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈ (lsbValue x).properDivisors.erase 1) =
      univ.filter fun z : Fin (P.width n + 1) → Bool => Fin.init z ∈
        univ.filter fun Y : Fin (P.width n) → Bool =>
          lsbValue (List.ofFn fun i : Fin n => readBit Y i) ∈
            (lsbValue x).properDivisors.erase 1 := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    rw [show (List.ofFn fun i : Fin n => readBit (Fin.init z) i) =
        List.ofFn fun i : Fin n => readBit z i from
      congrArg List.ofFn (funext fun i => readBit_init z (by have := P.le_width n; omega))]
  dsimp only [UniformPhaseCircuitFamily.realify]
  refine le_of_le_of_eq ?_ (congrArg (measureProb _) hS).symm
  rw [PhaseGateCode.measureProb_run_toRealCodes (P.wellFormed n) (P.le_width n)]
  exact hP x hN hp

/-- **The check of Shor's search**: the number of `q.2` divides the number of `q.1` and lies
strictly between `1` and it, both read as binary numerals (`Cslib.BitString.lsbValue`). -/
@[expose] def factorOk (q : List Bool × List Bool) : Bool :=
  decide (1 < lsbValue q.2 ∧ lsbValue q.2 < lsbValue q.1 ∧ lsbValue q.1 % lsbValue q.2 = 0)

/-- `factorOk` accepts exactly the divisors of the number of `x` other than `1` and itself. -/
theorem factorOk_eq_true {x y : List Bool} :
    factorOk (x, y) = true ↔ lsbValue y ∈ (lsbValue x).properDivisors.erase 1 := by
  simp only [factorOk, decide_eq_true_eq, mem_erase, Nat.mem_properDivisors,
    Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h1, hlt, hd⟩
    exact ⟨by omega, hd, hlt⟩
  · rintro ⟨h1, hd, hlt⟩
    refine ⟨?_, hlt, hd⟩
    by_contra h0
    obtain h0 | h0 : lsbValue y = 0 ∨ lsbValue y = 1 := by omega
    · rw [h0, Nat.mod_zero] at hd
      omega
    · exact h1 h0

/-- `factorOk` is computable in polynomial time. -/
theorem computableInPolyTime_factorOk :
    ComputableInPolyTime factorOk (encProd encBits encBits) encBool := by
  polytime [factorOk]

/-- The success probability of a search with the check `factorOk`: the first `|x|` qubits hold a
divisor of the number of `x` other than `1` and itself. -/
theorem UniformCircuitFamily.searchProb_factorOk (G : UniformCircuitFamily) (x : List Bool) :
    G.searchProb factorOk x =
      measureProb (Circuit.run (Circuit.ofCodes (G.width x.length) (G.gates x.length))
        (inputState (G.width x.length) x))
      (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
        (lsbValue x).properDivisors.erase 1) :=
  congrArg (measureProb _) (filter_congr fun _ _ => factorOk_eq_true)

open Turing.MultiTapeTM in
/-- **Shor's algorithm with small error.** For every polynomial-time `c`, a uniform family of
quantum circuits finds, for every input `x` that is the binary numeral of a composite number `N`, a
divisor of `N` other than `1` and `N` on its first `|x|` qubits with probability at least
`1 - (1 / 3) ^ c |x|`. -/
theorem exists_uniformCircuitFamily_factor_pow {c : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary encUnary) :
    ∃ F : UniformCircuitFamily, ∀ x : List Bool, 1 < lsbValue x → ¬ (lsbValue x).Prime →
      1 - (1 / 3) ^ c x.length ≤
        measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x))
        (univ.filter fun Y => lsbValue (List.ofFn fun i : Fin x.length => readBit Y i) ∈
          (lsbValue x).properDivisors.erase 1) := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_factor
  obtain ⟨G, hG⟩ := F.exists_searchAmplify computableInPolyTime_factorOk hc
  refine ⟨G, fun x hN hp => ?_⟩
  have h := hG x (2 / 3) ((hF x hN hp).trans_eq (F.searchProb_factorOk x).symm)
  rwa [G.searchProb_factorOk, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h

end Cslib.Quantum
