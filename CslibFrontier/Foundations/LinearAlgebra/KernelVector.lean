/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
import Batteries.Data.Vector.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

/-!
# A kernel vector by elimination

Let `A` be a matrix with `r` rows and `n` columns over a field. Gaussian elimination finds a
nonzero vector `v` with `A v = 0` whenever one exists. This module records a branch-free variant
that suits circuits: it maintains `n` vectors `N i` spanning the common kernel of the rows
processed so far, starting from the unit vectors. To process a row `a` it computes the values
`b i = a ⬝ N i`, takes the first index `j` with `b j ≠ 0` (the *pivot*), and replaces each `N i`
by `N i - (b i / b j) • N j`. The new vectors are killed by `a`, and every vector of the old span
killed by `a` lies in their span (`Cslib.LinearAlgebra.kernelStep`). When `b = 0` no pivot exists;
the pivot value and pivot vector are then zero, and since division by zero is zero in a field the
update leaves `N` unchanged. After all rows the vectors span the kernel of `A`
(`Cslib.LinearAlgebra.kernelBasis`), and the first nonzero one is the output
(`Cslib.LinearAlgebra.kernelVec`): it lies in the kernel (`Cslib.LinearAlgebra.mulVec_kernelVec`)
and it is nonzero whenever the kernel is (`Cslib.LinearAlgebra.kernelVec_ne_zero`).

Pivots are selected by the indicator `Cslib.LinearAlgebra.firstFlags b` of the first nonzero entry
of `b`, so every step is a fixed arithmetic expression in the entries, with tests for zero and no
other branching. Processing a row costs `O(n ^ 2)` field operations. The procedure is Gaussian
elimination organized for straight-line evaluation, as needed to count its gates in circuits.

## Main definitions

* `Cslib.LinearAlgebra.firstFlags`: the indicator of the first nonzero entry.
* `Cslib.LinearAlgebra.firstNonzero`: the first nonzero entry of a vector, as a value.
* `Cslib.LinearAlgebra.rowValues`: the values `a ⬝ N i` of a row on the vectors of the family.
* `Cslib.LinearAlgebra.pivotVec`: the pivot vector, the member of the family at the first nonzero
  row value, or zero.
* `Cslib.LinearAlgebra.kernelStep`: process one row.
* `Cslib.LinearAlgebra.kernelBasisUpTo`: process the first `k` rows, starting from the unit
  vectors.
* `Cslib.LinearAlgebra.kernelBasis`: process all rows, starting from the unit vectors.
* `Cslib.LinearAlgebra.kernelVec`: the first nonzero vector of the final family.

## Main results

* `Cslib.LinearAlgebra.mulVec_kernelBasis`: every member of `kernelBasis A` lies in the kernel.
* `Cslib.LinearAlgebra.exists_eq_sum_kernelBasis`: every kernel vector is a linear combination of
  `kernelBasis A`.
* `Cslib.LinearAlgebra.mulVec_kernelVec`: the output lies in the kernel.
* `Cslib.LinearAlgebra.kernelVec_ne_zero`: the output is nonzero when the kernel is nontrivial.

## References

* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*]
  [BurgisserClausenShokrollahi1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

@[expose] public section

namespace Cslib.LinearAlgebra

open Finset
open scoped Matrix

variable {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}

/-! ### The first nonzero entry -/

/-- `firstFlags b i` is one at the first index `i` with `b i ≠ 0` and zero elsewhere; it is zero
everywhere when `b = 0`. -/
def firstFlags (b : Fin n → F) (i : Fin n) : F :=
  if b i ≠ 0 ∧ ∀ i' < i, b i' = 0 then 1 else 0

/-- The flags of the zero vector are zero. -/
theorem firstFlags_of_eq_zero {b : Fin n → F} (hb : b = 0) : firstFlags b = 0 :=
  funext fun _ => by simp [firstFlags, hb]

/-- If `j` is the least index where `b` is nonzero, then `firstFlags b = Pi.single j 1`. -/
theorem firstFlags_eq_single_of_min_ne_zero {b : Fin n → F} {j : Fin n} (hj : b j ≠ 0)
    (hmin : ∀ i < j, b i = 0) : firstFlags b = Pi.single j 1 := funext fun i => by
  rcases eq_or_ne i j with rfl | hij
  · rw [Pi.single_eq_same, firstFlags, ite_eq_left ⟨hj, hmin⟩]
  · rw [Pi.single_eq_of_ne hij, firstFlags, ite_eq_right]
    exact fun ⟨hi, h⟩ => (lt_or_gt_of_ne hij).elim
      (fun h' => hi (hmin i h')) (fun h' => hj (h j h'))

/-- For `b ≠ 0`, `firstFlags b` is the indicator of the first index `j` with `b j ≠ 0`. -/
theorem exists_firstFlags_eq_single {b : Fin n → F} (hb : b ≠ 0) :
    ∃ j, b j ≠ 0 ∧ (∀ i < j, b i = 0) ∧ firstFlags b = Pi.single j 1 := by
  have hne : (univ.filter fun i => b i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  let j := (univ.filter fun i => b i ≠ 0).min' hne
  have hj : b j ≠ 0 := (mem_filter.1 (min'_mem _ hne)).2
  have hlt : ∀ i < j, b i = 0 := fun i hi =>
    by_contra fun h => (min'_le _ i (mem_filter.2 ⟨mem_univ i, h⟩)).not_gt hi
  exact ⟨j, hj, hlt, firstFlags_eq_single_of_min_ne_zero hj hlt⟩

/-- Weighting a family by `firstFlags b` selects its member at the first nonzero entry of `b`,
or gives zero when `b = 0`. -/
theorem sum_firstFlags_smul_eq {M : Type*} [AddCommMonoid M] [Module F M] (b : Fin n → F)
    (g : Fin n → M) :
    (b = 0 ∧ ∑ i, firstFlags b i • g i = 0) ∨
      ∃ j, b j ≠ 0 ∧ (∀ i < j, b i = 0) ∧ ∑ i, firstFlags b i • g i = g j :=
  if hb : b = 0 then Or.inl ⟨hb, by simp [firstFlags_of_eq_zero hb]⟩
  else let ⟨j, hj, hlt, hflags⟩ := exists_firstFlags_eq_single hb
    Or.inr ⟨j, hj, hlt, by simp [hflags, Pi.single_apply]⟩

/-! ### The first nonzero entry as a value -/

/-- The first nonzero entry of a vector, or zero for the zero vector. -/
def firstNonzero (u : Fin n → F) : F := ∑ i, firstFlags u i * u i

/-- The first nonzero entry vanishes only for the zero vector. -/
theorem firstNonzero_eq_zero_iff {u : Fin n → F} : firstNonzero u = 0 ↔ u = 0 := by
  rcases sum_firstFlags_smul_eq u u with ⟨hu, hsum⟩ | ⟨j, hj, -, hsum⟩
  · exact ⟨fun _ => hu, fun _ => hsum⟩
  · exact ⟨fun h => absurd (hsum.symm.trans h) hj, fun h => absurd (congrFun h j) hj⟩

/-- Scaling by a nonzero constant does not move the first nonzero entry. -/
private theorem firstFlags_smul {c : F} (hc : c ≠ 0) (u : Fin n → F) :
    firstFlags (c • u) = firstFlags u := by
  funext i
  simp [firstFlags, hc]

/-- Scaling a vector scales its first nonzero entry. -/
theorem firstNonzero_smul (c : F) (u : Fin n → F) : firstNonzero (c • u) = c * firstNonzero u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [firstNonzero, firstFlags]
  · simp only [firstNonzero, firstFlags_smul hc, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

/-- A vector `u` is `firstNonzero u` times its normalization `(firstNonzero u)⁻¹ • u`. -/
theorem firstNonzero_smul_inv_smul {u : Fin n → F} :
    firstNonzero u • (firstNonzero u)⁻¹ • u = u :=
  if hu : u = 0 then by simp [hu]
  else smul_inv_smul₀ (firstNonzero_eq_zero_iff.not.2 hu) u

/-! ### Elimination -/

/-- The values `a ⬝ N i` of the row `a` on the vectors of the family. -/
def rowValues (a : Fin n → F) (N : Fin n → Fin n → F) (i : Fin n) : F := a ⬝ᵥ N i

/-- The pivot vector: the member of the family at the first nonzero row value, or zero. -/
def pivotVec (a : Fin n → F) (N : Fin n → Fin n → F) : Fin n → F :=
  ∑ i, firstFlags (rowValues a N) i • N i

/-- **One elimination step.** Replace each vector `N i` of the family by
`N i - (b i / β) • P`, where `b` are the row values, `P` the pivot vector and `β = a ⬝ P` the
pivot value. -/
def kernelStep (a : Fin n → F) (N : Fin n → Fin n → F) (i : Fin n) : Fin n → F :=
  N i - (rowValues a N i / (a ⬝ᵥ pivotVec a N)) • pivotVec a N

/-- The family after processing the first `k` rows of `A`, starting from the unit vectors. -/
def kernelBasisUpTo (A : Matrix (Fin r) (Fin n) F) : ℕ → Fin n → Fin n → F
  | 0 => fun i => Pi.single i 1
  | k + 1 =>
    if h : k < r then kernelStep (A ⟨k, h⟩) (kernelBasisUpTo A k) else kernelBasisUpTo A k

/-- The family after processing all rows of `A`; its span is the kernel of `A`. -/
def kernelBasis (A : Matrix (Fin r) (Fin n) F) : Fin n → Fin n → F := kernelBasisUpTo A r

/-- **A kernel vector.** The first nonzero vector of `kernelBasis A`, or zero if all of them are
zero. -/
def kernelVec (A : Matrix (Fin r) (Fin n) F) : Fin n → F :=
  ∑ i, firstFlags (fun i => if kernelBasis A i = 0 then (0 : F) else 1) i • kernelBasis A i

/-! ### Correctness -/

/-- The family `N` spans exactly the vectors killed by the rows in `R`: each member is killed by
every row of `R`, and every vector killed by all of them is a combination of the members. -/
private structure SpansKernel (R : Set (Fin n → F)) (N : Fin n → Fin n → F) : Prop where
  /-- Every member of the family is killed by every row. -/
  dotProduct_eq_zero : ∀ a ∈ R, ∀ i, a ⬝ᵥ N i = 0
  /-- Every vector killed by all rows is a combination of the members. -/
  exists_eq_sum : ∀ v, (∀ a ∈ R, a ⬝ᵥ v = 0) → ∃ c : Fin n → F, v = ∑ i, c i • N i

omit [DecidableEq F] in
/-- The unit vectors span the kernel of the empty set of rows. -/
private theorem spansKernel_single : SpansKernel (∅ : Set (Fin n → F)) fun i => Pi.single i 1 where
  dotProduct_eq_zero := by simp
  exists_eq_sum v _ := ⟨v, funext fun l => by simp [Finset.sum_apply, Pi.single_apply]⟩

/-- The pivot value `a ⬝ P` is zero only when all row values are zero. -/
private theorem rowValues_eq_zero_of_pivot (a : Fin n → F) (N : Fin n → Fin n → F)
    (h : a ⬝ᵥ pivotVec a N = 0) (i : Fin n) : rowValues a N i = 0 :=
  (sum_firstFlags_smul_eq (rowValues a N) N).elim (fun ⟨hb, _⟩ => congrFun hb i)
    fun ⟨_, hj, _, hP⟩ => absurd (by rwa [pivotVec, hP] at h) hj

/-- **One elimination step is correct.** If `N` spans the kernel of the rows `R`, then
`kernelStep a N` spans the kernel of the rows `R` and `a`. -/
private theorem SpansKernel.kernelStep {R : Set (Fin n → F)} {N : Fin n → Fin n → F}
    (hN : SpansKernel R N) (a : Fin n → F) :
    SpansKernel (insert a R) (Cslib.LinearAlgebra.kernelStep a N) where
  dotProduct_eq_zero a' ha' i := by
    rcases Set.mem_insert_iff.1 ha' with rfl | ha'
    · simp only [Cslib.LinearAlgebra.kernelStep, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      by_cases hβ : a' ⬝ᵥ pivotVec a' N = 0
      · rw [rowValues_eq_zero_of_pivot a' N hβ i, zero_div, zero_mul, sub_zero]
        exact rowValues_eq_zero_of_pivot a' N hβ i
      · rw [div_mul_cancel₀ _ hβ, rowValues, sub_self]
    · simp [Cslib.LinearAlgebra.kernelStep, pivotVec, dotProduct_sum,
        hN.dotProduct_eq_zero a' ha']
  exists_eq_sum v hv := by
    obtain ⟨c, rfl⟩ := hN.exists_eq_sum v fun a' ha' => hv a' (Set.mem_insert_of_mem a ha')
    have hav : ∑ i, c i * rowValues a N i = 0 := by
      simpa [rowValues, dotProduct_sum, dotProduct_smul] using hv a (Set.mem_insert a R)
    exact ⟨c, by simp [Cslib.LinearAlgebra.kernelStep, smul_sub, sum_sub_distrib, smul_smul,
      ← Finset.sum_smul, mul_div_assoc', ← sum_div, hav]⟩

/-- After processing the first `k` rows, the family spans their common kernel. -/
private theorem spansKernel_kernelBasisUpTo (A : Matrix (Fin r) (Fin n) F) (k : ℕ) :
    SpansKernel {a | ∃ l : Fin r, (l : ℕ) < k ∧ a = A l} (kernelBasisUpTo A k) := by
  induction k with
  | zero =>
    exact (Set.eq_empty_of_forall_notMem (s := {a | ∃ l : Fin r, (l : ℕ) < 0 ∧ a = A l})
      fun _ ⟨_, hl, _⟩ => by omega).symm ▸ spansKernel_single
  | succ k ih =>
    by_cases hk : k < r
    · rw [kernelBasisUpTo, dite_eq_left hk]
      convert ih.kernelStep (A ⟨k, hk⟩) using 1
      ext a
      exact ⟨fun ⟨l, hl, h⟩ => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim
          (fun h' => Or.inr ⟨l, h', h⟩) (fun h' => Or.inl (h.trans (congrArg A (Fin.ext h')))),
        fun h => h.elim (fun h' => ⟨⟨k, hk⟩, Nat.lt_succ_self k, h'⟩)
          fun ⟨l, hl, h'⟩ => ⟨l, Nat.lt_succ_of_lt hl, h'⟩⟩
    · rw [kernelBasisUpTo, dite_eq_right hk]
      convert ih using 1
      ext a
      exact ⟨fun ⟨l, _, h⟩ => ⟨l, by omega, h⟩, fun ⟨l, _, h⟩ => ⟨l, by omega, h⟩⟩

/-- The final family spans the kernel of `A`. -/
private theorem spansKernel_kernelBasis (A : Matrix (Fin r) (Fin n) F) :
    SpansKernel (Set.range A) (kernelBasis A) :=
  (Set.ext fun _ => ⟨fun ⟨l, _, hl⟩ => ⟨l, hl.symm⟩, fun ⟨l, hl⟩ => ⟨l, l.isLt, hl.symm⟩⟩ :
    {a | ∃ l : Fin r, (l : ℕ) < r ∧ a = A l} = Set.range A) ▸ spansKernel_kernelBasisUpTo A r

/-- Every member of `kernelBasis A` lies in the kernel of `A`. -/
theorem mulVec_kernelBasis (A : Matrix (Fin r) (Fin n) F) (i : Fin n) :
    A *ᵥ kernelBasis A i = 0 :=
  funext fun k => (spansKernel_kernelBasis A).dotProduct_eq_zero (A k) ⟨k, rfl⟩ i

/-- Every vector in the kernel of `A` is a combination of the members of `kernelBasis A`. -/
theorem exists_eq_sum_kernelBasis (A : Matrix (Fin r) (Fin n) F) {v : Fin n → F}
    (hv : A *ᵥ v = 0) : ∃ c : Fin n → F, v = ∑ i, c i • kernelBasis A i :=
  (spansKernel_kernelBasis A).exists_eq_sum v fun _ ⟨k, hk⟩ => hk ▸ congrFun hv k

/-- **The kernel vector lies in the kernel.** -/
theorem mulVec_kernelVec (A : Matrix (Fin r) (Fin n) F) : A *ᵥ kernelVec A = 0 := by
  funext k
  simp only [Matrix.mulVec, Pi.zero_apply, kernelVec, dotProduct_sum, dotProduct_smul,
    (spansKernel_kernelBasis A).dotProduct_eq_zero (A k) ⟨k, rfl⟩, smul_zero, sum_const_zero]

/-- **The kernel vector is nonzero when the kernel is nontrivial.** -/
theorem kernelVec_ne_zero (A : Matrix (Fin r) (Fin n) F) (h : ∃ v ≠ 0, A *ᵥ v = 0) :
    kernelVec A ≠ 0 := by
  obtain ⟨v, hv, hAv⟩ := h
  obtain ⟨c, rfl⟩ := exists_eq_sum_kernelBasis A hAv
  rcases sum_firstFlags_smul_eq (fun i => if kernelBasis A i = 0 then (0 : F) else 1)
      (kernelBasis A) with ⟨hb, -⟩ | ⟨j, hj, -, hsum⟩
  · exact absurd (sum_eq_zero fun i _ => by
      have hi : kernelBasis A i = 0 := by simpa using congrFun hb i
      simp [hi]) hv
  · rw [kernelVec, hsum]; simpa using hj

end Cslib.LinearAlgebra

end

public section

namespace Cslib.LinearAlgebra

open Finset
open scoped Matrix

variable {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}

/-! ### Materialized elimination for execution -/

/-- Dot product of two length-`n` vectors. -/
private def vecDot (a v : Vector F n) : F :=
  Fin.foldl n (fun acc i => acc + a.get i * v.get i) 0

omit [DecidableEq F] in
private theorem fin_foldl_add {m : ℕ} (f : Fin m → F) (init : F) :
    Fin.foldl m (fun acc i => acc + f i) init = init + ∑ i : Fin m, f i := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ, ih, add_assoc]

omit [DecidableEq F] in
private theorem vecDot_eq_dotProduct (a v : Vector F n) :
    vecDot a v = a.get ⬝ᵥ v.get := by
  simp [vecDot, dotProduct, fin_foldl_add]

/-- First index `j ≥ k` where `b.get j ≠ 0`, or `none` if all entries from `k` onward vanish. -/
private def findFirstNonzeroAux (b : Vector F n) (k : ℕ) : Option (Fin n) :=
  if hk : k < n then
    if b.get ⟨k, hk⟩ ≠ 0 then some ⟨k, hk⟩
    else findFirstNonzeroAux b (k + 1)
  else none
termination_by n - k

private theorem findFirstNonzeroAux_spec (b : Vector F n) (k : ℕ) :
    match findFirstNonzeroAux b k with
    | none => ∀ i : Fin n, k ≤ i.val → b.get i = 0
    | some j => k ≤ j.val ∧ b.get j ≠ 0 ∧ ∀ i : Fin n, k ≤ i.val → i < j → b.get i = 0 := by
  unfold findFirstNonzeroAux
  split_ifs with hk hbk
  · exact ⟨le_rfl, hbk, fun i hi hlt => absurd (Fin.lt_def.mp hlt) (by dsimp; omega)⟩
  · have h0 : ∀ i : Fin n, i.val = k → b.get i = 0 := fun i hi => by
      rw [show i = ⟨k, hk⟩ from Fin.ext hi]
      exact not_not.mp hbk
    have ih := findFirstNonzeroAux_spec b (k + 1)
    cases h : findFirstNonzeroAux b (k + 1) with
    | none =>
      rw [h] at ih
      exact fun i hi => (Nat.eq_or_lt_of_le hi).elim (fun e => h0 i e.symm) (ih i)
    | some j =>
      rw [h] at ih
      exact ⟨Nat.le_of_succ_le ih.1, ih.2.1, fun i hi hlt =>
        (Nat.eq_or_lt_of_le hi).elim (fun e => h0 i e.symm) (fun hgt => ih.2.2 i hgt hlt)⟩
  · exact fun i hi => by omega
termination_by n - k

private theorem firstFlags_of_findFirstNonzeroAux (b : Vector F n) {f : Fin n → F}
    (hf : ∀ r, b.get r = f r) :
    match findFirstNonzeroAux b 0 with
    | none => firstFlags f = 0
    | some j => f j ≠ 0 ∧ firstFlags f = Pi.single j 1 := by
  have hs := findFirstNonzeroAux_spec b 0
  cases h : findFirstNonzeroAux b 0 with
  | none =>
    rw [h] at hs
    exact firstFlags_of_eq_zero (funext fun r => by rw [← hf r, hs r (Nat.zero_le _)]; rfl)
  | some j =>
    rw [h] at hs
    have hj : f j ≠ 0 := by rw [← hf j]; exact hs.2.1
    have hmin : ∀ r < j, f r = 0 := fun r hr => by rw [← hf r]; exact hs.2.2 r (Nat.zero_le _) hr
    exact ⟨hj, firstFlags_eq_single_of_min_ne_zero hj hmin⟩

/-- One elimination step on a materialized family of vectors (`O(n ^ 2)` field operations). -/
private def kernelStepVec (a : Vector F n) (N : Vector (Vector F n) n) :
    Vector (Vector F n) n :=
  let b : Vector F n := Vector.ofFn fun i => vecDot a (N.get i)
  match findFirstNonzeroAux b 0 with
  | none => N
  | some j =>
    let P := N.get j
    let invβ := (b.get j)⁻¹
    Vector.ofFn fun i =>
      let bi := b.get i
      if bi = 0 then N.get i
      else
        let scale := bi * invβ
        Vector.ofFn fun l => (N.get i).get l - scale * P.get l

private theorem kernelStepVec_get (a : Vector F n) (N : Vector (Vector F n) n) (i l : Fin n) :
    ((kernelStepVec a N).get i).get l = kernelStep a.get (fun r => (N.get r).get) i l := by
  set Nfn : Fin n → Fin n → F := fun r => (N.get r).get
  dsimp only [kernelStepVec]
  set b : Vector F n := Vector.ofFn fun r => vecDot a (N.get r)
  have hb : ∀ r : Fin n, b.get r = rowValues a.get Nfn r := fun r => by
    simp [b, rowValues, vecDot_eq_dotProduct, Nfn]
  have hff := firstFlags_of_findFirstNonzeroAux b hb
  cases hf : findFirstNonzeroAux b 0 with
  | none =>
    rw [hf] at hff
    simp [kernelStep, pivotVec, hff, Nfn]
  | some j =>
    rw [hf] at hff
    have hP : pivotVec a.get Nfn = Nfn j := by simp [pivotVec, hff.2, Pi.single_apply]
    have hβ : a.get ⬝ᵥ Nfn j = b.get j := (hb j).symm
    simp only [Vector.get_ofFn, kernelStep, hP, hβ, ← hb i, div_eq_mul_inv, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hbi : b.get i = 0 <;> simp [hbi, Nfn]

/-- The materialized family after processing the first `k` rows of `A`, starting from the unit
vectors. -/
private def kernelBasisUpToVec (A : Matrix (Fin r) (Fin n) F) : ℕ → Vector (Vector F n) n
  | 0 => Vector.ofFn fun i => Vector.ofFn fun l => if l = i then 1 else 0
  | k + 1 =>
    if h : k < r then
      kernelStepVec (Vector.ofFn (A ⟨k, h⟩)) (kernelBasisUpToVec A k)
    else
      kernelBasisUpToVec A k

private theorem kernelBasisUpToVec_get (A : Matrix (Fin r) (Fin n) F) (k : ℕ) (i l : Fin n) :
    ((kernelBasisUpToVec A k).get i).get l = kernelBasisUpTo A k i l := by
  induction k generalizing i l with
  | zero => simp [kernelBasisUpToVec, kernelBasisUpTo, Pi.single_apply]
  | succ k ih =>
    by_cases hk : k < r
    · simp only [kernelBasisUpToVec, kernelBasisUpTo, dite_eq_left hk]
      rw [kernelStepVec_get, show (Vector.ofFn (A ⟨k, hk⟩)).get = A ⟨k, hk⟩ from
        funext (Vector.get_ofFn _),
        show (fun a => ((kernelBasisUpToVec A k).get a).get) = kernelBasisUpTo A k from
        funext fun a => funext (ih a)]
    · simp only [kernelBasisUpToVec, kernelBasisUpTo, dite_eq_right hk]
      exact ih i l

/-- Compiler implementation of `kernelStep`, materializing the step table once. -/
def kernelStepImpl (a : Fin n → F) (N : Fin n → Fin n → F) : Fin n → Fin n → F :=
  let out := kernelStepVec (Vector.ofFn a) (Vector.ofFn fun i => Vector.ofFn (N i))
  fun i l => (out.get i).get l

/-- Proved compiler replacement of `kernelStep` by `kernelStepImpl`. -/
@[csimp] theorem kernelStep_eq_kernelStepImpl : @kernelStep = @kernelStepImpl := by
  funext F _ _ n a N i l
  dsimp only [kernelStepImpl]
  rw [kernelStepVec_get,
    show (Vector.ofFn a).get = a from funext (Vector.get_ofFn _),
    show (fun r => ((Vector.ofFn fun i => Vector.ofFn (N i)).get r).get) = N from
      funext fun r => funext fun c => by simp]

/-- Compiler implementation of `kernelBasisUpTo`, materializing each elimination round. -/
def kernelBasisUpToImpl (A : Matrix (Fin r) (Fin n) F) (k : ℕ) : Fin n → Fin n → F :=
  let out := kernelBasisUpToVec A k
  fun i l => (out.get i).get l

/-- Proved compiler replacement of `kernelBasisUpTo` by `kernelBasisUpToImpl`. -/
@[csimp] theorem kernelBasisUpTo_eq_kernelBasisUpToImpl :
    @kernelBasisUpTo = @kernelBasisUpToImpl := by
  funext F _ _ n r A k i l
  exact (kernelBasisUpToVec_get A k i l).symm

/-- Compiler implementation of `kernelBasis`, materializing each elimination round. -/
def kernelBasisImpl (A : Matrix (Fin r) (Fin n) F) : Fin n → Fin n → F :=
  let out := kernelBasisUpToVec A r
  fun i l => (out.get i).get l

/-- Proved compiler replacement of `kernelBasis` by `kernelBasisImpl`. -/
@[csimp] theorem kernelBasis_eq_kernelBasisImpl : @kernelBasis = @kernelBasisImpl := by
  funext F _ _ n r A i l
  exact (kernelBasisUpToVec_get A r i l).symm

/-- Compiler implementation of `kernelVec`, computing the materialized kernel basis once and
selecting its first nonzero vector. -/
def kernelVecImpl (A : Matrix (Fin r) (Fin n) F) : Fin n → F :=
  let basis := kernelBasisUpToVec A r
  let flags : Vector F n := Vector.ofFn fun i =>
    if (findFirstNonzeroAux (basis.get i) 0).isSome then 1 else 0
  match findFirstNonzeroAux flags 0 with
  | none => 0
  | some j => fun l => (basis.get j).get l

/-- Proved compiler replacement of `kernelVec` by `kernelVecImpl`. -/
@[csimp] theorem kernelVec_eq_kernelVecImpl : @kernelVec = @kernelVecImpl := by
  funext F _ _ n r A
  dsimp only [kernelVecImpl]
  set basis := kernelBasisUpToVec A r
  set flags : Vector F n := Vector.ofFn fun i =>
    if (findFirstNonzeroAux (basis.get i) 0).isSome then 1 else 0
  let target : Fin n → F := fun i => if kernelBasis A i = 0 then (0 : F) else 1
  have hflags : ∀ i : Fin n, flags.get i = target i := fun i => by
    have hs := findFirstNonzeroAux_spec (basis.get i) 0
    simp only [flags, Vector.get_ofFn, target]
    cases hf : findFirstNonzeroAux (basis.get i) 0 with
    | none =>
      rw [hf] at hs
      simp [show kernelBasis A i = 0 from
        funext fun l => (kernelBasisUpToVec_get A r i l).symm.trans (hs l (Nat.zero_le _))]
    | some l =>
      rw [hf] at hs
      have hnz : kernelBasis A i ≠ 0 :=
        fun hz => hs.2.1 ((kernelBasisUpToVec_get A r i l).trans (congrFun hz l))
      simp [hnz]
  have hff := firstFlags_of_findFirstNonzeroAux flags hflags
  cases hf : findFirstNonzeroAux flags 0 with
  | none =>
    rw [hf] at hff
    change ∑ i, firstFlags target i • kernelBasis A i = 0
    simp [hff]
  | some j =>
    rw [hf] at hff
    funext l
    change (∑ i, firstFlags target i • kernelBasis A i) l = (basis.get j).get l
    simp only [hff.2, Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ,
      ↓reduceIte, kernelBasis, ← kernelBasisUpToVec_get A r j l, basis]

end Cslib.LinearAlgebra
