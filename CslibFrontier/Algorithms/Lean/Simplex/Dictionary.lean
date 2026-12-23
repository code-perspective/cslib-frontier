/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field

/-!
# Simplex dictionaries and pivoting

This module sets up the dictionaries of the simplex method ([Chvatal1983], Chapters 2 and 3) over
an arbitrary field, with the order-dependent statements over a linearly ordered field (`ℚ`, `ℝ`,
…), and proves that pivoting preserves the solution set, the objective, and feasibility, together
with the two stopping certificates: optimality and unboundedness.

## Model

The variables are indexed by a finite linearly ordered type `ι`. A `Dictionary ι K` consists of a
set `basis` of basic variables, and for each basic `i` a row expressing it through the nonbasic
variables, `x i = rhs i + ∑ j ∉ basis, coeff i j * x j`, together with an objective row
`objConst + ∑ j ∉ basis, objCoeff j * x j`. Entries of `rhs`, `coeff` and `objCoeff` outside these
index ranges are ignored. `IsSolution D x` says that `x : ι → K` satisfies every row (no sign
condition), and `D.value x` is the objective at `x`. The linear program described by `D` is to
maximize `D.value x` over `D.feasibleSet = {x | D.IsSolution x ∧ 0 ≤ x}`. Two dictionaries are
`Equivalent` when they have the same solutions and agree on the objective there.

The basic solution `D.basicSolution` sets the nonbasic variables to `0`; `D` is `Feasible` when
it is nonnegative, that is `0 ≤ rhs i` for every basic `i`.

## Source mapping

[Chvatal1983], Chapter 2, writes a dictionary as `x_i = b_i - ∑ a_ij x_j`, `z = v + ∑ c_j x_j`;
here the sign of the coefficients is absorbed into `coeff`, so `coeff i j = -a_ij`. Pivoting
on a basic `r` (leaving) and a nonbasic `s` (entering) with `coeff r s ≠ 0` solves row `r` for
`x s` and substitutes into the other rows and the objective (`pivot`); `pivot` sets the entries
outside the new index ranges to `0`. The entering variable increases along the edge
`D.basicSolution + t • D.ray s`; the ratio test bounds `t` by `D.ratio s r = rhs r / -coeff r s`
for the rows with `coeff r s < 0`.

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.Dictionary`: a simplex dictionary.
* `Dictionary.IsSolution`, `Dictionary.value`, `Dictionary.feasibleSet`: the linear program it
  describes; `Dictionary.Equivalent`: equivalence of dictionaries.
* `Dictionary.basicSolution`, `Dictionary.Feasible`: the basic solution and feasibility.
* `Dictionary.pivot`, `Dictionary.ray`, `Dictionary.ratio`: pivoting, the edge direction of an
  entering variable and the ratio test.

## Main results

* `Dictionary.equivalent_pivot`: a pivot on a nonzero coefficient yields an equivalent dictionary.
* `Dictionary.basicSolution_pivot`, `Dictionary.objConst_pivot`: the pivot moves the basic
  solution along the edge of the entering variable by the ratio of the leaving row.
* `Dictionary.feasible_pivot`, `Dictionary.objConst_le_pivot`: under the ratio test the pivot
  preserves feasibility, and with a nonnegative reduced cost it does not decrease the objective.
* `Dictionary.isGreatest_value`: if no reduced cost is positive, the basic solution of a feasible
  dictionary is optimal.
* `Dictionary.not_bddAbove_value`: if an entering variable has no leaving row, the objective is
  unbounded on the feasible set.

## References

* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

/-- A **simplex dictionary** ([Chvatal1983], Chapter 2) on the variables `ι`: each basic variable
`i ∈ basis` is expressed as `x i = rhs i + ∑ j ∉ basis, coeff i j * x j`, and the objective as
`objConst + ∑ j ∉ basis, objCoeff j * x j`. Entries outside these index ranges are ignored. -/
@[ext]
structure Dictionary (ι K : Type*) where
  /-- The basic variables. -/
  basis : Finset ι
  /-- The constant term of the row of each basic variable. -/
  rhs : ι → K
  /-- `coeff i j` is the coefficient of the nonbasic `x j` in the row of the basic `x i`. -/
  coeff : ι → ι → K
  /-- The constant term of the objective row: the objective value of the basic solution. -/
  objConst : K
  /-- The reduced costs: `objCoeff j` is the coefficient of the nonbasic `x j` in the
  objective row. -/
  objCoeff : ι → K

namespace Dictionary

open Finset

variable {ι K : Type*}

section Field

variable [Field K]

/-- `x` satisfies every row of `D`. No sign condition is imposed. -/
@[expose] def IsSolution [Fintype ι] [DecidableEq ι] (D : Dictionary ι K) (x : ι → K) : Prop :=
  ∀ i ∈ D.basis, x i = D.rhs i + ∑ j ∈ D.basisᶜ, D.coeff i j * x j

/-- The objective of `D` at `x`. -/
@[expose] def value [Fintype ι] [DecidableEq ι] (D : Dictionary ι K) (x : ι → K) : K :=
  D.objConst + ∑ j ∈ D.basisᶜ, D.objCoeff j * x j

/-- The basic solution of `D`: the nonbasic variables are `0`, so each basic `x i` is
`rhs i`. -/
@[expose] def basicSolution [DecidableEq ι] (D : Dictionary ι K) (i : ι) : K :=
  if i ∈ D.basis then D.rhs i else 0

/-- `D` and `D'` describe the same linear program: they have the same solutions, and their
objectives agree on them. -/
structure Equivalent [Fintype ι] [DecidableEq ι] (D D' : Dictionary ι K) : Prop where
  isSolution_iff : ∀ x, D.IsSolution x ↔ D'.IsSolution x
  value_eq : ∀ x, D.IsSolution x → D.value x = D'.value x

/-- The **pivot** of `D` on the leaving basic variable `r` and the entering nonbasic variable `s`
([Chvatal1983], Chapter 2): row `r` is solved for `x s`, which is substituted into the other rows
and into the objective. The new basis is `insert s (D.basis.erase r)`. Entries outside the new
index ranges are set to `0`. The result is meaningful when `r ∈ D.basis`, `s ∉ D.basis` and
`D.coeff r s ≠ 0`. -/
@[expose] def pivot [DecidableEq ι] (D : Dictionary ι K) (r s : ι) : Dictionary ι K :=
  let piv := D.coeff r s
  let rhsR := D.rhs r
  let objS := D.objCoeff s
  { basis := insert s (D.basis.erase r)
    rhs := fun i =>
      if i = s then -rhsR / piv
      else if i ∈ D.basis ∧ i ≠ r then D.rhs i - D.coeff i s * rhsR / piv
      else 0
    coeff := fun i j =>
      if j = s ∨ j ∈ D.basis ∧ j ≠ r then 0
      else if i = s then (if j = r then 1 / piv else -D.coeff r j / piv)
      else if i ∈ D.basis ∧ i ≠ r then
        (if j = r then D.coeff i s / piv
          else D.coeff i j - D.coeff i s * D.coeff r j / piv)
      else 0
    objConst := D.objConst - objS * rhsR / piv
    objCoeff := fun j =>
      if j = s ∨ j ∈ D.basis ∧ j ≠ r then 0
      else if j = r then objS / piv
      else D.objCoeff j - objS * D.coeff r j / piv }

/-- The edge direction of the nonbasic variable `s`: increasing `x s` by `t` while keeping the
other nonbasic variables at `0` changes each basic `x i` by `t * coeff i s`. -/
@[expose] def ray [DecidableEq ι] (D : Dictionary ι K) (s i : ι) : K :=
  if i = s then 1 else if i ∈ D.basis then D.coeff i s else 0

/-- The ratio test: when `coeff i s < 0`, row `i` stays nonnegative along the edge of `s` for
step lengths up to `rhs i / -coeff i s`. -/
@[expose] def ratio (D : Dictionary ι K) (s i : ι) : K := D.rhs i / -D.coeff i s

variable [Fintype ι] [DecidableEq ι] (D : Dictionary ι K)

namespace Equivalent

@[refl] protected theorem refl : D.Equivalent D := ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

variable {D} {D' D'' : Dictionary ι K}

@[symm] protected theorem symm (h : D.Equivalent D') : D'.Equivalent D :=
  ⟨fun x => (h.isSolution_iff x).symm, fun x hx => (h.value_eq x ((h.isSolution_iff x).2 hx)).symm⟩

@[trans] protected theorem trans (h : D.Equivalent D') (h' : D'.Equivalent D'') :
    D.Equivalent D'' :=
  ⟨fun x => (h.isSolution_iff x).trans (h'.isSolution_iff x),
    fun x hx => (h.value_eq x hx).trans (h'.value_eq x ((h.isSolution_iff x).1 hx))⟩

end Equivalent

omit [Fintype ι] in
theorem basicSolution_of_mem {i : ι} (hi : i ∈ D.basis) : D.basicSolution i = D.rhs i :=
  ite_eq_left hi

omit [Fintype ι] in
theorem basicSolution_of_notMem {i : ι} (hi : i ∉ D.basis) : D.basicSolution i = 0 :=
  ite_eq_right hi

theorem isSolution_basicSolution : D.IsSolution D.basicSolution := by
  simp +contextual [IsSolution, basicSolution, Finset.sum_eq_zero]

/-- A solution vanishing off the basis is the basic solution. -/
theorem eq_basicSolution_of_isSolution {x : ι → K} (hx : D.IsSolution x)
    (h0 : ∀ j ∉ D.basis, x j = 0) : x = D.basicSolution := funext fun i =>
  if hi : i ∈ D.basis then by simp +contextual [basicSolution, hi, hx i hi, h0, Finset.sum_eq_zero]
  else by simp [basicSolution, hi, h0 i hi]

theorem value_basicSolution : D.value D.basicSolution = D.objConst := by
  simp [value, basicSolution, Finset.sum_eq_zero]

/-! ### Pivoting -/

omit [Fintype ι] in
theorem pivot_basis (r s : ι) : (D.pivot r s).basis = insert s (D.basis.erase r) := rfl

omit [Fintype ι] in
theorem mem_pivot_basis {r s i : ι} :
    i ∈ (D.pivot r s).basis ↔ i = s ∨ i ∈ D.basis ∧ i ≠ r := by
  rw [pivot_basis, Finset.mem_insert, Finset.mem_erase, and_comm]

omit [Fintype ι] in
theorem card_pivot_basis {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis) :
    #(D.pivot r s).basis = #D.basis := by
  rw [pivot_basis, Finset.card_insert_of_notMem (by simp [hs]), Finset.card_erase_of_mem hr,
    Nat.sub_add_cancel (Finset.card_pos.2 ⟨r, hr⟩)]

private theorem pivot_elim_row {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (ha : D.coeff r s ≠ 0) (x : ι → K) {v v' : K} {c c' : ι → K}
    (hv : v' = v - c s * D.rhs r / D.coeff r s)
    (hc : ∀ j ∉ (D.pivot r s).basis,
      c' j = if j = r then c s / D.coeff r s else c j - c s * D.coeff r j / D.coeff r s) :
    v' + ∑ j ∈ (D.pivot r s).basisᶜ, c' j * x j =
      v + ∑ j ∈ D.basisᶜ, c j * x j +
        c s / D.coeff r s * (x r - (D.rhs r + ∑ j ∈ D.basisᶜ, D.coeff r j * x j)) := by
  have hcompl : (D.pivot r s).basisᶜ = insert r (D.basisᶜ.erase s) :=
    ext fun j => by grind [mem_compl, mem_pivot_basis]
  have hsum : ∑ j ∈ D.basisᶜ.erase s, c' j * x j = ∑ j ∈ D.basisᶜ.erase s, c j * x j -
      c s / D.coeff r s * ∑ j ∈ D.basisᶜ.erase s, D.coeff r j * x j := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by grind [hc j, mem_compl, mem_pivot_basis]
  grind [sum_insert (show r ∉ D.basisᶜ.erase s by simp [hr]), hc r, mem_pivot_basis,
    add_sum_erase _ (fun j => c j * x j) (mem_compl.2 hs),
    add_sum_erase _ (fun j => D.coeff r j * x j) (mem_compl.2 hs)]

/-- A pivot on a nonzero coefficient preserves the solutions. -/
theorem isSolution_pivot_iff {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (ha : D.coeff r s ≠ 0) {x : ι → K} : (D.pivot r s).IsSolution x ↔ D.IsSolution x := by
  have hnew_s := D.pivot_elim_row hr hs ha x (v := 0) (c := fun j => if j = s then 1 else 0)
    (v' := (D.pivot r s).rhs s) (c' := (D.pivot r s).coeff s)
    (by grind [pivot]) fun j hj => by grind [pivot, mem_pivot_basis]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_compl.2 hs, ite_true, zero_add] at hnew_s
  have hnew_i (i : ι) (hi : i ∈ D.basis) (hir : i ≠ r) :=
    D.pivot_elim_row hr hs ha x (v := D.rhs i) (c := D.coeff i) (v' := (D.pivot r s).rhs i)
      (c' := (D.pivot r s).coeff i) (by grind [pivot]) fun j hj => by grind [pivot, mem_pivot_basis]
  exact ⟨fun h i hi => by grind [h s, h i, hnew_i i hi, mem_pivot_basis],
    fun h i hi => by grind [h r hr, h i, hnew_i i, mem_pivot_basis]⟩

/-- A pivot on a nonzero coefficient preserves the objective on solutions. -/
theorem value_pivot {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis) (ha : D.coeff r s ≠ 0)
    {x : ι → K} (hx : D.IsSolution x) : (D.pivot r s).value x = D.value x := by
  simpa only [value, hx r hr, sub_self, mul_zero, add_zero] using
    D.pivot_elim_row hr hs ha x (v := D.objConst) (c := D.objCoeff) (v' := (D.pivot r s).objConst)
      (c' := (D.pivot r s).objCoeff) rfl fun j hj => by grind [pivot, mem_pivot_basis]

/-- **Pivoting yields an equivalent dictionary** ([Chvatal1983], Chapter 2): a pivot on a basic
`r`, a nonbasic `s` and a nonzero coefficient `D.coeff r s` preserves the solutions and the
objective. -/
theorem equivalent_pivot {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (ha : D.coeff r s ≠ 0) : D.Equivalent (D.pivot r s) :=
  ⟨fun _ => (D.isSolution_pivot_iff hr hs ha).symm, fun _ hx => (D.value_pivot hr hs ha hx).symm⟩

/-! ### The edge direction of an entering variable -/

omit [Fintype ι] in
theorem ray_self (s : ι) : D.ray s s = 1 := ite_eq_left rfl

omit [Fintype ι] in
theorem ray_of_mem {s i : ι} (hi : i ∈ D.basis) (hs : s ∉ D.basis) :
    D.ray s i = D.coeff i s := by
  rw [ray, ite_eq_right (show i ≠ s from fun h => hs (h ▸ hi)), ite_eq_left hi]

omit [Fintype ι] in
theorem ray_of_notMem {s i : ι} (hi : i ∉ D.basis) (his : i ≠ s) : D.ray s i = 0 := by
  rw [ray, ite_eq_right his, ite_eq_right hi]

private theorem sum_add_smul_ray {s : ι} (hs : s ∉ D.basis) (f x : ι → K) (t : K) :
    ∑ j ∈ D.basisᶜ, f j * (x + t • D.ray s) j = ∑ j ∈ D.basisᶜ, f j * x j + t * f s := by
  simp [show ∀ j, (x + t • D.ray s) j = x j + t * D.ray s j from fun _ => rfl, mul_add,
    Finset.sum_add_distrib, Finset.sum_eq_single_of_mem s (Finset.mem_compl.2 hs)
      (f := fun j => f j * (t * D.ray s j))
      (fun j hj hjs => by simp [ray, Finset.mem_compl.1 hj, hjs]), D.ray_self, mul_comm]

/-- Moving a solution along the edge of a nonbasic variable keeps it a solution. -/
theorem isSolution_add_smul_ray {s : ι} (hs : s ∉ D.basis) {x : ι → K} (hx : D.IsSolution x)
    (t : K) : D.IsSolution (x + t • D.ray s) :=
  fun i hi => (congrArg (x i + t * ·) (D.ray_of_mem hi hs)).trans
    (by rw [D.sum_add_smul_ray hs, ← add_assoc, ← hx i hi])

/-- Along the edge of a nonbasic `s` the objective changes at rate `objCoeff s`. -/
theorem value_add_smul_ray {s : ι} (hs : s ∉ D.basis) (x : ι → K) (t : K) :
    D.value (x + t • D.ray s) = D.value x + t * D.objCoeff s := by
  rw [value, value, D.sum_add_smul_ray hs, add_assoc]

omit [Fintype ι] in
/-- The pivot on `r` and `s` moves the basic solution along the edge of `s` by the ratio of
row `r`. -/
theorem basicSolution_pivot [Finite ι] {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (ha : D.coeff r s ≠ 0) :
    (D.pivot r s).basicSolution = D.basicSolution + D.ratio s r • D.ray s := by
  let _ := Fintype.ofFinite ι
  exact ((D.pivot r s).eq_basicSolution_of_isSolution ((D.isSolution_pivot_iff hr hs ha).2
    (D.isSolution_add_smul_ray hs D.isSolution_basicSolution _)) fun j hj =>
    show D.basicSolution j + D.ratio s r * D.ray s j = 0 by
      grind [basicSolution, mem_pivot_basis, ray, ratio]).symm

omit [Fintype ι] in
/-- The pivot on `r` and `s` changes the objective value of the basic solution by
`objCoeff s * ratio s r`. -/
theorem objConst_pivot (r s : ι) :
    (D.pivot r s).objConst = D.objConst + D.objCoeff s * D.ratio s r := by
  grind [pivot, ratio]

end Field

section Materialize

/-- Binary search for `x` in a sorted array `elems` over `[lo, hi)`. -/
private def bsearchIdx {ι : Type*} [LinearOrder ι] (elems : Array ι) (x : ι) (lo hi : ℕ) :
    Option (Fin elems.size) :=
  if h : lo < hi ∧ hi ≤ elems.size then
    let mid := lo + (hi - lo) / 2
    let y := elems[mid]'(by omega)
    if x < y then bsearchIdx elems x lo mid
    else if y < x then bsearchIdx elems x (mid + 1) hi
    else some ⟨mid, by omega⟩
  else none
termination_by hi - lo

private theorem bsearchIdx_sound {ι : Type*} [LinearOrder ι] (elems : Array ι) (x : ι) :
    ∀ {lo hi : ℕ} {idx : Fin elems.size},
      bsearchIdx elems x lo hi = some idx → elems[idx] = x := by
  intro lo hi idx h
  fun_induction bsearchIdx elems x lo hi with
  | case1 _ _ _ _ _ _ ih => exact ih h
  | case2 _ _ _ _ _ _ _ ih => exact ih h
  | case3 _ _ _ _ _ hlt hgt =>
    cases Option.some.inj h
    exact le_antisymm (not_lt.1 hlt) (not_lt.1 hgt)
  | case4 => cases h

private theorem bsearchIdx_complete {ι : Type*} [LinearOrder ι] (elems : Array ι)
    (hmono : ∀ i j (hi : i < elems.size) (hj : j < elems.size), i < j → elems[i] ≤ elems[j])
    (x : ι) :
    ∀ {lo hi : ℕ}, hi ≤ elems.size →
      (∃ k : Fin elems.size, lo ≤ k.val ∧ k.val < hi ∧ elems[k] = x) →
      ∃ idx : Fin elems.size, bsearchIdx elems x lo hi = some idx := by
  intro lo hi hhi hk
  fun_induction bsearchIdx elems x lo hi with
  | case1 lo hi h mid y hlt ih =>
    obtain ⟨k, hlo, khi, hkx⟩ := hk
    have hkm : k.val < mid := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
      · exact hlt.ne (hkx.symm.trans (by simp [y, heq]))
      · exact hlt.not_ge (hkx ▸ hmono mid k.val (by omega) k.isLt hgt)
    exact ih (by omega) ⟨k, hlo, hkm, hkx⟩
  | case2 lo hi h mid y hlt hgt ih =>
    obtain ⟨k, hlo, khi, hkx⟩ := hk
    have hmk : mid < k.val := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt'
      · exact hgt.ne (by simpa [y, ← heq] using hkx)
      · exact hgt.not_ge (hkx ▸ hmono k.val mid k.isLt (by omega) hlt')
    exact ih hhi ⟨k, by omega, khi, hkx⟩
  | case3 lo hi h mid => exact ⟨⟨mid, by omega⟩, rfl⟩
  | case4 lo hi h =>
    obtain ⟨k, hlo, khi, _⟩ := hk
    exact absurd ⟨Nat.lt_of_le_of_lt hlo khi, hhi⟩ h

/-- Materialize the `rhs`, `coeff`, and `objCoeff` tables of `D` into vectors indexed by the
sorted enumeration of `ι`, so subsequent entry lookups run in `O(log |ι|)` time without nested
pivot closures. -/
def materialize [Fintype ι] [LinearOrder ι] [Zero K] (D : Dictionary ι K) : Dictionary ι K :=
  let elems : Array ι := (Finset.univ.sort (· ≤ ·)).toArray
  let rhsVec : Vector K elems.size := Vector.ofFn fun i => D.rhs elems[i]
  let objVec : Vector K elems.size := Vector.ofFn fun i => D.objCoeff elems[i]
  let coeffVec : Vector (Vector K elems.size) elems.size :=
    Vector.ofFn fun i => Vector.ofFn fun j => D.coeff elems[i] elems[j]
  { basis := D.basis
    rhs := fun i =>
      match bsearchIdx elems i 0 elems.size with
      | some ix => rhsVec[ix.val]
      | none => 0
    coeff := fun i j =>
      match bsearchIdx elems i 0 elems.size with
      | some ix =>
        match bsearchIdx elems j 0 elems.size with
        | some iy => (coeffVec[ix.val])[iy.val]
        | none => 0
      | none => 0
    objConst := D.objConst
    objCoeff := fun j =>
      match bsearchIdx elems j 0 elems.size with
      | some iy => objVec[iy.val]
      | none => 0 }

/-- Materializing a dictionary preserves it identically. -/
@[simp]
theorem materialize_eq [Fintype ι] [LinearOrder ι] [Zero K] (D : Dictionary ι K) :
    D.materialize = D := by
  let l := Finset.univ.sort (· ≤ · : ι → ι → Prop)
  let elems := l.toArray
  have hmono : ∀ i j (hi : i < elems.size) (hj : j < elems.size),
      i < j → elems[i] ≤ elems[j] :=
    List.pairwise_iff_getElem.1 (Finset.pairwise_sort (Finset.univ : Finset ι) (· ≤ ·))
  have hfind (x : ι) : ∃ idx : Fin elems.size, bsearchIdx elems x 0 elems.size = some idx := by
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ x))
    exact bsearchIdx_complete elems hmono x le_rfl ⟨⟨k, hk⟩, Nat.zero_le k, hk, hkx⟩
  apply Dictionary.ext
  · rfl
  · funext i
    obtain ⟨ix, hix⟩ := hfind i
    dsimp only [materialize]
    change (match bsearchIdx elems i 0 elems.size with | some ix => _ | none => 0) = D.rhs i
    rw [hix]
    simp only [Vector.getElem_ofFn]
    exact congrArg D.rhs (bsearchIdx_sound elems i hix)
  · funext i j
    obtain ⟨ix, hix⟩ := hfind i
    obtain ⟨iy, hiy⟩ := hfind j
    dsimp only [materialize]
    change (match bsearchIdx elems i 0 elems.size with
      | some ix => match bsearchIdx elems j 0 elems.size with | some iy => _ | none => 0
      | none => 0) = D.coeff i j
    rw [hix, hiy]
    simp only [Vector.getElem_ofFn]
    exact congrArg₂ D.coeff (bsearchIdx_sound elems i hix) (bsearchIdx_sound elems j hiy)
  · rfl
  · funext j
    obtain ⟨iy, hiy⟩ := hfind j
    dsimp only [materialize]
    change (match bsearchIdx elems j 0 elems.size with | some iy => _ | none => 0) = D.objCoeff j
    rw [hiy]
    simp only [Vector.getElem_ofFn]
    exact congrArg D.objCoeff (bsearchIdx_sound elems j hiy)

end Materialize

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `D` is **feasible** when its basic solution is nonnegative ([Chvatal1983], Chapter 2). -/
@[expose] def Feasible (D : Dictionary ι K) : Prop := ∀ i ∈ D.basis, 0 ≤ D.rhs i

/-- The feasible set of the linear program described by `D`. -/
def feasibleSet [Fintype ι] [DecidableEq ι] (D : Dictionary ι K) : Set (ι → K) :=
  {x | D.IsSolution x ∧ 0 ≤ x}

variable [Fintype ι] [DecidableEq ι] (D : Dictionary ι K)

omit [IsStrictOrderedRing K] in
theorem mem_feasibleSet {x : ι → K} : x ∈ D.feasibleSet ↔ D.IsSolution x ∧ 0 ≤ x := Iff.rfl

omit [Fintype ι] [IsStrictOrderedRing K] in
theorem feasible_iff_nonneg_basicSolution : D.Feasible ↔ 0 ≤ D.basicSolution :=
  ⟨fun h i => by by_cases hi : i ∈ D.basis <;> simp [basicSolution, hi, h i],
    fun h i hi => D.basicSolution_of_mem hi ▸ h i⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ratio_nonneg (hD : D.Feasible) {s r : ι} (hr : r ∈ D.basis) (har : D.coeff r s < 0) :
    0 ≤ D.ratio s r :=
  div_nonneg (hD r hr) (neg_nonneg.2 har.le)

omit [Fintype ι] in
/-- **The ratio test preserves feasibility** ([Chvatal1983], Chapter 2): pivoting a feasible
dictionary on a row `r` with `coeff r s < 0` of minimal ratio yields a feasible dictionary. -/
theorem feasible_pivot [Finite ι] (hD : D.Feasible) {r s : ι} (hr : r ∈ D.basis) (hs : s ∉ D.basis)
    (har : D.coeff r s < 0)
    (hmin : ∀ i ∈ D.basis, D.coeff i s < 0 → D.ratio s r ≤ D.ratio s i) :
    (D.pivot r s).Feasible := by
  rw [feasible_iff_nonneg_basicSolution, D.basicSolution_pivot hr hs har.ne]
  intro i
  change 0 ≤ D.basicSolution i + D.ratio s r * D.ray s i
  by_cases hi : i ∈ D.basis
  · rw [D.basicSolution_of_mem hi, D.ray_of_mem hi hs]
    exact (lt_or_ge (D.coeff i s) 0).elim
      (fun h => by
        simpa [sub_eq_add_neg, mul_neg] using
          sub_nonneg.2 ((le_div_iff₀ (neg_pos.2 h)).1 (hmin i hi h)))
      (fun h => add_nonneg (hD i hi) (mul_nonneg (D.ratio_nonneg hD hr har) h))
  · by_cases his : i = s
    · simpa [his, D.basicSolution_of_notMem hs, D.ray_self] using D.ratio_nonneg hD hr har
    · simp [D.basicSolution_of_notMem hi, D.ray_of_notMem hi his]

omit [Fintype ι] in
/-- A pivot on a row `r` with `coeff r s < 0` of a feasible dictionary, entering a variable with
nonnegative reduced cost, does not decrease the objective value of the basic solution. -/
theorem objConst_le_pivot (hD : D.Feasible) {r s : ι} (hr : r ∈ D.basis)
    (har : D.coeff r s < 0) (hc : 0 ≤ D.objCoeff s) : D.objConst ≤ (D.pivot r s).objConst :=
  D.objConst_pivot r s ▸ le_add_of_nonneg_right (mul_nonneg hc (D.ratio_nonneg hD hr har))

theorem value_le_objConst (h : ∀ j ∉ D.basis, D.objCoeff j ≤ 0) {x : ι → K} (hx : 0 ≤ x) :
    D.value x ≤ D.objConst :=
  add_le_of_nonpos_right (Finset.sum_induction _ (· ≤ 0) (fun _ _ => add_nonpos) le_rfl
    fun j hj => mul_nonpos_of_nonpos_of_nonneg (h j (Finset.mem_compl.1 hj)) (hx j))

/-- **Optimality certificate** ([Chvatal1983], Chapter 2): if no reduced cost of a feasible
dictionary is positive, its basic solution is optimal, with value `objConst`. -/
theorem isGreatest_value (hD : D.Feasible) (h : ∀ j ∉ D.basis, D.objCoeff j ≤ 0) :
    IsGreatest (D.value '' D.feasibleSet) D.objConst :=
  ⟨⟨D.basicSolution, ⟨D.isSolution_basicSolution, D.feasible_iff_nonneg_basicSolution.1 hD⟩,
    D.value_basicSolution⟩, fun _ ⟨_, ⟨_, hx⟩, h'⟩ => h' ▸ D.value_le_objConst h hx⟩

omit [Fintype ι] in
theorem ray_nonneg {s : ι} (hs : s ∉ D.basis) (h : ∀ i ∈ D.basis, 0 ≤ D.coeff i s) :
    0 ≤ D.ray s :=
  fun i => if hi : i ∈ D.basis then D.ray_of_mem hi hs ▸ h i hi
    else by by_cases his : i = s <;> simp [ray, hi, his]

/-- **Unboundedness certificate** ([Chvatal1983], Chapters 2–3): if a nonbasic variable of a
feasible dictionary has a positive reduced cost and no row bounds its increase, the objective is
unbounded on the feasible set. -/
theorem not_bddAbove_value (hD : D.Feasible) {s : ι} (hs : s ∉ D.basis)
    (hc : 0 < D.objCoeff s) (h : ∀ i ∈ D.basis, 0 ≤ D.coeff i s) :
    ¬BddAbove (D.value '' D.feasibleSet) := by
  rintro ⟨M, hM⟩
  have hle := hM ⟨D.basicSolution + (max 0 (M + 1 - D.objConst) / D.objCoeff s) • D.ray s,
    ⟨D.isSolution_add_smul_ray hs D.isSolution_basicSolution _, fun i => add_nonneg
      (D.feasible_iff_nonneg_basicSolution.1 hD i)
      (mul_nonneg (div_nonneg (le_max_left 0 _) hc.le) (D.ray_nonneg hs h i))⟩, rfl⟩
  rw [D.value_add_smul_ray hs, D.value_basicSolution, div_mul_cancel₀ _ hc.ne'] at hle
  exact (lt_add_one M).not_ge ((sub_le_iff_le_add'.1 (le_max_right 0 _)).trans hle)

omit [IsStrictOrderedRing K] in
theorem feasibleSet_eq {D' : Dictionary ι K} (h : D.Equivalent D') :
    D.feasibleSet = D'.feasibleSet :=
  Set.ext fun x => and_congr_left' (h.isSolution_iff x)

omit [IsStrictOrderedRing K] in
/-- Equivalent dictionaries describe the same linear program. -/
theorem image_value_feasibleSet_eq {D' : Dictionary ι K} (h : D.Equivalent D') :
    D.value '' D.feasibleSet = D'.value '' D'.feasibleSet :=
  D.feasibleSet_eq h ▸ Set.image_congr fun x hx => h.value_eq x hx.1

end Ordered

end Dictionary

end Cslib.Algorithms.Lean.Simplex
