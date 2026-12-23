/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Sort
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Matrix.OfLists
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Kernel-checked adjugates of matrices of multivariate polynomials

The resolvent check of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate` checks
`(s I - A) Y (s) = χ (s) I` for a rational matrix `A`, so that `(s I - A)⁻¹ = Y (s) / χ (s)`
wherever `χ (s) ≠ 0`. This module checks the same kind of identity, `M Y = D I`, for a square
matrix `M` whose entries are **multivariate** polynomials over `ℚ`, with a certificate `Y` and
`D` of the same kind. The motivating case is the pencil `s E (p) - F (p)` of a circuit whose
component values `p` are symbols: the variables are the Laplace variable `s` and the components.

## Polynomials as term lists

A `Cslib.LinearAlgebra.SymPoly` is a list of terms (`SymPoly.Term`), each a monomial `vars` (a
list of variable indices, with repetitions) and a rational coefficient `coeff`. Its meaning is
the polynomial `SymPoly.toMvPolynomial P : MvPolynomial ℕ ℚ`, and its value at `v : ℕ → K` in
any commutative `ℚ`-algebra `K` is `SymPoly.eval v P`, the evaluation of that polynomial.
Products (`SymPoly.mul`, which multiplies monomials by inserting variables with
`List.insertSorted`, the kernel-evaluable `List.orderedInsert`) and sums (`++`) are computed
term by term.

By convention the variable list of a monomial is **sorted** (`[0, 2, 2]` for `x₀ x₂²`); `mul`
keeps sorted lists sorted. `SymPoly.normalize` sorts the terms by a numeric key of their
variable lists (`SymPoly.normalize.key`, the exponent vector packed in base `64`) and, where keys
are equal, by core's lexicographic `List.lex`, with a natural bottom-up merge sort. It adds terms
whose variable lists are equal **as written** as soon as two runs meet, and drops zero sums. For
`n` terms it makes `O(n log n)` comparisons of keys; terms with equal keys also compare their
variable lists. `List.sortBy` followed by one pass that adds equal neighbours computes the same
result, but keeps all `n` terms until the end; products of polynomials repeat each monomial many
times, so merging early saves the kernel time and memory.

`SymPoly.isZero P`, whether `normalize P` is empty, is a **sound zero check**: `isZero P` implies
that `P` is the zero polynomial (`SymPoly.toMvPolynomial_eq_zero_of_isZero`), and only that is
proved. It may reject the zero polynomial: `[⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩]` is zero but fails the
check, because its two variable lists differ as written. A failed check proves nothing.

## The adjugate check

`Cslib.LinearAlgebra.adjCheck N M Y D` checks, for `N × N` matrices `M` and `Y` of term lists
given by their rows, that every entry of `M Y - D I` passes the zero check. It reads `M` and `Y`
at the given dimension `N`: a missing row or entry is the zero polynomial, and rows and entries
beyond `N` are ignored (as in `Cslib.LinearAlgebra.SymPoly.evalRows`). Acceptance gives
`M (v) Y (v) = D (v) I` at every point `v` of every commutative `ℚ`-algebra
(`Cslib.LinearAlgebra.adjCheck_mul`), and, in a field, at every point with `D (v) ≠ 0`, that
`M (v)` is invertible with inverse `Y (v) / D (v)` (`Cslib.LinearAlgebra.adjCheck_inv`).
`D` need not be the determinant of `M`; the check pins down only the identity.

## Main definitions

* `Cslib.LinearAlgebra.SymPoly.Term`, `Cslib.LinearAlgebra.SymPoly`, `SymPoly.toMvPolynomial`,
  `SymPoly.eval`, `SymPoly.mul`, `SymPoly.normalize`, `SymPoly.isZero`.
* `Cslib.LinearAlgebra.SymPoly.evalRows`: the matrix of values of rows of term lists.
* `Cslib.LinearAlgebra.adjCheck`.

## Main results

* `Cslib.LinearAlgebra.SymPoly.toMvPolynomial_mul`, `toMvPolynomial_normalize`,
  `toMvPolynomial_eq_zero_of_isZero`, `toMvPolynomial_eq_of_isZero_sub`.
* `Cslib.LinearAlgebra.adjCheck_mul`, `Cslib.LinearAlgebra.adjCheck_inv`.
-/

public section

open Matrix MvPolynomial Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- A term of a `SymPoly`: a monomial and its coefficient. -/
structure SymPoly.Term where
  /-- The monomial, as the list of its variables with repetitions, sorted by convention
  (`[0, 2, 2]` is `x₀ x₂²`). -/
  vars : List ℕ
  /-- The coefficient. -/
  coeff : ℚ

/-- A multivariate polynomial over `ℚ` in the variables `0, 1, 2, …`, as a list of terms
(`SymPoly.Term`). Equal monomials may occur more than once. -/
abbrev SymPoly := List SymPoly.Term

namespace SymPoly

/-- The polynomial of a term list. -/
@[expose] noncomputable def toMvPolynomial (P : SymPoly) : MvPolynomial ℕ ℚ :=
  (P.map fun t => C t.coeff * (t.vars.map X).prod).sum

/-- The value of a term list at the point `v`, in a commutative `ℚ`-algebra. -/
@[expose] noncomputable def eval {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    (P : SymPoly) : K :=
  aeval v P.toMvPolynomial

/-- The constant `c` (the empty list for `0`). -/
@[expose] def const (c : ℚ) : SymPoly := if c = 0 then [] else [⟨[], c⟩]

/-- The variable `i`. -/
@[expose] def var (i : ℕ) : SymPoly := [⟨[i], 1⟩]

/-- The multiple `c P`. -/
@[expose] def scale (c : ℚ) (P : SymPoly) : SymPoly :=
  P.map fun t => { t with coeff := c * t.coeff }

/-- The product, term by term. -/
@[expose] def mul (P Q : SymPoly) : SymPoly :=
  P.flatMap fun t => Q.map fun u => ⟨mergeVars t.vars u.vars, t.coeff * u.coeff⟩
where
  /-- The product of two sorted monomials, sorted: the variables of `xs` inserted into `ys` by
  `List.insertSorted`, which is `List.orderedInsert (· ≤ ·)` with a body the kernel can evaluate
  in a module that imports this one. -/
  mergeVars (xs ys : List ℕ) : List ℕ := xs.foldr List.insertSorted ys

/-- The normal form: terms sorted by `normalize.le` with a natural bottom-up merge sort (starting
from the runs of increasing keys), terms with equal variable lists (as written) added, zero
coefficients dropped. -/
@[expose] def normalize (P : SymPoly) : SymPoly :=
  (mergeAll P.length (runs ((P.filter fun t => t.coeff ≠ 0).map fun t => (key t.vars, t)))).map
    Prod.snd
where
  /-- The sort key of a variable list: its exponent vector packed in base `64`, `∑ 64 ^ v`.
  Multiplying monomials adds keys, so a product of a term with a key-sorted list is key-sorted
  (a run of the merge sort). Different variable lists can share a key: an exponent of `64` or more
  carries (`x₀ ^ 64` and `x₁`), and so do two orders of the same variables. -/
  key (vs : List ℕ) : ℕ := vs.foldl (fun a v => a + 64 ^ v) 0
  /-- The order of keyed terms: by key and, where keys are equal, by `List.lex` on the variable
  lists, so that a third list with the same key cannot separate two equal ones. -/
  le (x y : ℕ × Term) : Bool :=
    Nat.blt x.1 y.1 || (Nat.beq x.1 y.1 && !y.2.vars.lex x.2.vars)
  /-- Merge two keyed term lists sorted by `le`, adding terms with equal key and variable list and
  dropping zero sums; `n` is fuel (the sum of the lengths suffices). -/
  merge : ℕ → List (ℕ × Term) → List (ℕ × Term) → List (ℕ × Term)
    | 0, xs, ys => xs ++ ys
    | _ + 1, [], ys => ys
    | _ + 1, x :: xs, [] => x :: xs
    | n + 1, x :: xs, y :: ys =>
      if x.1 = y.1 ∧ x.2.vars = y.2.vars then
        (if x.2.coeff + y.2.coeff = 0 then merge n xs ys
          else (x.1, ⟨x.2.vars, x.2.coeff + y.2.coeff⟩) :: merge n xs ys)
      else if le x y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys
  /-- The maximal runs of strictly increasing keys, the natural start of the merge sort. -/
  runs : List (ℕ × Term) → List (List (ℕ × Term))
    | [] => []
    | x :: xs =>
      match runs xs with
      | (y :: r) :: rs => if x.1 < y.1 then (x :: y :: r) :: rs else [x] :: (y :: r) :: rs
      | rs => [x] :: rs
  /-- One round of the merge sort: merge neighbouring runs. -/
  mergePairs : List (List (ℕ × Term)) → List (List (ℕ × Term))
    | a :: b :: rest => merge (a.length + b.length) a b :: mergePairs rest
    | l => l
  /-- Rounds of `mergePairs` until one run is left; `n` is fuel. -/
  mergeAll : ℕ → List (List (ℕ × Term)) → List (ℕ × Term)
    | 0, ls => ls.flatten
    | _ + 1, [] => []
    | _ + 1, [a] => a
    | n + 1, a :: b :: rest => mergeAll n (mergePairs (a :: b :: rest))

/-- **The sound zero check**: whether the normal form is empty; then `P` is the zero polynomial
(`toMvPolynomial_eq_zero_of_isZero`). Variable lists are compared as written, so the check can
reject the zero polynomial when they are not sorted (`[⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩]`). -/
@[expose] def isZero (P : SymPoly) : Bool := (normalize P).isEmpty

@[simp] theorem toMvPolynomial_nil : toMvPolynomial [] = 0 := rfl

theorem toMvPolynomial_cons (t : Term) (P : SymPoly) :
    toMvPolynomial (t :: P) = C t.coeff * (t.vars.map X).prod + toMvPolynomial P := by
  simp [toMvPolynomial]

@[simp] theorem toMvPolynomial_append (P Q : SymPoly) :
    toMvPolynomial (P ++ Q) = toMvPolynomial P + toMvPolynomial Q := by
  simp [toMvPolynomial]

@[simp] theorem toMvPolynomial_const (c : ℚ) : toMvPolynomial (const c) = C c := by
  unfold const
  split_ifs with h <;> simp [toMvPolynomial, h]

@[simp] theorem toMvPolynomial_var (i : ℕ) : toMvPolynomial (var i) = X i := by
  simp [toMvPolynomial, var]

@[simp] theorem toMvPolynomial_scale (c : ℚ) (P : SymPoly) :
    toMvPolynomial (scale c P) = C c * toMvPolynomial P := by
  induction P with
  | nil => simp [scale]
  | cons t P ih =>
    simp only [scale, List.map_cons] at ih ⊢
    rw [toMvPolynomial_cons, toMvPolynomial_cons, ih, map_mul]
    ring

private theorem mergeVars_perm (xs ys : List ℕ) : (mul.mergeVars xs ys).Perm (xs ++ ys) := by
  induction xs with
  | nil => simp [mul.mergeVars]
  | cons x xs ih =>
    simp only [mul.mergeVars, List.foldr_cons] at ih ⊢
    rw [List.insertSorted_eq_orderedInsert]
    exact (List.perm_orderedInsert _ x _).trans (ih.cons x)

private theorem toMvPolynomial_map_mul (t : Term) (Q : SymPoly) :
    toMvPolynomial (Q.map fun u => ⟨mul.mergeVars t.vars u.vars, t.coeff * u.coeff⟩) =
      C t.coeff * (t.vars.map X).prod * toMvPolynomial Q := by
  induction Q with
  | nil => simp
  | cons u Q ih =>
    rw [List.map_cons, toMvPolynomial_cons, ih, toMvPolynomial_cons, mul_add,
      ((mergeVars_perm t.vars u.vars).map X).prod_eq, List.map_append, List.prod_append, map_mul]
    ring

/-- `mul` computes the product. -/
@[simp] theorem toMvPolynomial_mul (P Q : SymPoly) :
    toMvPolynomial (mul P Q) = toMvPolynomial P * toMvPolynomial Q := by
  induction P with
  | nil => simp [mul]
  | cons t P ih =>
    simp only [mul, List.flatMap_cons, toMvPolynomial_append] at ih ⊢
    rw [ih, toMvPolynomial_cons, add_mul, toMvPolynomial_map_mul]

/-- The polynomial of a keyed term list. -/
private noncomputable abbrev keyedPoly (l : List (ℕ × Term)) : MvPolynomial ℕ ℚ :=
  toMvPolynomial (l.map Prod.snd)

private theorem keyedPoly_cons (x : ℕ × Term) (l : List (ℕ × Term)) :
    keyedPoly (x :: l) = C x.2.coeff * (x.2.vars.map X).prod + keyedPoly l := by
  simp [keyedPoly, toMvPolynomial_cons]

/-- `merge` adds the polynomials. -/
private theorem keyedPoly_merge : ∀ (n : ℕ) (xs ys : List (ℕ × Term)),
    keyedPoly (normalize.merge n xs ys) = keyedPoly xs + keyedPoly ys
  | 0, xs, ys => by simp [normalize.merge, keyedPoly]
  | _ + 1, [], ys => by simp [normalize.merge, keyedPoly]
  | _ + 1, x :: xs, [] => by simp [normalize.merge, keyedPoly]
  | n + 1, x :: xs, y :: ys => by
    unfold normalize.merge
    split_ifs with h₁ h₂ h₃
    · rw [keyedPoly_merge, keyedPoly_cons, keyedPoly_cons, h₁.2]
      have h0 : C x.2.coeff * (y.2.vars.map X).prod + C y.2.coeff * (y.2.vars.map X).prod =
          (0 : MvPolynomial ℕ ℚ) := by rw [← add_mul, ← map_add, h₂, map_zero, zero_mul]
      rw [add_add_add_comm, h0, zero_add]
    · rw [keyedPoly_cons, keyedPoly_merge, keyedPoly_cons, keyedPoly_cons, h₁.2, map_add]
      ring
    · simp only [keyedPoly_cons, keyedPoly_merge]
      ring
    · simp only [keyedPoly_cons, keyedPoly_merge]
      ring

private theorem keyedPoly_mergePairs : ∀ ls : List (List (ℕ × Term)),
    ((normalize.mergePairs ls).map keyedPoly).sum = (ls.map keyedPoly).sum
  | a :: b :: rest => by
    simp only [normalize.mergePairs, List.map_cons, List.sum_cons, keyedPoly_merge,
      keyedPoly_mergePairs rest, add_assoc]
  | [] => rfl
  | [_] => rfl

private theorem keyedPoly_mergeAll : ∀ (n : ℕ) (ls : List (List (ℕ × Term))),
    keyedPoly (normalize.mergeAll n ls) = (ls.map keyedPoly).sum
  | 0, ls => by
    simp only [normalize.mergeAll, keyedPoly, List.map_flatten, toMvPolynomial]
    rw [List.sum_flatten, List.map_map, List.map_map]
    rfl
  | _ + 1, [] => rfl
  | _ + 1, [a] => by simp [normalize.mergeAll]
  | n + 1, a :: b :: rest => by
    rw [normalize.mergeAll, keyedPoly_mergeAll n, keyedPoly_mergePairs]

private theorem keyedPoly_runs : ∀ l : List (ℕ × Term),
    ((normalize.runs l).map keyedPoly).sum = keyedPoly l
  | [] => rfl
  | x :: xs => by
    have ih := keyedPoly_runs xs
    unfold normalize.runs
    split
    · rename_i y r rs h
      rw [h] at ih
      have h0 : keyedPoly [] = 0 := rfl
      split_ifs <;> simp only [List.map_cons, List.sum_cons, keyedPoly_cons] at ih ⊢ <;>
        rw [← ih] <;> simp [h0, add_assoc]
    · rw [List.map_cons, List.sum_cons, ih, keyedPoly_cons, keyedPoly_cons]
      simp [keyedPoly]

private theorem keyedPoly_keys (P : SymPoly) :
    keyedPoly ((P.filter fun t => t.coeff ≠ 0).map fun t => (normalize.key t.vars, t)) =
      toMvPolynomial P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases ht : t.coeff = 0
    · simp only [List.filter_cons, ht, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, ih, toMvPolynomial_cons, map_zero, zero_mul, zero_add]
    · simp only [List.filter_cons, ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, keyedPoly_cons, ih, toMvPolynomial_cons]

/-- `normalize` keeps the polynomial. -/
@[simp] theorem toMvPolynomial_normalize (P : SymPoly) :
    toMvPolynomial (normalize P) = toMvPolynomial P := by
  change keyedPoly (normalize.mergeAll P.length _) = _
  rw [keyedPoly_mergeAll, keyedPoly_runs, keyedPoly_keys]

/-- Terms cancel when another monomial with the same key stands between them: `x₀ ^ 64` and `x₁`
both have the key `64`. -/
private example : isZero [⟨List.replicate 64 0, 1⟩, ⟨[1], 1⟩, ⟨[1], -1⟩,
    ⟨List.replicate 64 0, -1⟩] = true := by decide +kernel

/-- The same for two orders of the variables of one monomial, which stay apart as written. -/
private example : isZero [⟨[0, 1], 1⟩, ⟨[1, 0], 1⟩, ⟨[1, 0], -1⟩, ⟨[0, 1], -1⟩] = true ∧
    isZero [⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩] = false := by decide +kernel

/-- **Soundness of the zero test.** -/
theorem toMvPolynomial_eq_zero_of_isZero {P : SymPoly} (h : isZero P = true) :
    toMvPolynomial P = 0 := by
  rw [← toMvPolynomial_normalize, List.isEmpty_iff.1 h, toMvPolynomial_nil]

/-- Two term lists whose difference passes the zero test are the same polynomial. -/
theorem toMvPolynomial_eq_of_isZero_sub {P Q : SymPoly} (h : isZero (P ++ scale (-1) Q) = true) :
    toMvPolynomial P = toMvPolynomial Q := by
  have := toMvPolynomial_eq_zero_of_isZero h
  rw [toMvPolynomial_append, toMvPolynomial_scale, map_neg, map_one, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at this
  exact this

section Eval

variable {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)

@[simp] theorem eval_nil : eval v [] = 0 := by simp [eval]

@[simp] theorem eval_append (P Q : SymPoly) : eval v (P ++ Q) = eval v P + eval v Q := by
  simp [eval]

@[simp] theorem eval_mul (P Q : SymPoly) : eval v (mul P Q) = eval v P * eval v Q := by
  simp [eval]

@[simp] theorem eval_scale (c : ℚ) (P : SymPoly) :
    eval v (scale c P) = algebraMap ℚ K c * eval v P := by
  simp [eval]

@[simp] theorem eval_const (c : ℚ) : eval v (const c) = algebraMap ℚ K c := by simp [eval]

@[simp] theorem eval_var (i : ℕ) : eval v (var i) = v i := by simp [eval]

theorem eval_eq_zero_of_isZero {P : SymPoly} (h : isZero P = true) : eval v P = 0 := by
  rw [eval, toMvPolynomial_eq_zero_of_isZero h, map_zero]

theorem eval_eq_of_isZero_sub {P Q : SymPoly} (h : isZero (P ++ scale (-1) Q) = true) :
    eval v P = eval v Q := by
  rw [eval, eval, toMvPolynomial_eq_of_isZero_sub h]

/-- The value of a sum of term lists. -/
theorem eval_flatMap {α : Type*} (l : List α) (f : α → SymPoly) :
    eval v (l.flatMap f) = (l.map fun a => eval v (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The value of a multiple `x P` that is omitted when `x = 0`. -/
theorem eval_ite_scale (x : ℚ) (P : SymPoly) :
    eval v (if x = 0 then [] else scale x P) = algebraMap ℚ K x * eval v P := by
  split_ifs with hx <;> simp [hx]

/-- `normalize` keeps the value. -/
@[simp] theorem eval_normalize (P : SymPoly) : eval v (normalize P) = eval v P := by
  rw [eval, eval, toMvPolynomial_normalize]

end Eval

/-- Entry `(i, j)` of rows of term lists (`[]`, the zero polynomial, outside). -/
@[expose] def entry (rows : List (List SymPoly)) (i j : ℕ) : SymPoly :=
  (rows.getD i []).getD j []

/-- The `a × b` matrix of values at `v` of rows of term lists. -/
@[expose] noncomputable def evalRows {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    (a b : ℕ) (rows : List (List SymPoly)) : Matrix (Fin a) (Fin b) K :=
  Matrix.of fun i j => eval v (entry rows i j)

end SymPoly

open SymPoly

/-- **The adjugate check**: every entry of `M Y - D I` passes the zero check, for `N × N`
matrices `M` and `Y` of term lists, read at the dimension `N` (`SymPoly.entry`: missing rows and
entries are zero, rows and entries beyond `N` are ignored). -/
@[expose] def adjCheck (N : ℕ) (M Y : List (List SymPoly)) (D : SymPoly) : Bool :=
  (List.range N).all fun r => (List.range N).all fun j => isZero (residual r j)
where
  /-- Entry `(r, j)` of `M Y - D I`, as a term list. -/
  residual (r j : ℕ) : SymPoly :=
    ((List.range N).flatMap fun c => mul (entry M r c) (entry Y c j)) ++
      (if r = j then scale (-1) D else [])

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **The adjugate identity.** If `adjCheck N M Y D` accepts, then `M (v) Y (v) = D (v) I` at
every point `v` of every commutative `ℚ`-algebra. -/
theorem adjCheck_mul {N : ℕ} {M Y : List (List SymPoly)} {D : SymPoly}
    (h : adjCheck N M Y D = true) (v : ℕ → K) :
    evalRows v N N M * evalRows v N N Y = eval v D • (1 : Matrix (Fin N) (Fin N) K) := by
  ext r j
  have hz := eval_eq_zero_of_isZero v (by
    simp only [adjCheck, List.all_eq_true, List.mem_range] at h
    exact h r r.is_lt j j.is_lt)
  rw [adjCheck.residual, eval_append, eval_flatMap] at hz
  have hs : ((List.range N).map fun c => eval v (mul (entry M r c) (entry Y c j))).sum =
      (evalRows v N N M * evalRows v N N Y) r j := by
    rw [Matrix.mul_apply, List.sum_map_range]
    simp [evalRows]
  rw [hs] at hz
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hrj : r = j
  · subst hrj
    simp only [ite_true, eval_scale, map_neg, map_one, neg_one_mul] at hz
    rw [Matrix.one_apply_eq, mul_one, ← sub_eq_zero, sub_eq_add_neg]
    exact hz
  · have hrj' : (r : ℕ) ≠ j := fun h => hrj (Fin.ext h)
    simp only [hrj', ite_false, eval_nil, add_zero] at hz
    rw [Matrix.one_apply_ne hrj, mul_zero, hz]

/-- **The inverse from an accepted adjugate.** In a field, at every point with `D (v) ≠ 0`, the
matrix `M (v)` is invertible with inverse `Y (v) / D (v)`. -/
theorem adjCheck_inv {K : Type*} [Field K] [Algebra ℚ K] {N : ℕ} {M Y : List (List SymPoly)}
    {D : SymPoly} (h : adjCheck N M Y D = true) {v : ℕ → K} (hD : eval v D ≠ 0) :
    IsUnit (evalRows v N N M) ∧ (evalRows v N N M)⁻¹ = (eval v D)⁻¹ • evalRows v N N Y := by
  have h1 : evalRows v N N M * ((eval v D)⁻¹ • evalRows v N N Y) = 1 := by
    rw [Matrix.mul_smul, adjCheck_mul h, smul_smul, inv_mul_cancel₀ hD, one_smul]
  exact ⟨⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩

/-- Entry `(o, k)` of the product `H Y G`, as a term list, for a rational `a × N` matrix `H`
and a rational `N × b` matrix `G` given by their rows. -/
@[expose] def sandwich (N : ℕ) (H : List (List ℚ)) (Y : List (List SymPoly))
    (G : List (List ℚ)) (o k : ℕ) : SymPoly :=
  (List.range N).flatMap fun j => (List.range N).flatMap fun r =>
    let x := (H.getD o []).getD j 0 * (G.getD r []).getD k 0
    if x = 0 then [] else scale x (entry Y j r)

/-- `sandwich` computes the entries of `H Y G`. -/
theorem eval_sandwich {a b : ℕ} (N : ℕ) (H : List (List ℚ)) (Y : List (List SymPoly))
    (G : List (List ℚ)) (v : ℕ → K) (o : Fin a) (k : Fin b) :
    eval v (sandwich N H Y G o k) = ((ofLists a N H).map (algebraMap ℚ K) * evalRows v N N Y *
      (ofLists N b G).map (algebraMap ℚ K)) o k := by
  simp only [sandwich, eval_flatMap, eval_ite_scale, List.sum_map_range, Matrix.mul_apply,
    Finset.sum_mul,
    map_apply, ofLists_apply, ofList_apply, evalRows, of_apply, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The transfer function from an accepted adjugate.** If `adjCheck N M Y D` accepts, then
in a field, at every point with `D (v) ≠ 0`, the entry `(o, k)` of `H M (v)⁻¹ G` is
`sandwich N H Y G o k` divided by `D`, for rational `H` and `G`. -/
theorem adjCheck_sandwich {K : Type*} [Field K] [Algebra ℚ K] {N a b : ℕ}
    {M Y : List (List SymPoly)} {D : SymPoly} (h : adjCheck N M Y D = true) {v : ℕ → K}
    (hD : eval v D ≠ 0) (H G : List (List ℚ)) (o : Fin a) (k : Fin b) :
    ((ofLists a N H).map (algebraMap ℚ K) * (evalRows v N N M)⁻¹ *
      (ofLists N b G).map (algebraMap ℚ K)) o k = eval v (sandwich N H Y G o k) / eval v D := by
  rw [(adjCheck_inv h hD).2, eval_sandwich, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

end Cslib.LinearAlgebra
