/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ParametricNetlist
public import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.PermRange
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Transfer functions of parametric netlists through a reduced pencil

`Cslib.Electrical.ParamCert` checks the full symbolic adjugate of the pencil `s E (p) - F (p)`
of a parametric netlist, an `N × N` matrix of polynomials. For a board with fifty unknowns that is
out of reach of the kernel, although the pencil is very sparse and most of its rows do not
depend on `s` or `p`: every Kirchhoff current-law row, and the row of every resistor, source or
controlled source without a parameter. This module eliminates those rows exactly, as the nominal
pipeline's structured decoupling (`Cslib.LinearAlgebra.SparseDecouplingCert`) eliminates the
algebraic part of a fixed-value netlist, and checks the adjugate of the small pencil that is left.

## The reduction

A certificate (`Cslib.Electrical.ReducedParamCert`) orders the rows and the unknowns: `rows` and
`cols` are permutations of `0, …, N - 1`, and the first `k` of each are **kept**. Every
eliminated row must pass a sufficient test for being constant (`ReducedParamCert.check.constRow`):
it has no parameter (`ParamNetlist.rowParam`) and its row of `E` vanishes at `p = 0` (hence at
every `p`, `ParamNetlist.eEntry_inst`), so the pencil's row is `-F` of the netlist at `p = 0`, a
rational row. A row with a parameter is rejected even if its stamps happen not to depend on it.
With the blocks of the reordered pencil

  `[[A (s, p), B (s, p)], [C, D]]`  (`A` is `k × k`, `D` is `r × r` with `k + r = N`),

the constant blocks `C`, `D` and the eliminated rows `G₂` of the input matrix are read from the
netlist; the certificate supplies sparse `LU` factors of `D` (so `D` is invertible,
`Cslib.LinearAlgebra.isLUOf`) and sparse solutions `X`, `W` of `D X = C` and `D W = G₂`, checked
with sparse rational products, as `SparseDecouplingCert.check` checks `F₂₂ K = F₂₁`. The kernel
then computes the **Schur complement** `S = A - B X`, a `k × k` matrix of polynomials in `s` and
`p` (`ReducedParamCert.schurRows`), and checks the certificate's `den` and `adj` against it with
the adjugate check of `ParamCert` (`Cslib.LinearAlgebra.adjCheck`): `S adj = den I`.

For the transfer function the kernel also computes, from the rational probe rows `H` and the
input matrix `G` split by the same orders,

  `H (s E - F)⁻¹ G = (H₁ - H₂ X) S⁻¹ (G₁ - B W) + H₂ W`,

so the numerator `ReducedParamCert.numer` is
`(H₁ - H₂ X) adj (G₁ - B W) + (H₂ W) den` and the denominator is `den`.

`den` and `adj` are untrusted witnesses of `S adj = den I`, normally the determinant and the
adjugate of `S`, but the check pins down only that identity (`S = [1]`, `adj = [2]`, `den = 2`
passes, and so does the zero pair). The conclusions hold wherever `den ≠ 0`. When `den` is `det S`,
it is, up to a sign from the two orders, `det (s E - F)` divided by the constant `det D`. Nothing
about the parameters is assumed: a branch with a parameter, reactive or not, simply keeps its row,
so each resistor or controlled source with a parameter adds one row to the kept pencil.

## Main definitions

* `Cslib.Electrical.ReducedParamCert`, `ReducedParamCert.check`, `ReducedParamCert.numer`,
  `ReducedParamCert.schurRows`.
* `Cslib.LinearAlgebra.SymPoly.toParPoly`: a `SymPoly` in `s` and the parameters as a
  `Cslib.LinearAlgebra.BoxGain.ParPoly`, the input of `BoxGain.boxCheck`.

## Main results

* `Cslib.LinearAlgebra.SymPoly.eval_toParPoly`: `toParPoly` keeps the value.
* `Cslib.Electrical.ReducedParamCert.transferFunction_pencil`: if the check accepts, then at every
  point of any field of characteristic zero where `den ≠ 0` the symbolic pencil is invertible and
  entry `(o, q)` of `H (s E - F)⁻¹ G` is `numer / den`, as `ParamCert.transferFunction_pencil`.
* `ReducedParamCert.transferFunction_eq`, `ReducedParamCert.sparseRealization_transferFunction_eq`:
  the same for every index-one decoupling, and for the checked realization, of the netlist at
  every rational parameter vector, as `ParamCert.transferFunction_eq` and
  `ParamCert.sparseRealization_transferFunction_eq`.
* `ReducedParamCert.normSq_lt_of_boxCheck`: an accepted `BoxGain.boxCheck` of `toParPoly den` and
  `toParPoly numer` bounds the gain over the whole box of real parameter values.
-/

public section

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly
open Cslib.ForMathlib.List.Perm (coe_finEquiv finEquiv)

namespace Cslib.LinearAlgebra

/-- **The Schur-complement form of `H M⁻¹ G`.** For a block matrix `M = [[A, B], [C, D]]` with
`D` invertible, `D X = C` and `D W = G₂`, and an invertible Schur complement `S = A - B X`, the
matrix `M` is invertible and `H M⁻¹ G = (H₁ - H₂ X) S⁻¹ (G₁ - B W) + H₂ W`. -/
private theorem schur_inv_mul {K : Type*} [CommRing K] {k r o m : ℕ}
    (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) K) (X : Matrix (Fin r) (Fin k) K)
    (W : Matrix (Fin r) (Fin m) K) (H : Matrix (Fin o) (Fin k ⊕ Fin r) K)
    (G : Matrix (Fin k ⊕ Fin r) (Fin m) K) (hD : IsUnit M.toBlocks₂₂.det)
    (hX : M.toBlocks₂₂ * X = M.toBlocks₂₁) (hW : M.toBlocks₂₂ * W = G.toRows₂)
    (hS : IsUnit (M.toBlocks₁₁ - M.toBlocks₁₂ * X).det) :
    IsUnit M.det ∧ H * M⁻¹ * G = (H.toCols₁ - H.toCols₂ * X) *
      (M.toBlocks₁₁ - M.toBlocks₁₂ * X)⁻¹ * (G.toRows₁ - M.toBlocks₁₂ * W) + H.toCols₂ * W := by
  have hM : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (fromBlocks_toBlocks M).symm
  let := M.toBlocks₂₂.invertibleOfIsUnitDet hD
  have hXD : ⅟M.toBlocks₂₂ * M.toBlocks₂₁ = X := by
    rw [← hX, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  have hdet : IsUnit M.det := by
    rw [hM, Matrix.det_fromBlocks₂₂, Matrix.mul_assoc, hXD]
    exact hD.mul hS
  refine ⟨hdet, ?_⟩
  set S := M.toBlocks₁₁ - M.toBlocks₁₂ * X
  set Z := S⁻¹ * (G.toRows₁ - M.toBlocks₁₂ * W)
  have hSZ : S * Z = G.toRows₁ - M.toBlocks₁₂ * W := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.one_mul]
  have hZ : M * fromRows Z (W - X * Z) = G := by
    conv_lhs => rw [hM]
    rw [fromBlocks_mul_fromRows, ← fromRows_toRows G]
    congr 1
    · calc M.toBlocks₁₁ * Z + M.toBlocks₁₂ * (W - X * Z) = S * Z + M.toBlocks₁₂ * W := by
            simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
        _ = G.toRows₁ := by rw [hSZ, sub_add_cancel]
    · rw [Matrix.mul_sub, hW, ← Matrix.mul_assoc M.toBlocks₂₂ X Z, hX, add_sub_cancel]
  have hInv : M⁻¹ * G = fromRows Z (W - X * Z) := by
    rw [← hZ, nonsing_inv_mul_cancel_left _ _ hdet]
  rw [Matrix.mul_assoc, hInv, ← fromCols_toCols H, fromCols_mul_fromRows, toCols₁_fromCols,
    toCols₂_fromCols]
  simp only [Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

end Cslib.LinearAlgebra

namespace Cslib.LinearAlgebra.SymPoly

open BoxGain Polynomial

/-- **A `SymPoly` as a `BoxGain.ParPoly`**, in the variables of `ParamNetlist.pt` (variable `0` is
`s`, variable `j + 1` is `p_j`): one term per monomial in the parameters *as written* (two orders of
the same variables stay apart), whose coefficient list in `s` collects the powers of `s`, so that
`BoxGain`'s remainder bounds see the polynomial in `s` of each parameter monomial and not its powers
separately. Zero coefficients are kept. -/
@[expose] def toParPoly (P : SymPoly) : ParPoly :=
  P.foldr (fun t Q => addParTerm (toParTerm t) Q) []
where
  /-- A term `c sᵃ Π p` as a `BoxGain.ParTerm`: the monomial `Π p` (variable `j`) and the
  coefficient list `[0, …, 0, c]` of `c sᵃ`. -/
  toParTerm (t : Term) : ParTerm :=
    ⟨(t.vars.filter (· != 0)).map (· - 1), List.replicate (t.vars.count 0) 0 ++ [t.coeff]⟩
  /-- Add a term to a `ParPoly`: its coefficient list is added to that of the first term with the
  same monomial (as written), or the term is appended. -/
  addParTerm (t : ParTerm) : ParPoly → ParPoly
    | [] => [t]
    | u :: P => if t.vars = u.vars then ⟨u.vars, CoeffList.add t.coeffs u.coeffs⟩ :: P
      else u :: addParTerm t P

private theorem eval_addParTerm (t : ParTerm) (P : ParPoly) (p : ℕ → ℝ) (z : ℂ) :
    ParPoly.eval (toParPoly.addParTerm t P) p z =
      aeval z (ofCoeffList t.coeffs) * (((t.vars.map p).prod : ℝ) : ℂ) + ParPoly.eval P p z := by
  induction P with
  | nil => simp [toParPoly.addParTerm, ParPoly.eval]
  | cons u P ih =>
    unfold toParPoly.addParTerm
    split_ifs with h
    · simp only [ParPoly.eval, List.map_cons, List.sum_cons, CoeffList.ofCoeffList_add, map_add,
        h]
      ring
    · simp only [ParPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- A monomial at the point `pt z q`: the powers of `s = z`, then the parameters. -/
private theorem prod_pt (z : ℂ) (q : ℕ → ℂ) (vs : List ℕ) :
    (vs.map (Electrical.ParamNetlist.pt z q)).prod =
      z ^ (vs.count 0) * (((vs.filter (· != 0)).map (· - 1)).map q).prod := by
  have h : Electrical.ParamNetlist.pt z q = fun v => if v = 0 then z else q (v - 1) := by
    funext v
    cases v <;> rfl
  rw [h, List.prod_map_ite, List.map_const', List.prod_replicate, List.count_eq_length_filter,
    List.map_map]
  simp [Function.comp_def, bne, beq_eq_decide]

/-- **`toParPoly` keeps the value**: the `ParPoly` at real parameter values `p` and `s = z` is the
`SymPoly` at the point `(z, p)`. -/
theorem eval_toParPoly (P : SymPoly) (p : ℕ → ℝ) (z : ℂ) :
    (toParPoly P).eval p z = eval (Electrical.ParamNetlist.pt z fun k => (p k : ℂ)) P := by
  induction P with
  | nil => simp [toParPoly, ParPoly.eval, eval]
  | cons t P ih =>
    have hc : eval (Electrical.ParamNetlist.pt z fun k => (p k : ℂ)) (t :: P) =
        (t.coeff : ℂ) * (t.vars.map (Electrical.ParamNetlist.pt z fun k => (p k : ℂ))).prod +
          eval (Electrical.ParamNetlist.pt z fun k => (p k : ℂ)) P := by
      simp [eval, toMvPolynomial_cons, map_list_prod, List.map_map, Function.comp_def]
    have hl : ∀ l : List ℝ, ((l.prod : ℝ) : ℂ) = (l.map (↑)).prod := fun l =>
      map_list_prod Complex.ofRealHom l
    rw [hc, ← ih, prod_pt]
    simp only [toParPoly, List.foldr_cons] at ih ⊢
    rw [eval_addParTerm, toParPoly.toParTerm, ofCoeffList_replicate_append, ofCoeffList_singleton]
    simp only [map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, hl, List.map_map,
      Function.comp_def]
    ring

end Cslib.LinearAlgebra.SymPoly

namespace Cslib.Electrical

/-- **An untrusted reduced certificate** for a parametric netlist with `N` unknowns: row and column
orders whose first `k` entries are kept, sparse `LU` factors of the constant eliminated block `D`,
sparse solutions `X` of `D X = C` and `W` of `D W = G₂`, and a polynomial `den` and the rows `adj`
of a matrix proposed to satisfy `S adj = den I` for the `k × k` Schur complement `S`, normally its
determinant and adjugate (see the module documentation). -/
structure ReducedParamCert where
  /-- The number of kept rows and unknowns. -/
  k : ℕ
  /-- The order of the rows: the first `k` are kept. -/
  rows : List ℕ
  /-- The order of the unknowns: the first `k` are kept. -/
  cols : List ℕ
  /-- The lower triangular factor of `D`. -/
  L : List (List (ℕ × ℚ))
  /-- The upper triangular factor of `D`. -/
  U : List (List (ℕ × ℚ))
  /-- The sparse rows of `D⁻¹ C`. -/
  X : List (List (ℕ × ℚ))
  /-- The sparse rows of `D⁻¹ G₂`. -/
  W : List (List (ℕ × ℚ))
  /-- The denominator, normally the determinant of the Schur complement. -/
  den : SymPoly
  /-- The rows of `adj` in `S adj = den I`, normally the adjugate of the Schur complement. -/
  adj : List (List SymPoly)

namespace ReducedParamCert

variable (R : ReducedParamCert) (c : ParamNetlist)

/-- The number of eliminated rows and unknowns. -/
@[expose] def r : ℕ := c.netlist.size - R.k

/-- The kept rows of the symbolic pencil, in the order of `cols`. -/
@[expose] def keptRows : List (List SymPoly) :=
  (R.rows.take R.k).map fun i => R.cols.map (c.pencilEntry i)

/-- The base entry `P` minus kept row `i` of `B` times column `j` of the sparse rational matrix `Y`,
in normal form; zero entries of `Y` are skipped. -/
@[expose] def rowUpdate (P : SymPoly) (i : ℕ) (Y : List (List (ℕ × ℚ))) (j : ℕ) : SymPoly :=
  normalize (P ++ (List.range (R.r c)).flatMap fun a =>
    let y := -sparseGet (Y.getD a []) j
    if y = 0 then [] else scale y (entry (R.keptRows c) i (R.k + a)))

/-- **The Schur complement** `A - B X`, by rows. -/
@[expose] def schurRows : List (List SymPoly) :=
  (List.range R.k).map fun i => (List.range R.k).map (schurEntry i)
where
  /-- Entry `(i, j)` of the Schur complement `A - B X`. -/
  schurEntry (i j : ℕ) : SymPoly := R.rowUpdate c (entry (R.keptRows c) i j) i R.X j

/-- **The numerator** from input `q` to probe `o`: entry `(o, q)` of
`(H₁ - H₂ X) adj (G₁ - B W) + (H₂ W) den`, with the probe rows `H`, in normal form
(`SymPoly.normalize`). -/
@[expose] def numer (probes : List Probe) (o q : ℕ) : SymPoly :=
  let H := c.netlist.probeRows probes
  normalize (((List.range R.k).flatMap fun j =>
    let h := outCoeff H o j
    if h = 0 then [] else (List.range R.k).flatMap fun i =>
      scale h (mul (entry R.adj j i) (inEntry i q))) ++ scale (feedCoeff H o q) R.den)
where
  /-- Entry `(i, q)` of the reduced input matrix `G₁ - B W`. -/
  inEntry (i q : ℕ) : SymPoly :=
    R.rowUpdate c (const ((c.netlist.gRows.getD (R.rows.getD i 0) []).getD q 0)) i R.W q
  /-- Entry `(o, j)` of the reduced output matrix `H₁ - H₂ X`, for rational rows `H`. -/
  outCoeff (H : List (List ℚ)) (o j : ℕ) : ℚ :=
    (H.getD o []).getD (R.cols.getD j 0) 0 - ((List.range (R.r c)).map fun a =>
      (H.getD o []).getD (R.cols.getD (R.k + a) 0) 0 * sparseGet (R.X.getD a []) j).sum
  /-- Entry `(o, q)` of the feedthrough `H₂ W`. -/
  feedCoeff (H : List (List ℚ)) (o q : ℕ) : ℚ :=
    ((List.range (R.r c)).map fun a =>
      (H.getD o []).getD (R.cols.getD (R.k + a) 0) 0 * sparseGet (R.W.getD a []) q).sum

/-- **The check**: the orders are permutations, the eliminated rows pass `constRow`, `D = L U` with
triangular factors without zeros on their diagonals (`isLUOf`), `D X = C`, `D W = G₂`, and
`S adj = den I` for the Schur complement `S`, by the sound but incomplete `adjCheck`. -/
@[expose] def check : Bool :=
  let N := c.netlist.size
  decide (R.k ≤ N) && R.rows.length == N && R.cols.length == N && R.rows.all (· < N) &&
    R.cols.all (· < N) && decide R.rows.Nodup && decide R.cols.Nodup &&
    (R.rows.drop R.k).all constRow &&
    isLUOf (R.r c) R.L R.U (elimRows.map (hiCols R.k)) &&
    decide (R.X.length ≤ R.r c) && decide (R.W.length ≤ R.r c) &&
    eqSparse (sparseMul (elimRows.map (hiCols R.k)) R.X) (elimRows.map (loCols R.k)) &&
    eqSparse (sparseMul (elimRows.map (hiCols R.k)) R.W) inRows₂ &&
    adjCheck R.k (R.schurRows c) R.adj R.den
where
  /-- A sufficient test for row `i` of the pencil to be constant: no parameter, and no `E` entry at
  `p = 0`. A row with a parameter fails even if its stamps do not depend on it. -/
  constRow (i : ℕ) : Bool :=
    c.rowParam i == none &&
      (List.range c.netlist.size).all fun j => (c.inst fun _ => 0).eEntry i j == 0
  /-- The eliminated rows, in the order of `cols`: `-F` of the netlist at `p = 0`. -/
  elimRows : List (List (ℕ × ℚ)) :=
    sparseOfRows ((List.range (R.r c)).map fun a => R.cols.map fun j =>
      -(c.inst fun _ => 0).fEntry (R.rows.getD (R.k + a) 0) j)
  /-- The eliminated rows of the input matrix, as sparse rows. -/
  inRows₂ : List (List (ℕ × ℚ)) :=
    sparseOfRows ((List.range (R.r c)).map fun a =>
      c.netlist.gRows.getD (R.rows.getD (R.k + a) 0) [])

/-! ### Soundness: reading the check -/

variable {R c}

/-- The facts an accepted check gives. -/
private structure Spec (R : ReducedParamCert) (c : ParamNetlist) : Prop where
  hk : R.k ≤ c.netlist.size
  rows_len : R.rows.length = c.netlist.size
  cols_len : R.cols.length = c.netlist.size
  rows_lt : ∀ x ∈ R.rows, x < c.netlist.size
  cols_lt : ∀ x ∈ R.cols, x < c.netlist.size
  rows_nd : R.rows.Nodup
  cols_nd : R.cols.Nodup
  const : ∀ x ∈ R.rows.drop R.k, check.constRow c x = true
  lu : isLUOf (R.r c) R.L R.U ((check.elimRows R c).map (hiCols R.k)) = true
  X_len : R.X.length ≤ R.r c
  W_len : R.W.length ≤ R.r c
  hX : eqSparse (sparseMul ((check.elimRows R c).map (hiCols R.k)) R.X)
    ((check.elimRows R c).map (loCols R.k)) = true
  hW : eqSparse (sparseMul ((check.elimRows R c).map (hiCols R.k)) R.W) (check.inRows₂ R c) = true
  adj : adjCheck R.k (R.schurRows c) R.adj R.den = true

private theorem spec (h : R.check c = true) : Spec R c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ :=
    h
  exact ⟨h1, h2, h3, fun x hx => by simpa using h4 x hx, fun x hx => by simpa using h5 x hx, h6,
    h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- A list of distinct indices below `N`, of length `N`, lists a permutation of `Fin N`. -/
private theorem exists_perm {N : ℕ} {l : List ℕ} (hl : l.length = N) (hlt : ∀ x ∈ l, x < N)
    (hnd : l.Nodup) : ∃ σ : Fin N ≃ Fin N, ∀ i, (σ i : ℕ) = l.getD i 0 := by
  have hp : l.Perm (List.range N) :=
    (hnd.subperm fun x hx => List.mem_range.2 (hlt x hx)).perm_of_length_le (by simp [hl])
  exact ⟨finEquiv hp hl, fun i => by
    rw [coe_finEquiv, List.getD_eq_getElem _ _ (hl ▸ i.is_lt)]⟩

/-- An entry of a constant row of the pencil is `-F` at `p = 0`. -/
private theorem eval_pencilEntry_const {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    {i j : ℕ} (h : check.constRow c i = true) (hj : j < c.netlist.size) :
    eval v (c.pencilEntry i j) = -algebraMap ℚ K ((c.inst fun _ => 0).fEntry i j) := by
  simp only [check.constRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  have he := h.2 j hj
  simp only [ParamNetlist.pencilEntry, ParamNetlist.pencilEntry.symEntry, h.1, eval_append,
    eval_mul, eval_var, eval_scale, eval_const, he, map_zero, mul_zero, zero_add, map_neg,
    map_one, neg_one_mul]

private theorem entry_pencilRows {x y : ℕ} (hx : x < c.netlist.size) (hy : y < c.netlist.size) :
    entry c.pencilRows x y = c.pencilEntry x y := by
  simp [entry, ParamNetlist.pencilRows, List.getD_eq_getElem?_getD, hx, hy]

private theorem entry_keptRows (hS : Spec R c) {i q : ℕ} (hi : i < R.k)
    (hq : q < c.netlist.size) :
    entry (R.keptRows c) i q = c.pencilEntry (R.rows.getD i 0) (R.cols.getD q 0) := by
  have hi' : i < R.rows.length := hS.rows_len ▸ lt_of_lt_of_le hi hS.hk
  simp [entry, keptRows, List.getD_eq_getElem?_getD, hi, hi', hS.cols_len ▸ hq]

private theorem sparseGet_elimRows (hS : Spec R c) {a q : ℕ} (ha : a < R.r c)
    (hq : q < c.netlist.size) :
    sparseGet ((check.elimRows R c).getD a []) q =
      -(c.inst fun _ => 0).fEntry (R.rows.getD (R.k + a) 0) (R.cols.getD q 0) := by
  have hq' := hS.cols_len ▸ hq
  rw [check.elimRows, sparseOfRows, getD_map_nil _ rfl, sparseGet_filter_ne_zero,
    sparseGet_toSparseFrom]
  simp [List.getD_eq_getElem?_getD, hq', ha]

private theorem hkr (hS : Spec R c) : R.k + R.r c = c.netlist.size := by
  have := hS.hk
  unfold r
  omega

private theorem const_elim (hS : Spec R c) {a : ℕ} (ha : a < R.r c) :
    check.constRow c (R.rows.getD (R.k + a) 0) = true := by
  have h1 : R.k + a < R.rows.length := by rw [hS.rows_len]; unfold r at ha; omega
  apply hS.const
  rw [List.getD_eq_getElem _ _ h1, List.mem_iff_getElem]
  exact ⟨a, by simp; omega, by simp⟩

/-! ### Soundness: the blocks of the reordered pencil -/

section Blocks

variable {K : Type*} [Field K] [Algebra ℚ K] (v : ℕ → K)

private theorem perm_inl {k r N : ℕ} (h : k + r = N) {l : List ℕ} {π : Fin N ≃ Fin N}
    (hπ : ∀ i, (π i : ℕ) = l.getD i 0) (i : Fin k) :
    (((blockEquiv h).symm.trans π (Sum.inl i) : Fin N) : ℕ) = l.getD i 0 := by
  simp [blockEquiv, hπ]

private theorem perm_inr {k r N : ℕ} (h : k + r = N) {l : List ℕ} {π : Fin N ≃ Fin N}
    (hπ : ∀ i, (π i : ℕ) = l.getD i 0) (a : Fin r) :
    (((blockEquiv h).symm.trans π (Sum.inr a) : Fin N) : ℕ) = l.getD (k + a) 0 := by
  simp [blockEquiv, hπ]

private theorem lt_rows (hS : Spec R c) (i : ℕ) (hi : i < c.netlist.size) :
    R.rows.getD i 0 < c.netlist.size :=
  hS.rows_lt _ (List.getD_mem 0 (hS.rows_len ▸ hi))

private theorem lt_cols (hS : Spec R c) (i : ℕ) (hi : i < c.netlist.size) :
    R.cols.getD i 0 < c.netlist.size :=
  hS.cols_lt _ (List.getD_mem 0 (hS.cols_len ▸ hi))

/-- The pencil with its rows and unknowns in the certificate's orders. -/
private noncomputable abbrev perm (h : R.k + R.r c = c.netlist.size)
    (σ τ : Fin c.netlist.size ≃ Fin c.netlist.size) :
    Matrix (Fin R.k ⊕ Fin (R.r c)) (Fin R.k ⊕ Fin (R.r c)) K :=
  (evalRows v c.netlist.size c.netlist.size c.pencilRows).submatrix
    ((blockEquiv h).symm.trans σ) ((blockEquiv h).symm.trans τ)

private theorem perm_toBlocks₂₂ (hS : Spec R c) {σ τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) :
    (perm v (hkr hS) σ τ).toBlocks₂₂ =
    (ofSparse (R.r c) (R.r c) ((check.elimRows R c).map (hiCols R.k))).map (algebraMap ℚ K) := by
  have hN := hkr hS
  ext a b
  simp only [toBlocks₂₂, of_apply, submatrix_apply, map_apply, ofSparse_apply, evalRows]
  rw [perm_inr (hkr hS) hσ, perm_inr (hkr hS) hτ, entry_pencilRows (lt_rows hS _ (by omega))
    (lt_cols hS _ (by omega)), eval_pencilEntry_const v (const_elim hS a.is_lt)
    (lt_cols hS _ (by omega)), getD_map_nil _ rfl, sparseGet_hiCols,
    sparseGet_elimRows hS a.is_lt (by omega), map_neg]

private theorem perm_toBlocks₂₁ (hS : Spec R c) {σ τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) :
    (perm v (hkr hS) σ τ).toBlocks₂₁ =
    (ofSparse (R.r c) R.k ((check.elimRows R c).map (loCols R.k))).map (algebraMap ℚ K) := by
  have hN := hkr hS
  ext a j
  simp only [toBlocks₂₁, of_apply, submatrix_apply, map_apply, ofSparse_apply, evalRows]
  rw [perm_inr (hkr hS) hσ, perm_inl (hkr hS) hτ, entry_pencilRows (lt_rows hS _ (by omega))
    (lt_cols hS _ (by omega)), eval_pencilEntry_const v (const_elim hS a.is_lt)
    (lt_cols hS _ (by omega)), getD_map_nil _ rfl,
    sparseGet_loCols _ _ j.is_lt, sparseGet_elimRows hS a.is_lt (by omega), map_neg]

private theorem eval_rowUpdate (hS : Spec R c) {σ τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0)
    (P : SymPoly) (Y : List (List (ℕ × ℚ))) {m : ℕ} (i : Fin R.k) (j : Fin m) :
    eval v (R.rowUpdate c P i Y j) = eval v P -
      ((perm v (hkr hS) σ τ).toBlocks₁₂ * (ofSparse (R.r c) m Y).map (algebraMap ℚ K)) i j := by
  have hN := hkr hS
  rw [rowUpdate, eval_normalize, eval_append, eval_flatMap, List.sum_map_range, Matrix.mul_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [toBlocks₁₂, of_apply, submatrix_apply, map_apply, ofSparse_apply, evalRows]
  rw [eval_ite_scale, map_neg, neg_mul, perm_inl hN hσ, perm_inr hN hτ,
    entry_keptRows hS i.is_lt (by omega),
    entry_pencilRows (lt_rows hS _ (by omega)) (lt_cols hS _ (by omega)), mul_comm]

private theorem perm_schur (hS : Spec R c) {σ τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) :
    (perm v (hkr hS) σ τ).toBlocks₁₁ -
    (perm v (hkr hS) σ τ).toBlocks₁₂ * (ofSparse (R.r c) R.k R.X).map (algebraMap ℚ K) =
      evalRows v R.k R.k (R.schurRows c) := by
  have hN := hkr hS
  ext i j
  have hE : entry (R.schurRows c) i j = schurRows.schurEntry R c i j := by
    simp [entry, schurRows, List.getD_eq_getElem?_getD, i.is_lt, j.is_lt]
  rw [evalRows, of_apply, hE, schurRows.schurEntry, eval_rowUpdate v hS hσ hτ, Matrix.sub_apply,
    entry_keptRows hS i.is_lt (by omega)]
  simp only [toBlocks₁₁, of_apply, submatrix_apply, evalRows]
  rw [perm_inl hN hσ, perm_inl hN hτ,
    entry_pencilRows (lt_rows hS _ (by omega)) (lt_cols hS _ (by omega))]

private theorem perm_inRows₂ (hS : Spec R c) {σ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) :
    (((ofLists c.netlist.size c.netlist.inputs c.netlist.gRows).map (algebraMap ℚ K)).submatrix
      ((blockEquiv (hkr hS)).symm.trans σ) id).toRows₂ =
      (ofSparse (R.r c) c.netlist.inputs (check.inRows₂ R c)).map (algebraMap ℚ K) := by
  rw [check.inRows₂, ofSparse_sparseOfRows]
  ext a q
  simp only [toRows₂_apply, submatrix_apply, map_apply, id, ofLists_apply, ofList_apply,
    perm_inr (hkr hS) hσ]
  simp [List.getD_eq_getElem?_getD, a.is_lt]

private theorem perm_inEntry (hS : Spec R c) {σ τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hσ : ∀ i, (σ i : ℕ) = R.rows.getD i 0) (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) :
    (((ofLists c.netlist.size c.netlist.inputs c.netlist.gRows).map (algebraMap ℚ K)).submatrix
      ((blockEquiv (hkr hS)).symm.trans σ) id).toRows₁ -
      (perm v (hkr hS) σ τ).toBlocks₁₂ * (ofSparse (R.r c) c.netlist.inputs R.W).map
        (algebraMap ℚ K) =
        of fun (i : Fin R.k) (q : Fin c.netlist.inputs) => eval v (numer.inEntry R c i q) := by
  ext i q
  rw [Matrix.sub_apply, of_apply, numer.inEntry, eval_rowUpdate v hS hσ hτ, eval_const,
    toRows₁_apply, submatrix_apply, map_apply, ofLists_apply, ofList_apply,
    perm_inl (hkr hS) hσ]
  rfl

private theorem perm_out (hS : Spec R c) {τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) (H : List (List ℚ)) (a : ℕ) :
    (((ofLists a c.netlist.size H).map (algebraMap ℚ K)).submatrix id
      ((blockEquiv (hkr hS)).symm.trans τ)).toCols₁ -
      (((ofLists a c.netlist.size H).map (algebraMap ℚ K)).submatrix id
        ((blockEquiv (hkr hS)).symm.trans τ)).toCols₂ *
        (ofSparse (R.r c) R.k R.X).map (algebraMap ℚ K) =
      of fun (o : Fin a) (j : Fin R.k) => algebraMap ℚ K (numer.outCoeff R c H o j) := by
  ext o j
  simp only [Matrix.sub_apply, Matrix.mul_apply, toCols₁_apply, toCols₂_apply, of_apply,
    submatrix_apply, map_apply, ofSparse_apply, id, ofLists_apply, ofList_apply, numer.outCoeff,
    map_sub, List.sum_map_range, map_sum, map_mul, perm_inl (hkr hS) hτ, perm_inr (hkr hS) hτ]

private theorem perm_feed (hS : Spec R c) {τ : Fin c.netlist.size ≃ Fin c.netlist.size}
    (hτ : ∀ i, (τ i : ℕ) = R.cols.getD i 0) (H : List (List ℚ)) (a m : ℕ) :
    (((ofLists a c.netlist.size H).map (algebraMap ℚ K)).submatrix id
        ((blockEquiv (hkr hS)).symm.trans τ)).toCols₂ *
        (ofSparse (R.r c) m R.W).map (algebraMap ℚ K) =
      of fun (o : Fin a) (q : Fin m) => algebraMap ℚ K (numer.feedCoeff R c H o q) := by
  ext o q
  simp only [Matrix.mul_apply, toCols₂_apply, of_apply, submatrix_apply, map_apply,
    ofSparse_apply, id, ofLists_apply, ofList_apply, numer.feedCoeff, List.sum_map_range, map_sum,
    map_mul, perm_inr (hkr hS) hτ]

end Blocks

/-- The value of the numerator: entry `(o, q)` of `(H₁ - H₂ X) adj (G₁ - B W)` plus
`(H₂ W) den`. -/
private theorem eval_numer {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    (probes : List Probe) {m : ℕ} (o : Fin probes.length) (q : Fin m) :
    eval v (R.numer c probes o q) =
      ((of fun (o : Fin probes.length) (j : Fin R.k) =>
          algebraMap ℚ K (numer.outCoeff R c (c.netlist.probeRows probes) o j)) *
        evalRows v R.k R.k R.adj *
          of fun (i : Fin R.k) (q : Fin m) => eval v (numer.inEntry R c i q)) o q +
        algebraMap ℚ K (numer.feedCoeff R c (c.netlist.probeRows probes) o q) * eval v R.den := by
  rw [numer, eval_normalize, eval_append, eval_scale, eval_flatMap, List.sum_map_range]
  congr 1
  simp only [Matrix.mul_apply, of_apply, evalRows, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hx : numer.outCoeff R c (c.netlist.probeRows probes) o j = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, eval_flatMap, List.sum_map_range, eval_scale, eval_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ### The transfer function -/

/-- **The transfer function of the symbolic pencil, from the reduced pencil.** If the check
accepts, then at every point `v` of any field of characteristic zero with `den (v) ≠ 0`, the
symbolic pencil `s E (p) - F (p)` is invertible and the AC response from input `q` to probe `o`,
entry `(o, q)` of `H (s E - F)⁻¹ G`, is `numer / den` at `v`. At `v = pt s p` with rational `p`,
the symbolic pencil is the pencil of `(c.inst p).mna` (`ParamNetlist.pencil_inst`). -/
theorem transferFunction_pencil {K : Type*} [Field K] [Algebra ℚ K] (h : R.check c = true)
    {v : ℕ → K} (hD : eval v R.den ≠ 0) (probes : List Probe) (o : Fin probes.length)
    (q : Fin c.netlist.inputs) :
    IsUnit (evalRows v c.netlist.size c.netlist.size c.pencilRows) ∧
      c.acResponse probes v o q = eval v (R.numer c probes o q) / eval v R.den := by
  have hS := spec h
  obtain ⟨σ, hσ⟩ := exists_perm hS.rows_len hS.rows_lt hS.rows_nd
  obtain ⟨τ, hτ⟩ := exists_perm hS.cols_len hS.cols_lt hS.cols_nd
  have hadj := adjCheck_inv hS.adj hD
  have hDu : IsUnit (perm v (hkr hS) σ τ).toBlocks₂₂.det := by
    rw [perm_toBlocks₂₂ v hS hσ hτ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero _).2 (det_ne_zero_of_isLUOf hS.lu))
  have hX : (perm v (hkr hS) σ τ).toBlocks₂₂ * (ofSparse (R.r c) R.k R.X).map (algebraMap ℚ K) =
      (perm v (hkr hS) σ τ).toBlocks₂₁ := by
    rw [perm_toBlocks₂₂ v hS hσ hτ, perm_toBlocks₂₁ v hS hσ hτ, ← Matrix.map_mul,
      ← ofSparse_sparseMul _ _ hS.X_len, ofSparse_eq_of_eqSparse hS.hX]
  have hW : (perm v (hkr hS) σ τ).toBlocks₂₂ *
      (ofSparse (R.r c) c.netlist.inputs R.W).map (algebraMap ℚ K) =
      (((ofLists c.netlist.size c.netlist.inputs c.netlist.gRows).map (algebraMap ℚ K)).submatrix
        ((blockEquiv (hkr hS)).symm.trans σ) id).toRows₂ := by
    rw [perm_toBlocks₂₂ v hS hσ hτ, perm_inRows₂ hS hσ, ← Matrix.map_mul,
      ← ofSparse_sparseMul _ _ hS.W_len, ofSparse_eq_of_eqSparse hS.hW]
  have hSu : IsUnit ((perm v (hkr hS) σ τ).toBlocks₁₁ - (perm v (hkr hS) σ τ).toBlocks₁₂ *
      (ofSparse (R.r c) R.k R.X).map (algebraMap ℚ K)).det := by
    rw [perm_schur v hS hσ hτ]
    exact (isUnit_iff_isUnit_det _).1 hadj.1
  obtain ⟨hU, hT⟩ := schur_inv_mul _ _ _
    (((ofLists probes.length c.netlist.size (c.netlist.probeRows probes)).map
      (algebraMap ℚ K)).submatrix id ((blockEquiv (hkr hS)).symm.trans τ)) _ hDu hX hW hSu
  refine ⟨(isUnit_submatrix_equiv _ _).1 ((isUnit_iff_isUnit_det _).2 hU), ?_⟩
  rw [perm, inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    at hT
  rw [ParamNetlist.acResponse, hT, perm_out hS hτ, ← perm, perm_schur v hS hσ hτ,
    perm_inEntry v hS hσ hτ, perm_feed hS hτ, hadj.2, eval_numer]
  simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    of_apply]
  field_simp

/-- **The transfer function at every rational parameter vector**, from the reduced pencil: if
the check accepts, then for every rational `p`, every index-one decoupling `D` of the modified
nodal equations of `c.inst p`, and every `s ∈ ℂ` with `den (s, p) ≠ 0`, the transfer function of
the realization of `D` from input `q` to probe `o` is `numer (s, p) / den (s, p)`. -/
theorem transferFunction_eq (h : R.check c = true) (p : ℕ → ℚ) {κ ρ : Type*} [Fintype κ]
    [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] (D : (c.inst p).mna.IndexOneDecoupling κ ρ)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) R.den ≠ 0)
    (o : Fin probes.length) (q : Fin c.netlist.inputs) :
    (D.realization (realOfRows probes.length (c.inst p).size ((c.inst p).probeRows probes))
        ).transferFunction s o q =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (R.numer c probes o q) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) R.den := by
  rw [ParamNetlist.transferFunction_eq_of_pencil p D probes
    (transferFunction_pencil h hs probes o q).1, (transferFunction_pencil h hs probes o q).2]

/-- **The transfer function of the checked realization at every rational parameter vector**:
`transferFunction_eq` for the realization `Netlist.sparseRealization` of accepted structured
certificates `d` and `e` of `c.inst p`. -/
theorem sparseRealization_transferFunction_eq (h : R.check c = true) (p : ℕ → ℚ)
    {d : SparseDecouplingCert} {e : SparseRealizationCert}
    (hd : d.check (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse = true)
    (he : e.check d (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse (c.inst p).gSparse =
      true)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) R.den ≠ 0)
    (o : Fin probes.length) (q : Fin c.netlist.inputs) :
    ((c.inst p).sparseRealization d e probes).transferFunction s o q =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (R.numer c probes o q) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) R.den := by
  rw [ParamNetlist.sparseRealization_transferFunction_eq_of_pencil p hd he probes
    (transferFunction_pencil h hs probes o q).1, (transferFunction_pencil h hs probes o q).2]

/-- **A gain bound over a box, from the reduced pencil.** If the check accepts and
`BoxGain.boxCheck` accepts `X = toParPoly den` and `Y = toParPoly numer` with the weight `γ`, then
for every point `t` of the unit box and every `ω` with `ω² ≥ u₀`, at the real parameter values
`p = B.val t` and `s = i ω` the symbolic pencil is invertible and the gain `H` from input `q` to
probe `o` satisfies `γ |H|² < 1`. -/
theorem normSq_lt_of_boxCheck (h : R.check c = true) {B : BoxGain.BoxSpec} {γ u0 : ℚ}
    {Wt : List BoxGain.Weights} {tree : BoxGain.BoxTree (List BoxGain.PieceCert)}
    (probes : List Probe) (o : Fin probes.length) (q : Fin c.netlist.inputs)
    (hb : BoxGain.boxCheck B (toParPoly R.den) (toParPoly (R.numer c probes o q)) γ u0 Wt tree =
      true) {t : ℕ → ℝ} (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (hω : (u0 : ℝ) ≤ ω ^ 2) :
    IsUnit (evalRows (ParamNetlist.pt ((ω : ℂ) * Complex.I) fun j => (B.val t j : ℂ))
        c.netlist.size c.netlist.size c.pencilRows) ∧
      γ * Complex.normSq (c.acResponse probes
        (ParamNetlist.pt ((ω : ℂ) * Complex.I) fun j => (B.val t j : ℂ)) o q) < 1 := by
  have hγ : (0 : ℝ) ≤ γ := by
    have := hb
    simp only [BoxGain.boxCheck, Bool.and_eq_true, decide_eq_true_eq] at this
    exact_mod_cast this.1
  have hb' := BoxGain.boxCheck_sound hb ht hω
  rw [eval_toParPoly, eval_toParPoly] at hb'
  set v := ParamNetlist.pt ((ω : ℂ) * Complex.I) fun j => (B.val t j : ℂ)
  have hden : eval v R.den ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb'
    nlinarith [Complex.normSq_nonneg (eval v (R.numer c probes o q))]
  obtain ⟨hU, hT⟩ := transferFunction_pencil h hden probes o q
  refine ⟨hU, ?_⟩
  rw [hT, map_div₀, mul_div_assoc', div_lt_one (Complex.normSq_pos.2 hden)]
  exact hb'

end ReducedParamCert

end Cslib.Electrical
