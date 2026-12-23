/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText
public import CslibFrontier.Languages.Electrical.NetlistTolerance
public import CslibFrontier.Languages.Electrical.SparseDecoupling
public import CslibFrontier.Algorithms.LinearAlgebra.ParamResolvent
public import CslibFrontier.Foundations.Analysis.ODE.DescriptorTransferFunction
import CslibFrontier.Languages.Electrical.PencilTransferFunction

/-!
# Netlists with symbolic component values and their transfer functions

A **parametric netlist** (`Cslib.Electrical.ParamNetlist`) is a netlist in which the values of
some branches are symbols `p₀, p₁, …`: each branch carries an optional parameter index. For a
rational parameter vector `p`, `ParamNetlist.inst c p` is the ordinary netlist with those values
set to `p k`; everything else (nodes, inputs, the other branches) is unchanged. The fixed-value
pipeline (`Cslib.Electrical.Netlist.mna`, decouplings and checked realizations) applies to each
`c.inst p`. Several branches may share a parameter.

## The symbolic pencil

In the modified nodal equations `E ż = F z + G u + b` of `CslibFrontier.Languages.Electrical.
LinearCircuit` every element value enters linearly, and only in the row of its own branch:
`v - R i`, `C v' - i`, `L i' - v`, `i - g v_c`, `v - μ v_c`. So each entry of `E` and `F` is
`a + d p_k`, where `p_k` is the parameter of the row's branch (if any), `a` is the entry at
`p = 0` and `a + d` the entry at `p = 1` (`ParamNetlist.eEntry_inst`,
`ParamNetlist.fEntry_inst`). The pencil `s E (p) - F (p)` is therefore a matrix of polynomials in
the variables `x₀ = s` and `x_{k+1} = p_k` (`ParamNetlist.pencilRows`), computed from the
rational stamps of `Netlist.eEntry` and `Netlist.fEntry` themselves at the two points `p = 0`
and `p = 1`; no second copy of the stamps is involved. `ParamNetlist.pt s p` is the point
`(s, p)`.

## The check and the transfer function

A certificate (`Cslib.Electrical.ParamCert`) is a polynomial `den` and an `N × N` matrix `adj` of
polynomials with `(s E (p) - F (p)) adj = den I` identically
(`Cslib.LinearAlgebra.adjCheck`), the parametric form of the resolvent check of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`. The
generator proposes the adjugate and the determinant; the kernel checks the identity, and
computes the numerator `ParamCert.numer`, the entry `(o, k)` of `H adj G` for the probe rows `H`
and the input matrix `G`, itself.

`ParamCert.transferFunction_eq`: if the check accepts, then for **every** rational parameter
vector `p`, every index-one decoupling of the modified nodal equations of `c.inst p` and every
`s ∈ ℂ` with `den (s, p) ≠ 0`, the transfer function of the decoupling's realization from input
`k` to probe `o` is `numer (s, p) / den (s, p)`. `den (s, p) ≠ 0` is the only hypothesis on `s`:
it makes the pencil invertible (`Cslib.LinearAlgebra.adjCheck_inv`), hence `s` not an
eigenvalue of the realization's state matrix
(`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff`).
`ParamCert.sparseRealization_transferFunction_eq` is the same for the checked realization
`Netlist.sparseRealization` of accepted structured certificates, the one of the text pipeline
(`Cslib.Electrical.Text.NetlistCert`). `ParamCert.transferFunction_pencil` states the inversion
for the symbolic pencil itself, at every point of any field of characteristic
zero (for instance at real parameter
values, where no netlist is defined); at rational `p` that pencil is the pencil of
`(c.inst p).mna` (`ParamNetlist.pencil_inst`).

## Netlist text with symbolic values

`Cslib.Electrical.Text.parseParam` reads the netlist text of
`CslibFrontier.Languages.Electrical.NetlistText` in which the value of an `R`, `C`, `L`, `G` or
`E` line may be a parameter `{name}` (a name in braces, as ngspice writes a parameter
expression, but without `.param` and without expressions). A parameter name is a letter or `_`
followed by letters, digits or `_`; any other brace word, such as `{R/2}`, `{R+1}` or `{1k}`, is
not a parameter and is rejected by the reader of values. Parameter names are compared in lower
case and numbered `0, 1, …` in order of first appearance. Each such line is read by
`Cslib.Electrical.Text.parse`'s own functions with the value `1` in place of the parameter, and
the branch is marked with the parameter's number; nothing else of the reader is changed or
copied.

## Main definitions

* `Cslib.Electrical.ParamNetlist`, `Cslib.Electrical.ParamNetlist.inst` (which sets values with
  `Cslib.Electrical.Element.withValue`), `Cslib.Electrical.ParamNetlist.pencilRows`,
  `Cslib.Electrical.ParamNetlist.pt`.
* `Cslib.Electrical.ParamCert`, `ParamCert.check`, `ParamCert.numer`.
* `Cslib.Electrical.Text.ParsedParamNetlist`, `Cslib.Electrical.Text.parseParam`.

## Main results

* `Cslib.Electrical.ParamNetlist.pencil_inst`: at rational `p`, the symbolic pencil evaluates to
  the pencil of `(c.inst p).mna`.
* `Cslib.Electrical.ParamNetlist.transferFunction_eq_of_pencil`,
  `Cslib.Electrical.ParamNetlist.sparseRealization_transferFunction_eq_of_pencil`: wherever the
  symbolic pencil is invertible at a rational parameter vector, every index-one realization of
  the netlist there has the AC response `H (s E (p) - F (p))⁻¹ G` of the symbolic pencil as its
  transfer function; both checks (`ParamCert` here and the reduced check of
  `CslibFrontier.Languages.Electrical.ParametricReduction`) go through them.
* `Cslib.Electrical.ParamCert.transferFunction_pencil`,
  `Cslib.Electrical.ParamCert.transferFunction_eq`,
  `Cslib.Electrical.ParamCert.sparseRealization_transferFunction_eq`.
-/

public section

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly
open Cslib.ForMathlib.DescriptorSystem (pencil)
open Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling (transferFunction_realization)

namespace Cslib.Electrical

/-- A netlist whose branch `b` has the symbolic value `p_k` when `params` has `some k` at
position `b` (and its own value otherwise). The values of the symbolic branches in `netlist`
are placeholders. -/
structure ParamNetlist where
  /-- The circuit, with placeholder values on the symbolic branches. -/
  netlist : Netlist
  /-- The parameter of each branch, if any, in the order of the branches. -/
  params : List (Option ℕ)

namespace ParamNetlist

variable (c : ParamNetlist)

/-- The parameter of branch `b`. -/
@[expose] def paramOf (b : ℕ) : Option ℕ := c.params.getD b none

/-- **The netlist at the parameter values `p`.** -/
@[expose] def inst (p : ℕ → ℚ) : Netlist :=
  { c.netlist with branches := c.netlist.branches.mapIdx fun b => setParam (c.paramOf b) }
where
  /-- The branch with the value of parameter `q` (if any) at `p`. -/
  setParam (q : Option ℕ) (br : Branch) : Branch :=
    match q with
    | none => br
    | some k => { br with elem := br.elem.withValue (p k) }

/-- The parameter of the equation in row `r`: that of the branch of a branch row. -/
@[expose] def rowParam (r : ℕ) : Option ℕ :=
  if r < c.netlist.nodes then none else c.paramOf (r - c.netlist.nodes)

/-- Entry `(r, j)` of the pencil `s E (p) - F (p)`, with `s` the variable `0`. -/
@[expose] def pencilEntry (r j : ℕ) : SymPoly :=
  mul (var 0) (symEntry Netlist.eEntry) ++ scale (-1) (symEntry Netlist.fEntry)
where
  /-- The entry `(r, j)` of a matrix of the modified nodal equations (`f` is `Netlist.eEntry` or
  `Netlist.fEntry`) as a polynomial `a + d x_{k+1}` in the parameter `p_k` of the row. -/
  symEntry (f : Netlist → ℕ → ℕ → ℚ) : SymPoly :=
    let a := f (c.inst fun _ => 0) r j
    match c.rowParam r with
    | none => const a
    | some k =>
      let d := f (c.inst fun _ => 1) r j - a
      if d = 0 then const a else const a ++ [⟨[k + 1], d⟩]

/-- **The symbolic pencil** `s E (p) - F (p)`, by rows. -/
@[expose] def pencilRows : List (List SymPoly) :=
  (List.range c.netlist.size).map fun r => (List.range c.netlist.size).map (c.pencilEntry r)

/-- The point `(s, p)`: the variable `0` is `s`, the variable `k + 1` is `p k`. -/
@[expose] def pt {K : Type*} (s : K) (p : ℕ → K) : ℕ → K
  | 0 => s
  | k + 1 => p k

/-! ### The netlist at a parameter vector -/

variable {c}

/-- Instantiation keeps the number of unknowns. -/
theorem size_inst (p : ℕ → ℚ) : (c.inst p).size = c.netlist.size := by
  simp [inst, Netlist.size, List.length_mapIdx]

/-- The branch lookup of `c.inst p`, from `List.getElem?_mapIdx`. -/
private theorem branch_inst (p : ℕ → ℚ) (b : ℕ) : (c.inst p).branch b =
    (c.netlist.branches[b]?.map (inst.setParam p (c.paramOf b))).getD default := by
  simp only [inst, Netlist.branch, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]

private theorem branch_eq (b : ℕ) : c.netlist.branch b = c.netlist.branches[b]?.getD default :=
  List.getD_eq_getElem?_getD ..

private theorem nodes_inst (p : ℕ → ℚ) : (c.inst p).nodes = c.netlist.nodes := rfl

private theorem ports_branch_inst (p : ℕ → ℚ) (b : ℕ) :
    ((c.inst p).branch b).pos = (c.netlist.branch b).pos ∧
      ((c.inst p).branch b).neg = (c.netlist.branch b).neg ∧
      ((c.inst p).branch b).elem.stamp.cp = (c.netlist.branch b).elem.stamp.cp ∧
      ((c.inst p).branch b).elem.stamp.cn = (c.netlist.branch b).elem.stamp.cn ∧
      ((c.inst p).branch b).elem.stamp.input = (c.netlist.branch b).elem.stamp.input := by
  rw [branch_inst, branch_eq]
  cases c.netlist.branches[b]? with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some br =>
    unfold inst.setParam
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := Element.stamp_ports_withValue br.elem (p _)
      exact ⟨rfl, rfl, h₁, h₂, h₃⟩

/-- The stamp of an element is affine in its value. -/
private theorem stamp_withValue (e : Element) (v : ℚ) :
    (e.withValue v).stamp.eV = (e.withValue 0).stamp.eV +
        v * ((e.withValue 1).stamp.eV - (e.withValue 0).stamp.eV) ∧
      (e.withValue v).stamp.eI = (e.withValue 0).stamp.eI +
        v * ((e.withValue 1).stamp.eI - (e.withValue 0).stamp.eI) ∧
      (e.withValue v).stamp.fV = (e.withValue 0).stamp.fV +
        v * ((e.withValue 1).stamp.fV - (e.withValue 0).stamp.fV) ∧
      (e.withValue v).stamp.fI = (e.withValue 0).stamp.fI +
        v * ((e.withValue 1).stamp.fI - (e.withValue 0).stamp.fI) ∧
      (e.withValue v).stamp.fC = (e.withValue 0).stamp.fC +
        v * ((e.withValue 1).stamp.fC - (e.withValue 0).stamp.fC) := by
  cases e <;> simp [Element.withValue, Element.stamp]

/-- A quantity `g` of a branch that is affine in the element value is affine in the parameter of
the branch: the common branch lookup of `eEntry_inst` and `fEntry_inst`. -/
private theorem affine_branch_inst (g : Branch → ℚ)
    (hg : ∀ (br : Branch) (v : ℚ), g { br with elem := br.elem.withValue v } =
      g { br with elem := br.elem.withValue 0 } +
        v * (g { br with elem := br.elem.withValue 1 } - g { br with elem := br.elem.withValue 0 }))
    (p : ℕ → ℚ) (b : ℕ) :
    g ((c.inst p).branch b) = match c.paramOf b with
      | none => g ((c.inst fun _ => 0).branch b)
      | some k => g ((c.inst fun _ => 0).branch b) +
          p k * (g ((c.inst fun _ => 1).branch b) - g ((c.inst fun _ => 0).branch b)) := by
  simp only [branch_inst]
  cases c.netlist.branches[b]? with
  | none => cases c.paramOf b <;> simp
  | some br =>
    cases c.paramOf b with
    | none => rfl
    | some k => exact hg br (p k)

/-- The value of an entry of `E` at `p`: `a + p_k d` in the parameter `p_k` of the row,
and `a` in a row without parameter (`Netlist.eEntry`). -/
theorem eEntry_inst (p : ℕ → ℚ) (r j : ℕ) :
    (c.inst p).eEntry r j = match c.rowParam r with
      | none => (c.inst fun _ => 0).eEntry r j
      | some k => (c.inst fun _ => 0).eEntry r j +
          p k * ((c.inst fun _ => 1).eEntry r j - (c.inst fun _ => 0).eEntry r j) := by
  unfold rowParam
  by_cases hr : r < c.netlist.nodes
  · simp [Netlist.eEntry, nodes_inst, hr]
  · simp only [hr, ite_false, Netlist.eEntry, nodes_inst]
    refine affine_branch_inst (fun br => br.elem.stamp.eV * vrow c.netlist.nodes br.pos br.neg j +
      br.elem.stamp.eI * crow c.netlist.nodes (r - c.netlist.nodes) j) (fun br v => ?_) p _
    obtain ⟨h₁, h₂, -⟩ := stamp_withValue br.elem v
    simp only [h₁, h₂]
    ring

/-- The value of an entry of `F` at `p` (`Netlist.fEntry`); see `eEntry_inst`. -/
theorem fEntry_inst (p : ℕ → ℚ) (r j : ℕ) :
    (c.inst p).fEntry r j = match c.rowParam r with
      | none => (c.inst fun _ => 0).fEntry r j
      | some k => (c.inst fun _ => 0).fEntry r j +
          p k * ((c.inst fun _ => 1).fEntry r j - (c.inst fun _ => 0).fEntry r j) := by
  unfold rowParam
  by_cases hr : r < c.netlist.nodes
  · simp [Netlist.fEntry, nodes_inst, hr, Branch.incidence, (ports_branch_inst _ _).1,
      (ports_branch_inst _ _).2.1]
  · simp only [hr, ite_false, Netlist.fEntry, nodes_inst]
    refine affine_branch_inst (fun br => br.elem.stamp.fV * vrow c.netlist.nodes br.pos br.neg j +
      br.elem.stamp.fI * crow c.netlist.nodes (r - c.netlist.nodes) j +
      br.elem.stamp.fC * vrow c.netlist.nodes br.elem.stamp.cp br.elem.stamp.cn j)
      (fun br v => ?_) p _
    obtain ⟨-, -, h₃, h₄, h₅⟩ := stamp_withValue br.elem v
    simp only [h₃, h₄, h₅, (Element.stamp_ports_withValue br.elem _).1,
      (Element.stamp_ports_withValue br.elem _).2.1]
    ring

/-- The value of a symbolic entry at `(s, p)`. -/
private theorem eval_symEntry {K : Type*} [CommRing K] [Algebra ℚ K]
    {f : Netlist → ℕ → ℕ → ℚ}
    (hf : ∀ p r j, f (c.inst p) r j = match c.rowParam r with
      | none => f (c.inst fun _ => 0) r j
      | some k => f (c.inst fun _ => 0) r j +
          p k * (f (c.inst fun _ => 1) r j - f (c.inst fun _ => 0) r j))
    (s : K) (p : ℕ → ℚ) (r j : ℕ) :
    eval (pt s fun k => algebraMap ℚ K (p k)) (pencilEntry.symEntry c r j f) =
      algebraMap ℚ K (f (c.inst p) r j) := by
  rw [hf]
  unfold pencilEntry.symEntry
  dsimp only
  split
  · simp
  · split_ifs with hd
    · rw [eval_const, sub_eq_zero.1 hd, sub_self, mul_zero, add_zero]
    · simp [eval, toMvPolynomial_cons, pt]
      ring

/-- **The symbolic pencil at a rational parameter vector** is the pencil of the modified nodal
equations of `c.inst p`, entry by entry. -/
theorem pencil_inst (p : ℕ → ℚ) (s : ℂ) :
    pencil (c.inst p).mna s = evalRows (pt s fun k => (p k : ℂ)) (c.inst p).size
      (c.inst p).size c.pencilRows := by
  ext r j
  have hr : (r : ℕ) < c.netlist.size := size_inst p ▸ r.is_lt
  have hj : (j : ℕ) < c.netlist.size := size_inst p ▸ j.is_lt
  have e := eval_symEntry (K := ℂ) (c := c) (f := Netlist.eEntry) eEntry_inst s p r j
  have f := eval_symEntry (K := ℂ) (c := c) (f := Netlist.fEntry) fEntry_inst s p r j
  simp only [eq_ratCast] at e f
  simp only [pencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Netlist.E_apply,
    Netlist.F_apply, evalRows, of_apply, entry, pencilRows, pencilEntry,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    List.getElem?_range hj, Option.map_some, Option.getD_some, eval_append, eval_mul, eval_var,
    eval_scale, e, f]
  simp [pt]
  ring

/-- **The AC response** of a parametric netlist at the point `v` of a commutative `ℚ`-algebra
(with `s` in variable `0` and the parameters after it, `ParamNetlist.pt`): entry `(o, k)` of
`H (s E - F)⁻¹ G` for the symbolic pencil, the probe rows `H` and the input matrix `G`. -/
@[expose] noncomputable def acResponse {K : Type*} [CommRing K] [Algebra ℚ K] (c : ParamNetlist)
    (probes : List Probe) (v : ℕ → K) (o : Fin probes.length) (k : Fin c.netlist.inputs) : K :=
  ((ofLists probes.length c.netlist.size (c.netlist.probeRows probes)).map (algebraMap ℚ K) *
      (evalRows v c.netlist.size c.netlist.size c.pencilRows)⁻¹ *
    (ofLists c.netlist.size c.netlist.inputs c.netlist.gRows).map (algebraMap ℚ K)) o k

end ParamNetlist

/-- An untrusted certificate for a parametric netlist: a polynomial `den` and the rows `adj` of
an `N × N` matrix of polynomials with `(s E (p) - F (p)) adj = den I`, in the variables of
`ParamNetlist.pt`. -/
structure ParamCert where
  /-- The denominator, normally the determinant of the pencil. -/
  den : SymPoly
  /-- The rows of the adjugate of the pencil. -/
  adj : List (List SymPoly)

namespace ParamCert

variable (cert : ParamCert) (c : ParamNetlist)

/-- **The check**: `(s E (p) - F (p)) adj = den I` as polynomials. -/
@[expose] def check : Bool := adjCheck c.netlist.size c.pencilRows cert.adj cert.den

/-- The numerator from input `k` to probe `o`: entry `(o, k)` of `H adj G`, with the probe rows
`H` and the input matrix `G` of the modified nodal equations (neither depends on the
parameters). -/
@[expose] def numer (probes : List Probe) (o k : ℕ) : SymPoly :=
  sandwich c.netlist.size (c.netlist.probeRows probes) cert.adj c.netlist.gRows o k

variable {cert c}

/-- **The transfer function of the symbolic pencil.** If the check accepts, then at every point
`v` of any field of characteristic zero with `den (v) ≠ 0`, the symbolic
pencil is invertible and the AC response from input `k` to probe `o`, entry `(o, k)` of
`H (s E - F)⁻¹ G`, is `numer / den` at `v`. At `v = pt s p` with rational `p`, the symbolic pencil
equals the pencil of `(c.inst p).mna` (`ParamNetlist.pencil_inst`). -/
theorem transferFunction_pencil {K : Type*} [Field K] [Algebra ℚ K] (h : cert.check c = true)
    {v : ℕ → K} (hD : eval v cert.den ≠ 0) (probes : List Probe) (o : Fin probes.length)
    (k : Fin c.netlist.inputs) :
    IsUnit (evalRows v c.netlist.size c.netlist.size c.pencilRows) ∧
      c.acResponse probes v o k = eval v (cert.numer c probes o k) / eval v cert.den :=
  ⟨(adjCheck_inv h hD).1, adjCheck_sandwich h hD _ _ o k⟩

end ParamCert

namespace ParamNetlist

variable {c : ParamNetlist}

private theorem probeRows_inst (p : ℕ → ℚ) (probes : List Probe) :
    (c.inst p).probeRows probes = c.netlist.probeRows probes := by
  simp only [Netlist.probeRows, size_inst]
  rfl

private theorem gRows_inst (p : ℕ → ℚ) : (c.inst p).gRows = c.netlist.gRows := by
  simp only [Netlist.gRows, size_inst]
  congr 1
  funext r q
  simp only [Netlist.gEntry, (ports_branch_inst p _).2.2.2.2]
  rfl

private theorem isUnit_pencil_inst {p : ℕ → ℚ} {s : ℂ}
    (hU : IsUnit (evalRows (pt s fun k => (p k : ℂ)) c.netlist.size c.netlist.size c.pencilRows)) :
    IsUnit (pencil (c.inst p).mna s) := by
  rw [pencil_inst, size_inst]
  exact hU

/-- `H (s E - F)⁻¹ G` of the netlist at a rational `p`, read on the symbolic pencil. -/
private theorem pencil_transfer_eq_acResponse (p : ℕ → ℚ) (probes : List Probe) (s : ℂ)
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    ((realOfRows probes.length (c.inst p).size ((c.inst p).probeRows probes)).map
        (algebraMap ℝ ℂ) * (pencil (c.inst p).mna s)⁻¹ *
      (c.inst p).mna.G.map (algebraMap ℝ ℂ)) o k =
      c.acResponse probes (pt s fun k => (p k : ℂ)) o k := by
  rw [pencil_inst, acResponse, ← size_inst p, ← probeRows_inst p, ← gRows_inst p]
  congr 3

/-- **From the symbolic pencil to the realizations.** If the symbolic pencil is invertible at
`(s, p)` for a rational `p`, then for every index-one decoupling `D` of the modified nodal
equations of `c.inst p`, the transfer function of the realization of `D` from input `k` to probe
`o` is the AC response of the symbolic netlist at `(s, p)`. -/
theorem transferFunction_eq_of_pencil (p : ℕ → ℚ) {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (D : (c.inst p).mna.IndexOneDecoupling κ ρ)
    (probes : List Probe) {s : ℂ}
    (hU : IsUnit (evalRows (pt s fun k => (p k : ℂ)) c.netlist.size c.netlist.size c.pencilRows))
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    (D.realization (realOfRows probes.length (c.inst p).size ((c.inst p).probeRows probes))
        ).transferFunction s o k = c.acResponse probes (pt s fun k => (p k : ℂ)) o k := by
  rw [transferFunction_realization D _ (isUnit_pencil_inst hU), pencil_transfer_eq_acResponse]

/-- `transferFunction_eq_of_pencil` for the checked realization `Netlist.sparseRealization` of
accepted structured certificates `d` and `e` of `c.inst p`. -/
theorem sparseRealization_transferFunction_eq_of_pencil (p : ℕ → ℚ)
    {d : SparseDecouplingCert} {e : SparseRealizationCert}
    (hd : d.check (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse = true)
    (he : e.check d (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse (c.inst p).gSparse =
      true)
    (probes : List Probe) {s : ℂ}
    (hU : IsUnit (evalRows (pt s fun k => (p k : ℂ)) c.netlist.size c.netlist.size c.pencilRows))
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    ((c.inst p).sparseRealization d e probes).transferFunction s o k =
      c.acResponse probes (pt s fun k => (p k : ℂ)) o k := by
  rw [Netlist.sparseRealization_transferFunction_eq hd he probes (isUnit_pencil_inst hU),
    pencil_transfer_eq_acResponse]

end ParamNetlist

namespace ParamCert

variable {cert : ParamCert} {c : ParamNetlist}

/-- **The transfer function at every rational parameter vector.** If the check accepts, then for
every rational `p`, every index-one decoupling `D` of the modified nodal equations of the
netlist `c.inst p`, and every `s ∈ ℂ` with `den (s, p) ≠ 0`, the transfer function of the
realization of `D` from input `k` to probe `o` is `numer (s, p) / den (s, p)`. -/
theorem transferFunction_eq (h : cert.check c = true) (p : ℕ → ℚ) {κ ρ : Type*} [Fintype κ]
    [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] (D : (c.inst p).mna.IndexOneDecoupling κ ρ)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den ≠ 0)
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    (D.realization (realOfRows probes.length (c.inst p).size ((c.inst p).probeRows probes))
        ).transferFunction s o k =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (cert.numer c probes o k) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den := by
  rw [ParamNetlist.transferFunction_eq_of_pencil p D probes (adjCheck_inv h hs).1,
    (transferFunction_pencil h hs probes o k).2]

/-- **The transfer function of the checked realization at every rational parameter vector**:
`transferFunction_eq` for the realization `Netlist.sparseRealization` of accepted structured
certificates `d` and `e` of `c.inst p`. -/
theorem sparseRealization_transferFunction_eq (h : cert.check c = true) (p : ℕ → ℚ)
    {d : SparseDecouplingCert} {e : SparseRealizationCert}
    (hd : d.check (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse = true)
    (he : e.check d (c.inst p).size (c.inst p).eSparse (c.inst p).fSparse (c.inst p).gSparse =
      true)
    (probes : List Probe) {s : ℂ}
    (hs : eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den ≠ 0)
    (o : Fin probes.length) (k : Fin c.netlist.inputs) :
    ((c.inst p).sparseRealization d e probes).transferFunction s o k =
      eval (ParamNetlist.pt s fun k => (p k : ℂ)) (cert.numer c probes o k) /
        eval (ParamNetlist.pt s fun k => (p k : ℂ)) cert.den := by
  rw [ParamNetlist.sparseRealization_transferFunction_eq_of_pencil p hd he probes
    (adjCheck_inv h hs).1, (transferFunction_pencil h hs probes o k).2]

end ParamCert

namespace Text

/-- A netlist text with symbolic values, read: the parsed netlist with every symbolic value set
to `1`, the parameter names in order, and the parameter of each branch. -/
structure ParsedParamNetlist where
  /-- The parsed netlist, with every symbolic value set to `1`. -/
  parsed : ParsedNetlist
  /-- The parameter names (lower case), numbered `0, 1, …` in order of first appearance. -/
  paramNames : List (List Char)
  /-- The parameter of each branch, in the order of the branches. -/
  params : List (Option ℕ)

/-- Equality of read texts is decidable (and the kernel decides it). A derived instance would not
be exposed to the kernel in importing modules. -/
instance : DecidableEq ParsedParamNetlist := fun a b =>
  if h : a.parsed = b.parsed ∧ a.paramNames = b.paramNames ∧ a.params = b.params then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (by rintro rfl; simp at h)

/-- The parametric netlist of a text. -/
@[expose] def ParsedParamNetlist.toParamNetlist (P : ParsedParamNetlist) : ParamNetlist :=
  ⟨P.parsed.netlist, P.params⟩

/-- **The reader of netlist texts with symbolic values**: `parse` with the value of each
`R`, `C`, `L`, `G` or `E` line that is a parameter `{name}` read as `1` and recorded as a
parameter of its branch. -/
@[expose] def parseParam (s : String) : Except String ParsedParamNetlist :=
  let ls := (lines s.toList).tail.map substLine
  let syms := ls.filterMap (·.2)
  let names := (syms.map (·.2)).eraseDups
  match cards (ls.map (·.1)) with
  | .error e => .error e
  | .ok cs =>
    match resolve cs with
    | .error e => .error e
    | .ok P => .ok { parsed := P, paramNames := names
                     params := P.branchNames.map fun b => (syms.lookup b).map names.idxOf }
where
  /-- The parameter of a value word `{name}`, with `name` a letter or `_` followed by letters,
  digits or `_`: the name, in lower case. -/
  paramName? : List Char → Option (List Char)
    | '{' :: rest =>
      match rest.getLast?, rest.dropLast with
      | some '}', c :: cs =>
        if (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_') then
          some (lower (c :: cs))
        else none
      | _, _ => none
    | _ => none
  /-- A line whose first word names a supported element other than a source (`R`, `C`, `L`, `G`
  or `E`: `arity` nonzero, not `isSource`) and whose last word is a parameter `{name}`: the line
  with that word replaced by `1`, and the element and parameter names. Every other line is
  returned unchanged. -/
  substLine (l : List Char) : List Char × Option (List Char × List Char) :=
    match words l with
    | w@(k :: _) :: ws =>
      match ws.getLast? with
      | some v =>
        match paramName? v with
        | some n =>
          if arity k.toLower != 0 && !isSource k.toLower then
            ([' '].intercalate (w :: (ws.dropLast ++ [['1']])), some (w, n))
          else (l, none)
        | none => (l, none)
      | none => (l, none)
    | _ => (l, none)

end Text

end Cslib.Electrical
