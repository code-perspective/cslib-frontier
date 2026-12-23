/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Output
import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBFast
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
meta import CslibFrontierTests.Logics.Propositional.VeriPBFast

/-! # Tests for the VeriPB redundance-based checker and text front end -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBRed.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBRed

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB
open CslibFrontierTests.Logics.Propositional.VeriPBText (lex2 lex2Trans lex2Refl notAuxO notAuxSpec
  notAuxTrans notAuxRefl)

/-! ### Repairing a solution -/

/-- The satisfiable database `x1 >= 1`, as constraint `1`. -/
def G : List PBConstr := [⟨[(1, (1, true))], 1⟩]

/-- `x0 >= 1`, which does not follow from `G`. -/
def D : PBConstr := ⟨[(1, (0, true))], 1⟩

/-- The witness `x0 ↦ 1`. -/
def setX0 : Witness := [(0, .one)]

/-- `red x0 >= 1 : x0 -> 1` needs no subproof: goal `#1`, `D|ω`, is `1 >= 1`, trivially true,
and `ω` touches no literal of constraint `1`. `~D` takes number `2`, and the step returns the
next number `3`, which `D` takes. -/
example : redCheck none (initDb G) 2 D setX0 [] none = some 3 := by decide

/-- A solution of `G` that violates `D`: `x1` true, `x0` false. -/
def σ₀ : ℕ → Bool := fun v => v == 1

example : (∀ c ∈ G, c.Holds σ₀) ∧ ¬ D.Holds σ₀ := by decide

-- The repaired assignment `σ₀ ∘ ω` sets `x0` true and satisfies both `G` and `D`.
example : (∀ c ∈ G, c.Holds (Witness.apply σ₀ setX0)) ∧ D.Holds (Witness.apply σ₀ setX0) := by
  decide

-- As a step of a proof without a subproof, `¬D` takes no number and `D` joins the database as
-- constraint `2`, as in VeriPB.
example : runTop G none (State.init G none none) [.red D setX0 none none] =
    some ⟨(2, D.normalize) :: initDb G, 3, none, none, initDb G, true, false, none, none, [], [],
      none, none, false⟩ := by
  decide

-- With a subproof, even an empty one, `¬D` takes `2` and `D` takes `3`.
example : runTop G none (State.init G none none) [.red D setX0 (some []) none] =
    some ⟨(3, D.normalize) :: initDb G, 4, none, none, initDb G, true, false, none, none, [], [],
      none, none, false⟩ := by
  decide

/-! ### Promoting to the core -/

-- `core id 1` on the input constraint `1`, already in the core set, is a no-op (§5.1): the core
-- set is unchanged, however often it is repeated.
example : runTop G none (State.init G none none) [.core [1], .core [1]] =
    some (State.init G none none) := by
  decide

-- A derived constraint is promoted once.
example : runTop G none (State.init G none none) [.red D setX0 none none, .core [2, 2], .core [2]] =
    some ⟨(2, D.normalize) :: initDb G, 3, none, none, (2, D.normalize) :: initDb G, true,
      false, none, none, [], [], none, none, false⟩ := by
  decide

-- `core id` needs at least one ID.
example : runTop G none (State.init G none none) [.core []] = none := by decide

/-! ### Checked deletion and fresh numbers -/

/-- The witness `x1 ↦ 1`. -/
def setX1 : Witness := [(1, .one)]

-- `delc 1 : x1 -> 1` with an empty subproof deletes the input constraint `1`, whose goal `#1` is
-- `1 >= 1`; `¬C` takes `2`, and the next number is `3`. The checker no longer checks that every
-- core constraint numbered `1` is that constraint: the invariant `Inv.ids` makes it so.
example : runTop G none (State.init G none none) [.delcChecked 1 setX1 (some []) none] =
    some ⟨[], 3, none, none, [], true, false, none, none, [], [], none, none, false⟩ := by
  decide +kernel

-- Its number is not reused, so a second deletion of `1` is rejected.
example : runTop G none (State.init G none none)
    [.delcChecked 1 setX1 (some []) none, .delcChecked 1 setX1 (some []) none] = none := by
  decide +kernel

/-- A state that the invariant rules out: two core constraints numbered `1`, `x1 >= 1` and
`x0 >= 1`. -/
def dupState : State :=
  ⟨[(1, G[0]), (1, D)], 2, none, none, [(1, G[0]), (1, D)], true, false, none, none, [], [], none,
    none, false⟩

-- The run-time check that this deletion used to make rejected it: `lookup` finds `x1 >= 1`, but
-- the core set holds `x0 >= 1` under the same number. The checker now accepts it, deleting both.
example : stepTop G none dupState (.delcChecked 1 setX1 none none) =
    some { dupState with db := [], core := [] } := by
  decide +kernel

-- No reachable state looks like this: its numbers are not distinct.
example : ¬ IdOk dupState.db dupState.next := fun h => by
  simpa [dupState] using h.nodup

/-! ### Breaking a symmetry -/

/-- `x0 ↔ x1` and exactly one of `x0`, `x1`: unsatisfiable, and symmetric under swapping the two
variables. Constraints `1`–`4`: `x0 + x1 >= 1`, `~x0 + ~x1 >= 1`, `x0 + ~x1 >= 1`,
`~x0 + x1 >= 1`. -/
def F : List PBConstr :=
  [⟨[(1, (0, true)), (1, (1, true))], 1⟩, ⟨[(1, (0, false)), (1, (1, false))], 1⟩,
    ⟨[(1, (0, true)), (1, (1, false))], 1⟩, ⟨[(1, (0, false)), (1, (1, true))], 1⟩]

/-- The swap `x0 ↦ x1`, `x1 ↦ x0`. -/
def swap : Witness := [(0, .lit (1, true)), (1, .lit (0, true))]

/-- `~x0 >= 1`. -/
def C : PBConstr := ⟨[(1, (0, false))], 1⟩

/-- `red ~x0 >= 1 : x0 -> x1 x1 -> x0` breaks the symmetry. `~C`, that is `x0 >= 1`, is
constraint `5`. Goal `#1`, `~x1 >= 1`, follows by RUP from its negation `6` (`x1`), `5` and `2`.
The goals of constraints `1`–`4` are the constraints with `x0` and `x1` swapped, which are
constraints `1`, `2`, `4` and `3`: they are in the database and need no subproof. `C` is then
constraint `8`, and RUP from `8`, `3`, `1` gives the contradiction `9`. -/
def proof : RedProof :=
  ⟨[.red C swap (some [.goal (.hash 1) [.rup ⟨[], 1⟩ [.id 6, .id 5, .id 2]] 7]) none,
    .step (.rup ⟨[], 1⟩ [.id 8, .id 3, .id 1])], .unsat 9⟩

example : checkRed F none proof = true := by decide

theorem F_unsat (σ : ℕ → Bool) : ¬ ∀ c ∈ F, c.Holds σ :=
  not_satisfiable_of_checkRed (obj := none) (P := proof) (pres := none) (by decide) rfl σ

-- The database goals may also be proved explicitly, each by RUP from its negation.
example : checkRed F none
    ⟨[.red C swap (some
        [.goal (.hash 1) [.rup ⟨[], 1⟩ [.id 6, .id 5, .id 2]] 7,
          .goal (.db 1) [.rup ⟨[], 1⟩ [.id 8, .id 1]] 9,
          .goal (.db 2) [.rup ⟨[], 1⟩ [.id 10, .id 2]] 11,
          .goal (.db 3) [.rup ⟨[], 1⟩ [.id 12, .id 4]] 13,
          .goal (.db 4) [.rup ⟨[], 1⟩ [.id 14, .id 3]] 15]) none,
      .step (.rup ⟨[], 1⟩ [.id 16, .id 3, .id 1])], .unsat 17⟩ = true := by
  decide

-- Goal `#1` is not in the database: without its subproof the step is rejected.
example : checkRed F none
    ⟨[.red C swap (some []) none, .step (.rup ⟨[], 1⟩ [.id 6, .id 3, .id 1])], .unsat 7⟩ =
      false := by
  decide

-- Without a witness, goal `#1` is `C` itself, which nothing covers.
example : checkRed F none
    ⟨[.red C [] (some []) none, .step (.rup ⟨[], 1⟩ [.id 6, .id 3, .id 1])], .unsat 7⟩ = false := by
  decide

-- The witness `x0 ↦ 0` makes goal `#1` trivial, but the goal of constraint `1` becomes `x1 >= 1`,
-- which does not follow from the database and `x0`: its subproof fails.
example : checkRed F none
    ⟨[.red C [(0, .zero)] (some [.goal (.db 1) [.rup ⟨[], 1⟩ [.id 6, .id 1]] 7]) none,
      .step (.rup ⟨[], 1⟩ [.id 8, .id 3, .id 1])], .unsat 9⟩ = false := by
  decide

-- A `red` subproof may instead derive a contradiction from `~C`: then `C` follows outright.
example : checkRed F none
    ⟨[.red C [] (some [.step (.rup ⟨[], 1⟩ [.id 5, .id 4, .id 2])]) (some 6),
      .step (.rup ⟨[], 1⟩ [.id 7, .id 3, .id 1])], .unsat 8⟩ = true := by
  decide

/-! ### Preserving an optimal solution -/

/-- `x0 + x1 >= 1` and `x1 + x2 >= 1`, constraints `1` and `2`. -/
def H : List PBConstr :=
  [⟨[(1, (0, true)), (1, (1, true))], 1⟩, ⟨[(1, (1, true)), (1, (2, true))], 1⟩]

/-- The objective `x0 + x1 + x2`. -/
def f : Objective := ⟨[(0, 1), (1, 1), (2, 1)], 0⟩

/-- `x0 >= 1`. -/
def X0 : PBConstr := ⟨[(1, (0, true))], 1⟩

-- `red x0 >= 1 : x0 -> 1` repairs every solution, so for the decision problem it is accepted,
example : redCheck none (initDb H) 3 X0 [(0, .one)] [] none = some 4 := by decide

-- but it raises the objective: the goal `#2`, `f|ω ≤ f`, is `x0 >= 1`, which `~x0 >= 1` does
-- not imply, so for the objective `f` the step is rejected.
example : objGoal f [(0, .one)] = ⟨[(1, (0, true))], 1⟩ := by decide
example : redCheck (some f) (initDb H) 3 X0 [(0, .one)] [] none = none := by decide

/-- `~x0 >= 1`. -/
def NX0 : PBConstr := ⟨[(1, (0, false))], 1⟩

-- `red ~x0 >= 1 : x0 -> 0 x1 -> 1` does not raise the objective under `x0 >= 1`: its goal `#2`,
-- `x0 + x1 >= 1`, follows from `x0 >= 1` by adding a literal axiom.
example : redCheck (some f) (initDb H) 3 NX0 [(0, .zero), (1, .one)] [] none = some 4 := by
  decide

/-! ### Orders and dominance

The order `lex2` and its proofs are shared with the text tests
(`CslibFrontierTests.Logics.Propositional.VeriPBFast`). -/

/-- The fresh right variables `14`, `15`, and no fresh auxiliary variables. -/
def lex2W : TransVars := ⟨[14, 15], [], []⟩

example : lex2.defCheck [] lex2W lex2Trans lex2Refl = true := by decide

/-- The check gives a genuine preorder on assignments, for the order loaded over `x0, x1`. -/
theorem lex2_isPreorder : IsPreorder (ℕ → Bool) (LoadedOrder.Le ⟨lex2, [(0, true), (1, true)]⟩) :=
  LoadedOrder.isPreorder ⟨Order.good_of_defCheck (sp := []) (w := lex2W) (trans := lex2Trans)
    (refl := lex2Refl) (by decide), rfl, by simp [lex2]⟩

-- The relation `u1 ∨ v1` is not transitive (nor reflexive): the same transitivity proof fails.
example : Order.defCheck ⟨[10], [12], [], [], [⟨[(1, (10, true)), (1, (12, true))], 1⟩]⟩ []
    ⟨[14], [], []⟩ lex2Trans lex2Refl = false := by
  decide

-- Fresh right variables must be fresh.
example : lex2.defCheck [] ⟨[12, 15], [], []⟩ lex2Trans lex2Refl = false := by decide

/-- The strict order `u1 < v1` on one bit, `~u1 + v1 >= 2`. It is transitive, vacuously: its
premises `u < v` and `v < w` sum to the contradiction `4` already. It is not reflexive. -/
def ltBit : Order := ⟨[10], [12], [], [], [⟨[(1, (10, false)), (1, (12, true))], 2⟩]⟩

/-- Its transitivity proof: `1 + 2` is a contradiction. -/
def ltBitTrans : OrderProof := ⟨[.goal (.hash 1) [.pol [.id 1, .id 2, .add]] 4], none⟩

-- The transitivity check passes, and only the reflexivity check fails: the negation `5` of the
-- goal `~u1 + u1 >= 2` is not a contradiction.
example : (ltBit.transCheck ⟨[14], [], []⟩ ltBitTrans).isSome = true ∧
    ltBit.reflCheck 5 ⟨[.goal (.hash 1) [] 5], none⟩ = false ∧
    ltBit.defCheck [] ⟨[14], [], []⟩ ltBitTrans ⟨[.goal (.hash 1) [] 5], none⟩ = false := by
  decide

example : notAuxO.defCheck notAuxSpec ⟨[14], [21], [22]⟩ notAuxTrans notAuxRefl = true := by
  decide
-- The fresh auxiliary variables must be fresh, and as many as `a`; the specification must be
-- derived by witnesses on `a`.
example : notAuxO.defCheck notAuxSpec ⟨[14], [20], [22]⟩ notAuxTrans notAuxRefl = false ∧
    notAuxO.defCheck notAuxSpec ⟨[14], [], []⟩ notAuxTrans notAuxRefl = false ∧
    notAuxO.defCheck [⟨[(10, .one)], some [], none⟩, ⟨[(20, .zero)], some [], none⟩]
      ⟨[14], [21], [22]⟩ notAuxTrans notAuxRefl = false := by
  decide

-- The relation `∃ ρ, S⪯(x, y, ρ) ∧ O⪯(x, y, ρ)` is decided by trying the values of `$a1`:
-- `0 ⪯ 1` and `1 ⪯ 1`, and not `1 ⪯ 0`.
example : notAuxO.Le [false] [true] ∧ notAuxO.Le [true] [true] := by decide
example : ¬ notAuxO.Le [true] [false] := by decide

/-- The check gives a preorder on assignments, for `notAuxO` loaded over `x0`. -/
theorem notAux_isPreorder : IsPreorder (ℕ → Bool) (LoadedOrder.Le ⟨notAuxO, [(0, true)]⟩) :=
  LoadedOrder.isPreorder ⟨Order.good_of_defCheck (sp := notAuxSpec) (w := ⟨[14], [21], [22]⟩)
    (trans := notAuxTrans) (refl := notAuxRefl) (by decide), rfl, by decide⟩

/-- `x0 + x1 >= 1`, symmetric under swapping `x0` and `x1`. -/
def S : List PBConstr := [⟨[(1, (0, true)), (1, (1, true))], 1⟩]

/-- `~x0 + x1 >= 1`, that is `x0 ≤ x1`: the lex-leader constraint `z ⪯ z∘swap` for
`z = (x0, x1)`. -/
def lead : PBConstr := ⟨[(1, (0, false)), (1, (1, true))], 1⟩

/-- Symmetry breaking by dominance: define and load `lex2` over `x0, x1`, and derive `lead` by
`dom` with the swap. `¬lead` is `2`; goal `#1`, the order goal, follows from `¬lead`; goal `#2`
adds `O⪯(z, z↾ω)`, which is `lead` itself, as `3`, and `2 + 3` is the contradiction `4`; for an
objective, goal `#3` is `f|ω ≤ f`. `lead` is `5`. Then `soli ~x0 x1` logs the value `1` and adds
the improving constraint `6`, `f ≤ 0`, which with `1` gives the contradiction `7`. -/
def domProof : RedProof :=
  ⟨[.defOrder "lex2" lex2 [] lex2W lex2Trans lex2Refl, .loadOrder "lex2" [(0, true), (1, true)],
    .dom lead swap (some [.goal (.hash 2) [.pol [.id 2, .id 3, .add]] 4]) none,
    .soli [(0, false), (1, true)], .step (.pol [.id 1, .id 6, .add])],
    .bounds (some 1) 7 (some 1) none⟩

/-- The symmetric objective `x0 + x1`. -/
def fSym : Objective := ⟨[(0, 1), (1, 1)], 0⟩

example : checkRed S (some fSym) domProof = true := by decide

/-- The proof certifies that the optimum is `1`. -/
theorem fSym_optimum (σ : ℕ → Bool) (hσ : ∀ c ∈ S, c.Holds σ) : 1 ≤ fSym.eval σ :=
  le_eval_of_checkRed (pres := none) (P := domProof) (by decide) rfl σ hσ

-- The objective `x0 + 2 x1` is not symmetric: the swap raises it where `¬lead` holds, goal `#3`
-- fails, and the step is rejected. (Its optimum `1` is reached only at `x0`, which `lead`
-- excludes.)
example : checkRed S (some ⟨[(0, 1), (1, 2)], 0⟩) domProof = false := by decide

-- `dom` needs a loaded order.
example : checkRed S (some fSym) ⟨domProof.steps.drop 2, domProof.conclusion⟩ = false := by
  decide

-- Loaded over `x1, x0` instead, `lead` is not the lex-leader constraint: the order goal
-- `z↾ω ⪯ z` becomes `x0 ≤ x1`, which `¬lead` contradicts, goal `#2` is no longer refuted, and the
-- step is rejected.
example : checkRed S (some fSym)
    ⟨[.defOrder "lex2" lex2 [] lex2W lex2Trans lex2Refl, .loadOrder "lex2" [(1, true), (0, true)],
      .dom lead swap (some [.goal (.hash 2) [.pol [.id 2, .id 3, .add]] 4]) none],
      .noClaim⟩ = false := by
  decide

/-! ### An output section -/

/-- `G` preserving `x1`: the input. -/
def GI : Instance := ⟨G, none, some [1]⟩

/-- The output formula: `x0 >= 1` and `x1 >= 1`, preserving `x1`. -/
def GO : Instance := ⟨[D, ⟨[(1, (1, true))], 1⟩], none, some [1]⟩

/-- `red x0 >= 1 : x0 -> 1` moves only the unpreserved `x0`; `core id 2` puts it in the core set,
which is then the output formula. -/
def outProof : RedProof := ⟨[.red D setX0 none none, .core [2]], .noClaim⟩

/-- The `EQUIENUMERABLE` output of `outProof`, with an infinite bound. -/
def outGO : Output := ⟨.equienumerable, GO, none⟩

theorem checkRedOutput_outProof :
    checkRedOutput G none outProof (some [1]) ⟨.equienumerable, some GO⟩ = some outGO := by
  decide

-- Its guarantee: below any bound, the solutions of `G` and of `GO` project alike to `x1`.
example : semOutput GI none GO .equienumerable :=
  semOutput_of_checkRedOutput checkRedOutput_outProof

-- So `G` and `GO` have the same projected solutions.
example : projections G [1] = projections GO.constraints [1] :=
  projections_eq_of_checkRedOutput checkRedOutput_outProof rfl rfl (by simp [outProof])

-- `x0` is not preserved in the input, so `EQUIENUMERABLE` with `x0` preserved is rejected.
example : checkRedOutput G none outProof (some [1])
    ⟨.equienumerable, some { GO with preserved := some [0, 1] }⟩ = none := by
  decide


/-! ### The compiled checker agrees -/

open CslibFrontierTests.Logics.Propositional.VeriPBFast in
section


#guard agree F none none proof
#guard agree S (some fSym) none domProof
#guard agree S (some fSym) none ⟨domProof.steps.drop 2, domProof.conclusion⟩
#guard agree G none (some [1]) outProof

end

end CslibFrontierTests.Logics.Propositional.VeriPBRed
end

/-! ## Logics/Propositional/VeriPBTextDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBText

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-- The `decision_output` proof is accepted with an `EQUISATISFIABLE` output and no bound. -/
theorem amo3_accepted : ∃ o : Output, checkOPBOutput amo3 amo3Proof amo3Out =
    some (.noClaim, some o) ∧ o.guarantee = .equisatisfiable ∧ o.bound = none := by
  have h : (checkOPBOutput amo3 amo3Proof amo3Out).map
      (fun r => (r.1, r.2.map fun o => (o.guarantee, o.bound))) =
      some (.noClaim, some (.equisatisfiable, none)) := by
    decide +kernel
  rcases hc : checkOPBOutput amo3 amo3Proof amo3Out with _ | ⟨c, _ | o⟩ <;>
    simp only [hc, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq, and_false] at h
  obtain ⟨rfl, hg, hb⟩ := h
  exact ⟨o, rfl, hg, hb⟩

-- So `amo3` is satisfiable exactly when the output formula, read from `amo3Out` with well-formed
-- names extending those of `amo3`, is.
example : ∃ I O, parseOPB amo3 = some I ∧ (I.Satisfiable ↔ O.Satisfiable) ∧
    ∃ N : Names, N.WF ∧ N.Extends (opbNames amo3) ∧ parseOPBWith N amo3Out = some O := by
  obtain ⟨o, h, hg, -⟩ := amo3_accepted
  obtain ⟨I, hI, hsem, -, hN⟩ := semOutput_of_checkOPBOutput h
  rw [hg] at hsem
  exact ⟨I, o.formula, hI, hsem, hN amo3Out rfl⟩

/-- The optimization proof, with its output formula as a file, is accepted with
`BOUNDS 2 : 14 2`. -/
theorem amo3Opt_accepted : (checkOPBOutput amo3Opt amo3OptProof amo3OptOut).map (·.1) =
    some (.bounds (some 2) 14 (some 2) none) := by
  decide +kernel

-- So the optimum of `amo3Opt` is `2`.
example : ∃ I f, parseOPB amo3Opt = some I ∧ I.objective = some f ∧
    (∀ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) → 2 ≤ f.eval σ) ∧
    ∃ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) ∧ f.eval σ ≤ 2 := by
  obtain ⟨I, f, hI, hf, hlb, hub⟩ := bounds_of_checkOPB amo3Opt_accepted
  refine ⟨I, f, hI, hf, fun σ hσ => ?_, hub 2 rfl⟩
  obtain ⟨l, hl, hle⟩ := hlb σ hσ
  cases hl
  exact hle

/-- The PHP(3, 2) proof with symmetry breaking by `dom` under the order `lex4` is accepted with
`UNSAT : 16`. -/
theorem domPhp32_accepted : (checkOPBOutput php32 domPhp32).map (·.1) = some (.unsat 16) := by
  decide +kernel

-- So PHP(3, 2) has no solution.
example : ∃ I, parseOPB php32 = some I ∧ ∀ σ : ℕ → Bool, ¬ ∀ c ∈ I.constraints, c.Holds σ :=
  not_satisfiable_of_checkOPB domPhp32_accepted

/-- The optimality proof by `dom` under the order `notAux`, whose negated order is refuted in
`scope geq`, is accepted with `BOUNDS 1 : 9 1`. -/
theorem domAuxObj_accepted : (checkOPBOutput sym2Aux domAuxObjProof).map (·.1) =
    some (.bounds (some 1) 9 (some 1) none) := by
  decide +kernel

-- So the optimum of `x1 + x2` subject to `x1 + x2 >= 1` is `1`.
example : ∃ I f, parseOPB sym2Aux = some I ∧ I.objective = some f ∧
    (∀ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) → 1 ≤ f.eval σ) ∧
    ∃ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) ∧ f.eval σ ≤ 1 := by
  obtain ⟨I, f, hI, hf, hlb, hub⟩ := bounds_of_checkOPB domAuxObj_accepted
  refine ⟨I, f, hI, hf, fun σ hσ => ?_, hub 1 rfl⟩
  obtain ⟨l, hl, hle⟩ := hlb σ hσ
  cases hl
  exact hle

/-- The enumeration that logs a solution and then removes `x5` from the preserved set by
`preserved_rm` is accepted with `ENUMERATION_PARTIAL 1`. -/
theorem enumAfterRm_accepted :
    (checkOPBOutput pres4Rm enumAfterRm).map (·.1) = some (.enumPartial 1) := by
  decide +kernel

-- So the input formula has a solution, counted against its own preserved set `x1 x3 x5`.
example : ∃ I P, parseOPB pres4Rm = some I ∧ I.preserved = some P ∧
    (1 : ℕ∞) ≤ (projections I.constraints P).encard :=
  le_encard_of_checkOPB_enumPartial enumAfterRm_accepted

/-- The proof that removes `x5` from the preserved set, redefines it as `~x1` and adds it back is
accepted with an `EQUIENUMERABLE` output and no bound. -/
theorem flipX5_accepted : ∃ o : Output,
    checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ flipX5)) pres4Flip = some (.noClaim, some o) ∧
      o.guarantee = .equienumerable ∧ o.bound = none := by
  have h : (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ flipX5)) pres4Flip).map
      (fun r => (r.1, r.2.map fun o => (o.guarantee, o.bound))) =
      some (.noClaim, some (.equienumerable, none)) := by
    decide +kernel
  rcases hc : checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ flipX5)) pres4Flip with
    _ | ⟨c, _ | o⟩ <;>
    simp only [hc, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq, and_false] at h
  obtain ⟨rfl, hg, hb⟩ := h
  exact ⟨o, rfl, hg, hb⟩

-- So, although the preserved set was changed, the projections of the solutions of `pres4Rm` to
-- its preserved set are in bijection with those of the output formula, read from `pres4Flip` with
-- well-formed names extending those of `pres4Rm`, to its own.
example : ∃ I O P Q, parseOPB pres4Rm = some I ∧ I.preserved = some P ∧
    O.preserved = some Q ∧
    (∃ f, Set.BijOn f (projections I.constraints P) (projections O.constraints Q)) ∧
    ∃ N : Names, N.WF ∧ N.Extends (opbNames pres4Rm) ∧ parseOPBWith N pres4Flip = some O := by
  obtain ⟨o, h, hg, hb⟩ := flipX5_accepted
  obtain ⟨I, hI, hsem, -, hN⟩ := semOutput_of_checkOPBOutput h
  rw [hg, hb] at hsem
  obtain ⟨P, Q, hP, hQ, -⟩ := id hsem
  exact ⟨I, o.formula, P, Q, hI, hP, hQ, exists_bijOn_projections_of_semOutput hP hQ hsem,
    hN pres4Flip rfl⟩

/-- After removing `x5` and deleting its definition, an output that still preserves `x5`, which
would double the count of projections, is rejected. -/
theorem freeX5_rejected : checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ freeX5))
    pres4FreeX5 = none := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBText
end

/-! ## Logics/Propositional/VeriPBText.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBText

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-! ### Parsing -/

-- An equality is two constraints, `≥` then `≤`; negative coefficients move to the negated literal;
-- comments are skipped.
#guard (parseOPB "* comment\n+1 x1 -2 x2 = 1 ;\n3 ~x3 <= 2 ;\n").map (·.constraints) ==
  some [⟨[(1, (0, true)), (2, (1, false))], 3⟩, ⟨[(1, (0, false)), (2, (1, true))], 0⟩,
    ⟨[(3, (2, true))], 1⟩]

-- The objective line comes first; `-2 ~x2` is `2 x2 - 2`. Without it there is no objective.
#guard (parseOPB "* comment\nmin: +1 x1 -2 ~x2 ;\n+1 x1 >= 1 ;\n").map (·.objective) ==
  some (some ⟨[(0, 1), (1, 2)], -2⟩)
#guard (parseOPB "+1 x1 >= 1 ;\n").map (·.objective) == some none
-- An objective line after a constraint, or two of them, is rejected.
#guard (parseOPB "+1 x1 >= 1 ;\nmin: +1 x1 ;\n").isNone
#guard (parseOPB "min: +1 x1 ;\nmin: +1 x1 ;\n").isNone
-- A constraint needs a relation.
#guard (parseOPB "+1 x1 1 ;\n").isNone

-- DIMACS clauses may span lines; the variable `v + 1` is `v`.
#guard parseDIMACS "c comment\np cnf 2 2\n1 -2 0\n2\n0\n" ==
  some [[(0, true), (1, false)], [(1, true)]]

/-! ### PHP(3, 2), cutting planes -/

/-- The elaborated proof: division by `2` of the sums of the hole clauses, then the sum of
everything. -/
def php32Proof : String := "pseudo-Boolean proof version 3.0
f 9;
pol 4 5 + 6 + 2 d;
pol 7 8 + 9 + 2 d;
pol 1 2 + 3 + 10 + 11 +;
output NONE ;
conclusion UNSAT : 12;
end pseudo-Boolean proof;
"

#guard checkOPB php32 php32Proof == some (.unsat 12)

-- The conclusion must name the contradiction.
#guard (checkOPB php32 (php32Proof.replace "UNSAT : 12" "UNSAT : 11")).isNone

-- `f` must give the number of constraints.
#guard (checkOPB php32 (php32Proof.replace "f 9;" "f 8;")).isNone

-- The rounding variant of division, `c`, is not supported.
#guard (checkOPB php32 (php32Proof.replace "+ 2 d;" "+ 2 c;")).isNone

/-! ### PHP(4, 3), unit propagation -/

/-- PHP(4, 3) in DIMACS. -/
def php43 : String := "p cnf 12 22
1 2 3 0
4 5 6 0
7 8 9 0
10 11 12 0
-1 -4 0
-1 -7 0
-1 -10 0
-4 -7 0
-4 -10 0
-7 -10 0
-2 -5 0
-2 -8 0
-2 -11 0
-5 -8 0
-5 -11 0
-8 -11 0
-3 -6 0
-3 -9 0
-3 -12 0
-6 -9 0
-6 -12 0
-9 -12 0
"

/-- The proof logged by DPLL, before elaboration: hintless `rup` and `del id`. -/
def php43Logged : String := "pseudo-Boolean proof version 3.0
f 22 ;
rup 1 ~x1 1 ~x2 >= 1 ;
rup 1 ~x1 1 x2 1 ~x3 >= 1 ;
rup 1 ~x1 1 x2 1 x3 1 ~x5 >= 1 ;
rup 1 ~x1 1 x2 1 x3 1 x5 >= 1 ;
rup 1 ~x1 1 x2 1 x3 >= 1 ;
del id 25 ;
del id 26 ;
rup 1 ~x1 1 x2 >= 1 ;
del id 24 ;
del id 27 ;
rup 1 ~x1 >= 1 ;
del id 23 ;
del id 28 ;
rup 1 x1 1 ~x2 1 ~x3 >= 1 ;
rup 1 x1 1 ~x2 1 x3 1 ~x4 >= 1 ;
rup 1 x1 1 ~x2 1 x3 1 x4 >= 1 ;
rup 1 x1 1 ~x2 1 x3 >= 1 ;
del id 31 ;
del id 32 ;
rup 1 x1 1 ~x2 >= 1 ;
del id 30 ;
del id 33 ;
rup 1 x1 1 x2 1 ~x4 >= 1 ;
rup 1 x1 1 x2 1 x4 >= 1 ;
rup 1 x1 1 x2 >= 1 ;
del id 35 ;
del id 36 ;
rup 1 x1 >= 1 ;
del id 34 ;
del id 37 ;
rup  >= 1 ;
del id 29 ;
del id 38 ;
output NONE ;
conclusion UNSAT : 39 ;
end pseudo-Boolean proof ;
"

/-- The kernel proof elaborated by VeriPB from `php43Logged`. -/
def php43Kernel : String := "pseudo-Boolean proof version 3.0
f 22;
rup 1 ~x1 1 ~x2 >= 1 : ~ 5 6 11 12 2 3 20;
rup 1 ~x1 1 x2 1 ~x3 >= 1 : ~ 6 5 17 18 2 3 14;
rup 1 ~x1 1 x2 1 x3 1 ~x5 >= 1 : ~ 6 7 15 14 4 3 22;
rup 1 ~x1 1 x2 1 x3 1 x5 >= 1 : ~ 7 6 5 2 21 20 4 3 16;
rup 1 ~x1 1 x2 1 x3 >= 1 : ~ 26 25;
deld 25;
deld 26;
rup 1 ~x1 1 x2 >= 1 : ~ 27 24;
deld 24;
deld 27;
rup 1 ~x1 >= 1 : ~ 28 23;
deld 23;
deld 28;
rup 1 x1 1 ~x2 1 ~x3 >= 1 : ~ 13 11 19 17 4 2 9;
rup 1 x1 1 ~x2 1 x3 1 ~x4 >= 1 : ~ 12 13 8 9 3 4 22;
rup 1 x1 1 ~x2 1 x3 1 x4 >= 1 : ~ 13 12 11 2 20 21 3 4 10;
rup 1 x1 1 ~x2 1 x3 >= 1 : 29 ~ 32 31;
deld 31;
deld 32;
rup 1 x1 1 ~x2 >= 1 : 29 ~ 33 30;
deld 30;
deld 33;
rup 1 x1 1 x2 1 ~x4 >= 1 : 29 34 1 18 19 ~ 9 8 4 3 16;
rup 1 x1 1 x2 1 x4 >= 1 : 29 34 1 17 18 19 35 2 14 15 3 4 10;
rup 1 x1 1 x2 >= 1 : 29 34 1 17 18 19 35 2 14 15 3 4 10;
deld 35;
deld 36;
rup 1 x1 >= 1 : 29 34 37;
deld 34;
deld 37;
rup >= 1 : 29 38;
deld 29;
deld 38;
output NONE ;
conclusion UNSAT : 39;
end pseudo-Boolean proof;
"

#guard checkDIMACS php43 php43Kernel == some (.unsat 39)

#guard checkDIMACS php43 php43Logged == some (.unsat 39)

-- Dropping the last hint of the final `rup` leaves no conflict.
def php43DropHint : String := php43Kernel.replace "rup >= 1 : 29 38;" "rup >= 1 : 29;"

#guard php43DropHint != php43Kernel
#guard (checkDIMACS php43 php43DropHint).isNone

-- A constraint cannot be deleted twice.
def php43DeleteTwice : String := php43Kernel.replace "deld 38;" "deld 38 38;"

#guard php43DeleteTwice != php43Kernel
#guard (checkDIMACS php43 php43DeleteTwice).isNone

-- The DIMACS header must give the numbers of variables and clauses, and the clauses must match.
#guard (checkDIMACS ("p cnf\n" ++ (php43.drop 12).toString) php43Kernel).isNone
#guard parseDIMACS "p cnf\n0\n" == none
#guard parseDIMACS "p cnf 2 1\n1 -2 0\n2 0\n" == none
#guard parseDIMACS "p cnf 1 1\n1 -2 0\n" == none
#guard (php43.take 12).toString == "p cnf 12 22\n"

/-! ### Redundance-based strengthening -/

/-- The instance `redundance_explicit_subproof.opb` of the VeriPB test suite. -/
def rotation : String := "* #variable= 4 #constraint= 7
2 ~x1 1 ~x3 >= 1 ;
1 ~x3 1 ~x5 >= 1 ;
1 ~x1 1 ~x5 >= 1 ;
1 ~x2 1 ~x4 1 ~x6 >= 2 ;
+1 x1 +1 x2 >= 1 ;
+1 x3 +1 x4 >= 1 ;
+1 x5 +1 x6 >= 1 ;
"

/-- Its proof, elaborated by VeriPB: a `red` step with the rotation witness
`x1 → x3 → x5 → x1`, `x2 → x4 → x6 → x2`, proving goal `#1` and the goal of constraint `1`;
the goals of the other constraints are rotations of database constraints, or implied. -/
def rotationProof : String := "pseudo-Boolean proof version 3.0
f 7;
pol 1 s;
pol 8 2 + 3 +;
pol 9 2 d;
red 1 x1 >= 1 : x1 -> x3 x3 -> x5 x5 -> x1 x2 -> x4 x4 -> x6 x6 -> x2 : subproof
  proofgoal #1
    pol 12 11 + 5 + 6 +;
    pol 13 4 +;
    pol 14 x6 +;
  qed : 15;
  proofgoal 1
    pol 16 2 +;
  qed : 17;
qed;
rup >= 1 : 18 3 7 4 6 1;
output NONE ;
conclusion UNSAT : 19;
end pseudo-Boolean proof;
"

#guard checkOPB rotation rotationProof == some (.unsat 19)

/-- `rotationProof` without the `proofgoal 1` block, renumbered: `C` is now `16`. -/
def rotationNoGoal1 : String :=
  ((rotationProof.replace "  proofgoal 1\n    pol 16 2 +;\n  qed : 17;\n" "").replace
    "rup >= 1 : 18 3" "rup >= 1 : 16 3").replace "UNSAT : 19" "UNSAT : 17"

-- The goal of constraint `1`, `2 ~x3 + ~x5 >= 1`, is then not covered: it is not in the
-- database and not implied by `1` or by `~x1 >= 1`.
#guard rotationNoGoal1 != rotationProof
#guard (checkOPB rotation rotationNoGoal1).isNone

-- Deletion is accepted only at top level: not inside a `proofgoal` block.
def rotationNestedDel : String :=
  rotationProof.replace "    pol 16 2 +;\n" "    deld 9;\n    pol 16 2 +;\n"

#guard rotationNestedDel != rotationProof
#guard (parseProof 7 6 rotationNestedDel).isNone
#guard (parseProof 7 6 (rotationProof.replace "output NONE" "deld 9;\noutput NONE")).isSome

/-! ### Optimization -/

/-- Minimize `x1 + x2 + x3` subject to `x1 + x2 >= 1` and `x2 + x3 >= 1`; the optimum is `1`. -/
def cover : String := "* #variable= 3 #constraint= 2
min: 1 x1 1 x2 1 x3 ;
1 x1 1 x2 >= 1 ;
1 x2 1 x3 >= 1 ;
"

/-- The kernel proof elaborated by VeriPB of an optimality proof: `red` adds `~x1 >= 1`, with
`x1 -> 0 x2 -> 1` not raising the objective (goal `#2` is autoproven from `~C`); the solution
`x2` of value `1` is logged with `soli`, adding `x1 + x2 + x3 <= 0` as constraint `5`; RUP from
`5` and `1` refutes it, so `1` is a lower bound. CakePB (CakeML `14856fcf`) also accepts it. -/
def coverProof : String := "pseudo-Boolean proof version 3.0
f 2;
red 1 ~x1 >= 1 : x1 -> 0 x2 -> 1 : subproof
qed;
soli ~x1 x2 ~x3;
rup >= 1 : 5 1;
output NONE ;
conclusion BOUNDS 1 : 6 1;
end pseudo-Boolean proof;
"

#guard checkOPB cover coverProof == some (.bounds (some 1) 6 (some 1) none)

-- Goal `#2` may be proved explicitly: its negation `x1 + x2 <= 0` is `4`, and with `~C`, `3`,
-- it sums to a contradiction. VeriPB and CakePB accept this proof too.
def coverGoal2 : String :=
  ((coverProof.replace "qed;\nsoli"
    "  proofgoal #2\n    pol 4 3 +;\n  qed : 5;\nqed;\nsoli").replace "5 1;" "7 1;").replace
    "BOUNDS 1 : 6 1" "BOUNDS 1 : 8 1"

#guard coverGoal2 != coverProof
#guard checkOPB cover coverGoal2 == some (.bounds (some 1) 8 (some 1) none)

-- `INF` bounds claim nothing above, and a weaker lower bound may name any constraint implying
-- it; both are accepted by VeriPB and CakePB.
#guard checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "BOUNDS 1 : 6 INF") ==
  some (.bounds (some 1) 6 none none)
#guard checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "BOUNDS 0 : 1 1") ==
  some (.bounds (some 0) 1 (some 1) none)

-- Rejected, as by VeriPB and CakePB: a lower bound above the logged value,
#guard (checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "BOUNDS 2 : 6 1")).isNone
-- an upper bound below it,
#guard (checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "BOUNDS 1 : 6 0")).isNone
-- a logged solution that violates constraint `1`,
#guard (checkOPB cover (coverProof.replace "soli ~x1 x2 ~x3" "soli ~x1 ~x2 ~x3")).isNone
-- and `UNSAT` for a feasible instance.
#guard (checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "UNSAT : 6")).isNone

-- Rejected, as by VeriPB (CakePB accepts both): an upper bound other than the logged value,
#guard (checkOPB cover (coverProof.replace "BOUNDS 1 : 6 1" "BOUNDS 1 : 6 2")).isNone
-- and a `soli` solution that leaves a variable of the objective unassigned.
#guard (checkOPB cover (coverProof.replace "soli ~x1 x2 ~x3" "soli ~x1 x2")).isNone

/-- A `red` step whose witness `x1 -> 1` raises the objective, followed by the logged solution
`x1 x3` of value `2` and a refutation of its improving constraint: the claim that the optimum is
`2` is false, and VeriPB and CakePB reject the `red` step because goal `#2` is not proved. -/
def coverBadRed : String := "pseudo-Boolean proof version 3.0
f 2;
red 1 x1 >= 1 : x1 -> 1 : subproof
qed;
soli x1 ~x2 x3;
rup >= 1 : 5 4 2;
output NONE ;
conclusion BOUNDS 2 : 6 2;
end pseudo-Boolean proof;
"

#guard (checkOPB cover coverBadRed).isNone

-- Without the objective, the same `red` step is accepted, and a logged solution proves `SAT`
-- (as for VeriPB and CakePB).
def coverDecision : String := "* #variable= 3 #constraint= 2
1 x1 1 x2 >= 1 ;
1 x2 1 x3 >= 1 ;
"

def coverDecisionSat : String :=
  ((coverBadRed.replace "soli" "sol").replace "rup >= 1 : 5 4 2;\n" "").replace
    "BOUNDS 2 : 6 2" "SAT"

#guard checkOPB coverDecision coverDecisionSat == some (.sat none)
-- `soli` needs an objective, and `BOUNDS` too.
#guard (checkOPB coverDecision coverBadRed).isNone
#guard (checkOPB coverDecision (coverDecisionSat.replace "SAT" "BOUNDS 0 : 1 INF")).isNone

/-! ### Unchecked deletion and the witness -/

/-- Minimize `x1` subject to `x1 >= 1` and `x1 >= 0`; the optimum is `1`. -/
def delOpt : String := "* #variable= 1 #constraint= 2
min: 1 x1 ;
1 x1 >= 1 ;
1 x1 >= 0 ;
"

/-- `x1` is logged while both constraints are present, then constraint `1` is deleted without a
proof (`delc` without a subproof is unchecked deletion in VeriPB's kernel format), and `~x1`,
of value `0`, is logged against the weakened database. `~x1` gives the best logged value, so
the lower bound `0` is accepted. It does not solve the input, so `x1` stays the witness, of
value `1`, for the upper bound. VeriPB 3.0.2 and CakePB both accept this proof. -/
def delOptProof : String := "pseudo-Boolean proof version 3.0
f 2;
soli x1;
delc 1;
soli ~x1;
output NONE;
conclusion BOUNDS 0 : 2 1;
end pseudo-Boolean proof;
"

#guard checkOPB delOpt delOptProof == some (.bounds (some 0) 2 (some 1) none)
-- The invalid `~x1` does not certify the upper bound `0` (VeriPB and CakePB reject it too).
#guard (checkOPB delOpt (delOptProof.replace "BOUNDS 0 : 2 1" "BOUNDS 0 : 2 0")).isNone

/-- The decision version of `delOpt`. -/
def delDec : String := "* #variable= 1 #constraint= 2
1 x1 >= 1 ;
1 x1 >= 0 ;
"

/-- After an unchecked deletion, `~x1` (not a solution of the input) is logged, then `x1` (one
that is), with the same value. The later valid solution becomes the witness, so `SAT` is
accepted. VeriPB accepts this proof. CakePB rejects it: it ignores solutions logged after an
unchecked deletion, where this checker tests them against the input instead. -/
def delDecProof : String := "pseudo-Boolean proof version 3.0
f 2;
delc 1;
sol ~x1;
sol x1;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

#guard checkOPB delDec delDecProof == some (.sat none)
-- With only the invalid solution logged, `SAT` is rejected (CakePB rejects it too).
#guard (checkOPB delDec (delDecProof.replace "sol x1;\n" "")).isNone

/-! ### Core and derived constraints

The fixtures below were also run through VeriPB 3.0.2 and CakePB; their verdicts are noted. CakePB
parses `red` and checked `delc` only with a subproof, so the subproof forms are the ones compared
with it. -/

/-- Minimize `x2` subject to `x1 >= 1`; the optimum is `0`. -/
def ck : String := "* #variable= 2 #constraint= 1
min: 1 x2 ;
1 x1 >= 1 ;
"

/-- The checked deletion of constraint `1` with the witness `x1 ↦ 1`, whose goals are trivial.
Then `~x1 ~x2`, of value `0`, is logged. It does not solve the input, but no unchecked deletion
has happened, so it certifies the upper bound: the witness maps it to the input solution
`x1 ~x2`. The subproof gives `¬C` the number `2`, so the improving constraint is `3`. VeriPB and
CakePB accept this proof. -/
def ckProof : String := "pseudo-Boolean proof version 3.0
f 1;
delc 1 : x1 -> 1 : subproof
qed delc;
soli ~x1 ~x2;
output NONE;
conclusion BOUNDS 0 : 3 0;
end pseudo-Boolean proof;
"

#guard checkOPB ck ckProof == some (.bounds (some 0) 3 (some 0) none)
-- Without a subproof, `¬C` takes no number and the improving constraint is `2` (VeriPB accepts).
#guard checkOPB ck ((ckProof.replace " : subproof\nqed delc;" " ;").replace ": 3 0" ": 2 0") ==
  some (.bounds (some 0) 2 (some 0) none)
-- After an unchecked deletion the same solution certifies nothing (VeriPB and CakePB reject).
#guard (checkOPB ck (ckProof.replace "delc 1 : x1 -> 1 : subproof\nqed delc;" "delc 1;")).isNone
-- The witness `x1 ↦ 0` falsifies goal `#1` (VeriPB and CakePB reject).
#guard (checkOPB ck (ckProof.replace "x1 -> 1" "x1 -> 0")).isNone
-- `deld` of a core constraint is an error (VeriPB and CakePB reject).
#guard (checkOPB ck (ckProof.replace "delc 1 : x1 -> 1 : subproof\nqed delc;" "deld 1;")).isNone

/-- `x1 >= 1`. -/
def one : String := "* #variable= 2 #constraint= 1
1 x1 >= 1 ;
"

/-- Constraint `2`, `x1 + x2 >= 1`, is derived and moved to the core; it is then deleted by a
checked deletion whose subproof refutes its negation `3` with constraint `1`. VeriPB and CakePB
accept this proof. -/
def coreProof : String := "pseudo-Boolean proof version 3.0
f 1;
pol 1 x2 + ;
core id 2;
delc 2 : : subproof
rup >= 1 : 3 1;
qed delc : 4;
sol x1;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

#guard checkOPB one coreProof == some (.sat none)

/-- Two checked deletions in turn: constraint `2` as in `coreProof`, then `x1 + x2 >= 1` again as
constraint `5`, whose negation in the subproof is `6`. The numbers of the first subproof are not
reused. VeriPB and CakePB accept this proof. -/
def twoCheckedProof : String := coreProof.replace "qed delc : 4;\n"
  "qed delc : 4;\npol 1 x2 + ;\ncore id 5;\ndelc 5 : : subproof\nrup >= 1 : 6 1;\nqed delc : 7;\n"

#guard (twoCheckedProof.splitOn "delc").length == 5
#guard checkOPB one twoCheckedProof == some (.sat none)
-- The number `2` is gone after its deletion, so deleting it again is rejected (VeriPB and CakePB
-- reject).
#guard (checkOPB one (twoCheckedProof.replace "delc 5 : :" "delc 2 : :")).isNone
-- Promoting a core constraint again is a no-op (VeriPB and CakePB accept).
#guard checkOPB one (coreProof.replace "core id 2;" "core id 2 2;\ncore id 1 2;") ==
  some (.sat none)
-- `core id` needs at least one ID (§5.1; VeriPB 3.0.2 and CakePB accept the empty list).
#guard (checkOPB one (coreProof.replace "core id 2;" "core id 2;\ncore id ;")).isNone
-- `~x1` is not a solution of the database (VeriPB and CakePB reject).
#guard (checkOPB one (coreProof.replace "sol x1;" "sol ~x1;")).isNone
-- Without `core id`, constraint `2` is derived and `delc` cannot delete it (VeriPB rejects; CakePB
-- deletes it unchecked, then rejects `SAT`).
#guard (checkOPB one ((coreProof.replace "core id 2;\n" "").replace
  "delc 2 : : subproof\nrup >= 1 : 3 1;\nqed delc : 4;" "delc 2;")).isNone
/-- `deld` deletes it instead (VeriPB and CakePB accept). -/
def deldProof : String := (coreProof.replace "core id 2;\n" "").replace
  "delc 2 : : subproof\nrup >= 1 : 3 1;\nqed delc : 4;" "deld 2;"

#guard (deldProof.splitOn "deld 2;").length == 2 && (deldProof.splitOn "core").length == 1
#guard checkOPB one deldProof == some (.sat none)

/-- Unchecked deletion of the core constraint `2`: `sol x1` solves the input, so `SAT` stands
(VeriPB accepts; CakePB ignores solutions logged after unchecked deletion and rejects). -/
def uncheckedProof : String := coreProof.replace
  "delc 2 : : subproof\nrup >= 1 : 3 1;\nqed delc : 4;" "delc 2;"

#guard uncheckedProof != coreProof
#guard checkOPB one uncheckedProof == some (.sat none)

/-- `red` without a subproof: `¬C` takes no number, so `C`, `x2 >= 1`, is constraint `2`, which
the next step uses. VeriPB accepts this proof. -/
def redNumProof : String := "pseudo-Boolean proof version 3.0
f 1;
red 1 x2 >= 1 : x2 -> 1 ;
pol 2 1 + ;
sol x1 x2;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

#guard checkOPB one redNumProof == some (.sat none)
/-- With a subproof, `¬C` is `2` and `C` is `3` (VeriPB and CakePB accept). -/
def redNumSubProof : String :=
  (redNumProof.replace "x2 -> 1 ;" "x2 -> 1 : subproof\nqed;").replace "pol 2 1" "pol 3 1"

#guard (redNumSubProof.splitOn "subproof").length == 2
#guard (redNumSubProof.splitOn "pol 3").length == 2
#guard checkOPB one redNumSubProof == some (.sat none)
-- The old numbering fails without a subproof: constraint `3` does not exist.
#guard (checkOPB one (redNumProof.replace "pol 2 1" "pol 3 1")).isNone

/-- Strengthening-to-core mode: `red` adds a core constraint. VeriPB and CakePB accept this
proof. -/
def tcbProof : String := "pseudo-Boolean proof version 3.0
f 1;
strengthening_to_core on;
red 1 x2 >= 1 : x2 -> 1 : subproof
qed;
sol x1 x2;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

#guard checkOPB one tcbProof == some (.sat none)
#guard (tcbProof.replace "core on" "core off") != tcbProof
#guard checkOPB one (tcbProof.replace "core on" "core off") == some (.sat none)
-- In the mode, a checked deletion takes no witness (VeriPB and CakePB reject).
#guard (checkOPB one (tcbProof.replace "red 1 x2 >= 1 : x2 -> 1 : subproof\nqed;\nsol x1 x2;"
  "delc 1 : x1 -> 1 : subproof\nqed delc;\nsol ~x1;")).isNone
/-- In the mode, a checked deletion is a proof by contradiction: its subproof must close with a
contradiction `qed : n` (§5.7.4; CakePB's `check_tcb_idopt`). VeriPB and CakePB accept this proof;
without `: 4`, CakePB rejects it and VeriPB accepts it. -/
def tcbCheckedProof : String := tcbProof.replace
  "red 1 x2 >= 1 : x2 -> 1 : subproof\nqed;\nsol x1 x2;"
  "pol 1 x2 + ;\ncore id 2;\ndelc 2 : : subproof\nrup >= 1 : 3 1;\nqed delc : 4;\nsol x1;"

#guard checkOPB one tcbCheckedProof == some (.sat none)
#guard (checkOPB one (tcbCheckedProof.replace "qed delc : 4;" "qed delc;")).isNone
-- In the mode, an unchecked core deletion needs an empty derived set (VeriPB and CakePB reject).
#guard (checkOPB one (tcbProof.replace "red 1 x2 >= 1 : x2 -> 1 : subproof\nqed;\nsol x1 x2;"
  "pol 1 x2 + ;\ndelc 1;\nsol x1;")).isNone

/-- With the derived set emptied first it is allowed (§5.7.4), and `sol x1` solves the input.
CakePB allows the deletion and then rejects `SAT`, as it ignores the later solution. VeriPB
rejects the deletion: it checks a core deletion in this mode by RUP. -/
def tcbDeleteProof : String := tcbProof.replace
  "red 1 x2 >= 1 : x2 -> 1 : subproof\nqed;\nsol x1 x2;" "pol 1 x2 + ;\ndeld 2;\ndelc 1;\nsol x1;"

#guard (tcbDeleteProof.splitOn "delc 1;").length == 2
#guard checkOPB one tcbDeleteProof == some (.sat none)

/-! ### Bounds without a solution

`obji v` adds the improving constraint `f ≤ v - 1` without logging a solution (§5.8.2). It
lowers the value that the lower bounds are checked against to `v`, but certifies no upper bound,
and rules out `UNSAT`. VeriPB 3.0.2 and CakePB give the same verdicts as this checker on every
fixture below. -/

/-- On `cover`, `obji 1` asserts `f ≤ 0`, constraint `3`, which contradicts constraint `1` by
RUP. So every solution has value at least `1`, with no solution logged. -/
def objiProof : String := "pseudo-Boolean proof version 3.0
f 2;
obji 1;
rup >= 1 : 3 1;
output NONE;
conclusion BOUNDS 1 : 4 INF;
end pseudo-Boolean proof;
"

#guard checkOPB cover objiProof == some (.bounds (some 1) 4 none none)
-- `obji` certifies no upper bound.
#guard (checkOPB cover (objiProof.replace "4 INF" "4 1")).isNone
-- The lower bound may not exceed the asserted value.
#guard (checkOPB cover (objiProof.replace "BOUNDS 1" "BOUNDS 2")).isNone
-- After `obji`, a contradiction proves no unsatisfiability: the formula has solutions of value
-- at least `1`.
#guard (checkOPB cover
  (objiProof.replace "conclusion BOUNDS 1 : 4 INF;" "conclusion UNSAT : 4;")).isNone
-- With a logged solution of value `1` first, its improving constraint and that of `obji` are
-- constraints `3` and `4`, and the optimum `1` is certified.
#guard checkOPB cover ((objiProof.replace "obji 1;" "soli ~x1 x2 ~x3;\nobji 1;").replace
  "rup >= 1 : 3 1;\noutput NONE;\nconclusion BOUNDS 1 : 4 INF;"
  "rup >= 1 : 4 1;\noutput NONE;\nconclusion BOUNDS 1 : 5 1;") ==
  some (.bounds (some 1) 5 (some 1) none)
/-- `obji` needs an objective: on the decision problem `coverDecision`, this proof is rejected,
while it is accepted without `obji 1` (VeriPB and CakePB agree). -/
def objiDecision : String := "pseudo-Boolean proof version 3.0
f 2;
obji 1;
sol x2;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

#guard checkOPB coverDecision (objiDecision.replace "obji 1;\n" "") == some (.sat none)
#guard (checkOPB coverDecision objiDecision).isNone

/-! ### Stated assignments and `NONE`

A conclusion may state its solution (§4.3): `SAT : ρ` is accepted when `ρ` solves the input,
whatever was logged, and `BOUNDS lb : q ub : ρ` when `ρ` solves the input, assigns every
objective variable and has value `ub`. `NONE` claims nothing. VeriPB 3.0.2 and CakePB give the
same verdicts as this checker, except where noted. -/

/-- `objiProof` with its conclusion replaced. -/
def objiConcl (c : String) : String := objiProof.replace "BOUNDS 1 : 4 INF" c

-- The optimal solution `~x1 x2 ~x3`, stated, certifies the upper bound with nothing logged.
#guard checkOPB cover (objiConcl "BOUNDS 1 : 4 1 : ~x1 x2 ~x3") ==
  some (.bounds (some 1) 4 (some 1) (some [(0, false), (1, true), (2, false)]))
-- `x1 x2 ~x3` solves the input but has value `2`.
#guard (checkOPB cover (objiConcl "BOUNDS 1 : 4 1 : x1 x2 ~x3")).isNone
-- `x1 ~x2 ~x3` violates `x2 + x3 >= 1`.
#guard (checkOPB cover (objiConcl "BOUNDS 1 : 4 1 : x1 ~x2 ~x3")).isNone
-- `x2` leaves `x1` and `x3` unassigned (VeriPB rejects; CakePB sets them false and accepts).
#guard (checkOPB cover (objiConcl "BOUNDS 1 : 4 1 : x2")).isNone
-- After `INF` the assignment is not checked: `~x1 ~x2 ~x3` violates the input, yet the
-- conclusion is accepted with no finite upper bound (VeriPB and CakePB accept).
#guard checkOPB cover (objiConcl "BOUNDS 1 : 4 INF : ~x1 ~x2 ~x3") ==
  some (.bounds (some 1) 4 none (some [(0, false), (1, false), (2, false)]))
-- `NONE` claims nothing.
#guard checkOPB cover "pseudo-Boolean proof version 3.0
f 2;
obji 1;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim

/-- `SAT : ρ` for `x1 >= 1` with no step at all. -/
def satAsgProof : String := "pseudo-Boolean proof version 3.0
f 1;
output NONE;
conclusion SAT : x1;
end pseudo-Boolean proof;
"

#guard checkOPB one satAsgProof == some (.sat (some [(0, true)]))
-- A logged solution does not rescue a wrong stated one.
#guard (checkOPB one ((satAsgProof.replace "output" "sol x1;\noutput").replace
  "SAT : x1" "SAT : ~x1")).isNone
-- `x2` does not satisfy `x1 >= 1`.
#guard (checkOPB one (satAsgProof.replace "SAT : x1" "SAT : x2")).isNone
#guard checkOPB one (satAsgProof.replace "SAT : x1" "NONE") == some .noClaim
-- A step that fails is rejected even under `NONE`.
#guard (checkOPB one ((satAsgProof.replace "SAT : x1" "NONE").replace "output"
  "rup >= 1 : 1;\noutput")).isNone

/-! ### Objective updates

`obju new g` or `obju diff g` replaces the objective `f` by `g` or `f + g` (§5.9). Its goals
`#1`, the new objective at least the old, and `#2`, the old at least the new, must follow from the
core set alone. VeriPB 3.0.2 gives the same verdicts as this checker, except where noted; CakePB
parses `obju` only with a subproof. -/

/-- Minimize `x1 + x2 + x3` subject to `x1 = x2` and `x1 + x3 >= 1`; the optimum is `1`. -/
def eqOpt : String := "* #variable= 3 #constraint= 3
min: 1 x1 1 x2 1 x3 ;
1 x1 1 ~x2 >= 1 ;
1 ~x1 1 x2 >= 1 ;
1 x1 1 x3 >= 1 ;
"

/-- As `x1 = x2` in the core, the objective becomes `2 x1 + x3`; both goals are constraints of
the core, so they need no subproof. Then `~x1 ~x2 x3` of value `1` is logged, and its improving
constraint `4` contradicts constraint `3`. -/
def objuProof : String := "pseudo-Boolean proof version 3.0
f 3;
obju new 2 x1 1 x3 ;
soli ~x1 ~x2 x3;
rup >= 1 : 4 3;
output NONE;
conclusion BOUNDS 1 : 5 1;
end pseudo-Boolean proof;
"

#guard checkOPB eqOpt objuProof == some (.bounds (some 1) 5 (some 1) none)
-- The same update as a difference.
#guard checkOPB eqOpt (objuProof.replace "obju new 2 x1 1 x3" "obju diff 1 x1 -1 x2") ==
  some (.bounds (some 1) 5 (some 1) none)
-- With explicit `proofgoal` blocks: each negated goal takes a number (`4`, then `6`), and the
-- improving constraint is `8` (VeriPB and CakePB accept).
#guard checkOPB eqOpt (objuProof.replace "obju new 2 x1 1 x3 ;\nsoli ~x1 ~x2 x3;\nrup >= 1 : 4 3;"
  "obju new 2 x1 1 x3 : subproof\nproofgoal #1\npol 4 1 + ;\nqed : 5;\nproofgoal #2\n\
  pol 6 2 + ;\nqed : 7;\nqed obju;\nsoli ~x1 ~x2 x3;\nrup >= 1 : 8 3;" |>.replace
  "BOUNDS 1 : 5 1" "BOUNDS 1 : 9 1") == some (.bounds (some 1) 9 (some 1) none)
-- A solution logged before the update keeps the value it had then (VeriPB accepts); here the
-- value `1` is the same under both objectives, which `objuLoggedProof` below separates.
#guard checkOPB eqOpt (objuProof.replace "obju new 2 x1 1 x3 ;\nsoli ~x1 ~x2 x3;"
  "soli ~x1 ~x2 x3;\nobju new 2 x1 1 x3 ;") == some (.bounds (some 1) 5 (some 1) none)

/-- The solution `x1 x2 ~x3` of value `2` is logged; its improving constraint `4`,
`x1 + x2 + x3 <= 1`, joins the core, where `x1 = x2` then forces `x1 = x2 = 0` and `x3 = 1`. So the
objective becomes the constant `1`. The logged solution keeps its value `2`, which it no longer
has under the new objective. Constraint `9`, `2 >= 1` from constraint `3` and literal axioms, is
trivially true, hence weakly implies `f ≥ 1` for the constant objective `f = 1`. VeriPB and CakePB
accept this proof. -/
def objuLoggedProof : String := "pseudo-Boolean proof version 3.0
f 3;
soli x1 x2 ~x3;
obju new 1 : subproof
proofgoal #1
pol 5 4 + ;
qed : 6;
proofgoal #2
pol 7 3 + ;
qed : 8;
qed obju;
pol 3 ~x1 + ~x3 + ;
output NONE;
conclusion BOUNDS 1 : 9 2;
end pseudo-Boolean proof;
"

#guard checkOPB eqOpt objuLoggedProof == some (.bounds (some 1) 9 (some 2) none)
-- The upper bound is the value at logging, `2`, not `1` (VeriPB and CakePB reject).
#guard (checkOPB eqOpt (objuLoggedProof.replace "1 : 9 2" "1 : 9 1")).isNone
-- A stated assignment is valued under the input objective: `x1 x2 ~x3` has value `2` there,
-- though `1` under the final objective (VeriPB and CakePB agree).
#guard checkOPB eqOpt (objuLoggedProof.replace "1 : 9 2" "1 : 9 2 : x1 x2 ~x3") ==
  some (.bounds (some 1) 9 (some 2) (some [(0, true), (1, true), (2, false)]))
#guard (checkOPB eqOpt (objuLoggedProof.replace "1 : 9 2" "1 : 9 1 : x1 x2 ~x3")).isNone
-- `x1 + x3` is not the objective on the core: it drops `x2` (VeriPB rejects).
#guard (checkOPB eqOpt (objuProof.replace "2 x1 1 x3" "1 x1 1 x3")).isNone

/-- Minimize `x1` subject to `x1 >= 1` and `x2 >= 1`. -/
def twoOpt : String := "* #variable= 2 #constraint= 2
min: 1 x1 ;
1 x1 >= 1 ;
1 x2 >= 1 ;
"

/-- The goals of `obju new 1 x2`, `x2 + ~x1 >= 1` and `x1 + ~x2 >= 1`, are derived as `3` and
`4` and moved to the core, so they are constraints of the core. -/
def objuCoreProof : String := "pseudo-Boolean proof version 3.0
f 2;
pol 2 ~x1 + ;
pol 1 ~x2 + ;
core id 3 4;
obju new 1 x2 ;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkOPB twoOpt objuCoreProof == some .noClaim
-- Without `core id` the goals rest on derived constraints, which §5.9 forbids. VeriPB accepts
-- this proof: its autoproving checks the goals against the whole database.
#guard (checkOPB twoOpt (objuCoreProof.replace "core id 3 4;\n" "")).isNone
-- `obju` needs an objective.
#guard (checkOPB "* #variable= 2 #constraint= 2\n1 x1 >= 1 ;\n1 x2 >= 1 ;\n"
  objuCoreProof).isNone
#guard (checkOPB "* #variable= 2 #constraint= 2\n1 x1 >= 1 ;\n1 x2 >= 1 ;\n"
  (objuCoreProof.replace "obju new 1 x2 ;\n" "")).isSome

/-- An objective ends in an optional constant (§5.9, reusing the OPB syntax): as `x1 = 1` on the
core, `obju diff -1 x1 1` makes the objective the constant `1`. The improving constraint of the
solution `x1 x2` is then `0 >= 1`, constraint `3`. VeriPB accepts this proof. -/
def objuConstProof : String := "pseudo-Boolean proof version 3.0
f 2;
obju diff -1 x1 1 ;
soli x1 x2;
output NONE;
conclusion BOUNDS 1 : 3 1;
end pseudo-Boolean proof;
"

#guard checkOPB twoOpt objuConstProof == some (.bounds (some 1) 3 (some 1) none)
#guard checkOPB twoOpt (objuConstProof.replace "obju diff -1 x1 1" "obju new 1") ==
  some (.bounds (some 1) 3 (some 1) none)
-- Without the constant, the objective `0` is not `x1` on the core (VeriPB rejects).
#guard (checkOPB twoOpt (objuConstProof.replace "-1 x1 1 ;" "-1 x1 ;")).isNone
-- A constraint still needs its relation: a constant is no constraint (VeriPB and CakePB reject
-- the instance).
#guard (parseOPB "* #variable= 2 #constraint= 2\nmin: 1 x1 ;\n1 x1 1 ;\n1 x2 >= 1 ;\n").isNone
#guard (parseOPB "* #variable= 2 #constraint= 2\nmin: 1 x1 ;\n1 x1 >= 1 ;\n1 x2 >= 1 ;\n").isSome
-- `min:` ends in an optional constant: `x1 + 5`, and `~x1 + 3`, that is `-x1 + 4`.
#guard (parseOPB "min: 1 x1 5 ;\n1 x1 >= 1 ;\n").map (·.objective) == some (some ⟨[(0, 1)], 5⟩)
#guard (parseOPB "min: 1 ~x1 3 ;\n1 x1 >= 1 ;\n").map (·.objective) == some (some ⟨[(0, -1)], 4⟩)
-- The constant shifts the optimum: minimizing `x1 + 5` under `x1 >= 1` gives `6` (VeriPB and
-- CakePB accept).
#guard checkOPB "* #variable= 2 #constraint= 2\nmin: 1 x1 5 ;\n1 x1 >= 1 ;\n1 x2 >= 1 ;\n"
  "pseudo-Boolean proof version 3.0
f 2;
soli x1 x2;
rup >= 1 : 3 1;
output NONE;
conclusion BOUNDS 6 : 4 6;
end pseudo-Boolean proof;
" == some (.bounds (some 6) 4 (some 6) none)

/-- Minimize `x1 + x2` subject to `x1 + x2 >= 1` and `~x2 >= 1`. -/
def cancelOpt : String := "* #variable= 2 #constraint= 2
min: 1 x1 1 x2 ;
1 x1 1 x2 >= 1 ;
1 ~x2 >= 1 ;
"

/-- `obju diff -1 x2` cancels `x2` from the objective, leaving `x1`. Once constraint `2` is
deleted, `soli x1` leaves `x2` unassigned, which only the old objective mentions. VeriPB accepts
this proof. -/
def cancelProof : String := "pseudo-Boolean proof version 3.0
f 2;
obju diff -1 x2 ;
delc 2;
soli x1;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkOPB cancelOpt cancelProof == some .noClaim
-- Under the old objective, `soli x1` leaves `x2` unassigned (VeriPB rejects).
#guard (checkOPB cancelOpt (cancelProof.replace "obju diff -1 x2 ;\n" "")).isNone

/-! ### Projected enumeration

`solx ρ` logs `ρ` and excludes every assignment that agrees with it on the preserved set
(§5.8.3); `ENUMERATION_PARTIAL n` and `ENUMERATION_COMPLETE n : q` claim at least, or exactly,
`n` distinct projections of solutions (§4.3). VeriPB 3.0.2 and CakePB give the same verdicts as
this checker, except where noted. -/

/-- `x1 + x2 >= 1`, preserving both variables: three solutions. -/
def enum3 : String := "* #variable= 2 #constraint= 1
preserved: x1 x2 ;
1 x1 1 x2 >= 1 ;
"

#guard (parseOPB enum3).map (·.preserved) == some (some [0, 1])

/-- The three solutions, then a contradiction from the three exclusions and the input: `5` is
`~x1`, `6` is `x1`. -/
def enumProof : String := "pseudo-Boolean proof version 3.0
f 1;
solx x1 x2;
solx x1 ~x2;
solx ~x1 x2;
pol 2 3 + 2 d ;
pol 1 4 + 2 d ;
pol 5 6 + ;
output NONE;
conclusion ENUMERATION_COMPLETE 3 : 7;
end pseudo-Boolean proof;
"

#guard checkOPB enum3 enumProof == some (.enumComplete 3 7)
-- Two of them, as a partial enumeration.
def enumPartialProof : String := "pseudo-Boolean proof version 3.0
f 1;
solx x1 x2;
solx ~x1 x2;
output NONE;
conclusion ENUMERATION_PARTIAL 2;
end pseudo-Boolean proof;
"

#guard checkOPB enum3 enumPartialProof == some (.enumPartial 2)
-- The count must match.
#guard (checkOPB enum3 (enumPartialProof.replace "PARTIAL 2" "PARTIAL 3")).isNone
-- Completeness needs a contradiction.
#guard (checkOPB enum3 (enumPartialProof.replace "ENUMERATION_PARTIAL 2"
  "ENUMERATION_COMPLETE 2 : 1")).isNone
-- A solution cannot be logged twice: its exclusion rules it out.
#guard (checkOPB enum3 (enumPartialProof.replace "solx ~x1 x2;" "solx x1 x2;")).isNone
-- Every preserved variable must be assigned (CakePB sets `x2` false and accepts).
#guard (checkOPB enum3 ((enumPartialProof.replace "solx ~x1 x2;\n" "").replace "solx x1 x2;"
  "solx x1;" |>.replace "PARTIAL 2" "PARTIAL 1")).isNone
-- Not after an unchecked deletion.
#guard (checkOPB enum3 ((enumPartialProof.replace "solx x1 x2;" "delc 1;").replace "PARTIAL 2"
  "PARTIAL 1")).isNone
-- A witness may not move a preserved variable.
#guard (checkOPB enum3 ((enumPartialProof.replace "solx x1 x2;"
  "red 1 ~x1 >= 1 : x1 -> 0 : subproof\nqed;").replace "PARTIAL 2" "PARTIAL 1")).isNone
-- Without a preserved set there is nothing to enumerate.
#guard (checkOPB "* #variable= 2 #constraint= 1\n1 x1 1 x2 >= 1 ;\n" enumPartialProof).isNone
-- A variable listed twice is preserved once: the exclusions stay normalized and the proof
-- still checks (VeriPB and CakePB accept).
#guard checkOPB (enum3.replace "preserved: x1 x2" "preserved: x1 x1 x2") enumProof ==
  some (.enumComplete 3 7)
-- An empty preserved set has one projection; the exclusion of `solx x1` is `0 >= 1`
-- (VeriPB and CakePB accept).
#guard checkOPB (enum3.replace "preserved: x1 x2" "preserved:") "pseudo-Boolean proof version 3.0
f 1;
solx x1;
output NONE;
conclusion ENUMERATION_COMPLETE 1 : 2;
end pseudo-Boolean proof;
" == some (.enumComplete 1 2)
#guard (parseOPB (enum3.replace "preserved: x1 x2" "preserved:")).map (·.preserved) ==
  some (some [])
/-- `solx x1 x2` with no conclusion. -/
def solxNone : String := "pseudo-Boolean proof version 3.0
f 1;
solx x1 x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkOPB enum3 solxNone == some .noClaim
-- `solx` is not allowed under an objective (VeriPB and CakePB reject).
#guard (checkOPB (enum3.replace "preserved:" "min: 1 x1 ;\npreserved:") solxNone).isNone
/-- A checked deletion whose witness moves a preserved variable. -/
def delcPresProof : String := "pseudo-Boolean proof version 3.0
f 1;
delc 1 : x1 -> 1 : subproof
qed delc;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

-- VeriPB and CakePB reject it with `x1` preserved, and accept it without a preserved set.
#guard (checkOPB enum3 delcPresProof).isNone
#guard checkOPB "* #variable= 2 #constraint= 1\n1 x1 1 x2 >= 1 ;\n" delcPresProof == some .noClaim

/-- `x4` is preserved but appears neither in the constraints nor in the proof. -/
def presOnly : String := "* #variable= 4 #constraint= 1
preserved: x1 x4 ;
1 x1 >= 1 ;
"

/-- A `red` step on the proof's own name `aux`. -/
def presOnlyProof : String := "pseudo-Boolean proof version 3.0
f 1;
red 1 aux >= 1 : aux -> 1 : subproof
qed;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The variable of the witness of a proof consisting of one `red` step. -/
def redVar : Option RedProof → Option ℕ
  | some ⟨[.red _ [(v, _)] _ _], _⟩ => some v
  | _ => none

-- The proof's names other than `xN` are numbered from the base in order of first appearance,
-- keywords included: `pseudo-Boolean`, `proof`, `version`, `red`, `aux`. So numbered after the
-- constraints alone (base `1`), `aux` is variable `5`, past the preserved `x4` only by chance;
-- numbered after the preserved set too (base `4`), it is `8`.
#guard redVar (parseProof 1 1 presOnlyProof) == some 5
#guard redVar (parseProof 1 4 presOnlyProof) == some 8
-- So the witness `aux -> 1` leaves the preserved set alone (VeriPB and CakePB accept).
#guard checkOPB presOnly presOnlyProof == some .noClaim

/-- `x1 + x2 + x3 >= 1`, preserving `x1` and `x2`. A witness that moves only the unpreserved `x3`
is allowed (VeriPB and CakePB accept). -/
def enum2 : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 ;
1 x1 1 x2 1 x3 >= 1 ;
"

#guard checkOPB enum2 "pseudo-Boolean proof version 3.0
f 1;
red 1 x3 >= 1 : x3 -> 1 : subproof
qed;
solx ~x1 ~x2 x3;
output NONE;
conclusion ENUMERATION_PARTIAL 1;
end pseudo-Boolean proof;
" == some (.enumPartial 1)

/-! ### Output sections

`output g FILE;` checks the output formula, a separate OPB text, against the core set at the end
of the proof, and `output g IMPLICIT;` takes the core set itself (§4.2). The verdicts are
compared with VeriPB 3.0.2 and CakePB (CakeML commit `14856fcf`), run on the same texts; CakePB
supports only `FILE`, and this checker follows its `check_output` where the two tools differ. -/

-- All three tools accept, also with the terms of a constraint reordered.
#guard (checkOPBOutput amo3 amo3Proof amo3Out).map (·.2.map (·.guarantee)) ==
  some (some .equisatisfiable)
#guard (checkOPBOutput amo3 amo3Proof
  (amo3Out.replace "1 ~x1 1 ~x2 >= 1 ;" "1 ~x2 1 ~x1 >= 1 ;")).isSome
-- A missing or an extra constraint (the derived `6`), or no output text: all three reject.
#guard (checkOPBOutput amo3 amo3Proof (amo3Out.replace "1 ~x1 1 ~x2 1 ~x3 1 ~y1 >= 3 ;\n" ""))
  |>.isNone
#guard (checkOPBOutput amo3 amo3Proof (amo3Out ++ "1 ~x1 1 ~x2 1 ~x3 3 ~y1 >= 3 ;\n")).isNone
#guard (checkOPBOutput amo3 amo3Proof).isNone
-- `checkOPB` takes no output text.
#guard (checkOPB amo3 amo3Proof).isNone
-- `DERIVABLE` needs only the output in the core set (CakePB accepts; VeriPB asks for every core
-- constraint), not the converse.
#guard (checkOPBOutput amo3 (amo3Proof.replace "EQUISATISFIABLE" "DERIVABLE")
  (amo3Out.replace "1 ~x1 1 ~x2 1 ~x3 1 ~y1 >= 3 ;\n" "")).isSome
#guard (checkOPBOutput amo3 (amo3Proof.replace "EQUISATISFIABLE" "DERIVABLE")
  (amo3Out ++ "1 ~x1 1 ~x2 1 ~x3 3 ~y1 >= 3 ;\n")).isNone
-- `IMPLICIT` outputs the core set (VeriPB accepts; CakePB does not parse it); it takes no output
-- text (VeriPB ignores one).
#guard (checkOPBOutput amo3 (amo3Proof.replace "FILE" "IMPLICIT")).map
  (·.2.map (·.formula.constraints.length)) == some (some 6)
#guard (checkOPB amo3 (amo3Proof.replace "FILE" "IMPLICIT")) == some .noClaim
#guard (checkOPBOutput amo3 (amo3Proof.replace "FILE" "IMPLICIT") amo3Out).isNone
-- `EQUIOPTIMAL` needs an objective (all three reject), and `EQUIENUMERABLE` a preserved set
-- (CakePB rejects; VeriPB rejects as well, but for another reason: without `preserved:` it treats
-- every variable as preserved, and the `red` witnesses on `y1` move one).
#guard (checkOPBOutput amo3 (amo3Proof.replace "EQUISATISFIABLE" "EQUIOPTIMAL") amo3Out).isNone
#guard (checkOPBOutput amo3 (amo3Proof.replace "EQUISATISFIABLE" "EQUIENUMERABLE") amo3Out)
  |>.isNone
-- After the unchecked deletion of `1`, `EQUISATISFIABLE` is rejected and `DERIVABLE` accepted
-- (as by CakePB; VeriPB accepts both, reading `delc 1;` as a checked deletion it autoproves).
#guard (checkOPBOutput amo3 (amo3Proof.replace "output" "delc 1;\noutput")
  (amo3Out.replace "1 ~x1 1 ~x2 >= 1 ;\n" "")).isNone
#guard (checkOPBOutput amo3
  ((amo3Proof.replace "output" "delc 1;\noutput").replace "EQUISATISFIABLE" "DERIVABLE")
  (amo3Out.replace "1 ~x1 1 ~x2 >= 1 ;\n" "")).isSome
-- After a logged solution, neither (CakePB rejects; VeriPB accepts both).
#guard (checkOPBOutput amo3 (amo3Proof.replace "output" "sol ~x1 ~x2 ~x3 y1;\noutput") amo3Out)
  |>.isNone
#guard (checkOPBOutput amo3 ((amo3Proof.replace "output" "sol ~x1 ~x2 ~x3 y1;\noutput").replace
  "EQUISATISFIABLE" "DERIVABLE") amo3Out).isNone

-- All three tools accept, for values below the bound `2`, also with the objective written
-- `y1 + 2`, and the conclusion is checked as well.
#guard (checkOPBOutput amo3Opt amo3OptProof amo3OptOut).map
  (fun r => (r.1, r.2.map (·.bound))) == some (.bounds (some 2) 14 (some 2) none, some (some 2))
#guard (checkOPBOutput amo3Opt amo3OptProof
  (amo3OptOut.replace "1 y1 2 x1 2 ~x1" "1 y1 2")).isSome
-- Another objective constant, or an extra term: all three reject.
#guard (checkOPBOutput amo3Opt amo3OptProof
  (amo3OptOut.replace "1 y1 2 x1 2 ~x1" "1 y1 1")).isNone
#guard (checkOPBOutput amo3Opt amo3OptProof
  (amo3OptOut.replace "1 y1 2 x1 2 ~x1" "1 y1 2 x1")).isNone
-- `EQUISATISFIABLE` after a logged solution, or `EQUIENUMERABLE` without a preserved set: all
-- three reject (VeriPB rejects `EQUIENUMERABLE` after any logged solution).
#guard (checkOPBOutput amo3Opt (amo3OptProof.replace "EQUIOPTIMAL" "EQUISATISFIABLE")
  amo3OptOut).isNone
#guard (checkOPBOutput amo3Opt (amo3OptProof.replace "EQUIOPTIMAL" "EQUIENUMERABLE")
  amo3OptOut).isNone
-- Without the solution: `EQUIOPTIMAL` for every value (all three accept), and `EQUISATISFIABLE`
-- under an objective (CakePB accepts; VeriPB asks for a decision problem).
#guard (checkOPBOutput amo3Opt
  ((amo3OptProof.replace "soli x1 ~x2 ~x3 ~y1;\n" "").replace "BOUNDS 2 : 14 2" "NONE")
  (amo3OptOut.replace "1 ~y1 >= 2 ;\n" "")).map (·.2.map (·.bound)) == some (some none)
#guard (checkOPBOutput amo3Opt
  (((amo3OptProof.replace "soli x1 ~x2 ~x3 ~y1;\n" "").replace "BOUNDS 2 : 14 2" "NONE").replace
    "EQUIOPTIMAL" "EQUISATISFIABLE") (amo3OptOut.replace "1 ~y1 >= 2 ;\n" "")).isSome

/-- `amo3OptProof` with the output formula given by `IMPLICIT`, and no conclusion. -/
def amo3OptImplicit : String :=
  (amo3OptProof.replace "FILE" "IMPLICIT").replace "BOUNDS 2 : 14 2" "NONE"

#guard (checkOPBOutput amo3Opt amo3OptImplicit).map (·.2.map (·.bound)) == some (some (some 2))
-- `EQUIOPTIMAL` needs `bound` at most `dbound`. An `obji` below the logged value, or in place of
-- the logged solution, breaks it (CakePB rejects both, with the output formula given as a file;
-- VeriPB accepts both).
#guard (checkOPBOutput amo3Opt (amo3OptImplicit.replace "soli x1 ~x2 ~x3 ~y1;"
  "soli x1 ~x2 ~x3 ~y1;\nobji 1;")).isNone
#guard (checkOPBOutput amo3Opt (amo3OptImplicit.replace "soli x1 ~x2 ~x3 ~y1;" "obji 2;")).isNone

/-- `amo3Opt` preserving `x1`, `x2` and `x3`. -/
def amo3OptPres : String := amo3Opt.replace "min: 1 ~x1 1 ~x2 1 ~x3 ;"
  "min: 1 ~x1 1 ~x2 1 ~x3 ;\npreserved: x1 x2 x3 ;"

/-- `amo3OptImplicit` with an `EQUIENUMERABLE` output section. -/
def amo3OptEnum : String := amo3OptImplicit.replace "EQUIOPTIMAL" "EQUIENUMERABLE"

-- With the preserved set, `EQUIENUMERABLE` is accepted below the bound `2` (CakePB accepts with
-- the output formula as a file; VeriPB rejects after a logged solution), and the same proof with
-- only an `obji` below the logged value added is rejected, as then `bound` exceeds `dbound`
-- (CakePB rejects).
#guard (checkOPBOutput amo3OptPres amo3OptEnum).map (·.2.map (·.bound)) ==
  some (some (some 2))
#guard (checkOPBOutput amo3OptPres
  (amo3OptEnum.replace "soli x1 ~x2 ~x3 ~y1;" "soli x1 ~x2 ~x3 ~y1;\nobji 1;")).isNone

/-- `x1 + x2 + x3 >= 1`, preserving `x1` and `x2`. -/
def enumOut : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 ;
1 x1 1 x2 1 x3 >= 1 ;
"

/-- `x3 >= 1` is added by `red` with a witness on the unpreserved `x3`, and the input constraint
is deleted by a checked deletion, so the output `x3 >= 1` has the same projections. -/
def enumOutProof : String := "pseudo-Boolean proof version 3.0
f 1;
red 1 x3 >= 1 : x3 -> 1 : subproof
qed;
core id 3;
delc 1 : : subproof
rup >= 1 : 4 3;
qed delc : 5;
output EQUIENUMERABLE FILE;
conclusion NONE;
end pseudo-Boolean proof;
"

-- All three tools accept, also with the preserved variables in another order.
#guard (checkOPBOutput enumOut enumOutProof "preserved: x1 x2 ;\n1 x3 >= 1 ;\n").isSome
#guard (checkOPBOutput enumOut enumOutProof "preserved: x2 x1 ;\n1 x3 >= 1 ;\n").isSome
#guard (checkOPBOutput enumOut (enumOutProof.replace "FILE" "IMPLICIT")).isSome
-- Another preserved set, or none: all three reject.
#guard (checkOPBOutput enumOut enumOutProof "preserved: x1 ;\n1 x3 >= 1 ;\n").isNone
#guard (checkOPBOutput enumOut enumOutProof "1 x3 >= 1 ;\n").isNone
-- The preserved variable `x12` appears only in `preserved:`, and the output formula preserves the
-- fresh `y1` instead: the names of the proof and the output are numbered after `x12`, so `y1` is
-- not `x12`, and all three reject. The same output with `x12` is accepted (VeriPB and CakePB
-- accept).
#guard (checkOPBOutput "preserved: x1 x12 ;\n1 x1 >= 1 ;\n" "pseudo-Boolean proof version 3.0
f 1;
output EQUIENUMERABLE FILE;
conclusion NONE;
end pseudo-Boolean proof;
" "preserved: x1 y1 ;\n1 x1 >= 1 ;\n").isNone
#guard (checkOPBOutput "preserved: x1 x12 ;\n1 x1 >= 1 ;\n" "pseudo-Boolean proof version 3.0
f 1;
output EQUIENUMERABLE FILE;
conclusion NONE;
end pseudo-Boolean proof;
" "preserved: x1 x12 ;\n1 x1 >= 1 ;\n").isSome
-- After `solx` the bound is `0`, and the guarantee is vacuous: CakePB accepts, VeriPB rejects.
#guard (checkOPBOutput enumOut (enumOutProof.replace "output" "solx x1 x2 x3;\noutput")
  "preserved: x1 x2 ;\n1 x3 >= 1 ;\n1 ~x1 1 ~x2 >= 1 ;\n").map (·.2.map (·.bound)) ==
  some (some (some 0))

/-! ### Orders and dominance -/

#guard checkOPB php32 domPhp32 == some (.unsat 16)
-- The goals of `dom` cover only the core set: a derived constraint, `x2 + ~x3 >= 1` (`10`), may
-- lie between `load_order` and `dom`, though the swap does not map it into the database. VeriPB
-- and CakePB accept.
#guard checkOPB php32 ((domPhp32.replace "x3 x4;\n" "x3 x4;\npol 1 4 +;\n").replace
  "pol 10 11 +;\nqed : 12;" "pol 11 12 +;\nqed : 13;" |>.replace "14 + 15 +;\n" "15 + 16 +;\n"
  |>.replace "UNSAT : 16" "UNSAT : 17") == some (.unsat 17)
-- Moved to the core set by `core id 10`, its goal is a goal of `dom` and nothing proves it:
-- rejected, as by CakePB; VeriPB's augmented format autoproves it by RUP.
#guard (checkOPB php32 ((domPhp32.replace "x3 x4;\n" "x3 x4;\npol 1 4 +;\ncore id 10;\n").replace
  "pol 10 11 +;\nqed : 12;" "pol 11 12 +;\nqed : 13;" |>.replace "14 + 15 +;\n" "15 + 16 +;\n"
  |>.replace "UNSAT : 16" "UNSAT : 17")).isNone
-- Goal `#2`, the negated order, proved in `scope leq` does not count, even though `lex4` has no
-- specification: all three reject. In `scope geq` it counts: all three accept.
#guard (checkOPB php32 (domPhp32.replace "proofgoal #2\npol 10 11 +;\nqed : 12;\n"
  "scope leq\nproofgoal #2\npol 10 11 +;\nqed : 12;\nend;\n")).isNone
#guard checkOPB php32 (domPhp32.replace "proofgoal #2\npol 10 11 +;\nqed : 12;\n"
  "scope geq\nproofgoal #2\npol 10 11 +;\nqed : 12;\nend;\n") == some (.unsat 16)
-- Without its subproof, goal `#2`, the negated order, is not proved: all three reject.
#guard (checkOPB php32 (domPhp32.replace "proofgoal #2\npol 10 11 +;\nqed : 12;\n" "")).isNone
-- A witness that leaves `x2` alone: the negated order is no longer refuted, and all three
-- reject.
#guard (checkOPB php32 (domPhp32.replace " x2 -> x4 " " ")).isNone
-- A transitivity proof that does not end at a contradiction: all three reject.
#guard (checkOPB php32 (domPhp32.replace "qed : 4;" "qed : 3;")).isNone
-- An auxiliary variable needs as many `fresh_aux_1` and `fresh_aux_2` variables in the
-- transitivity proof, as CakePB's `check_ws` requires: CakePB and this checker reject, VeriPB
-- accepts.
#guard (checkOPB php32 (domPhp32.replace "aux;" "aux $a1;")).isNone
-- An empty `spec` section is the empty specification: all three accept.
#guard checkOPB php32 (domPhp32.replace "end;\ndef\n" "end;\nspec\nend;\ndef\n") ==
  some (.unsat 16)

/-- `u1 ≤ v1` on one bit, numbered as `lex4`. -/
def simpleOrder : String := "def_order simple
vars
left u1;
right v1;
aux;
end;
def
1 ~u1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
end;
proof
proofgoal #1
pol 1 2 + 3 +;
qed : 4;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 5;
qed;
end;
end;
"

/-- The instance `x1 >= 1`. -/
def x1Opb : String := "* #variable= 1 #constraint= 1
+1 x1 >= 1 ;
"

/-- A proof with the given steps after defining `simpleOrder`, for a formula of `m`
constraints. -/
def withSimple (m : ℕ) (steps : String) : String :=
  "pseudo-Boolean proof version 3.0\nf " ++ toString m ++ ";\n" ++ simpleOrder ++ steps ++
    "output NONE;\nconclusion NONE;\nend pseudo-Boolean proof;\n"

/-- The empty formula. -/
def emptyOpb : String := "* #variable= 1 #constraint= 0\n"

-- `dom x1 >= 1 : x1 -> 1` for the order loaded over `~x1`: setting `x1` makes `~x1` smaller.
-- Goal `#2` adds `x1 >= 1` as `2`, refuted with `¬C`. This is the test instance
-- `dominance_load_order_literal` of the VeriPB repository (MIT/Apache-2.0), elaborated by
-- VeriPB; all three accept.
#guard checkOPB emptyOpb (withSimple 0 "load_order simple ~x1;
dom 1 x1 >= 1 : x1 -> 1 : subproof
proofgoal #2
rup >= 1 : 1 2;
qed : 3;
qed;
") == some .noClaim
-- Loaded over `x1`, setting `x1` makes it larger: the order goal `#1`, `x1 >= 1`, fails, and goal
-- `#2` is no longer refuted. All three reject.
#guard (checkOPB emptyOpb (withSimple 0 "load_order simple x1;
dom 1 x1 >= 1 : x1 -> 1 : subproof
proofgoal #2
rup >= 1 : 1 2;
qed : 3;
qed;
")).isNone
-- `dom` needs a loaded order (VeriPB and CakePB agree).
#guard (checkOPB emptyOpb (withSimple 0 "dom 1 x1 >= 1 : x1 -> 1 : subproof
qed;
")).isNone

/-- Equality on one bit: a preorder whose strict part is empty, so no `dom` step can be checked.
Transitivity has two goals, refuted from the premises `1`–`4`; reflexivity has two trivial
goals. -/
def eqOrderProof (steps : String) : String := "pseudo-Boolean proof version 3.0
f 0;
def_order eq
vars
left u1;
right v1;
aux;
end;
def
1 u1 1 ~v1 >= 1;
1 ~u1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
end;
proof
proofgoal #1
pol 1 3 + 5 +;
qed : 6;
proofgoal #2
pol 4 2 + 7 +;
qed : 8;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 9;
proofgoal #2
qed : 10;
qed;
end;
end;
load_order eq x1;
" ++ steps ++ "output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

-- The order is accepted by all three tools,
#guard checkOPB emptyOpb (eqOrderProof "") == some .noClaim
-- but a `dom` step whose negated order is refuted still fails the order goal `#2`, `x1 >= 1`:
-- all three reject.
#guard (checkOPB emptyOpb (eqOrderProof "dom 1 x1 >= 1 : x1 -> 1 : subproof
proofgoal #3
pol 1 2 +;
qed : 4;
qed;
")).isNone

-- `u1 + v1 >= 1` is not transitive, and the proof of goal `#1` fails: all three reject.
#guard (checkOPB emptyOpb ("pseudo-Boolean proof version 3.0
f 0;
" ++ (simpleOrder.replace "1 ~u1 1 v1 >= 1;" "1 u1 1 v1 >= 1;") ++ "output NONE;
conclusion NONE;
end pseudo-Boolean proof;
")).isNone

-- The strict order `u1 < v1`, `1 ~u1 1 v1 >= 2`: its transitivity proof is accepted (the
-- premises alone sum to a contradiction), and only its reflexivity proof fails. All three
-- reject.
#guard (checkOPB emptyOpb ("pseudo-Boolean proof version 3.0
f 0;
" ++ (simpleOrder.replace "1 ~u1 1 v1 >= 1;" "1 ~u1 1 v1 >= 2;" |>.replace
  "pol 1 2 + 3 +;" "pol 1 2 +;") ++ "output NONE;
conclusion NONE;
end pseudo-Boolean proof;
")).isNone

-- `red` gets the order goal `#2` (§5.4.1): with the order over `~x1` it is trivial, over `x1` it
-- fails. VeriPB and CakePB agree.
#guard checkOPB emptyOpb (withSimple 0 "load_order simple ~x1;
red 1 x1 >= 1 : x1 -> 1 : subproof
qed;
") == some .noClaim
#guard (checkOPB emptyOpb (withSimple 0 "load_order simple x1;
red 1 x1 >= 1 : x1 -> 1 : subproof
qed;
")).isNone

-- Deletion while an order is loaded (§5.7.4). `load_order` moves the derived constraint `1` to
-- the core set, so `deld 1` is rejected and the unchecked `delc 1` accepted, by all three tools.
#guard (checkOPB emptyOpb (withSimple 0 "pol x1;
load_order simple x1;
deld 1;
")).isNone
#guard checkOPB emptyOpb (withSimple 0 "pol x1;
load_order simple x1;
delc 1;
") == some .noClaim
-- With the derived constraint `2`, the unchecked `delc 1` is rejected, as CakePB rejects and
-- §5.7.4 requires; VeriPB 3.0.2 accepts.
#guard (checkOPB emptyOpb (withSimple 0 "pol x1;
load_order simple x1;
pol x1;
delc 1;
")).isNone
-- A checked deletion takes a witness, with the order goal `#2`, as in VeriPB and CakePB (§5.7.4
-- allows none): accepted with the order over `~x1`, rejected over `x1`.
#guard checkOPB x1Opb (withSimple 1 "load_order simple ~x1;
delc 1 : x1 -> 1 : subproof
qed;
") == some .noClaim
#guard (checkOPB x1Opb (withSimple 1 "load_order simple x1;
delc 1 : x1 -> 1 : subproof
qed;
")).isNone
-- Unloading without a loaded order: accepted, as by VeriPB; CakePB rejects it.
#guard checkOPB emptyOpb (withSimple 0 "load_order ;\n") == some .noClaim

/-- `x1 + x2 >= 1`, symmetric under swapping `x1` and `x2`, minimizing `x1 + x2`. -/
def sym2 : String := "* #variable= 2 #constraint= 1
min: +1 x1 +1 x2 ;
+1 x1 +1 x2 >= 1 ;
"

/-- The lex-leader constraint `~x1 + x2 >= 1` by `dom` with the swap under the order `lex2`,
then the solution `x2` of value `1`, whose improving constraint `6` refutes `1`. Goal `#3`, the
objective, is trivial for `sym2`. VeriPB and CakePB accept. -/
def domObjProof : String := "pseudo-Boolean proof version 3.0
f 1;
def_order lex2
vars
left u1 u2;
right v1 v2;
aux;
end;
def
-2 u1 -1 u2 2 v1 1 v2 >= 0;
end;
transitivity
vars
fresh_right w1 w2;
end;
proof
proofgoal #1
pol 1 2 + 3 +;
qed : 4;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 5;
qed;
end;
end;
load_order lex2 x1 x2;
dom 1 ~x1 1 x2 >= 1 : x1 -> x2 x2 -> x1 : subproof
proofgoal #2
pol 2 3 +;
qed : 4;
qed;
soli ~x1 x2;
pol 1 6 +;
output NONE;
conclusion BOUNDS 1 : 7 1;
end pseudo-Boolean proof;
"

#guard checkOPB sym2 domObjProof == some (.bounds (some 1) 7 (some 1) none)
-- With `x1` preserved, the swap moves a preserved variable: all three reject.
#guard (checkOPB (sym2.replace "x2 ;\n+1" "x2 ;\npreserved: x1 ;\n+1") domObjProof).isNone
-- For the objective `x1 + 2 x2` the swap can raise the value, goal `#3` fails, and all three
-- reject: the optimum `1` is reached only at `x1`, which the lex-leader constraint excludes.
#guard (checkOPB (sym2.replace "+1 x2 ;" "+2 x2 ;") domObjProof).isNone

/-! ### Orders with auxiliary variables and a specification (§5.3)

The one-bit order `notAux`, defined through the auxiliary variable `$a1`, with `dom` and `red`
steps in its scopes, and the elaborated `lex10` instances of the VeriPB repository. Each fixture
was also run through VeriPB 3.0.2 and CakePB, on VeriPB's elaboration when VeriPB accepted. -/

-- The order is accepted by all three tools.
#guard checkOPB emptyOpb (withNotAux 0 "") == some .noClaim

/-- `dom ~x1 + x2 >= 1` (that is `x1 ≤ x2`) with the swap, under `notAux` over `x1`, with the
subproof items `sub`. `¬C` is `1`. In `scope geq`, `S⪯(z, z↾ω, a)` takes `2`, `3`, and goal
`#2` adds `O⪯(z, z↾ω, a)`; goal `#1`, `$a1 + x1 >= 1`, follows from `¬C`. -/
def domSwap (sub : String) : String :=
  withNotAux 0 ("load_order notaux x1;
dom 1 ~x1 1 x2 >= 1 : x1 -> x2 x2 -> x1 : subproof
" ++ sub ++ "qed;
")

-- Goal `#2` in `scope geq`: its premise `4`, with `3` and `¬C`, is a contradiction. All three
-- accept.
#guard checkOPB emptyOpb (domSwap "scope geq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end;
") == some .noClaim
-- Goal `#1` proved in `scope leq` from the premises `2`, `3` of `S⪯(z↾ω, z, a)`, then goal `#2`
-- in `scope geq`, numbered on: all three accept, as with the scopes in the other order.
#guard checkOPB emptyOpb (domSwap "scope leq
proofgoal #1
pol 4 1 +;
qed : 5;
end;
scope geq
proofgoal #2
pol 8 7 + 1 +;
qed : 9;
end;
") == some .noClaim
#guard checkOPB emptyOpb (domSwap "scope geq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end scope geq;
scope leq
proofgoal #1
pol 8 1 +;
qed : 9;
end scope;
") == some .noClaim
-- Mismatched or unrecognized named scope closers are rejected by the parser.
#guard (checkOPB emptyOpb (domSwap "scope geq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end scope leq;
")).isNone
#guard (checkOPB emptyOpb (domSwap "scope leq
proofgoal #1
pol 4 1 +;
qed : 5;
end scope geq;
scope geq
proofgoal #2
pol 8 7 + 1 +;
qed : 9;
end scope geq;
")).isNone
#guard (checkOPB emptyOpb (domSwap "scope geq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end scope bogus;
")).isNone
#guard (parseProof 0 4 (domSwap "scope geq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end scope leq;
")).isNone
#guard (parseProof 0 4 (domSwap "scope leq
proofgoal #1
pol 4 1 +;
qed : 5;
end scope geq;
")).isNone

-- Kernel-checked scope-closer regression tests on `ProofParser.redItems`.
private example :
    let c0 : ProofParser.Numbering := ⟨[], 1, [], (0, 0)⟩
    let parseScope (ts : List String) := ProofParser.redItems ⟨[], 0⟩ (fun _ => 1) 0 10 c0 ts
    (parseScope ["scope", "geq", "end", "scope", "geq", ";", "qed", ";"]).isSome = true ∧
    (parseScope ["scope", "leq", "end", "scope", "leq", ";", "qed", ";"]).isSome = true ∧
    parseScope ["scope", "geq", "end", "scope", "leq", ";", "qed", ";"] = none ∧
    parseScope ["scope", "leq", "end", "scope", "geq", ";", "qed", ";"] = none ∧
    parseScope ["scope", "geq", "end", "scope", "bogus", ";", "qed", ";"] = none := by
  decide
-- A scope may be entered twice: all three accept.
#guard checkOPB emptyOpb (domSwap "scope geq
end;
scope geq
proofgoal #2
pol 6 5 + 1 +;
qed : 7;
end;
") == some .noClaim
-- Outside `scope geq`, `S⪯(z, z↾ω, a)` is missing, and goal `#2` is not refuted: all three
-- reject.
#guard (checkOPB emptyOpb (domSwap "proofgoal #2
pol 2 1 +;
qed : 3;
")).isNone
-- In `scope leq`, goal `#2` does not count (its premises there are `S⪯(z↾ω, z, a)`): all three
-- reject.
#guard (checkOPB emptyOpb (domSwap "scope leq
proofgoal #2
pol 4 3 + 1 +;
qed : 5;
end;
")).isNone
-- Goal `#1` proved in `scope geq` does not count either, but it is autoproven from `¬C`. CakePB
-- and this checker accept; VeriPB rejects the block itself.
#guard checkOPB emptyOpb (domSwap "scope geq
proofgoal #1
pol 4 1 +;
qed : 5;
proofgoal #2
pol 6 3 + 1 +;
qed : 7;
end;
") == some .noClaim
-- `$a1` in the database: it is not fresh, so `dom` is rejected by all three (CakePB's
-- `check_fresh_aspo`).
#guard (checkOPB emptyOpb (withNotAux 0 "red 1 $a1 >= 1 : $a1 -> 1 : subproof
qed;
load_order notaux x1;
dom 1 ~x1 1 x2 >= 1 : x1 -> x2 x2 -> x1 : subproof
scope geq
proofgoal #2
pol 5 4 + 2 +;
qed : 6;
end;
qed;
")).isNone
-- `red ~x1 >= 1 : x1 -> 0`, its order goal `#2` proved in `scope leq` from the premise `2`,
-- `$a1 >= 1`, of `S⪯(0, x1, a)`: all three accept, also with the goal autoproven.
#guard checkOPB emptyOpb (withNotAux 0 "load_order notaux x1;
red 1 ~x1 >= 1 : x1 -> 0 : subproof
scope leq
proofgoal #2
pol 2 4 +;
qed : 5;
end;
qed;
") == some .noClaim
#guard checkOPB emptyOpb (withNotAux 0 "load_order notaux x1;
red 1 ~x1 >= 1 : x1 -> 0 : subproof
qed;
") == some .noClaim
-- With `$a1` in the database, a `red` step that leaves the order alone and uses no scope needs no
-- freshness: all three accept. One that touches the order does: CakePB and this checker reject,
-- VeriPB accepts.
#guard checkOPB emptyOpb (withNotAux 0 "red 1 $a1 >= 1 : $a1 -> 1 : subproof
qed;
load_order notaux x1;
red 1 x2 >= 1 : x2 -> 1 : subproof
qed;
") == some .noClaim
#guard (checkOPB emptyOpb (withNotAux 0 "red 1 $a1 >= 1 : $a1 -> 1 : subproof
qed;
load_order notaux x1;
red 1 ~x1 >= 1 : x1 -> 0 : subproof
qed;
")).isNone
-- A checked deletion that touches the order needs the auxiliary variables fresh only in its
-- premises, the remaining core set: with `$a1` in a derived constraint, VeriPB and this checker
-- accept, CakePB rejects (its `check_fresh_aspo` scans the whole database).
#guard checkOPB "* #variable= 1 #constraint= 1\n+1 x1 >= 1 ;\n"
  (withNotAux 1 "load_order notaux ~x1;
red 1 $a1 >= 1 : $a1 -> 1 : subproof
qed;
delc 1 : x1 -> 1 : subproof
qed;
") == some .noClaim
-- With `$a1` in the database, a `red` step that leaves the order alone but enters `scope leq`
-- needs freshness too: CakePB and this checker reject, VeriPB accepts.
#guard (checkOPB emptyOpb (withNotAux 0 "red 1 $a1 >= 1 : $a1 -> 1 : subproof
qed;
load_order notaux x1;
red 1 x2 >= 1 : x2 -> 1 : subproof
scope leq
end;
qed;
")).isNone
-- A `proofgoal` outside the scopes counts, also when its premise list is the specification's:
-- under an order whose specification is `>= 0`, the core goal `1` of `dom x1 >= 1 : x1 -> 0`
-- has the negation `>= 0`. All three accept.
#guard checkOPB "* #variable= 1 #constraint= 1\n+1 x1 >= 1 ;\n" "pseudo-Boolean proof version 3.0
f 1;
def_order simple
vars
left u1;
right v1;
aux;
end;
spec
red >= 0 : : subproof
qed;
end;
def
1 ~u1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
end;
proof
proofgoal #1
pol 4 5 + 6 +;
qed : 7;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 9;
qed;
end;
end;
load_order simple ~x1;
dom 1 x1 >= 1 : x1 -> 0 : subproof
proofgoal 1
pol 1 2 +;
qed : 4;
proofgoal #2
pol 1 2 +;
qed : 6;
qed;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim
-- Without an order, `scope leq` adds nothing: all three accept.
#guard checkOPB emptyOpb "pseudo-Boolean proof version 3.0
f 0;
red 1 ~x1 >= 1 : x1 -> 0 : subproof
scope leq
end;
qed;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == some .noClaim
-- An order cannot be loaded over an auxiliary variable: all three reject.
#guard (checkOPB emptyOpb (withNotAux 0 "load_order notaux $a1;
")).isNone
-- A specification step whose witness sets `u1`, not an auxiliary variable, and one whose witness
-- does not repair it: all three reject.
#guard (checkOPB emptyOpb
  (withNotAux 0 "" |>.replace " : $a1 -> 1 : subproof" " : u1 -> 0 : subproof")).isNone
#guard (checkOPB emptyOpb
  (withNotAux 0 "" |>.replace "1 u1 >= 1 : $a1 -> 1" "1 u1 >= 1 : $a1 -> 0")).isNone
-- A specification step without its subproof, `red C : ω;`, is not kernel format: CakePB and this
-- checker reject it, VeriPB (which reads the augmented format) accepts.
#guard (checkOPB emptyOpb (withNotAux 0 "" |>.replace
  "red 1 $a1 1 u1 >= 1 : $a1 -> 1 : subproof\nqed;" "red 1 $a1 1 u1 >= 1 : $a1 -> 1;")).isNone
-- Without `fresh_aux_1` and `fresh_aux_2`, or with `fresh_aux_1` reusing `$a1`, the transitivity
-- check fails (CakePB's `check_ws`): CakePB and this checker reject, VeriPB accepts.
#guard (checkOPB emptyOpb
  (withNotAux 0 "" |>.replace "fresh_aux_1 $b1;\nfresh_aux_2 $c1;\n" "")).isNone
#guard (checkOPB emptyOpb (withNotAux 0 "" |>.replace "fresh_aux_1 $b1;" "fresh_aux_1 $a1;")).isNone
-- A transitivity proof that ends at no contradiction, and a reflexivity proof that uses the
-- premise `1` of the transitivity proof: all three reject.
#guard (checkOPB emptyOpb (withNotAux 0 "" |>.replace "qed : 10;" "qed : 9;")).isNone
#guard (checkOPB emptyOpb (withNotAux 0 "" |>.replace "pol 11 13 +;" "pol 1 13 +;")).isNone

-- All three accept, and reject for the objective `x1 + 2 x2`, which the swap can raise.
#guard checkOPB sym2Aux domAuxObjProof == some (.bounds (some 1) 9 (some 1) none)
#guard (checkOPB (sym2Aux.replace "+1 x2 ;" "+2 x2 ;") domAuxObjProof).isNone

-- The `lex10` instances of the VeriPB repository, elaborated: all three accept.
#guard checkOPB lex10Opb lex10Dom == some .noClaim
#guard checkOPB lex10RedOpb lex10Red == some .noClaim
#guard checkOPB lex10RedOpb lex10RedSub == some .noClaim

/-! #### Syntactic order equivalence (§5.11.3)

`eord_def` and `eord_loaded` are documented in §5.11.3 but implemented by neither tool: VeriPB
3.0.2 reports that their rules are not implemented, and CakePB does not parse them. This checker
follows the documentation. -/

/-- `eord_def notaux` with the given specification lines. -/
def eordNotAux (spec : String) : String := "eord_def notaux
vars
left u1;
right v1;
aux $a1;
end;
spec
" ++ spec ++ "end;
def
1 $a1 1 v1 >= 1;
end;
end;
"

-- The definition matches, up to the order of terms; the same constraints in the other order do
-- not.
#guard checkOPB emptyOpb (withNotAux 0 (eordNotAux "1 u1 1 $a1 >= 1;\n1 ~$a1 1 ~u1 >= 1;\n")) ==
  some .noClaim
#guard (checkOPB emptyOpb (withNotAux 0 (eordNotAux "1 ~$a1 1 ~u1 >= 1;\n1 $a1 1 u1 >= 1;\n"))
  ).isNone
-- The loaded order and its literals match, but not other literals, nor after unloading.
#guard checkOPB emptyOpb (withNotAux 0 "load_order notaux x1;\neord_loaded notaux x1;\n") ==
  some .noClaim
#guard (checkOPB emptyOpb (withNotAux 0 "load_order notaux x1;\neord_loaded notaux ~x1;\n")
  ).isNone
#guard (checkOPB emptyOpb
  (withNotAux 0 "load_order notaux x1;\nload_order;\neord_loaded notaux x1;\n")).isNone

/-! ### Changing the preserved set (§5.10, §5.11.4)

Each fixture was also run through VeriPB 3.0.2 and CakePB, on VeriPB's elaboration when VeriPB
accepted. -/

-- `preserved_add x5 : x1 >= 1` after defining `x5 ⇔ x1`, then `epreserved` of the new set in any
-- order: all three accept; `epreserved` of the old set fails.
#guard checkOPB pres4 (presProof 4 (defX5 ++ addX5)) == some .noClaim
#guard checkOPB pres4 (presProof 4 (defX5 ++ addX5 ++ "epreserved x3 x1 x5;\n")) == some .noClaim
#guard (checkOPB pres4 (presProof 4 (defX5 ++ addX5 ++ "epreserved x1 x3;\n"))).isNone
-- `epreserved` before any change: the input set matches, a wrong one does not.
#guard checkOPB pres4 (presProof 4 "epreserved x3 x1;\n") == some .noClaim
#guard (checkOPB pres4 (presProof 4 "epreserved x1 x2;\n")).isNone
-- Goal `#2` refuted with the wrong constraint: all three reject.
#guard (checkOPB pres4 (presProof 4 (defX5 ++ addX5.replace "pol 11 8 +;" "pol 11 6 +;"))).isNone
-- Goal `#2` without its block: it is the core constraint `8`, but the kernel format needs the
-- block. CakePB and this checker reject; VeriPB, which autoproves it, accepts.
#guard (checkOPB pres4 (presProof 4 (defX5 ++ addX5.replace "proofgoal #2\npol 11 8 +;\nqed : 12;\n"
  ""))).isNone
-- The definition of `x5` only in the derived set: the goals do not follow from the core set, and
-- all three reject.
#guard (checkOPB pres4
  (presProof 4 ((defX5.replace "core id 6;\n" "").replace "core id 8;\n" "" ++ addX5))).isNone
-- `x6 ⇔ x2` over the unpreserved `x2`: all three reject.
#guard (checkOPB pres4 (presProof 4 (defX5 ++ "red 1 x2 1 ~x6 >= 1 : x6 -> 0 : subproof
qed;
core id 10;
red 1 ~x2 1 x6 >= 1 : x6 -> 1 : subproof
qed;
core id 12;
preserved_add x6 : 1 x2 >= 1 : subproof
proofgoal #1
pol 13 10 +;
qed : 14;
proofgoal #2
pol 15 12 +;
qed : 16;
qed;
"))).isNone
-- `solx` is accepted before the change (all three accept) but not after it, as §5.8.3 requires:
-- VeriPB and this checker reject, CakePB accepts.
#guard checkOPB pres4 (presProof 4 (defX5 ++ "solx x1 ~x2 x3 x4 x5;\n" ++
  (addX5.replace "pol 9 6 +;\nqed : 10;" "pol 10 6 +;\nqed : 11;"
    |>.replace "pol 11 8 +;\nqed : 12;" "pol 12 8 +;\nqed : 13;"))) == some .noClaim
#guard (checkOPB pres4 (presProof 4 (defX5 ++ addX5 ++ "solx x1 ~x2 x3 x4 x5;\n"))).isNone
-- `preserved_rm x5 : x1 >= 1` from the input definition of `x5`: all three accept.
#guard checkOPB pres4Rm (presProof 6 "preserved_rm x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 7 5 +;
qed : 8;
proofgoal #2
pol 9 6 +;
qed : 10;
qed;
epreserved x1 x3;
") == some .noClaim
-- `C` mentioning `x5` itself, and an unproved removal: all three reject.
#guard (checkOPB pres4Rm (presProof 6 "preserved_rm x5 : 1 x1 1 x5 >= 2 : subproof\nqed;\n")).isNone
#guard (checkOPB pres4Rm (presProof 6 "preserved_rm x2 : 1 x1 >= 1 : subproof\nqed;\n")).isNone
-- Without a preserved set there is nothing to change: all three reject.
#guard (checkOPB "* #variable= 5 #constraint= 2\n1 ~x5 1 x1 >= 1 ;\n1 x5 1 ~x1 >= 1 ;\n"
  (presProof 2 "preserved_add x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 3 1 +;
qed : 4;
proofgoal #2
pol 5 2 +;
qed : 6;
qed;
")).isNone
-- A solution logged before `preserved_rm` still counts for the input's preserved set: all three
-- accept.
#guard checkOPB pres4Rm enumAfterRm == some (.enumPartial 1)
-- The witnesses of `red` must leave the *current* preserved set alone. Moving `x5` is accepted
-- before `preserved_add x5` and rejected after it; on `pres4Rm`, it is rejected before
-- `preserved_rm x5` and accepted after it. All three agree.
#guard checkOPB pres4 (presProof 4 (defX5 ++ moveX5)) == some .noClaim
#guard (checkOPB pres4 (presProof 4 (defX5 ++ addX5 ++ moveX5))).isNone
#guard (checkOPB pres4Rm (presProof 6 moveX5)).isNone
#guard checkOPB pres4Rm (presProof 6 (rmX5 ++ moveX5)) == some .noClaim
-- The subproof may close with `qed preserved_add;`, but not with the label of the other rule:
-- all three accept the first and reject the second.
#guard checkOPB pres4 (presProof 4 (defX5 ++ addX5.replace "qed;\n" "qed preserved_add;\n")) ==
  some .noClaim
#guard (checkOPB pres4
  (presProof 4 (defX5 ++ addX5.replace "qed;\n" "qed preserved_rm;\n"))).isNone

-- `EQUIENUMERABLE` with the input as the output: accepted with no change of the preserved set,
-- and after removing `x5` and adding it back, which leaves the core set, the preserved set (as
-- `epreserved` checks) and the output text the same. All three accept both.
#guard (checkOPBOutput pres4Rm (presEnumOut "") pres4Rm).isSome
#guard checkOPB pres4Rm (presProof 6 (rmX5 ++ readdX5 ++ "epreserved x1 x3 x5;\n")) ==
  some .noClaim
#guard (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ readdX5 ++ "epreserved x1 x3 x5;\n"))
  pres4Rm).isSome
-- After removing `x5`, the output must preserve the new set `x1 x3`, in any order, not the old
-- one: all three accept the first and reject the second.
#guard (checkOPBOutput pres4Rm (presEnumOut rmX5)
  (pres4Rm.replace "preserved: x1 x3 x5 ;" "preserved: x3 x1 ;")).isSome
#guard (checkOPBOutput pres4Rm (presEnumOut rmX5) pres4Rm).isNone
-- After removing `x5` and deleting its definition, `x5` is free: the output without it preserving
-- `x1 x3` is accepted, and preserving `x1 x3 x5`, which would double the count, is rejected. All
-- three agree.
#guard (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ freeX5)) pres4Free).isSome
#guard (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ freeX5))
  pres4FreeX5).isNone
-- Removing `x5`, redefining it as `~x1` and adding it back: the output preserves `x1 x3 x5`
-- again, but its projections are those of the input with `x5` flipped, in bijection and not
-- equal. All three accept it, and reject the input as the output.
#guard (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ flipX5)) pres4Flip).isSome
#guard (checkOPBOutput pres4Rm (presEnumOut (rmX5 ++ flipX5)) pres4Rm).isNone

/-! ### The order, dominance and preserved-set API under ordinary imports

This module imports `Text`, and with it `Redundance`, by ordinary imports: the checks below use
only the public API, through `#guard`, exposed bodies and the soundness theorems. -/

-- `lex2` and its proofs come from `CslibFrontierTests.Logics.Propositional.VeriPBFast`.
#guard lex2.defCheck [] ⟨[14, 15], [], []⟩ lex2Trans lex2Refl

-- The relation itself unfolds through exposed bodies: `01 ⪯ 10`, and not `10 ⪯ 01`.
example : lex2.Le [false, true] [true, false] := by decide
example : ¬ lex2.Le [true, false] [false, true] := by decide
-- With an auxiliary variable, `∃ ρ, S⪯(x, y, ρ) ∧ O⪯(x, y, ρ)` is decided by trying its values,
-- also under ordinary imports: `0 ⪯ 1`, and not `1 ⪯ 0`, for `notAuxO`.
example : notAuxO.Le [false] [true] := by decide
example : ¬ notAuxO.Le [true] [false] := by decide

-- A passing `def_order` check gives a preorder on assignments, for any literals of the right
-- length.
example {O : Order} {sp : List SpecStep} {w : TransVars} {tp rp : OrderProof}
    (h : O.defCheck sp w tp rp = true) (z : List (Literal ℕ)) (hz : z.length = O.left.length)
    (ha : ∀ l ∈ z, l.1 ∉ O.aux) : IsPreorder (ℕ → Bool) (LoadedOrder.Le ⟨O, z⟩) :=
  LoadedOrder.isPreorder ⟨Order.good_of_defCheck h, hz, ha⟩

/-- `lex2` loaded over `x0, x1`. -/
def lex2Z : LoadedOrder := ⟨lex2, [(0, true), (1, true)]⟩

/-- `x0 + x1 >= 1`, as the database `1`. -/
def symDb : List (ℕ × PBConstr) := [(1, ⟨[(1, (0, true)), (1, (1, true))], 1⟩)]

/-- `dom ~x0 + x1 >= 1 : x0 -> x1 x1 -> x0`, its goal `#2` refuted from `¬C` (`2`) and the
premise `3`. -/
def symDom (pres : Option (List ℕ)) (core : List (ℕ × PBConstr)) : Option ℕ :=
  domCheck pres none lex2Z symDb core 2 ⟨[(1, (0, false)), (1, (1, true))], 1⟩
    [(0, .lit (1, true)), (1, .lit (0, true))] [.goal (.hash 2) [.pol [.id 2, .id 3, .add]] 4]
    none

#guard symDom none symDb == some 5
-- The witness moves the preserved variable `x0`, so the check fails.
#guard symDom (some [0]) symDb == none
-- Without the core goal of `1`, the check is the same.
#guard symDom none [] == some 5

/-- `x1 ⇒ x0` and `x0 ⇒ x1`, as the core constraints `1` and `2`. -/
def presCore : List (ℕ × PBConstr) :=
  [(1, ⟨[(1, (1, false)), (1, (0, true))], 1⟩), (2, ⟨[(1, (1, true)), (1, (0, false))], 1⟩)]

/-- `preserved_add x1 : x0 >= 1` or `preserved_rm x1 : x0 >= 1` over the preserved set `P`, with
`C` given by `c`: the goals `#1` and `#2`, negated as `3` and `5`, are refuted with `1` and
`2`. -/
def presX1 (P : List ℕ) (c : PBConstr) : Option ℕ :=
  presChangeCheck presCore 3 P 1 c
    [.goal (.hash 1) [.pol [.id 3, .id 1, .add]] 4, .goal (.hash 2) [.pol [.id 5, .id 2, .add]] 6]

#guard presX1 [0, 1] ⟨[(1, (0, true))], 1⟩ == some 7
-- `C` must avoid `x1` and stay in the preserved set.
#guard presX1 [0, 1] ⟨[(1, (1, true))], 1⟩ == none
#guard presX1 [1] ⟨[(1, (0, true))], 1⟩ == none

-- An accepted change makes `x ⇔ C` on every solution of the core set.
example {core : List (ℕ × PBConstr)} {n n' : ℕ} {P : List ℕ} {x : ℕ} {c : PBConstr}
    {items : List RedItem} (h : presChangeCheck core n P x c items = some n') (τ : ℕ → Bool)
    (hτ : AllHold τ core) : τ x = true ↔ c.Holds τ :=
  (presChangeCheck_sound h).2 τ hτ

-- An accepted `dom` step maps a solution violating its constraint strictly down the order.
example {σ : ℕ → Bool} {L : LoadedOrder} {pres : Option (List ℕ)} {obj : Option Objective}
    {db core : List (ℕ × PBConstr)} {n n' : ℕ} {c : PBConstr} {ω : Witness}
    {items : List RedItem} {q : Option ℕ} (hL : L.Good) (hdb : AllHold σ db)
    (hcore : AllHold σ core) (hc : ¬ c.Holds σ)
    (h : domCheck pres obj L db core n c ω items q = some n') :
    L.Le (Witness.apply σ ω) σ ∧ ¬ L.Le σ (Witness.apply σ ω) :=
  ⟨(domCheck_sound hL hdb hcore hc h).2.1, (domCheck_sound hL hdb hcore hc h).2.2.1⟩

/-! ### Fresh numbers and monotonicity -/

-- In a state that an accepted run reaches, two core constraints with the same number are the same,
-- as checked deletion relies on, and the numbering has only advanced.
example {F : List PBConstr} {obj : Option Objective} {pres : Option (List ℕ)} {ts : List TopStep}
    {s : State} (h : runTop F obj (State.init F obj pres) ts = some s) {i : ℕ} {c c' : PBConstr}
    (hc : (i, c) ∈ s.core) (hc' : (i, c') ∈ s.core) : c = c' ∧ F.length + 1 ≤ s.next :=
  have hinv := (invariants_of_runTop h).1
  ⟨hinv.ids.eq_of_mem (hinv.sub _ hc) (hinv.sub _ hc'), (runTop_mono h).next⟩

-- Once `chk` is lost, it is not restored, and a run logs no more projections for an enumeration.
example {F : List PBConstr} {obj : Option Objective} {s s' : State} {ts : List TopStep}
    (h : runTop F obj s ts = some s') (hc : s.chk = false) :
    s'.chk = false ∧ s'.logged = s.logged :=
  ⟨Bool.eq_false_iff.2 fun h' => by simpa [hc] using (runTop_mono h).chk h',
    (runTop_mono h).logged_eq hc⟩

/-! ### Soundness -/

-- The accepted optimality proof: every solution of `cover` has value at least `1`, and one has
-- value at most `1`, so the optimum is `1`.
example (h : (checkOPBOutput cover coverProof).map (·.1) =
    some (.bounds (some 1) 6 (some 1) none)) :
    ∃ I f, parseOPB cover = some I ∧ I.objective = some f ∧
    (∀ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) →
      ∃ l, some 1 = some l ∧ l ≤ f.eval σ) ∧
    ∀ u, some 1 = some u →
      ∃ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) ∧ f.eval σ ≤ u :=
  bounds_of_checkOPB h

-- An accepted complete enumeration counts the projections of the solutions to the preserved set.
example (h : (checkOPBOutput enum3 enumProof).map (·.1) = some (.enumComplete 3 7)) :
    ∃ I P, parseOPB enum3 = some I ∧ I.preserved = some P ∧
      (projections I.constraints P).encard = 3 :=
  encard_eq_of_checkOPB_enumComplete h

-- An accepted partial enumeration bounds that count from below.
example (h : (checkOPBOutput enum3 enumPartialProof).map (·.1) = some (.enumPartial 2)) :
    ∃ I P, parseOPB enum3 = some I ∧ I.preserved = some P ∧
      (2 : ℕ∞) ≤ (projections I.constraints P).encard :=
  le_encard_of_checkOPB_enumPartial h

-- The output and `FILE` conclusion clients, with their acceptance decided in the kernel, appear
-- in the `VeriPBTextDecide` section below.

-- An accepted pair of texts is an unsatisfiable formula.
example (h : checkDIMACS php43 php43Kernel = some (.unsat 39)) :
    ∃ φ, parseDIMACS php43 = some φ ∧ ¬ φ.Satisfiable :=
  not_satisfiable_of_checkDIMACS h


/-! ### The compiled checker

The compiled checker `Cslib.Logic.PL.VeriPB.checkRedFast` reaches the same final state as the
reference run on each fixture, or both reject
(`CslibFrontierTests.Logics.Propositional.VeriPBFast.agree`). -/

open CslibFrontierTests.Logics.Propositional.VeriPBFast in
section

#guard agreeOPB php32 php32Proof
#guard agreeOPB php32 (php32Proof.replace "UNSAT : 12" "UNSAT : 11")
#guard agreeDIMACS php43 php43Kernel
#guard agreeDIMACS php43 php43Logged
#guard agreeDIMACS php43 php43DropHint
#guard agreeDIMACS php43 php43DeleteTwice
#guard agreeOPB rotation rotationProof
#guard agreeOPB rotation rotationNoGoal1
#guard agreeOPB cover coverProof
#guard agreeOPB cover coverBadRed
#guard agreeOPB coverDecision coverDecisionSat
#guard agreeOPB coverDecision objiDecision
#guard agreeOPB cover objiProof
#guard agreeOPB delOpt delOptProof
#guard agreeOPB delDec delDecProof
#guard agreeOPB ck ckProof
#guard agreeOPB one coreProof
#guard agreeOPB one deldProof
#guard agreeOPB one uncheckedProof
#guard agreeOPB one redNumProof
#guard agreeOPB one redNumSubProof
#guard agreeOPB one tcbProof
#guard agreeOPB one tcbCheckedProof
#guard agreeOPB one tcbDeleteProof
#guard agreeOPB one satAsgProof
#guard agreeOPB eqOpt objuProof
#guard agreeOPB eqOpt objuLoggedProof
#guard agreeOPB twoOpt objuCoreProof
#guard agreeOPB twoOpt objuConstProof
#guard agreeOPB cancelOpt cancelProof
#guard agreeOPB enum3 enumProof
#guard agreeOPB enum3 enumPartialProof
#guard agreeOPB enum3 solxNone
#guard agreeOPB enum3 delcPresProof
#guard agreeOPB presOnly presOnlyProof
#guard agreeOPB amo3Opt amo3OptImplicit
#guard agreeOPB amo3OptPres amo3OptEnum
#guard agreeOPB enumOut enumOutProof
#guard agreeOPB sym2 domObjProof

/-! Through ordinary imports: the compiled checker of output sections accepts `enumOut` with
its output `EQUIENUMERABLE IMPLICIT`, and the equality theorems carry an acceptance by a
reference checker over to the compiled one. -/

#guard match parseOPB enumOut with
  | some I =>
    match parseProof I.constraints.length 1000 (noOutput enumOutProof) with
    | some P =>
      (checkRedOutputFast I.constraints I.objective P I.preserved ⟨.equienumerable, none⟩).isSome
    | none => false
  | none => false

example (F : List PBConstr) (obj : Option Objective) (P : RedProof) (pres : Option (List ℕ))
    (h : checkRed F obj P pres = true) : checkRedFast F obj P pres = true := by
  rw [checkRedFast_eq_checkRed]
  exact h

example (F : List PBConstr) (obj : Option Objective) (P : RedProof) (pres : Option (List ℕ))
    (sec : OutputSection) (o : Output) (h : checkRedOutput F obj P pres sec = some o) :
    checkRedOutputFast F obj P pres sec = some o := by
  rw [checkRedOutputFast_eq_checkRedOutput]
  exact h

end

end CslibFrontierTests.Logics.Propositional.VeriPBText
end
