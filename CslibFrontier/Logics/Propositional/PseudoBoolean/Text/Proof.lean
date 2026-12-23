/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Text.Formula

/-!
# VeriPB kernel-proof text parser

This module parses VeriPB 3.0 kernel proofs (with constraint labels and optional `f N;`) into
`Cslib.Logic.PL.VeriPB.RedProof`, tracking constraint numbering and labels across steps, subproofs,
scopes, and order proofs (`Cslib.Logic.PL.VeriPB.Text.ProofParser`,
`Cslib.Logic.PL.VeriPB.Text.parseProof`).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Text

/-! ### Proofs -/

namespace ProofParser

/-- **How a proof being read numbers and labels its constraints** (§5 of the documentation,
"Constraint Labels"): the labels in scope, the number the next constraint takes, and the sizes of
the orders, which fix how many numbers the scopes and the goal `#N + 1` of `dom` take. The numbers
follow `Cslib.Logic.PL.VeriPB.checkRed`. -/
structure Numbering where
  /-- The labels in scope with the numbers of their constraints, the most recent first. -/
  labels : List (String × ℕ)
  /-- The number of the next constraint. -/
  next : ℕ
  /-- The defined orders, with the numbers of constraints of their specification and their
  definition. -/
  orders : List (String × ℕ × ℕ) := []
  /-- Those of the loaded order, `(0, 0)` without one. -/
  loaded : ℕ × ℕ := (0, 0)

/-- `k` constraints take the next numbers. -/
@[expose] def Numbering.skip (c : Numbering) (k : ℕ) : Numbering := { c with next := c.next + k }

/-- A constraint reference: a positive number, or a label in scope (§5). -/
@[expose] def Numbering.ref? (c : Numbering) (t : String) : Option ℕ :=
  if isLabel t then c.labels.lookup t else id? t

/-- Define the label `l`, if any, as the constraint `n` that its rule names; `none` when there is
a label and the rule names no constraint. -/
@[expose] def Numbering.labelAs (c : Numbering) : Option String → Option ℕ → Option Numbering
  | none, _ => some c
  | some l, some n => some { c with labels := (l, n) :: c.labels }
  | some _, none => none

/-- A label before a rule, if any, and the rest. -/
@[expose] def splitLabel : List String → Option String × List String
  | t :: ts => if isLabel t then (some t, ts) else (none, t :: ts)
  | [] => (none, [])

/-- Constraint references and `~` up to `;`, as RUP hints. -/
@[expose] def hints (c : Numbering) : List String → Option (List Hint × List String)
  | ";" :: ts => some ([], ";" :: ts)
  | t :: ts =>
    (if t == "~" then some Hint.neg else (c.ref? t).map Hint.id).bind fun h =>
      (hints c ts).map fun (hs, rest) => (h :: hs, rest)
  | [] => none

/-- Constraint references up to `;`. -/
@[expose] def ids (c : Numbering) : List String → Option (List ℕ × List String)
  | ";" :: ts => some ([], ";" :: ts)
  | t :: ts => (c.ref? t).bind fun n => (ids c ts).map fun (ns, rest) => (n :: ns, rest)
  | [] => none

/-- Prepend an operation to the result of parsing the rest. -/
@[expose] def consOp (op : PolOp) :
    Option (List PolOp × List String) → Option (List PolOp × List String) :=
  Option.map fun (ops, rest) => (op :: ops, rest)

/-- The operations of a `pol` step, up to `;`. A number followed by `*` or `d` is the operand of
that operation, and a variable followed by `w` the variable of a weakening. -/
@[expose] def polOps (N : Names) (c : Numbering) : List String → Option (List PolOp × List String)
  | ";" :: ts => some ([], ";" :: ts)
  | "+" :: ts => consOp .add (polOps N c ts)
  | "s" :: ts => consOp .sat (polOps N c ts)
  | t :: "*" :: ts => (nat? t).bind fun k => consOp (.mul k) (polOps N c ts)
  | t :: "d" :: ts => (nat? t).bind fun k => consOp (.div k) (polOps N c ts)
  | t :: "w" :: ts =>
    match N.lit? t with
    | some (v, true) => consOp (.weaken v) (polOps N c ts)
    | _ => none
  | t :: ts =>
    match c.ref? t with
    | some n => consOp (.id n) (polOps N c ts)
    | none => (N.lit? t).bind fun l => consOp (.lit l) (polOps N c ts)
  | [] => none

/-- The pairs `x -> b` of a witness, up to `:` or `;`; `b` is `0`, `1` or a literal. -/
@[expose] def witness (N : Names) : List String → Option (Witness × List String)
  | x :: "->" :: b :: ts =>
    (N.var? x).bind fun v =>
      (if b == "0" then some WVal.zero else if b == "1" then some WVal.one
        else (N.lit? b).map WVal.lit).bind fun w =>
          (witness N ts).map fun (ω, rest) => ((v, w) :: ω, rest)
  | ts => some ([], ts)

/-- The end `qed [label] : id;` of a subproof, with the number of its contradiction. -/
@[expose] def qedId (c : Numbering) : List String → Option (ℕ × List String)
  | "qed" :: ":" :: n :: ";" :: ts => (c.ref? n).map (·, ts)
  | "qed" :: _ :: ":" :: n :: ";" :: ts => (c.ref? n).map (·, ts)
  | _ => none

/-- The end `qed [label] [: id];` of a `red` subproof. -/
@[expose] def qedOpt (c : Numbering) : List String → Option (Option ℕ × List String)
  | "qed" :: ";" :: ts => some (none, ts)
  | "qed" :: ":" :: n :: ";" :: ts => (c.ref? n).map (some ·, ts)
  | "qed" :: _ :: ";" :: ts => some (none, ts)
  | "qed" :: _ :: ":" :: n :: ";" :: ts => (c.ref? n).map (some ·, ts)
  | _ => none

/-- A proof goal label: `#k` or a constraint reference. -/
@[expose] def goalId (c : Numbering) (t : String) : Option GoalId :=
  match dropChar? '#' t with
  | some k => (id? k).map .hash
  | none => (c.ref? t).map .db

/-- The literals of a logged solution, up to `;`. -/
@[expose] def lits (N : Names) : List String → Option (List (Literal ℕ) × List String)
  | ";" :: ts => some ([], ";" :: ts)
  | t :: ts => (N.lit? t).bind fun l => (lits N ts).map fun (ls, rest) => (l :: ls, rest)
  | [] => none

/-- The items of a `solx` solution, up to `;`: literals, and variables marked as shrunk by `*`
(VeriPB's `shrunk_solution` at revision `f50be284`, beyond the 22 June 2026 documentation and
CakePB). Only a variable can be shrunk: `*~x` is not read. -/
@[expose] def shrunkLits (N : Names) :
    List String → Option ((List (Literal ℕ) × List ℕ) × List String)
  | ";" :: ts => some (([], []), ";" :: ts)
  | t :: ts =>
    match dropChar? '*' t with
    | some r =>
      (N.var? r).bind fun v => (shrunkLits N ts).map fun ((ls, S), rest) => ((ls, v :: S), rest)
    | none =>
      (N.lit? t).bind fun l => (shrunkLits N ts).map fun ((ls, S), rest) => ((l :: ls, S), rest)
  | [] => none

mutual

/-- An implicational step: `pol`, `rup`, or `pbc` with its subproof, numbered by `c`, with the
numbering after it; `fuel` bounds the nesting. The step derives the constraint before the next
number, and `¬C` of `pbc` takes the first number of its subproof. -/
@[expose] def step (N : Names) :
    ℕ → Numbering → List String → Option (Step × Numbering × List String)
  | 0, _, _ => none
  | _ + 1, c, "pol" :: ts =>
    match polOps N c ts with
    | some (ops, ";" :: rest) => some (.pol ops, c.skip 1, rest)
    | _ => none
  | _ + 1, c, "rup" :: ts =>
    match geq N ts with
    | some (d, ";" :: rest) => some (.rupSearch d, c.skip 1, rest)
    | some (d, ":" :: rest) =>
      match hints c rest with
      | some (hs, ";" :: rest) => some (.rup d hs, c.skip 1, rest)
      | _ => none
    | _ => none
  | _ + 1, c, "ia" :: ts =>
    match geq N ts with
    | some (d, ":" :: n :: ";" :: rest) =>
      (c.ref? n).map fun j => (.rup d [.neg, .id j], c.skip 1, rest)
    | _ => none
  | fuel + 1, c, "pbc" :: ts =>
    match geq N ts with
    | some (d, ":" :: "subproof" :: rest) =>
      match steps N fuel (c.skip 1) rest with
      | some (sub, c', rest) =>
        (qedId c' rest).map fun (q, rest) => (.pbc d sub q, c'.skip 1, rest)
      | none => none
    | _ => none
  | _, _, _ => none

/-- Implicational steps, each with an optional label, up to a `qed` or a `proofgoal`. -/
@[expose] def steps (N : Names) :
    ℕ → Numbering → List String → Option (List Step × Numbering × List String)
  | 0, _, _ => none
  | fuel + 1, c, ts =>
    match ts with
    | "qed" :: _ | "proofgoal" :: _ => some ([], c, ts)
    | _ =>
      let (l, ts) := splitLabel ts
      match step N fuel c ts with
      | some (s, c', rest) =>
        (c'.labelAs l (some (c'.next - 1))).bind fun c' =>
          (steps N fuel c' rest).map fun (ss, c'', rest) => (s :: ss, c'', rest)
      | none => none

end

/-- The end `end [scope [k]];` of a scope `scope k`, and the rest after it. -/
@[expose] def endScope (k : String) : List String → Option (List String)
  | "end" :: ";" :: ts | "end" :: "scope" :: ";" :: ts => some ts
  | "end" :: "scope" :: k' :: ";" :: ts => if k' == k then some ts else none
  | _ => none

/-- `endScope k` rejects an explicit named closer `end scope k';` (`k' ≠ ";"`) whenever
`k' ≠ k`. -/
theorem endScope_eq_none_of_ne {k k' : String} {ts : List String}
    (hsemi : k' ≠ ";") (h : k' ≠ k) :
    endScope k ("end" :: "scope" :: k' :: ";" :: ts) = none := by
  simp [endScope, h]

/-- An explicit named scope closer `end scope k';` (`k' ≠ ";"`) succeeds if and only if `k' = k`,
returning the remaining token stream `ts`. -/
theorem endScope_named_eq_some_iff {k k' : String} (hsemi : k' ≠ ";") (ts rest : List String) :
    endScope k ("end" :: "scope" :: k' :: ";" :: ts) = some rest ↔ k' = k ∧ ts = rest := by
  rcases eq_or_ne k' k with rfl | h
  · simp [endScope]
  · simp [endScope, h]

/-- The items of a `red` subproof, up to its closing `qed` (or, in a scope, its `end`):
derivation steps, `proofgoal` blocks, and the scopes `scope leq` and `scope geq` (§5.4). The
premises of the goal `g` take `goal g` numbers, and those of a scope `scope` numbers. -/
@[expose] def redItems (N : Names) (goal : GoalId → ℕ) (scope : ℕ) :
    ℕ → Numbering → List String → Option (List RedItem × Numbering × List String)
  | 0, _, _ => none
  | fuel + 1, c, "proofgoal" :: g :: ts =>
    (goalId c g).bind fun g =>
      match steps N fuel (c.skip (goal g)) ts with
      | some (sub, c', rest) =>
        (qedId c' rest).bind fun (q, rest) =>
          (redItems N goal scope fuel c' rest).map fun (items, c'', rest) =>
            (.goal g sub q :: items, c'', rest)
      | none => none
  | fuel + 1, c, "scope" :: k :: ts =>
    (if k == "leq" then some false else if k == "geq" then some true else none).bind fun geq =>
      (redItems N goal scope fuel (c.skip scope) ts).bind fun (inner, c', rest) =>
        (endScope k rest).bind fun rest =>
          (redItems N goal scope fuel c' rest).map fun (items, c'', rest) =>
            (.scope geq inner :: items, c'', rest)
  | _ + 1, c, "qed" :: ts => some ([], c, "qed" :: ts)
  | _ + 1, c, "end" :: ts => some ([], c, "end" :: ts)
  | fuel + 1, c, ts =>
    let (l, ts) := splitLabel ts
    match step N fuel c ts with
    | some (s, c', rest) =>
      (c'.labelAs l (some (c'.next - 1))).bind fun c' =>
        (redItems N goal scope fuel c' rest).map fun (items, c'', rest) =>
          (.step s :: items, c'', rest)
    | none => none

/-- Variables up to `;`, and the rest after it. -/
@[expose] def varList (N : Names) : List String → Option (List ℕ × List String)
  | ";" :: ts => some ([], ts)
  | t :: ts => (N.var? t).bind fun v => (varList N ts).map fun (vs, rest) => (v :: vs, rest)
  | [] => none

/-- The end `end [kw];` of a section, and the rest after it. -/
@[expose] def endOf (kw : String) : List String → Option (List String)
  | "end" :: ";" :: ts => some ts
  | "end" :: k :: ";" :: ts => if k == kw then some ts else none
  | _ => none

/-- The constraints of a `def` section, each ended by `;`, up to its `end`. -/
@[expose] def defConstrs (N : Names) : ℕ → List String → Option (List PBConstr × List String)
  | 0, _ => none
  | _ + 1, "end" :: ts => some ([], "end" :: ts)
  | fuel + 1, ts =>
    match geq N ts with
    | some (c, ";" :: rest) => (defConstrs N fuel rest).map fun (cs, rest) => (c :: cs, rest)
    | _ => none

/-- A `proof … qed [proof] [: id];` block of a transitivity or reflexivity proof, numbered from
`next`, with labels of its own (as in `order_proof` of VeriPB 3.0.2's parser); with the next
number after it. -/
@[expose] def orderProof (N : Names) (fuel next : ℕ) :
    List String → Option ((OrderProof × ℕ) × List String)
  | "proof" :: ts =>
    (redItems N (fun _ => 1) 0 fuel ⟨[], next, [], (0, 0)⟩ ts).bind fun (items, c, rest) =>
      (qedOpt c rest).map fun (q, rest) => ((⟨items, q⟩, c.next), rest)
  | _ => none

/-- The witness and optional subproof after the first `:` of `red`, `dom` and a checked `delc`:
`ω;`, or `ω : subproof … qed [label] [: n];`, with the subproof's items and closing
contradiction, numbered from `c` after `¬C`, and the numbering after it. The premises of the
goal `g` take `goal g` numbers, and those of a scope `scope` numbers. -/
@[expose] def witnessTail (N : Names) (goal : GoalId → ℕ) (scope fuel : ℕ) (c : Numbering)
    (ts : List String) :
    Option ((Witness × Option (List RedItem) × Option ℕ) × Numbering × List String) :=
  match witness N ts with
  | some (ω, ";" :: rest) => some ((ω, none, none), c, rest)
  | some (ω, ":" :: "subproof" :: rest) =>
    (redItems N goal scope fuel (c.skip 1) rest).bind fun (items, c', rest) =>
      (qedOpt c' rest).map fun (q, rest) => ((ω, some items, q), c', rest)
  | _ => none

/-- The optional subproof after the constraint or objective of `obju`, `preserved_add` and
`preserved_rm`: `;`, or `: subproof … qed [label];`, with no closing contradiction, numbered from
`c`, and the numbering after it. -/
@[expose] def subproofTail (label : String) (N : Names) (fuel : ℕ) (c : Numbering) :
    List String → Option (Option (List RedItem) × Numbering × List String)
  | ";" :: rest => some (none, c, rest)
  | ":" :: "subproof" :: rest =>
    (redItems N (fun _ => 1) 0 fuel c rest).bind fun (items, c', rest) =>
      match rest with
      | "qed" :: ";" :: rest => some (some items, c', rest)
      | "qed" :: k :: ";" :: rest => if k == label then some (some items, c', rest) else none
      | _ => none
  | _ => none

/-- The `vars` section of an order (§5.3): `left u;`, `right v;` and an optional `aux a;`, with
`a` possibly empty, then `end [vars];`. -/
@[expose] def orderVars (N : Names) (ts : List String) :
    Option ((List ℕ × List ℕ × List ℕ) × List String) := do
  let ("vars" :: "left" :: ts) := ts | none
  let (u, ts) ← varList N ts
  let ("right" :: ts) := ts | none
  let (v, ts) ← varList N ts
  let (a, ts) ← match ts with
    | "aux" :: ts => varList N ts
    | ts => some ([], ts)
  let ts ← endOf "vars" ts
  pure ((u, v, a), ts)

/-- The lines of a `spec` section of `def_order` (§5.3), up to its `end`, numbered by `c`:
`[@l] red C : ω : subproof … qed [: n];`, the constraint and its justification. As in CakePB's
parser, each line needs its subproof, possibly empty; `red C : ω;` is rejected. -/
@[expose] def specLines (N : Names) : ℕ → Numbering → List String →
    Option (List (PBConstr × SpecStep) × List String)
  | 0, _, _ => none
  | _ + 1, _, "end" :: ts => some ([], "end" :: ts)
  | fuel + 1, c, ts =>
    match splitLabel ts with
    | (l, "red" :: ts) =>
      match geq N ts with
      | some (d, ":" :: rest) =>
        (witnessTail N (fun _ => 1) 0 fuel c rest).bind fun ((ω, sub, q), c', rest) =>
          if sub.isSome then
            (c'.labelAs l (some c'.next)).bind fun c'' =>
              (specLines N fuel (c''.skip 1) rest).map fun (ls, rest) =>
                ((d, ⟨ω, sub, q⟩) :: ls, rest)
          else none
      | _ => none
    | _ => none

/-- The body of `def_order name`, after its name (§5.3): the `vars` section, an optional `spec`
section, the `def` section, the `transitivity` section with its `fresh_right` variables, the
`fresh_aux_1` and `fresh_aux_2` variables if any, and its proof, an optional `reflexivity`
section, and `end [def_order];`. The specification, the transitivity proof and the reflexivity
proof are numbered as `Cslib.Logic.PL.VeriPB.Order.defCheck` numbers them, each with labels of
its own, as in VeriPB 3.0.2. -/
@[expose] def defOrderBody (N : Names) (fuel : ℕ) (ts : List String) :
    Option ((Order × List SpecStep × TransVars × OrderProof × OrderProof) × List String) := do
  let ((u, v, a), ts) ← orderVars N ts
  let (spec, ts) ← match ts with
    | "spec" :: ts => do
      let (ls, ts) ← specLines N fuel ⟨[], 1, [], (0, 0)⟩ ts
      let ts ← endOf "spec" ts
      pure (ls, ts)
    | ts => pure ([], ts)
  let ("def" :: ts) := ts | none
  let (defn, ts) ← defConstrs N fuel ts
  let ts ← endOf "def" ts
  let ("transitivity" :: "vars" :: "fresh_right" :: ts) := ts | none
  let (w, ts) ← varList N ts
  let (b, c, ts) ← match ts with
    | "fresh_aux_1" :: ts => do
      let (b, ts) ← varList N ts
      let ("fresh_aux_2" :: ts) := ts | none
      let (c, ts) ← varList N ts
      pure (b, c, ts)
    | ts => pure ([], [], ts)
  let ts ← endOf "vars" ts
  -- The premises of the transitivity proof are three instances of the specification and two of
  -- the definition, and those of the reflexivity proof one of the specification.
  let ((tp, n), ts) ← orderProof N fuel (3 * spec.length + 2 * defn.length + 1) ts
  let ts ← endOf "transitivity" ts
  let (rp, ts) ← match ts with
    | "reflexivity" :: ts => do
      let ((rp, _), ts) ← orderProof N fuel (n + spec.length) ts
      let ts ← endOf "reflexivity" ts
      pure (rp, ts)
    | ts => pure (⟨[], none⟩, ts)
  let ts ← endOf "def_order" ts
  pure ((⟨u, v, a, spec.map (·.1), defn⟩, spec.map (·.2), ⟨w, b, c⟩, tp, rp), ts)

/-- The body of `eord_def name`, after its name (§5.11.3): the `vars` section, an optional `spec`
section of constraints, the `def` section, and `end [eord_def];`. -/
@[expose] def eordDefBody (N : Names) (fuel : ℕ) (ts : List String) :
    Option (Order × List String) := do
  let ((u, v, a), ts) ← orderVars N ts
  let (spec, ts) ← match ts with
    | "spec" :: ts => do
      let (cs, ts) ← defConstrs N fuel ts
      let ts ← endOf "spec" ts
      pure (cs, ts)
    | ts => pure ([], ts)
  let ("def" :: ts) := ts | none
  let (defn, ts) ← defConstrs N fuel ts
  let ts ← endOf "def" ts
  let ts ← endOf "eord_def" ts
  pure (⟨u, v, a, spec, defn⟩, ts)

/-- The number of premises of each goal of `dom` with an order whose definition has `d`
constraints: `d` for the negated order `#d + 1`, and one for the others
(`Cslib.Logic.PL.VeriPB.domHashPremises`). -/
@[expose] def domGoal (d : ℕ) : GoalId → ℕ
  | .hash k => if k == d + 1 then d else 1
  | .db _ => 1

/-- A top-level step: a `red` or `dom` step, an order definition or loading, a deletion, `core id`,
`strengthening_to_core`, solution logging, or an implicational step. These steps other than the
implicational ones are top-level only: subproof scopes are specified in §5.5 of the format
documentation, the orders in §5.3, `core id` in §5.1,
strengthening-to-core mode in §5.6, and the kernel deletions in §5.7.1. A checked deletion
`delc id : ω [: subproof … qed [delc] [: n]];` deletes one constraint. Numbered by `c`, with the
number of the constraint that a label before the step names, if any, and the numbering after it:
the constraint the step adds, or the constraint `j` of `e C : j`, as in VeriPB 3.0.2 (§5.11.1). -/
@[expose] def topStep (N : Names) (fuel : ℕ) (c : Numbering) :
    List String → Option (List TopStep × Option ℕ × Numbering × List String)
  | k@"red" :: ts | k@"dom" :: ts =>
    let mk := if k == "red" then TopStep.red else TopStep.dom
    let goal : GoalId → ℕ := if k == "red" then fun _ => 1 else domGoal c.loaded.2
    match geq N ts with
    | some (d, ";" :: rest) => some ([mk d [] none none], some c.next, c.skip 1, rest)
    | some (d, ":" :: rest) =>
      (witnessTail N goal c.loaded.1 fuel c rest).map fun ((ω, sub, q), c', rest) =>
        ([mk d ω sub q], some c'.next, c'.skip 1, rest)
    | _ => none
  | "def_order" :: name :: ts =>
    (defOrderBody N fuel ts).map fun ((O, sp, w, tp, rp), rest) =>
      ([.defOrder name O sp w tp rp], none,
        { c with orders := (name, O.spec.length, O.defn.length) :: c.orders }, rest)
  | "eord_def" :: name :: ts =>
    (eordDefBody N fuel ts).map fun (O, rest) => ([.eordDef name O], none, c, rest)
  | "eord_loaded" :: name :: ts =>
    match lits N ts with
    | some (z, ";" :: rest) => some ([.eordLoaded name z], none, c, rest)
    | _ => none
  | "load_order" :: ";" :: rest => some ([.unloadOrder], none, { c with loaded := (0, 0) }, rest)
  | "load_order" :: name :: ts =>
    match lits N ts with
    | some (z, ";" :: rest) =>
      some ([.loadOrder name z], none,
        { c with loaded := (c.orders.lookup name).getD (0, 0) }, rest)
    | _ => none
  | "deld" :: ts =>
    match ids c ts with
    | some (ns, ";" :: rest) => some ([.deld ns], none, c, rest)
    | _ => none
  | "delc" :: n :: ":" :: ts =>
    (c.ref? n).bind fun i =>
      (witnessTail N (fun _ => 1) c.loaded.1 fuel c ts).map fun ((ω, sub, q), c', rest) =>
        ([.delcChecked i ω sub q], none, c', rest)
  | "delc" :: ts =>
    match ids c ts with
    | some (ns, ";" :: rest) => some ([.delc ns], none, c, rest)
    | _ => none
  | "del" :: "id" :: ts =>
    match ids c ts with
    | some (ns, ";" :: rest) => some ([.step (.del ns)], none, c, rest)
    | _ => none
  | "strengthening_to_core" :: "on" :: ";" :: rest =>
    some ([.strengthenToCore true], none, c, rest)
  | "strengthening_to_core" :: "off" :: ";" :: rest =>
    some ([.strengthenToCore false], none, c, rest)
  | "sol" :: ts =>
    match lits N ts with
    | some (ρ, ";" :: rest) => some ([.sol ρ], none, c, rest)
    | _ => none
  | "solx" :: ts =>
    match shrunkLits N ts with
    | some ((ρ, S), ";" :: rest) => some ([.solx ρ S], some c.next, c.skip 1, rest)
    | _ => none
  | "soli" :: ts =>
    match lits N ts with
    | some (ρ, ";" :: rest) => some ([.soli ρ], some c.next, c.skip 1, rest)
    | _ => none
  | "obji" :: v :: ";" :: rest => (int? v).map fun v => ([.obji v], some c.next, c.skip 1, rest)
  | "obju" :: kind :: ts =>
    (if kind == "new" then some false else if kind == "diff" then some true else none).bind
      fun diff =>
        (objTerms N.lit? ts).bind fun (g, rest) =>
          (subproofTail "obju" N fuel c rest).map fun (sub, c', rest) =>
            ([.obju diff g sub], none, c', rest)
  | k@"preserved_add" :: x :: ":" :: ts | k@"preserved_rm" :: x :: ":" :: ts =>
    (N.var? x).bind fun v =>
      (geq N ts).bind fun (d, rest) =>
        (subproofTail k N fuel c rest).map fun (sub, c', rest) =>
          ([.presChange (k == "preserved_add") v d sub], none, c', rest)
  | "epreserved" :: ts => (varList N ts).map fun (vs, rest) => ([.epreserved vs], none, c, rest)
  | "e" :: ts =>
    match geq N ts with
    | some (d, ":" :: n :: ";" :: rest) =>
      (c.ref? n).map fun j => ([.econstr d j], some j, c, rest)
    | _ => none
  | "core" :: "id" :: ts =>
    match ids c ts with
    | some (ns, ";" :: rest) => some ([.core ns], none, c, rest)
    | _ => none
  | ts => (step N fuel c ts).map fun (s, c', rest) => ([.step s], some (c'.next - 1), c', rest)

/-- The top-level steps, each with an optional label, up to `output`; with the numbering after
them. -/
@[expose] def topSteps (N : Names) :
    ℕ → Numbering → List String → Option (List TopStep × Numbering × List String)
  | 0, _, _ => none
  | _ + 1, c, "output" :: ts => some ([], c, "output" :: ts)
  | fuel + 1, c, ts =>
    let (l, ts) := splitLabel ts
    (topStep N fuel c ts).bind fun (ss, n, c', rest) =>
      (c'.labelAs l n).bind fun c' =>
        (topSteps N fuel c' rest).map fun (ss', c'', rest) => (ss ++ ss', c'', rest)

/-- A bound of `BOUNDS`: an integer, or `INF` as `none`. -/
@[expose] def bound? (t : String) : Option (Option ℤ) :=
  if t == "INF" then some none else (int? t).map some

/-- An optional assignment `: ρ` at the end of a conclusion, up to the final `;`. -/
@[expose] def asgOpt (N : Names) : List String → Option (Option (List (Literal ℕ)))
  | [";"] => some none
  | ":" :: ts =>
    match lits N ts with
    | some (ρ, [";"]) => some (some ρ)
    | _ => none
  | _ => none

/-- The conclusion section, after `conclusion`, with the labels of `c`: `UNSAT : id`,
`SAT [: ρ]`, `BOUNDS lb : id ub [: ρ]` or `NONE` (§4.3). -/
@[expose] def conclusion (N : Names) (c : Numbering) : List String → Option Conclusion
  | ["UNSAT", ":", q, ";"] => (c.ref? q).map .unsat
  | ["NONE", ";"] => some .noClaim
  | ["ENUMERATION_PARTIAL", n, ";"] => (nat? n).map .enumPartial
  | ["ENUMERATION_COMPLETE", n, ":", q, ";"] =>
    (nat? n).bind fun n => (c.ref? q).map (.enumComplete n)
  | "SAT" :: ts => (asgOpt N ts).map .sat
  | "BOUNDS" :: lb :: ":" :: q :: ub :: ts =>
    (bound? lb).bind fun lb => (c.ref? q).bind fun q => (bound? ub).bind fun ub =>
      (asgOpt N ts).map (.bounds lb q ub ·)
  | _ => none

/-- An output guarantee other than `NONE` (§4.2). -/
@[expose] def guarantee? : String → Option Guarantee
  | "DERIVABLE" => some .derivable
  | "EQUISATISFIABLE" => some .equisatisfiable
  | "EQUIOPTIMAL" => some .equioptimal
  | "EQUIENUMERABLE" => some .equienumerable
  | _ => none

/-- An output section after `output`, up to its `;`: `NONE`, or a guarantee with `FILE`
(`true`) or `IMPLICIT` (`false`), and the rest. -/
@[expose] def outputSection : List String → Option (Option (Guarantee × Bool) × List String)
  | "NONE" :: ";" :: rest => some (none, rest)
  | g :: k :: ";" :: rest =>
    (guarantee? g).bind fun g =>
      if k == "FILE" then some (some (g, true), rest)
      else if k == "IMPLICIT" then some (some (g, false), rest)
      else none
  | _ => none

/-- A proof given as tokens, read with the names `N`, for a formula with `m` constraints labelled
by `L`, the most recent first: the proof and its output section, `none` for `output NONE;`. -/
@[expose] def proofIn (m : ℕ) (N : Names) (L : List (String × ℕ)) (ts : List String) :
    Option (RedProof × Option (Guarantee × Bool)) :=
  match ts with
  | "pseudo-Boolean" :: "proof" :: "version" :: "3.0" :: rest =>
    let rest := match rest with
      | "f" :: n :: ";" :: rest => if nat? n == some m then some rest else none
      | rest => some rest
    rest.bind fun rest =>
      match topSteps N (ts.length + 1) ⟨L, m + 1, [], (0, 0)⟩ rest with
      | some (ss, c, "output" :: rest) =>
        match outputSection rest with
        | some (out, "conclusion" :: rest) =>
          match rest.reverse with
          | ";" :: "proof" :: "pseudo-Boolean" :: "end" :: concl =>
            (conclusion N c concl.reverse).map fun k => (⟨ss, k⟩, out)
          | _ => none
        | _ => none
      | _ => none
  | _ => none

end ProofParser

/-- **A proof** in the supported fragment (kernel proofs, with `f N;` optional and constraint
labels) with the output section `output NONE;`, for a formula with `m` constraints over the
variables below `nvars`, named by their standard names. -/
@[expose] def parseProof (m nvars : ℕ) (s : String) : Option RedProof :=
  match ProofParser.proofIn m ((⟨[], nvars⟩ : Names).extend (tokens s)) [] (tokens s) with
  | some (P, none) => some P
  | _ => none

/-- Kernel-checked regression tests verifying `ProofParser.endScope` accepts unnamed or matching
scope closers and rejects mismatched or unrecognized named scope closers. -/
private example :
    ProofParser.endScope "geq" ["end", ";", "qed", ";"] = some ["qed", ";"] ∧
    ProofParser.endScope "geq" ["end", "scope", ";", "qed", ";"] = some ["qed", ";"] ∧
    ProofParser.endScope "geq" ["end", "scope", "geq", ";", "qed", ";"] = some ["qed", ";"] ∧
    ProofParser.endScope "leq" ["end", "scope", "leq", ";", "qed", ";"] = some ["qed", ";"] ∧
    ProofParser.endScope "geq" ["end", "scope", "leq", ";", "qed", ";"] = none ∧
    ProofParser.endScope "leq" ["end", "scope", "geq", ";", "qed", ";"] = none ∧
    ProofParser.endScope "geq" ["end", "scope", "bogus", ";", "qed", ";"] = none := by
  decide

end Cslib.Logic.PL.VeriPB.Text

end
