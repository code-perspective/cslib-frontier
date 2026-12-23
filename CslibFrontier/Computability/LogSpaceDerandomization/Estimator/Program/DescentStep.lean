/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTourBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsNums
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourEdge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The step of the descent tour as a procedure

The edge procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.edgeHyp`) calls a
*step procedure* that makes the forward step of the tour on the state held in the global
registers. For the descent of a position (`PositionDescent`) this file gives that procedure.

The node lives in one global register, packed (`Turing.CounterProgram.WithCalls.Tour.pack`) in
front of its encoding `PositionDescent.Node.enc`: a start is encoded by `0`, so that it is stored
by one expression in its port, and every other node by the list of its numbers
(`Turing.CounterProgram.WithCalls.Nums.enc`): a tag, its own numbers, and the numbers of its
records. The packing is injective. The procedure reads the node by primitives, and makes the
parts of the step that depend on the rows by calls of *row procedures*, assumed at their numbers
(`PositionDescent.RowHyp`): the start test, the route of a group, the child of a line, the move of
a line and the final map with the terminal test.

**The frame discipline.** No record crosses a call. A row procedure is called with the node in its
register and gets only the numbers of the node that name its group and line (`[ℓ, o]` or
`[ℓ, e]`); it reads the records from the node register itself, and must restore that register.
Before a call the step clears the node from its local registers, and afterwards it reads the node
again from its register (`PositionDescent.rowCall`, `PositionDescent.tRowCall`). So while it calls
a row procedure, each local register holds only a number passed to it, a tag or a token
(`PositionDescent.sCall`): the frame is linear in the digits of the group of the call, and the
records are paid once, in the node register, however deep the calls nest. The numbers of the next
node enter after the last call, so they cost width but no budget. The budget of the step is that
frame plus the budget of the row procedure that it calls (`PositionDescent.stepNeed`).

## Main definitions

* `PositionDescent.Node.enc`: the encoding of a node.
* `PositionDescent.RowHyp`: the hypotheses on the row procedures.
* `PositionDescent.rowCall`: a call of a row procedure that keeps no record in its frame.
* `PositionDescent.stepBody`: the step procedure.

## Main results

* `PositionDescent.pk_injective`: the packing of the nodes is injective.
* `PositionDescent.tRowCall`: a call of a row procedure keeps the local registers other than the
  value, with only the numbers it passes in its frame.

That the step procedure makes the step of the tour is proved in a separate file, case by case.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] getD_write_self
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace PositionDescent

/-! ### The encoding of the nodes -/

/-- The numbers of a list of records. -/
def recNums : List Record → List ℕ
  | [] => []
  | r :: rs => r.code :: r.term :: r.token :: recNums rs

/-- The numbers of a node: a tag, its own numbers, and the numbers of its records. -/
def Node.nums : Node → List ℕ
  | .start i => [0, i]
  | .walk rs ℓ o => 1 :: ℓ :: o :: recNums rs
  | .chosen rs ℓ e => 2 :: ℓ :: e :: recNums rs
  | .arrived rs r => 3 :: r.code :: r.term :: r.token :: recNums rs
  | .done rs => 4 :: recNums rs
  | .pop rs ℓ n => 5 :: ℓ :: n :: recNums rs

/-- The encoding of a node: `0` for a start, else the encoding of its numbers. -/
def Node.enc (k : Node) : ℕ :=
  match k with
  | .start _ => 0
  | _ => Nums.enc k.nums

/-- The encoding of the records. -/
def recEnc (rs : List Record) : ℕ := Nums.enc (recNums rs)

theorem recNums_injective : Function.Injective recNums := by
  intro rs rs' h
  induction rs generalizing rs' with
  | nil => cases rs' with
    | nil => rfl
    | cons r rs' => simp [recNums] at h
  | cons r rs ih => cases rs' with
    | nil => simp [recNums] at h
    | cons r' rs' =>
      simp only [recNums, List.cons.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      rw [ih h₄]
      cases r
      cases r'
      simp_all

theorem recEnc_eq_zero {rs : List Record} : recEnc rs = 0 ↔ rs = [] := by
  unfold recEnc
  rw [Nums.enc_eq_zero]
  cases rs <;> simp [recNums]

theorem Record.eq_iff {r r' : Record} :
    r = r' ↔ r.code = r'.code ∧ r.term = r'.term ∧ r.token = r'.token := by
  cases r
  cases r'
  simp

theorem Node.nums_injective : Function.Injective Node.nums := by
  intro k k' h
  cases k <;> cases k' <;>
    simp only [Node.nums, List.cons.injEq, recNums_injective.eq_iff, reduceCtorEq, false_and,
      Nat.succ.injEq, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, Node.start.injEq,
      Node.walk.injEq, Node.chosen.injEq, Node.arrived.injEq, Node.done.injEq,
      Node.pop.injEq, Record.eq_iff] at h ⊢ <;> (try omega) <;> simp_all

variable {ρ σ : Type} (D : PositionDescent ρ σ) (root : ρ)

/-- The value of the node register, with radix `B`. -/
noncomputable abbrev pk (B : ℕ) : Node → ℕ := pack (D.tour root) port Node.enc B

variable {D root}

theorem pk_start (B i : ℕ) : D.pk root B (.start i) = B * (B * (2 * i)) := by
  simp [pack, tour, port, Node.enc, idx]

/-- The packing of a node other than a start, with the code of its candidates `c`, its index `i`
and finality `f`. -/
theorem pk_eq {B : ℕ} {k : Node} {c i f : ℕ} (hk : ∀ j, k ≠ .start j) (hc : nc k + 1 = c)
    (hi : idx k = i) (hf : ((D.tour root).final k).toNat = f) :
    D.pk root B k = c + B * (i + B * (f + 2 * (B * Nums.enc k.nums))) := by
  have hm : (D.tour root).mark k = false := by
    cases k <;> first | rfl | exact absurd rfl (hk _)
  have hp : port k = 0 := by
    cases k <;> first | rfl | exact absurd rfl (hk _)
  have he : Node.enc k = Nums.enc k.nums := by
    cases k <;> first | rfl | exact absurd rfl (hk _)
  simp only [pack, hm, Bool.false_eq_true, ↓reduceIte, hp, he, zero_add, ← hf, ← hi, ← hc]
  rfl

private theorem code_lt {B : ℕ} (hB : 7 ≤ B) (k : Node) :
    (if (D.tour root).mark k then 0 else (D.tour root).nc k + 1) < B := by
  have : nc k ≤ 5 := by cases k <;> simp [nc]
  split
  · omega
  · change nc k + 1 < B
    omega

private theorem idx_lt {B : ℕ} (hB : 7 ≤ B) (k : Node) : (D.tour root).idx k < B := by
  have : idx k ≤ 4 := by
    cases k <;> simp only [idx] <;> try omega
    split_ifs <;> omega
  exact lt_of_le_of_lt this (by omega)

/-- **The packing of the nodes is injective** for a radix of at least `7`. -/
theorem pk_injective {B : ℕ} (hB : 7 ≤ B) : Function.Injective (D.pk root B) := by
  intro k k' h
  have key : ∀ k, D.pk root B k / B / B / 2 = port k + B * Node.enc k := fun k => by
    rw [pack_div_div (code_lt hB k) (idx_lt hB k)]
    have := Bool.toNat_le ((D.tour root).final k)
    omega
  have hc := pack_mod (port := port) (enc := Node.enc) (code_lt (D := D) (root := root) hB k)
  have hc' := pack_mod (port := port) (enc := Node.enc) (code_lt (D := D) (root := root) hB k')
  have hx : port k + B * Node.enc k = port k' + B * Node.enc k' := by rw [← key k, ← key k', h]
  simp only [pk] at h
  rw [h, hc'] at hc
  have hs : ∀ k : Node, (∃ i, k = .start i) ∨ ((D.tour root).mark k = false ∧ port k = 0 ∧
      Node.enc k = Nums.enc k.nums) := by
    intro k
    cases k <;> simp [tour, port, Node.enc]
  rcases hs k with ⟨i, rfl⟩ | ⟨hm, hp, he⟩ <;> rcases hs k' with ⟨i', rfl⟩ | ⟨hm', hp', he'⟩
  · simp only [port, Node.enc, mul_zero, add_zero] at hx
    rw [hx]
  · rw [hm', show (D.tour root).mark (.start i) = true from rfl] at hc
    simp at hc
  · rw [hm, show (D.tour root).mark (.start i') = true from rfl] at hc
    simp at hc
  · rw [hp, hp', he, he', zero_add, zero_add] at hx
    exact Node.nums_injective (Nums.enc_injective (Nat.eq_of_mul_eq_mul_left (by omega) hx))

/-- A start packs to a multiple of `B`. -/
theorem pk_start_mod (B i : ℕ) : D.pk root B (.start i) % B = 0 := by
  rw [pk_start, Nat.mul_mod_right]

/-- A node other than a start packs to its number of predecessor candidates plus one modulo `B`,
and to the encoding of its numbers when divided by `2 * B * B * B`. -/
theorem pk_mod_div {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) :
    D.pk root B k % B = nc k + 1 ∧ D.pk root B k / (2 * B * B * B) = Nums.enc k.nums := by
  have hc : nc k + 1 < B := by
    have : nc k ≤ 5 := by cases k <;> simp [nc]
    omega
  have hi := idx_lt (D := D) (root := root) hB k
  have hf := Bool.toNat_le ((D.tour root).final k)
  rw [pk_eq hk rfl rfl rfl]
  set E := Nums.enc k.nums
  set i := idx k
  set f := ((D.tour root).final k).toNat
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · have hlow : nc k + 1 + B * i + B * B * f < 2 * B * B * B := by
      have h1 := Nat.mul_le_mul_left B (show i + 1 ≤ B from hi)
      rw [mul_add, mul_one] at h1
      have h2 : B * B * f ≤ B * B * 1 := Nat.mul_le_mul_left (B * B) hf
      have h3 : 2 * (B * B) ≤ 2 * B * B * B := by nlinarith
      omega
    rw [show nc k + 1 + B * (i + B * (f + 2 * (B * E))) =
      (nc k + 1 + B * i + B * B * f) + 2 * B * B * B * E by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]

/-- The encoding of the numbers of a node other than a start is at most its packing. -/
theorem enc_le_pk {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) :
    Nums.enc k.nums ≤ D.pk root B k := by
  rw [pk_eq hk rfl rfl rfl]
  set E := Nums.enc k.nums
  have h1 : E ≤ B * E := Nat.le_mul_of_pos_left E (by omega)
  have h2 : B * E ≤ B * (B * E) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : B * (B * E) ≤ B * (idx k + B * (((D.tour root).final k).toNat + 2 * (B * E))) :=
    Nat.mul_le_mul_left B (by nlinarith)
  omega

/-- The numbers of a node other than a start after its first `j` are at most its packing. -/
theorem drop_enc_le_pk {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) (j : ℕ) :
    Nums.drop j (Nums.enc k.nums) ≤ D.pk root B k :=
  (Nums.drop_le _ _).trans (enc_le_pk hB hk)

/-- The records of a node are at most its packing. -/
theorem recEnc_le_pk {B : ℕ} (hB : 7 ≤ B) {k : Node} : recEnc k.records ≤ D.pk root B k := by
  by_cases hk : ∀ j, k ≠ .start j
  · cases k with
    | start j => exact absurd rfl (hk j)
    | walk | chosen | pop =>
      simpa [Node.nums, Node.records, Nums.enc, recEnc] using drop_enc_le_pk hB hk 3
    | arrived => simpa [Node.nums, Node.records, Nums.enc, recEnc] using drop_enc_le_pk hB hk 4
    | done => simpa [Node.nums, Node.records, Nums.enc, recEnc] using drop_enc_le_pk hB hk 1
  · obtain ⟨j, rfl⟩ := not_forall_not.mp hk
    simp [Node.records, recEnc, recNums, Nums.enc]

/-! ### The row procedures -/

variable (D root)

/-- The value of a route: `0` for none, `2 * o + 1` for a number `o` of the list before the
group, `2 * e + 2` for a term `e`. -/
def routeCode : Option (ℕ ⊕ ℕ) → ℕ
  | none => 0
  | some (.inl o) => 2 * o + 1
  | some (.inr e) => 2 * e + 2

/-- The value of the child of a line: `0` for no line, `1` for a leaf, and `q + 2` for a child
row entered at a port `q` below the bound of its first group (else `0`). -/
def childCode : Option (DescentLine ρ σ) → ℕ
  | none => 0
  | some l => match l.child with
    | none => 1
    | some (c, q) => if q < D.ordinals c 0 then q + 2 else 0

/-- The end of a row procedure that may move the cursor: either it moved the cursor to `y` and
restored the node register, and the value is one more than the token `u`, or nothing changed and
the value is `0`. -/
def Moved (Rb' : List ℕ → σ → Prop) (node : ℕ) (g g' : List ℕ) (v : ℕ) : Option (ℕ × σ) → Prop
  | none => g' = g ∧ v = 0
  | some (u, y) => Rb' g' y ∧ g'.getD node 0 = g.getD node 0 ∧ v = u + 1

/-- A call of procedure `p` on the arguments `args` meets the specification `S` within the
budget `n`, and its postcondition gives `Q`. -/
def Call (S : Spec) (P : WithCalls) (w : List Bool) (W G p : ℕ) (g args : List ℕ) (n : ℕ)
    (Q : List ℕ → ℕ → Prop) : Prop :=
  S.HoldsAt P w W G p g args ∧ S.pre p g args ∧ S.need p g args ≤ n ∧
    ∀ g' v, S.post p g args g' v → Q g' v

/-- The numbers of the procedures and primitives that the step and predecessor procedures use. -/
structure DescentIdx extends EdgeIdx where
  /-- The start test, on `[i]`. -/
  admits : ℕ
  /-- The route of a group, on `[ℓ, o]`. -/
  route : ℕ
  /-- The child of a line, on `[ℓ, e]`. -/
  child : ℕ
  /-- The move of a line, on `[ℓ, e]`. -/
  up : ℕ
  /-- The final map and terminal test of a line, on `[ℓ, e]`. -/
  close : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.nth`. -/
  nth : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.drop`. -/
  drop : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.cons`. -/
  cons : ℕ
  /-- A primitive that computes `Nat.pair`. -/
  pair : ℕ

/-- **The hypotheses on the row procedures of the step.** A row procedure is called at a legal
state held in the global registers, with the node in its register (packed with base `B`), and
gets only the numbers of the node that name its group and line. It reads the records from the
node register itself, and restores that register: it meets its specification `S` within the
budget `nRow rs ℓ` at the records `rs` of its row and the group code `ℓ`, and ends as the descent
says: the start test, the route, the child of a line, the move of a line and the final map with
the terminal test. The start test reads no record, so it may be called with any node register,
at a port of the root, with global registers that fit. -/
structure RowHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (Lb : σ → Prop)
    (Rb' : List ℕ → σ → Prop) (a : DescentIdx) (B : ℕ) (nRow : List Record → ℕ → ℕ) : Prop where
  admits {g : List ℕ} {x : σ} {i : ℕ} : Rb' g x → Lb x → i < D.ports → width g ≤ G →
    Call S P w W G a.admits g [i] (nRow [] 0) fun g' v => g' = g ∧ v = (D.admits x i).toNat
  route {g : List ℕ} {x : σ} {rs : List Record} {ℓ o : ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, .walk rs ℓ o) → D.Legal root Lb (x, .walk rs ℓ o) →
    Call S P w W G a.route g [ℓ, o] (nRow rs ℓ) fun g' v =>
      g' = g ∧ v = routeCode ((D.row root rs).bind fun c => D.route c x ℓ o)
  child {g : List ℕ} {x : σ} {rs : List Record} {ℓ e : ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, .chosen rs ℓ e) → D.Legal root Lb (x, .chosen rs ℓ e) →
    Call S P w W G a.child g [ℓ, e] (nRow rs ℓ) fun g' v =>
      g' = g ∧ v = D.childCode (D.lineAt root rs ℓ e)
  up {g : List ℕ} {x : σ} {rs : List Record} {ℓ e : ℕ} :
    EdgeR Rb' a.node (D.pk root B) g (x, .chosen rs ℓ e) → D.Legal root Lb (x, .chosen rs ℓ e) →
    Call S P w W G a.up g [ℓ, e] (nRow rs ℓ) fun g' v =>
      Moved Rb' a.node g g' v ((D.lineAt root rs ℓ e).bind fun l => l.move.up l.port x)
  close {g : List ℕ} {x : σ} {rs : List Record} {r : Record} {k : Node} :
    k = .arrived rs r ∨ k = .done (r :: rs) → EdgeR Rb' a.node (D.pk root B) g (x, k) →
    D.Legal root Lb (x, k) →
    Call S P w W G a.close g [r.code, r.term] (nRow rs r.code) fun g' v =>
      Moved Rb' a.node g g' v (((D.lineAt root rs r.code r.term).bind fun l =>
        (l.post x).filter l.fits).map ((0, ·)))

/-! ### Bounds -/

/-- The bounds of a row at a group code and its neighbours. -/
def rowBnd (c : ρ) (ℓ : ℕ) : ℕ :=
  D.groups c + D.ordinals c (ℓ - 1) + D.ordinals c ℓ + D.ordinals c (ℓ + 1) + D.terms c (ℓ - 1) +
    D.terms c ℓ

/-- The bounds of the row of the records at a group code, or `0`. -/
def bndAt (rs : List Record) (ℓ : ℕ) : ℕ := (D.row root rs).elim 0 (D.rowBnd · ℓ)

/-- The bound of the first group of the child row of a line, or `0`. -/
def childBnd (rs : List Record) (ℓ e : ℕ) : ℕ :=
  ((D.lineAt root rs ℓ e).bind (·.child)).elim 0 fun c => D.ordinals c.1 0

/-- A bound on the numbers that the step or a predecessor step of a node introduces. -/
def bnd : Node → ℕ
  | .start _ => D.tokens + D.ports
  | .walk rs ℓ _ => D.tokens + D.bndAt root rs ℓ
  | .chosen rs ℓ e => D.tokens + D.bndAt root rs ℓ + D.childBnd root rs ℓ e
  | .arrived rs r => D.tokens + D.bndAt root rs r.code
  | .done [] => D.tokens
  | .done (r :: rs) => D.tokens + D.bndAt root rs r.code
  | .pop rs ℓ _ => D.tokens + D.bndAt root rs ℓ

/-- The binary digits of the numbers of a node that the step passes to a row procedure: its own
numbers, or those of its top record at an end. -/
def Node.callBits : Node → ℕ
  | .done (r :: _) => r.bits
  | k => k.own

/-- The binary digits of the local registers of the step and predecessor procedures at a node. -/
noncomputable def sz (B : ℕ) (k : Node) : ℕ :=
  Nat.size (D.pk root B k) + 16 * Nat.size (D.bnd root k) + 4 * Nat.size B + 64 + k.callBits

/-- The binary digits of each local register of the step procedure while it calls a row
procedure: the numbers that it passes, a tag, and a token. The node stays in its register, so the
frame of the call holds no record. -/
def sCall (k : Node) : ℕ := k.callBits + Nat.size D.tokens + 4

theorem tokens_le_bnd (k : Node) : D.tokens ≤ D.bnd root k := by
  cases k with
  | done rs => cases rs <;> simp [bnd]
  | _ =>
    simp only [bnd]
    omega

theorem sCall_le_sz (B : ℕ) (k : Node) : D.sCall k ≤ D.sz root B k := by
  have : Nat.size D.tokens ≤ Nat.size (D.bnd root k) := Nat.size_le_size (D.tokens_le_bnd root k)
  simp only [sCall, sz]
  omega

/-- The budget of the row procedure that the step calls at a node. -/
def stepNeed (nRow : List Record → ℕ → ℕ) : Node → ℕ
  | .start _ => nRow [] 0
  | .walk rs ℓ _ | .chosen rs ℓ _ => nRow rs ℓ
  | .arrived rs r | .done (r :: rs) => nRow rs r.code
  | _ => 0

/-! ### The step procedure -/

section Body

variable (a : DescentIdx) (B : ℕ)

/-- `1` if the value of `m` is at least `2`, else `0`. -/
def bigE (m : Expr) : Expr := .sub (.const 1) (.sub (.const 1) (.sub m (.const 1)))

/-- The index of a pop node with group code `ℓ` and digits `m`. -/
def popIdxE (ℓ m : Expr) : Expr :=
  .add (.mul (bigE m) (.mod m (.const 2)))
    (.mul (.sub (.const 1) (bigE m)) (.mul (.const 2) (.sub (.const 1) (.sub (.const 1) ℓ))))

/-- The packing of a node other than a start, from its code `c`, index `i`, finality `f` and
the encoding `E` of its numbers. -/
def packE (c i f E : Expr) : Expr :=
  .add c (.mul (.const B) (.add i (.mul (.const B) (.add f (.mul (.const 2) (.mul (.const B) E))))))

/-- Put the numbers `vs` in front of register `9`. -/
def pushAll : List Expr → Stmt
  | [] => .skip
  | v :: vs => .seq (pushAll vs) (.prim 9 a.cons [v, .reg 9])

/-- Store the node with numbers `vs` in front of the encoding `base` and the code `c`, index `i`
and finality `f`, and return `1`. -/
def build (vs : List Expr) (base c i f : Expr) : Stmt :=
  .seq (.assign 9 base) (.seq (pushAll a vs)
    (.seq (.store a.node (packE B c i f (.reg 9))) (.assign 0 (.const 1))))

/-- No step: the node register still holds the node; return `0`. -/
def noStep : Stmt := .assign 0 (.const 0)

/-- Clear the local registers that hold the node: its packing in `1`, its numbers in `2` and
its numbers without the tag in `4`. -/
def clearNode : Stmt :=
  .seq (.assign 1 (.const 0)) (.seq (.assign 2 (.const 0)) (.assign 4 (.const 0)))

/-- Read the node again from its register into the local registers `1`, `2` and `4`. -/
def reloadNode : Stmt :=
  .seq (.load 1 a.node) (.seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B))))
    (.prim 4 a.drop [.const 1, .reg 2]))

/-- **A call of a row procedure**: clear the node from the local registers, call procedure `p`
on `args` into register `i`, and read the node again from its register, which the row procedure
restores. So the frame of the call holds no record. -/
def rowCall (i p : ℕ) (args : List Expr) : Stmt :=
  .seq (clearNode) (.seq (.call i p args) (reloadNode a B))

/-- At a start: the start test. -/
def startStep : Stmt :=
  .seq (.assign 2 (.div (.reg 1) (.const (2 * B * B)))) (.seq (.assign 1 (.const 0))
    (.seq (.call 8 a.admits [.reg 2]) (.ite (.reg 8) (.const 1) noStep
      (build a B [.const 1, .const 0, .reg 2] (.const 0) (.const 2) (.const 0) (.const 0)))))

/-- At a walk node: the route of its group. -/
def walkStep : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.seq (rowCall a B 8 a.route [.reg 5, .reg 6]) (.seq (.prim 7 a.drop [.const 2, .reg 4])
      (.ite (.reg 8) (.const 1) noStep
        (.ite (.mod (.reg 8) (.const 2)) (.const 1)
          (build a B [.const 2, .reg 5, .div (.sub (.reg 8) (.const 2)) (.const 2)] (.reg 7)
            (.const 2) (.const 0) (.const 0))
          (build a B [.const 1, .add (.reg 5) (.const 1), .div (.reg 8) (.const 2)] (.reg 7)
            (.const 2) (.const 0) (.const 0)))))))

/-- After the move of the line of a chosen node: the child of the line, then the arrived node of
a leaf or the walk of the child row. -/
def childStep : Stmt :=
  .seq (rowCall a B 12 a.child [.reg 5, .reg 6]) (.seq (.prim 7 a.drop [.const 2, .reg 4])
    (.ite (.reg 12) (.const 2)
      (build a B [.const 3, .reg 5, .reg 6, .sub (.reg 8) (.const 1)] (.reg 7)
        (.const 2) (.const 3) (.const 0))
      (build a B [.const 1, .const 0, .sub (.reg 12) (.const 2), .reg 5, .reg 6,
        .sub (.reg 8) (.const 1)] (.reg 7) (.const 2) (.const 0) (.const 0))))

/-- At a chosen node: the move of its line, then its child. -/
def chosenStep : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.seq (rowCall a B 8 a.up [.reg 5, .reg 6]) (.ite (.reg 8) (.const 1) noStep
      (childStep a B))))

/-- Close the record with numbers in registers `5`, `6`, `7` in front of register `4`: the final
map and the terminal test, then the pop node over the records behind it. -/
def closeStep : Stmt :=
  .seq (rowCall a B 8 a.close [.reg 5, .reg 6]) (.ite (.reg 8) (.const 1) noStep
    (.seq (.prim 10 a.drop [.const 3, .reg 4]) (.seq (.prim 11 a.pair [.reg 6, .reg 7])
      (build a B [.const 5, .reg 5, .add (.reg 11) (.const 1)] (.reg 10) (.const 6)
        (popIdxE (.reg 5) (.add (.reg 11) (.const 1))) (.const 0)))))

/-- Read the record in front of register `4` into registers `5`, `6`, `7`, then run `st`. -/
def readRecord (st : Stmt) : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.seq (.prim 7 a.nth [.const 2, .reg 4]) st))

/-- At a pop node: the next digit, the next group code, or the end of the row. -/
def popStep : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.seq (.prim 7 a.drop [.const 2, .reg 4]) (.ite (.reg 6) (.const 2)
      (.ite (.reg 5) (.const 1)
        (build a B [.const 4] (.reg 7) (.const 2) (.const 4) (.sub (.const 1) (.reg 7)))
        (build a B [.const 5, .sub (.reg 5) (.const 1), .const 1] (.reg 7) (.const 6)
          (popIdxE (.sub (.reg 5) (.const 1)) (.const 1)) (.const 0)))
      (build a B [.const 5, .reg 5, .div (.reg 6) (.const 2)] (.reg 7) (.const 6)
        (popIdxE (.reg 5) (.div (.reg 6) (.const 2))) (.const 0)))))

/-- **The step procedure**: load the node, and dispatch on its tag. -/
def stepBody : Stmt :=
  .seq (.load 1 a.node) (.ite (.mod (.reg 1) (.const B)) (.const 1) (startStep a B)
    (.seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B))))
      (.seq (.prim 3 a.nth [.const 0, .reg 2]) (.seq (.prim 4 a.drop [.const 1, .reg 2])
        (.ite (.reg 3) (.const 2) (.ite (.reg 3) (.const 1) (.assign 0 (.const 0)) (walkStep a B))
          (.ite (.reg 3) (.const 3) (chosenStep a B)
            (.ite (.reg 3) (.const 4) (readRecord a (closeStep a B))
              (.ite (.reg 3) (.const 5)
                (.ite (.reg 4) (.const 1) (.assign 0 (.const 0))
                  (readRecord a (closeStep a B)))
                (.ite (.reg 3) (.const 6) (popStep a B) (.assign 0 (.const 0)))))))))))

end Body

/-- Primitive `q` of the program `P` computes `f` of its first two arguments. -/
abbrev PrimComputes (P : WithCalls) (q : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ z, (P.prim q).f z = f (z.1.getD 0 0) (z.1.getD 1 0)

/-! ### Runs from an exact start -/

section Exact

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {g r : List ℕ}
  {Q : List ℕ × List ℕ → Prop} {st : Stmt}

/-- The expression does not read register `9`. -/
def No9 (e : Expr) (r : List ℕ) : Prop := ∀ u, e.eval (write r 9 u) = e.eval r

/-- The encoding of the values of `vs` in front of `E`. -/
def consAll (vs : List ℕ) (E : ℕ) : ℕ := vs.foldr Nums.cons E

theorem tPushAll {a : DescentIdx} (hW : 16 * (2 * s + 1) ≤ W)
    (hcons : PrimComputes P a.cons Nums.cons) {vs : List Expr} {E : ℕ} (hg : width g ≤ G)
    (hr : Small 16 s r) (hev : ∀ v ∈ vs, No9 v r)
    (hb : ∀ j ≤ vs.length, consAll ((vs.drop j).map (·.eval r)) E < 2 ^ s) :
    P.Triple w W G n (· = (g, write r 9 E)) (pushAll a vs)
      (· = (g, write r 9 (consAll (vs.map (·.eval r)) E))) := by
  induction vs with
  | nil =>
    exact Triple.skip fun x hx => ⟨hx ▸ fits_of_small hW hg (hr.write (by omega)
      (by simpa [consAll] using hb 0 le_rfl)), by simp [hx, consAll]⟩
  | cons v vs ih =>
    refine Triple.seq (ih (fun u hu => hev u (List.mem_cons_of_mem _ hu))
      fun j hj => hb (j + 1) (by simp; omega)) (Triple.prim fun _ _ h => ?_)
    cases h
    have hX := hb 1 (by simp)
    have hY := hb 0 (by simp)
    simp only [List.drop_one, List.tail_cons, List.drop_zero, List.map_cons] at hX hY
    have hval : (P.prim a.cons).f ([v, .reg 9].map (·.eval (write r 9 (consAll
        (vs.map (·.eval r)) E))), w) = consAll (v.eval r :: vs.map (·.eval r)) E := by
      simp only [hcons, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, Expr.eval, getD_write_self, consAll, List.foldr_cons]
      rw [hev v List.mem_cons_self]
    rw [hval, write_write]
    exact ⟨fits_of_small hW hg (hr.write (by omega) hX), fits_of_small hW hg (hr.write (by omega)
      (by simpa [consAll] using hY)), rfl⟩

theorem tBuild {a : DescentIdx} {B : ℕ} (hW : 16 * (2 * s + 1) ≤ W) (hs : 0 < s)
    (hcons : PrimComputes P a.cons Nums.cons) {vs : List Expr} {base c i f : Expr}
    (hg : width g ≤ G) (hr : Small 16 s r) (hev : ∀ v ∈ vs, No9 v r) (hc : No9 c r) (hi : No9 i r)
    (hf : No9 f r)
    (hb : ∀ j ≤ vs.length, consAll ((vs.drop j).map (·.eval r)) (base.eval r) < 2 ^ s)
    {pkv : ℕ} (hpkv : c.eval r + B * (i.eval r + B * (f.eval r + 2 * (B *
      consAll (vs.map (·.eval r)) (base.eval r)))) = pkv)
    (hg' : width (write g a.node pkv) ≤ G)
    (hQ : Q (write g a.node pkv,
      write (write r 9 (consAll (vs.map (·.eval r)) (base.eval r))) 0 1)) :
    P.Triple w W G n (· = (g, r)) (build a B vs base c i f) Q := by
  set X := consAll (vs.map (·.eval r)) (base.eval r)
  have h0 : base.eval r < 2 ^ s := by simpa [consAll] using hb vs.length le_rfl
  have hX : X < 2 ^ s := by simpa using hb 0 (Nat.zero_le _)
  have he : (packE B c i f (.reg 9)).eval (write r 9 X) =
      pkv := by
    rw [← hpkv]
    simp [packE, hc _, hi _, hf _, X]
  refine Triple.assign_seq_of_small (c := 16) hW hg hr (by omega) h0 fun _ =>
    Triple.seq (tPushAll hW hcons hg hr hev hb)
    (Triple.store_seq_of_small (c := 16) hW hg (by rw [he]; exact hg') (hr.write (by omega) hX)
      (Triple.assign_of_small (c := 16) hW (by rw [he]; exact hg') (hr.write (by omega) hX)
        (by omega)
        (by simp; omega) fun _ => ?_))
  change Q (write g a.node ((packE B c i f (.reg 9)).eval (write r 9 X)), write (write r 9 X) 0 1)
  rw [he]
  exact hQ

theorem small_getD_lt {r : List ℕ} (h : Small 16 s r) (i : ℕ) : r.getD i 0 < 2 ^ s := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : r[i]? with
  | none => simp
  | some v => simpa using h.2 v (List.mem_of_getElem? hi)

theorem tNth {a : DescentIdx} (hW : 16 * (2 * s + 1) ≤ W) (hnth : PrimComputes P a.nth Nums.nth)
    {i j m : ℕ} (hg : width g ≤ G) (hr : Small 16 s r) (hi : i < 16)
    (k : Small 16 s (write r i (Nums.nth j (r.getD m 0))) →
      P.Triple w W G n (· = (g, write r i (Nums.nth j (r.getD m 0)))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i a.nth [.const j, .reg m]) st) Q := by
  have hv : (P.prim a.nth).f ([Expr.const j, .reg m].map (·.eval r), w) =
      Nums.nth j (r.getD m 0) := by simp [hnth]
  exact Triple.prim_seq_of_small (c := 16) hW hg hr hi
    (hv ▸ lt_of_le_of_lt (Nums.nth_le _ _) (small_getD_lt hr m)) (hv ▸ k)

theorem tDrop {a : DescentIdx} (hW : 16 * (2 * s + 1) ≤ W) (hdrop : PrimComputes P a.drop Nums.drop)
    {i j m : ℕ} (hg : width g ≤ G) (hr : Small 16 s r) (hi : i < 16)
    (k : Small 16 s (write r i (Nums.drop j (r.getD m 0))) →
      P.Triple w W G n (· = (g, write r i (Nums.drop j (r.getD m 0)))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i a.drop [.const j, .reg m]) st) Q := by
  have hv : (P.prim a.drop).f ([Expr.const j, .reg m].map (·.eval r), w) =
      Nums.drop j (r.getD m 0) := by simp [hdrop]
  exact Triple.prim_seq_of_small (c := 16) hW hg hr hi
    (hv ▸ lt_of_le_of_lt (Nums.drop_le _ _) (small_getD_lt hr m)) (hv ▸ k)

theorem tPair {a : DescentIdx} (hW : 16 * (2 * s + 1) ≤ W) (hpair : PrimComputes P a.pair Nat.pair)
    {i j m : ℕ} (hg : width g ≤ G) (hr : Small 16 s r) (hi : i < 16)
    (hv : Nat.pair (r.getD j 0) (r.getD m 0) < 2 ^ s)
    (k : Small 16 s (write r i (Nat.pair (r.getD j 0) (r.getD m 0))) →
      P.Triple w W G n (· = (g, write r i (Nat.pair (r.getD j 0) (r.getD m 0)))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i a.pair [.reg j, .reg m]) st) Q := by
  have he : (P.prim a.pair).f ([Expr.reg j, .reg m].map (·.eval r), w) =
      Nat.pair (r.getD j 0) (r.getD m 0) := by simp [hpair]
  exact Triple.prim_seq_of_small (c := 16) hW hg hr hi (he ▸ hv) (he ▸ k)

/-- A call charged with the registers bounded by `s`, continued with the registers bounded by
the larger `s'`. -/
theorem tCallC {S : Spec} {s' : ℕ} (hW : 16 * (2 * s' + 1) ≤ W) (hs : s ≤ s') {i p : ℕ}
    {args : List Expr} {vals : List ℕ} (hargs : args.map (·.eval r) = vals) {m : ℕ}
    {R : List ℕ → ℕ → Prop} (hC : Call S P w W G p g vals m R) (hg : width g ≤ G)
    (hr : Small 16 s r) (hn : 16 * (2 * s + 1) + 1 + m ≤ n) (hi : i < 16)
    (k : ∀ g' v, R g' v → width g' ≤ G ∧ v < 2 ^ s' ∧
      (Small 16 s' (write r i v) → P.Triple w W G n (· = (g', write r i v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (.call i p args) st) Q := by
  subst hargs
  have hW' : 16 * (2 * s + 1) ≤ W := le_trans (by omega) hW
  refine Triple.seq (post := Q) (mid := fun x => ∃ g' v, R g' v ∧ Small 16 s' x.2 ∧
      x = (g', write r i v)) (Spec.call_of_holdsAt (S := S) fun _ _ h => ?_) ?_
  · cases h
    refine ⟨fits_of_small hW' hg hr, hC.1, hC.2.1,
      by linarith [hr.width_le, hC.2.2.1], fun g' v hp => ?_⟩
    obtain ⟨hg', hv, -⟩ := k g' v (hC.2.2.2 g' v hp)
    have hr' := (hr.mono hs).write hi hv
    exact ⟨fits_of_small hW hg' hr', g', v, hC.2.2.2 g' v hp, hr', rfl⟩
  · rintro x ⟨g', v, hp, hs', rfl⟩
    exact (k g' v hp).2.2 hs' _ rfl

/-- The local registers of the step at a node packed as `pkv` with base `B`: the packing in `1`,
its numbers in `2`, the numbers without the tag in `4`, and numbers below `2 ^ s` elsewhere. -/
def NodeRegs (B pkv s : ℕ) (r : List ℕ) : Prop :=
  r.getD 1 0 = pkv ∧ r.getD 2 0 = pkv / (2 * B * B * B) ∧ r.getD 4 0 = Nums.drop 1 (r.getD 2 0) ∧
    4 < r.length ∧ ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 4 → r.getD j 0 < 2 ^ s

theorem NodeRegs.write {B pkv s : ℕ} {r : List ℕ} (h : NodeRegs B pkv s r) {j v : ℕ} (h1 : j ≠ 1)
    (h2 : j ≠ 2) (h4 : j ≠ 4) (hv : v < 2 ^ s) : NodeRegs B pkv s (write r j v) := by
  obtain ⟨e1, e2, e4, hl, hs⟩ := h
  refine ⟨by simp [getD_write, Ne.symm h1, e1], by simp [getD_write, Ne.symm h2, e2],
    by simp [getD_write, Ne.symm h4, Ne.symm h2, e4], by rw [length_write]; omega,
    fun i i1 i2 i4 => ?_⟩
  rw [getD_write]
  split_ifs
  · exact hv
  · exact hs i i1 i2 i4

/-- The local registers with the node cleared. -/
def cleared (r : List ℕ) : List ℕ := write (write (write r 1 0) 2 0) 4 0

theorem small_cleared {B pkv s sB : ℕ} {r : List ℕ} (hr : Small 16 sB r) (h : NodeRegs B pkv s r) :
    Small 16 s (cleared r) := by
  have hp := Nat.two_pow_pos s
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [cleared, length_write]
    have := hr.1
    omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rw [show (cleared r)[j] = (cleared r).getD j 0 by simp [List.getD_eq_getElem?_getD, hj]]
    simp only [cleared, getD_write]
    split_ifs with h4 h2 h1
    · exact hp
    · exact hp
    · exact hp
    · exact h.2.2.2.2 j h1 h2 h4

/-- **A call of a row procedure** (`PositionDescent.rowCall`): the frame of the call holds only
the registers other than the node, bounded by `s`, and afterwards the local registers are those
before the call with the value in register `i`, if the row procedure restores the node
register. -/
theorem tRowCall {a : DescentIdx} {B : ℕ} {S : Spec} {s sB : ℕ} (hW : 16 * (2 * sB + 1) ≤ W)
    (hs : s ≤ sB) (hdrop : PrimComputes P a.drop Nums.drop) {i p : ℕ} {args : List Expr}
    {vals : List ℕ} (hargs : args.map (·.eval (cleared r)) = vals) {m : ℕ}
    {R : List ℕ → ℕ → Prop} (hC : Call S P w W G p g vals m R) (hg : width g ≤ G)
    (hr : Small 16 sB r) (hN : NodeRegs B (g.getD a.node 0) s r)
    (hn : 16 * (2 * s + 1) + 1 + m ≤ n) (hi : i < 16) (hi1 : i ≠ 1) (hi2 : i ≠ 2) (hi4 : i ≠ 4)
    (k : ∀ g' v, R g' v → g'.getD a.node 0 = g.getD a.node 0 ∧ width g' ≤ G ∧ v < 2 ^ sB ∧
      (Small 16 sB (write r i v) → P.Triple w W G n (· = (g', write r i v)) st Q)) :
    P.Triple w W G n (· = (g, r)) (.seq (rowCall a B i p args) st) Q := by
  obtain ⟨e1, e2, e4, hl, hs0⟩ := hN
  refine Triple.seq (mid := fun x => ∃ g' v, R g' v ∧ x = (g', write r i v)) ?_ ?_
  swap
  · rintro x ⟨g', v, hR, rfl⟩
    obtain ⟨-, -, hv, hk⟩ := k g' v hR
    exact hk (hr.write hi hv) _ rfl
  unfold rowCall clearNode reloadNode
  refine Triple.seq (mid := (· = (g, cleared r))) ?_ ?_
  · exact Triple.assign_seq_of_small (c := 16) hW hg hr (i := 1) (by omega) (by simp) fun hr₁ =>
      Triple.assign_seq_of_small (c := 16) hW hg hr₁ (i := 2) (by omega) (by simp) fun hr₂ =>
        Triple.assign_of_small (c := 16) hW hg hr₂ (i := 4) (by omega) (by simp) fun _ => rfl
  refine tCallC hW hs hargs hC hg (small_cleared hr ⟨e1, e2, e4, hl, hs0⟩) hn hi ?_
  intro g' v hR
  obtain ⟨hnode, hg', hv, -⟩ := k g' v hR
  refine ⟨hg', hv, fun hr₀ => ?_⟩
  have hpk : g'.getD a.node 0 = r.getD 1 0 := by rw [hnode, e1]
  have e2' : r.getD 1 0 / (2 * B * B * B) = r.getD 2 0 := by rw [e2, e1]
  refine Triple.load_seq_of_small (c := 16) hW hg' hr₀ (i := 1) (by omega)
    (by rw [hpk]; exact small_getD_lt hr 1)
    fun hr₁ => Triple.assign_seq_of_small (c := 16) hW hg' hr₁ (i := 2) (by omega) ?_ fun hr₂ => ?_
  · simp only [Expr.eval, getD_write_self, hpk, e2']
    exact small_getD_lt hr 2
  refine Triple.prim fun _ _ h => ?_
  cases h
  have hd : (P.prim a.drop).f ([Expr.const 1, .reg 2].map (·.eval (write (write (write (cleared r)
      i v) 1 (g'.getD a.node 0)) 2 ((Expr.div (.reg 1) (.const (2 * B * B * B))).eval (write
      (write (cleared r) i v) 1 (g'.getD a.node 0))))), w) = r.getD 4 0 := by
    simp [hdrop, Expr.eval, hpk, e2', e4]
  rw [hd]
  have hr₃ := hr₂.write (i := 4) (by omega) (small_getD_lt hr 4)
  refine ⟨fits_of_small hW hg' hr₂, fits_of_small hW hg' hr₃, g', v, hR, ?_⟩
  congr 1
  refine Cslib.ForMathlib.List.ext_getD 0 ?_ fun j _ => ?_
  · simp only [cleared, length_write]
    omega
  · simp only [cleared, getD_write, Expr.eval, hpk]
    split_ifs <;> subst_vars <;> simp_all

/-- Read the first two numbers of the node, behind its tag, into registers `5` and `6`. -/
theorem tRead2 {a : DescentIdx} {B pkv s s' u v E : ℕ} (hW : 16 * (2 * s + 1) ≤ W)
    (hnth : PrimComputes P a.nth Nums.nth) (hg : width g ≤ G) (hr : Small 16 s r)
    (hN : NodeRegs B pkv s' r) (h4 : r.getD 4 0 = Nums.cons u (Nums.cons v E)) (hu : u < 2 ^ s')
    (hv : v < 2 ^ s')
    (k : Small 16 s (write (write r 5 u) 6 v) → NodeRegs B pkv s' (write (write r 5 u) 6 v) →
      P.Triple w W G n (· = (g, write (write r 5 u) 6 v)) st Q) :
    P.Triple w W G n (· = (g, r))
      (.seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4]) st)) Q := by
  have e5 : Nums.nth 0 (r.getD 4 0) = u := by rw [h4, Nums.nth_zero_cons]
  refine tNth hW hnth hg hr (i := 5) (by omega) fun hr₁ => ?_
  rw [e5] at hr₁ ⊢
  have e6 : Nums.nth 1 ((write r 5 u).getD 4 0) = v := by
    simp [getD_write, h4, Nums.nth_succ_cons, Nums.nth_zero_cons]
  refine tNth hW hnth hg hr₁ (i := 6) (by omega) fun hr₂ => ?_
  rw [e6] at hr₂ ⊢
  exact k hr₂ ((hN.write (by omega) (by omega) (by omega) hu).write (by omega) (by omega)
    (by omega) hv)

/-- A number below `2 ^ s` when its digits are at most `s`. -/
theorem lt_of_size_le {v s : ℕ} (h : Nat.size v ≤ s) : v < 2 ^ s :=
  lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by omega) h)

/-- A number below `2 ^ s` when it is at most `U` and the digits of `U` are at most `s`. -/
theorem lt_of_le_len {v U s : ℕ} (h : v ≤ U) (hs : Nat.size U ≤ s) : v < 2 ^ s :=
  lt_of_le_of_lt h (lt_of_size_le hs)

/-- A number below `2 ^ s` when it is at most `2 * U + 7` and `Nat.size U + 3 ≤ s`. -/
theorem lt_len_three {v U s : ℕ} (h : v ≤ 2 * U + 7) (hs : Nat.size U + 3 ≤ s) : v < 2 ^ s := by
  have h1 := Nat.lt_size_self U
  have h2 : 2 ^ (Nat.size U + 3) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  rw [pow_add] at h2
  omega

theorem pair_lt_len {a b U : ℕ} (ha : a ≤ U) (hb : b ≤ U) :
    Nat.pair a b + 1 < 2 ^ (2 * Nat.size U + 3) := by
  have h₁ := Nat.pair_lt_max_add_one_sq a b
  have h₂ := Nat.lt_size_self U
  have h₃ : max a b + 1 ≤ 2 ^ Nat.size U := Nat.succ_le_of_lt (lt_of_le_of_lt (max_le ha hb) h₂)
  have h₄ : (max a b + 1) ^ 2 ≤ (2 ^ Nat.size U) ^ 2 := Nat.pow_le_pow_left h₃ 2
  rw [← pow_mul, mul_comm] at h₄
  have : 2 ^ (2 * Nat.size U) * 8 = 2 ^ (2 * Nat.size U + 3) := by rw [pow_add]; norm_num
  omega

theorem consAll_lt {vs : List ℕ} {E t b : ℕ} (hv : ∀ v ∈ vs, v < 2 ^ t) (hE : E < 2 ^ b) :
    consAll vs E < 2 ^ (b + vs.length * (2 * t + 3)) := by
  induction vs with
  | nil => simpa [consAll] using hE
  | cons v vs ih =>
    have h := Nums.cons_lt (hv v List.mem_cons_self)
      (ih fun u hu => hv u (List.mem_cons_of_mem _ hu))
    refine lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) ?_)
    simp only [List.length_cons]
    ring_nf
    omega

/-- The bounds that `tBuild` asks for, from bounds on the values and the base. -/
theorem build_bound {vs : List Expr} {base : Expr} {r : List ℕ} {t b : ℕ}
    (hv : ∀ v ∈ vs, v.eval r < 2 ^ t) (hE : base.eval r < 2 ^ b)
    (hs : b + vs.length * (2 * t + 3) ≤ s) :
    ∀ j ≤ vs.length, consAll ((vs.drop j).map (·.eval r)) (base.eval r) < 2 ^ s := by
  intro j _
  refine lt_of_lt_of_le (consAll_lt (t := t) ?_ hE) (Nat.pow_le_pow_right (by omega) ?_)
  · intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    exact hv e (List.mem_of_mem_drop he)
  · have : ((vs.drop j).map (·.eval r)).length ≤ vs.length := by simp
    have := Nat.mul_le_mul_right (2 * t + 3) this
    omega

end Exact

/-! ### Storing the next node -/

section Store

variable {D root}
variable {P : WithCalls} {w : List Bool} {W G : ℕ} {Lb : σ → Prop} {Rb' : List ℕ → σ → Prop}
  {a : DescentIdx} {B : ℕ}

/-- Storing a node in the global registers of a cursor. -/
theorem store_next (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x) {g : List ℕ} {y : σ}
    {k : Node} (hb : Rb' g y) :
    EdgeR Rb' a.node (D.pk root B) (write g a.node (D.pk root B k)) (y, k) :=
  ⟨hRbw hb, by simp⟩

/-- **Store the node** `k` at the legal cursor `y` of the global registers `g'`, and return `1`:
the numbers `vs` in front of `base`, with the code `c`, the index `i` and the finality `f`, with
the local registers bounded by `s`. -/
theorem tStore (hcons : PrimComputes P a.cons Nums.cons)
    (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
    (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)
    {g' r : List ℕ} {y : σ} {k : Node} {n s t b : ℕ} {vs : List Expr}
    {base c i f : Expr} {Q : List ℕ × List ℕ → Prop} (hWs : 16 * (2 * s + 1) ≤ W) (hs0 : 0 < s)
    (hz : D.Legal root Lb (y, k)) (hb' : Rb' g' y) (hg' : width g' ≤ G) (hr : Small 16 s r)
    (h9 : ∀ e ∈ c :: i :: f :: vs, No9 e r) (hvs : ∀ v ∈ vs, v.eval r < 2 ^ t)
    (hE : base.eval r < 2 ^ b) (hs : b + vs.length * (2 * t + 3) ≤ s)
    (hpk : c.eval r + B * (i.eval r + B * (f.eval r + 2 * (B *
      consAll (vs.map (·.eval r)) (base.eval r)))) = D.pk root B k)
    (hQ : ∀ r' : List ℕ, r'.getD 0 0 = 1 → Q (write g' a.node (D.pk root B k), r')) :
    P.Triple w W G n (· = (g', r)) (build a B vs base c i f) Q :=
  tBuild hWs hs0 hcons hg' hr (fun e he => h9 e (by simp [he])) (h9 c (by simp)) (h9 i (by simp))
    (h9 f (by simp)) (build_bound hvs hE hs) hpk (hfit (store_next hRbw hb') hz) (hQ _ (by simp))

/-- The local registers after a procedure read a node other than a start, from the registers `l`
of values at most `7`. -/
theorem nodeRegs_init (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) {pkv s : ℕ}
    {l : List ℕ} (hp : pkv = D.pk root B k) (hs : 3 ≤ s) (hl : ∀ j, l.getD j 0 ≤ 7) :
    NodeRegs B pkv s (write (write (write (write l 1 (D.pk root B k)) 2
      (Nums.enc k.nums)) 3 (Nums.nth 0 (Nums.enc k.nums))) 4 (Nums.drop 1 (Nums.enc k.nums))) := by
  subst hp
  obtain ⟨-, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hk
  have h8 : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have htag : Nums.nth 0 (Nums.enc k.nums) ≤ 5 := by cases k <;> simp [Node.nums, Nums.enc]
  refine ⟨by simp [getD_write], by simp [getD_write, hdiv], by simp [getD_write],
    by simp only [length_write]; omega, fun j h1 h2 h4 => ?_⟩
  simp only [getD_write, h1, h2, h4, ite_false]
  split_ifs
  · omega
  · have := hl j
    omega

end Store

theorem bigE_eval (m : Expr) (r : List ℕ) :
    (bigE m).eval r = if 2 ≤ m.eval r then 1 else 0 := by
  simp only [bigE, Expr.eval]
  split_ifs <;> omega

theorem popIdxE_eval (ℓ m : Expr) (r : List ℕ) (rs : List Record) :
    (popIdxE ℓ m).eval r = idx (.pop rs (ℓ.eval r) (m.eval r)) := by
  simp only [popIdxE, Expr.eval, bigE_eval, idx]
  by_cases h : 2 ≤ m.eval r
  · simp [h]
  · by_cases hℓ : ℓ.eval r = 0
    · simp [h, hℓ]
    · simp [h, hℓ]
      omega

/-! ### The size of a packing -/

section Size

variable {D root}

/-- The packing of a node is below `2 * B ^ 3` times its encoded numbers plus one. -/
theorem pk_lt {B : ℕ} (hB : 7 ≤ B) (k : Node) :
    D.pk root B k < 2 * B * B * B * (Nums.enc k.nums + 1) := by
  by_cases hs : ∃ i, k = .start i
  · obtain ⟨i, rfl⟩ := hs
    have hi : i ≤ Nums.enc (Node.start i).nums := by
      simpa [Node.nums, Nums.enc] using Nums.le_cons_left i 0 |>.trans (Nums.le_cons_right 0 _)
    rw [pk_start]
    have h1 : B * (B * (2 * i)) ≤ B * (B * (2 * i)) * B := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : B * (B * (2 * i)) * B ≤ 2 * B * B * B * Nums.enc (Node.start i).nums := by
      have := Nat.mul_le_mul_left (2 * B * B * B) hi
      nlinarith
    have h3 : 0 < 2 * B * B * B := by positivity
    nlinarith
  · push Not at hs
    have h := Nat.lt_mul_div_succ (D.pk root B k) (show 0 < 2 * B * B * B by positivity)
    rwa [(pk_mod_div hB hs).2] at h

end Size

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
