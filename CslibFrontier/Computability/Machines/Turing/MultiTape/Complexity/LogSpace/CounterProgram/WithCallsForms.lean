/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Derived forms of counter programs with calls

Statements built from the statements of `Turing.CounterProgram.WithCalls.Stmt`, each with a rule
for `Turing.CounterProgram.WithCalls.Triple`, and a tactic for the width side conditions of the
rules.

## Main definitions

* `Turing.CounterProgram.WithCalls.Stmt.forRange`: run a body for `k = 0, …, m - 1` in a register.
* `Turing.CounterProgram.WithCalls.Stmt.countSat`: count, up to a saturation value, the
  `k < m` that pass a test statement, for example a call.
* `Turing.CounterProgram.WithCalls.Stmt.search`: the first `k < m` that passes a test statement,
  or `m`.
* `Turing.CounterProgram.WithCalls.Stmt.withMoved`: add a value to a global register, run a body,
  and subtract the value again.
* `Turing.CounterProgram.WithCalls.Small`: at most `c` registers, each below `2 ^ s`.
* The tactic `cp_fits N`, which proves `Fits W G x` and `width r ≤ W` for registers with values
  at most `N`.

## Main results

* `Turing.CounterProgram.WithCalls.width_le_of_le`: registers with values at most `N` have width
  at most `2 * (encNat N).length + 1` each.
* `Turing.CounterProgram.WithCalls.Triple.forRange`,
  `Turing.CounterProgram.WithCalls.Triple.countSat`,
  `Turing.CounterProgram.WithCalls.Triple.search`: the rules of the loops, with an invariant
  indexed by the loop counter.
* `Turing.CounterProgram.WithCalls.Triple.assign_of_small`,
  `Turing.CounterProgram.WithCalls.Triple.assign_seq_of_small`,
  `Turing.CounterProgram.WithCalls.Triple.prim_seq_of_small`,
  `Turing.CounterProgram.WithCalls.Triple.load_seq_of_small`,
  `Turing.CounterProgram.WithCalls.Triple.store_seq_of_small`: assignments, primitives, loads and
  stores from an exact start whose registers stay small, so that their width side conditions are
  bounds on the values.
* `Turing.CounterProgram.WithCalls.Triple.load_seq`,
  `Turing.CounterProgram.WithCalls.Triple.prim_seq`,
  `Turing.CounterProgram.WithCalls.Triple.assign_seq`,
  `Turing.CounterProgram.WithCalls.Triple.assign_end`,
  `Turing.CounterProgram.WithCalls.Triple.store_seq`: steps from an exact start to explicit
  registers.
* `Turing.CounterProgram.WithCalls.Triple.ite_of_lt`,
  `Turing.CounterProgram.WithCalls.Triple.ite_of_ge`: branches from an exact start.
* `Turing.CounterProgram.WithCalls.Triple.withMoved`: the restore law: if the body restores the
  moved global registers, the statement restores the global registers it started with.
-/

public section

namespace Turing.CounterProgram.WithCalls

open MultiTapeTM

/-! ### Widths -/

/-- Registers with values at most `N` have width at most `2 * (encNat N).length + 1` each. -/
theorem width_le_of_le {r : List ℕ} {N W : ℕ} (h : ∀ v ∈ r, v ≤ N)
    (hW : r.length * (2 * (encNat N).length + 1) ≤ W) : width r ≤ W :=
  (length_encList_le encNat r fun v hv => length_encNat_mono (h v hv)).trans hW

/-- At most `c` registers, each below `2 ^ s`. -/
@[expose] def Small (c s : ℕ) (r : List ℕ) : Prop := r.length ≤ c ∧ ∀ v ∈ r, v < 2 ^ s

/-- Writing a value below `2 ^ s` to one of the first `c` registers keeps them small. -/
theorem Small.write {c s : ℕ} {r : List ℕ} {i v : ℕ} (h : Small c s r) (hi : i < c)
    (hv : v < 2 ^ s) : Small c s (CounterProgram.write r i v) :=
  ⟨by rw [length_write]; exact max_le h.1 hi, forall_mem_write h.2 (Nat.two_pow_pos s) hv⟩

/-- Small registers stay small for a larger bound. -/
theorem Small.mono {c s s' : ℕ} {r : List ℕ} (h : Small c s r) (hs : s ≤ s') : Small c s' r :=
  ⟨h.1, fun v hv => lt_of_lt_of_le (h.2 v hv) (Nat.pow_le_pow_right (by omega) hs)⟩

/-- Small registers have width at most `c * (2 * s + 1)`. -/
theorem Small.width_le {c s : ℕ} {r : List ℕ} (h : Small c s r) : width r ≤ c * (2 * s + 1) :=
  width_le_of_le (N := 2 ^ s - 1) (fun v hv => by have := h.2 v hv; omega)
    ((Nat.mul_le_mul_right _ h.1).trans (Nat.mul_le_mul_left _ (by
      have := length_encNat_le_of_lt_two_pow (a := 2 ^ s - 1) (p := s)
        (by have := Nat.two_pow_pos s; omega)
      omega)))

/-- Small local registers fit when `c * (2 * s + 1) ≤ W`. -/
theorem fits_of_small {c s W G : ℕ} {g r : List ℕ} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hr : Small c s r) : Fits W G (g, r) :=
  ⟨hg, hr.width_le.trans hW⟩

/-- `cp_fits N` proves a goal `Fits W G x` or `width r ≤ W` about registers whose values are at
most `N`: it reduces the goal by `Turing.CounterProgram.WithCalls.width_le_of_le` to bounds on the
values and the number of registers, normalizes writes and expressions on explicit lists, and
closes the bounds by `omega` from the hypotheses. Constant registers are closed by `decide`.
`cp_fits N [h₁, …]` also unfolds by the given lemmas. -/
syntax (name := cpFits) "cp_fits " colGt term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? :
  tactic

macro_rules
  | `(tactic| cp_fits $N $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| first
      | decide
      | ((try refine ⟨?_, ?_⟩) <;> refine width_le_of_le (N := $N) ?_ ?_ <;>
          (try simp only [write, List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true,
            List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
            and_true, Expr.eval_const, Expr.eval_reg, Expr.eval_add, Expr.eval_sub,
            Expr.eval_mul, Expr.eval_div, List.getD_cons_zero, List.getD_cons_succ,
            List.getD_nil, $ls,*]) <;> omega))

/-! ### Loops over a range -/

namespace Stmt

/-- Run `s` for `k = 0, …, m - 1` in register `i`, where `m` is the value of `b`. -/
@[expose] def forRange (i : ℕ) (b : Expr) (s : Stmt) : Stmt :=
  .seq (.assign i (.const 0)) (.loop (.reg i) b (.seq s (.assign i (.add (.reg i) (.const 1)))))

/-- Count into register `c`, up to the value of `sat`, the `k` below the value of `b` for which
the test `s` leaves a positive value in register `t`; `k` runs in register `z`. -/
@[expose] def countSat (c z t : ℕ) (b sat : Expr) (s : Stmt) : Stmt :=
  let e : Expr := .add (.reg c) (.sub (.reg t) (.sub (.reg t) (.const 1)))
  .seq (.assign c (.const 0)) (.forRange z b (.seq s (.assign c (.sub e (.sub e sat)))))

/-- Store in register `a` the first `k` below the value `m` of `b` for which the test `s` leaves a
positive value in register `t`, or `m` if there is none; `k` runs in register `z`. -/
@[expose] def search (a z t : ℕ) (b : Expr) (s : Stmt) : Stmt :=
  .seq (.assign a b) (.forRange z b (.seq s (.assign a
    (.sub (.reg a) (.mul (.sub (.reg t) (.sub (.reg t) (.const 1))) (.sub (.reg a) (.reg z)))))))

/-- Add the value of `e` to global register `j`, run `s`, and subtract the value of `e` again;
register `t` holds the global register while it is changed. -/
@[expose] def withMoved (j t : ℕ) (e : Expr) (s : Stmt) : Stmt :=
  .seq (.load t j) (.seq (.store j (.add (.reg t) e))
    (.seq s (.seq (.load t j) (.store j (.sub (.reg t) e)))))

end Stmt

namespace Triple

variable {P : WithCalls} {w : List Bool} {W G n : ℕ} {pre : List ℕ × List ℕ → Prop} {s : Stmt}

/-- **The rule of `forRange`.** If `I 0` holds after register `i` is set to `0`, the invariant
gives the bound `m` and fitting registers, and the body takes `I k` with `k` in register `i` to
registers that keep `k` there and satisfy `I (k + 1)` once `k + 1` is written, then the loop ends
with `I m`. -/
theorem forRange {i : ℕ} {b : Expr} {m : ℕ} {I : ℕ → List ℕ × List ℕ → Prop}
    (hpre : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ I 0 (g, write r i 0))
    (hI : ∀ k x, I k x → b.eval x.2 = m ∧ Fits W G x)
    (hs : ∀ k < m, P.Triple w W G n (fun x => I k x ∧ x.2.getD i 0 = k) s fun x =>
      x.2.getD i 0 = k ∧ I (k + 1) (x.1, write x.2 i (k + 1))) :
    P.Triple w W G n pre (.forRange i b s) (I m) := by
  refine seq (mid := fun x => ∃ k ≤ m, x.2.getD i 0 = k ∧ I k x)
    (assign fun g r h => ?_) ((loop (fun x => m - x.2.getD i 0) ?_ fun v => ?_).conseq
      (fun _ h => h) ?_)
  · obtain ⟨h₁, h₃⟩ := hpre g r h
    exact ⟨h₁, (hI 0 _ h₃).2, 0, Nat.zero_le _, getD_write_self .., h₃⟩
  · rintro x ⟨k, -, -, hk⟩ -
    exact (hI k x hk).2
  · rintro ⟨g, r⟩ ⟨⟨k, -, hik, hk⟩, hlt, rfl⟩
    have hm := (hI _ _ hk).1
    simp only [Expr.eval_reg] at hlt hm hik
    obtain ⟨⟨g₁, r₁⟩, hr₁, hi₁, hI₁⟩ := hs k (by omega) _ ⟨hk, hik⟩
    have hfit := (hI _ _ hI₁).2
    have he : (Expr.add (.reg i) (.const 1)).eval r₁ = k + 1 := by
      simp only [Expr.eval_add, Expr.eval_reg, Expr.eval_const]; rw [hi₁]
    refine ⟨_, .seq hr₁ (he ▸ .assign hr₁.fits_end (he ▸ hfit)), ⟨k + 1, by omega,
      getD_write_self .., hI₁⟩, ?_⟩
    simp only [getD_write_self]
    omega
  · rintro x ⟨⟨k, hkm, hik, hk⟩, hge⟩
    have hm := (hI k x hk).1
    simp only [Expr.eval_reg] at hge
    obtain rfl : k = m := by omega
    exact hk

/-- `forRange` with an accumulator in register `a`, updated by `e` after each test. -/
private theorem accumulate {a z : ℕ} {init b e : Expr} {m : ℕ} {acc : ℕ → ℕ}
    {I : ℕ → List ℕ × List ℕ → Prop} (haz : a ≠ z)
    (hpre : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ init.eval r = acc 0 ∧
      Fits W G (g, write r a (acc 0)) ∧ I 0 (g, write (write r a (acc 0)) z 0))
    (hI : ∀ k x, I k x → b.eval x.2 = m ∧ Fits W G x)
    (hs : ∀ k < m, P.Triple w W G n (fun x => I k x ∧ x.2.getD z 0 = k ∧ x.2.getD a 0 = acc k) s
      fun x => x.2.getD z 0 = k ∧ e.eval x.2 = acc (k + 1) ∧
        Fits W G (x.1, write x.2 a (acc (k + 1))) ∧
        I (k + 1) (x.1, write (write x.2 a (acc (k + 1))) z (k + 1))) :
    P.Triple w W G n pre (.seq (.assign a init) (.forRange z b (.seq s (.assign a e))))
      fun x => I m x ∧ x.2.getD a 0 = acc m := by
  refine seq (mid := fun x => ∃ g r, pre (g, r) ∧ init.eval r = acc 0 ∧ x = (g, write r a (acc 0)))
    (assign fun g r h => ?_) (forRange (I := fun k x => I k x ∧ x.2.getD a 0 = acc k)
      (fun g r h => ?_) (fun k x h => hI k x h.1) fun k hk => ?_)
  · obtain ⟨h₁, h₂, -⟩ := hpre g r h
    exact ⟨h₁, h₂ ▸ (hpre g r h).2.2.1, g, r, h, h₂, by rw [h₂]⟩
  · obtain ⟨g, r, h, -, he⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨-, -, h₁, h₃⟩ := hpre g r h
    exact ⟨h₁, h₃, by rw [getD_write_ne haz, getD_write_self]⟩
  · rintro ⟨g, r⟩ ⟨⟨hk', ha⟩, hz⟩
    obtain ⟨⟨g₁, r₁⟩, hr₁, hz₁, he, hfit₁, hI₁⟩ := hs k hk _ ⟨hk', hz, ha⟩
    have hr₂ : P.Runs w W G (.assign a e) (g₁, r₁) n (g₁, write r₁ a (acc (k + 1))) := by
      have := Runs.assign (P := P) (w := w) (n := n) (i := a) (e := e) hr₁.fits_end
        (by rw [he]; exact hfit₁)
      rwa [he] at this
    refine ⟨_, .seq hr₁ hr₂, ?_, hI₁, ?_⟩
    · rw [getD_write_ne (Ne.symm haz)]; exact hz₁
    · rw [getD_write_ne haz, getD_write_self]

/-- **The rule of the saturated count.** If the test `s` keeps the loop register and the count,
and leaves in register `t` a value that is positive exactly if `T k` holds, the count ends with
`min S (#{k < m ∣ T k})` in register `c`. -/
theorem countSat {c z t : ℕ} {b sat : Expr} {m S : ℕ} {T : ℕ → Bool}
    {I : ℕ → List ℕ × List ℕ → Prop} (hcz : c ≠ z)
    (hpre : ∀ g r, pre (g, r) → Fits W G (g, r) ∧ Fits W G (g, write r c 0) ∧
      I 0 (g, write (write r c 0) z 0))
    (hI : ∀ k x, I k x → b.eval x.2 = m ∧ Fits W G x)
    (hs : ∀ k < m, P.Triple w W G n (fun x => I k x ∧ x.2.getD z 0 = k ∧
        x.2.getD c 0 = min S ((List.range k).countP T)) s fun x =>
      x.2.getD z 0 = k ∧ x.2.getD c 0 = min S ((List.range k).countP T) ∧ sat.eval x.2 = S ∧
        (0 < x.2.getD t 0 ↔ T k) ∧
        Fits W G (x.1, write x.2 c (min S ((List.range (k + 1)).countP T))) ∧
        I (k + 1) (x.1, write (write x.2 c (min S ((List.range (k + 1)).countP T))) z (k + 1))) :
    P.Triple w W G n pre (.countSat c z t b sat s)
      fun x => I m x ∧ x.2.getD c 0 = min S ((List.range m).countP T) := by
  refine accumulate (acc := fun k => min S ((List.range k).countP T)) hcz (fun g r h => ?_) hI
    fun k hk => (hs k hk).conseq (fun _ h => h) ?_
  · obtain ⟨h₁, h₂, h₄⟩ := hpre g r h
    exact ⟨h₁, by simp, by simpa using h₂, by simpa using h₄⟩
  · rintro ⟨g, r⟩ ⟨hz, hc, hS, ht, h₁, h₃⟩
    refine ⟨hz, ?_, h₁, h₃⟩
    simp only at hc hS ht ⊢
    simp only [Expr.eval_sub, Expr.eval_add, Expr.eval_reg, Expr.eval_const, hc, hS,
      List.range_succ, List.countP_append, List.countP_singleton]
    generalize r.getD t 0 = tv at ht ⊢
    cases hT : T k <;> simp only [hT, Bool.false_eq_true, iff_false, iff_true, Nat.not_lt] at ht <;>
      simp <;> omega

/-- The first `k < m` with `T k`, or `m`, after the test at `k`. -/
private theorem find_range_succ (T : ℕ → Bool) {k m : ℕ} (hk : k < m) :
    ((List.range (k + 1)).find? T).getD m =
      ((List.range k).find? T).getD m - (if T k then 1 else 0) *
        (((List.range k).find? T).getD m - k) := by
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? T with
  | some j =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    split
    · simp only [Option.some_or, Option.getD_some]
      omega
    · simp
  | none =>
    split
    · simp_all
      omega
    · simp_all

/-- **The rule of the bounded search.** If the test `s` keeps the loop register and the result
register, and leaves in register `t` a value that is positive exactly if `T k` holds, the search
ends with the first `k < m` with `T k`, or `m` if there is none, in register `a`. -/
theorem search {a z t : ℕ} {b : Expr} {m : ℕ} {T : ℕ → Bool}
    {I : ℕ → List ℕ × List ℕ → Prop} (haz : a ≠ z)
    (hpre : ∀ g r, pre (g, r) → b.eval r = m ∧ Fits W G (g, r) ∧ Fits W G (g, write r a m) ∧
      I 0 (g, write (write r a m) z 0))
    (hI : ∀ k x, I k x → b.eval x.2 = m ∧ Fits W G x)
    (hs : ∀ k < m, P.Triple w W G n (fun x => I k x ∧ x.2.getD z 0 = k ∧
        x.2.getD a 0 = ((List.range k).find? T).getD m) s fun x =>
      x.2.getD z 0 = k ∧ x.2.getD a 0 = ((List.range k).find? T).getD m ∧
        (0 < x.2.getD t 0 ↔ T k) ∧
        Fits W G (x.1, write x.2 a (((List.range (k + 1)).find? T).getD m)) ∧
        I (k + 1) (x.1, write (write x.2 a (((List.range (k + 1)).find? T).getD m)) z (k + 1))) :
    P.Triple w W G n pre (.search a z t b s)
      fun x => I m x ∧ x.2.getD a 0 = ((List.range m).find? T).getD m := by
  refine accumulate (acc := fun k => ((List.range k).find? T).getD m) haz (fun g r h => ?_) hI
    fun k hk => (hs k hk).conseq (fun _ h => h) ?_
  · obtain ⟨h₀, h₁, h₂, h₄⟩ := hpre g r h
    exact ⟨h₁, by simpa using h₀, by simpa using h₂, by simpa using h₄⟩
  · rintro ⟨g, r⟩ ⟨hz, ha, ht, h₁, h₃⟩
    refine ⟨hz, ?_, h₁, h₃⟩
    simp only at hz ha ht ⊢
    rw [find_range_succ T hk]
    simp only [Expr.eval_sub, Expr.eval_mul, Expr.eval_reg, Expr.eval_const, ha, hz]
    generalize r.getD t 0 = tv at ht ⊢
    rw [show tv - (tv - 1) = if T k then 1 else 0 by
      by_cases hT : T k
      · have := ht.mpr hT
        simp only [hT, ↓reduceIte]
        omega
      · have : ¬ 0 < tv := fun h => hT (ht.mp h)
        simp only [hT, Bool.false_eq_true, ↓reduceIte]
        omega]

/-! ### Branches from an exact start -/

/-- A triple from an exact start gives a run. -/
theorem run {x : List ℕ × List ℕ} {Q : List ℕ × List ℕ → Prop}
    (h : P.Triple w W G n (· = x) s Q) : ∃ x', P.Runs w W G s x n x' ∧ Q x' :=
  h x rfl

/-- A branch whose test holds at the exact start runs its first statement. -/
theorem ite_of_lt {a b : Expr} {t : Stmt} {x : List ℕ × List ℕ} {Q : List ℕ × List ℕ → Prop}
    (hc : a.eval x.2 < b.eval x.2) (h : P.Triple w W G n (· = x) s Q) :
    P.Triple w W G n (· = x) (.ite a b s t) Q :=
  ite (h.conseq (fun _ h => h.1) fun _ h => h) fun _ ⟨h, h'⟩ => by subst h; omega

/-- A branch whose test fails at the exact start runs its second statement. -/
theorem ite_of_ge {a b : Expr} {t : Stmt} {x : List ℕ × List ℕ} {Q : List ℕ × List ℕ → Prop}
    (hc : b.eval x.2 ≤ a.eval x.2) (h : P.Triple w W G n (· = x) t Q) :
    P.Triple w W G n (· = x) (.ite a b s t) Q :=
  ite (fun _ ⟨h, h'⟩ => by subst h; omega) (h.conseq (fun _ h => h.1) fun _ h => h)

/-- An assignment from an exact start with bounded local registers, followed by `st`. -/
theorem assign_seq_of_small {c s : ℕ} {st : Stmt} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
    {i : ℕ} {e : Expr} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G) (hr : Small c s r)
    (hi : i < c) (hv : e.eval r < 2 ^ s)
    (k : Small c s (write r i (e.eval r)) → P.Triple w W G n (· = (g, write r i (e.eval r))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.assign i e) st) Q :=
  seq (assign fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), rfl⟩) (k (hr.write hi hv))

/-- An assignment from an exact start with bounded local registers. -/
theorem assign_of_small {c s : ℕ} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
    {i : ℕ} {e : Expr} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G) (hr : Small c s r)
    (hi : i < c) (hv : e.eval r < 2 ^ s)
    (k : Small c s (write r i (e.eval r)) → Q (g, write r i (e.eval r))) :
    P.Triple w W G n (· = (g, r)) (.assign i e) Q :=
  assign fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), k (hr.write hi hv)⟩

/-- A primitive from an exact start with bounded local registers, followed by `st`. -/
theorem prim_seq_of_small {c s : ℕ} {st : Stmt} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
    {i q : ℕ} {args : List Expr} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hr : Small c s r) (hi : i < c) (hv : (P.prim q).f (args.map (·.eval r), w) < 2 ^ s)
    (k : Small c s (write r i ((P.prim q).f (args.map (·.eval r), w))) →
      P.Triple w W G n (· = (g, write r i ((P.prim q).f (args.map (·.eval r), w)))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i q args) st) Q :=
  seq (prim fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), rfl⟩) (k (hr.write hi hv))

/-- A load from an exact start with bounded local registers, followed by `st`. -/
theorem load_seq_of_small {c s : ℕ} {st : Stmt} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
    {i j : ℕ} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G) (hr : Small c s r) (hi : i < c)
    (hv : g.getD j 0 < 2 ^ s)
    (k : Small c s (write r i (g.getD j 0)) →
      P.Triple w W G n (· = (g, write r i (g.getD j 0))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.load i j) st) Q :=
  seq (load fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg (hr.write hi hv), rfl⟩) (k (hr.write hi hv))

/-- A store from an exact start with bounded local registers, followed by `st`. -/
theorem store_seq_of_small {c s : ℕ} {st : Stmt} {g r : List ℕ} {Q : List ℕ × List ℕ → Prop}
    {j : ℕ} {e : Expr} (hW : c * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hg' : width (write g j (e.eval r)) ≤ G) (hr : Small c s r)
    (k : P.Triple w W G n (· = (write g j (e.eval r), r)) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.store j e) st) Q :=
  seq (store fun _ _ h => by
    cases h
    exact ⟨fits_of_small hW hg hr, fits_of_small hW hg' hr, rfl⟩) k

/-! ### Steps with explicit registers

Each rule is stated around the sequence, so that `refine` knows the start `(g, r)` before it
elaborates the width side conditions. -/

section Steps

variable {g r g' r' : List ℕ} {Q : List ℕ × List ℕ → Prop} {st : Stmt}

/-- A load from an exact start, followed by `st`. -/
theorem load_seq {i j : ℕ} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (g.getD j 0) = r') (k : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.load i j) st) Q :=
  seq (load fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

/-- An assignment from an exact start, followed by `st`. -/
theorem assign_seq {i : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (e.eval r) = r') (k : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.assign i e) st) Q :=
  seq (assign fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

/-- An assignment from an exact start. -/
theorem assign_end {i : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (e.eval r) = r') (k : Q (g, r')) :
    P.Triple w W G n (· = (g, r)) (.assign i e) Q :=
  assign fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, k⟩

/-- A primitive from an exact start, followed by `st`. -/
theorem prim_seq {i k : ℕ} {args : List Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i ((P.prim k).f (args.map (·.eval r), w)) = r')
    (c : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i k args) st) Q :=
  seq (prim fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) c

/-- A store to a global register from an exact start, followed by `st`. -/
theorem store_seq {j : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g', r))
    (he : write g j (e.eval r) = g') (k : P.Triple w W G n (· = (g', r)) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.store j e) st) Q :=
  seq (store fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

end Steps

/-! ### Invertible moves of global registers -/

/-- **The restore law of `withMoved`.** Let `v` be the value of `e` once global register `j` is
in register `t`. If the body, started with `v` added to global register `j`, ends with the same
global registers, the statement ends with the global registers it started with. -/
theorem withMoved {j t : ℕ} {e : Expr} {g r : List ℕ} {v : ℕ}
    {Q : List ℕ × List ℕ → Prop} (hj : j < g.length)
    (hv : e.eval (write r t (g.getD j 0)) = v)
    (hfit : Fits W G (g, r))
    (hs : P.Triple w W G n (· = (write g j (g.getD j 0 + v), write r t (g.getD j 0))) s fun y =>
      y.1 = write g j (g.getD j 0 + v) ∧ e.eval (write y.2 t (g.getD j 0 + v)) = v ∧
        width (write y.2 t (g.getD j 0 + v)) ≤ W ∧ Q (g, write y.2 t (g.getD j 0 + v))) :
    P.Triple w W G n (· = (g, r)) (.withMoved j t e s) Q := by
  rintro _ rfl
  obtain ⟨⟨g₁, r₁⟩, hr, rfl, he, hw₁, hq⟩ := hs _ rfl
  simp only at he hw₁ hq
  have hf₀ := hr.fits_start
  have hf₁ : Fits W G (write g j (g.getD j 0 + v), write r₁ t (g.getD j 0 + v)) :=
    ⟨hr.fits_end.1, hw₁⟩
  have hf₂ : Fits W G (g, write r₁ t (g.getD j 0 + v)) := ⟨hfit.1, hw₁⟩
  have hft : Fits W G (g, write r t (g.getD j 0)) := ⟨hfit.1, hf₀.2⟩
  set a := g.getD j 0
  have h₁ : (Expr.add (.reg t) e).eval (write r t a) = a + v := by
    rw [Expr.eval_add, Expr.eval_reg, getD_write_self, hv]
  have h₂ : (write g j (a + v)).getD j 0 = a + v := getD_write_self ..
  have h₃ : (Expr.sub (.reg t) e).eval (write r₁ t (a + v)) = a := by
    rw [Expr.eval_sub, Expr.eval_reg, getD_write_self, he]
    omega
  have h₄ : write (write g j (a + v)) j a = g := by rw [write_write, write_getD_self hj]
  have r₂ : P.Runs w W G (.store j (.add (.reg t) e)) (g, write r t a) n
      (write g j (a + v), write r t a) := by
    have := Runs.store (P := P) (w := w) (n := n) (e := .add (.reg t) e) (j := j) hft
      (by rw [h₁]; exact hf₀)
    rwa [h₁] at this
  have r₃ : P.Runs w W G (.load t j) (write g j (a + v), r₁) n
      (write g j (a + v), write r₁ t (a + v)) := by
    have := Runs.load (P := P) (w := w) (n := n) (i := t) (j := j) hr.fits_end
      (by rw [h₂]; exact hf₁)
    rwa [h₂] at this
  have r₄ : P.Runs w W G (.store j (.sub (.reg t) e)) (write g j (a + v), write r₁ t (a + v)) n
      (g, write r₁ t (a + v)) := by
    have := Runs.store (P := P) (w := w) (n := n) (e := .sub (.reg t) e) (j := j) hf₁
      (by rw [h₃, h₄]; exact hf₂)
    rwa [h₃, h₄] at this
  exact ⟨_, .seq (.load hfit hft) (.seq r₂ (.seq hr (.seq r₃ r₄))), hq⟩

end Triple

end Turing.CounterProgram.WithCalls
