/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lists of numbers in one register

A counter program with calls keeps a list of numbers of unbounded length in one register as a
stream of base-`4` digits, read from the least significant digit: every number is written by its
binary digits, least significant first, as the digits `2` and `3`, and ends with the digit `1`.
The encoding of a list has about twice as many binary digits as its numbers together.

## Main definitions

* `Turing.CounterProgram.WithCalls.Nums.cons`: a number in front of an encoded list.
* `Turing.CounterProgram.WithCalls.Nums.enc`: the encoding of a list.
* `Turing.CounterProgram.WithCalls.Nums.nth`, `Turing.CounterProgram.WithCalls.Nums.drop`: an
  entry, and the list without its first entries.

## Main results

* `Turing.CounterProgram.WithCalls.Nums.nth_enc`, `Turing.CounterProgram.WithCalls.Nums.drop_enc`:
  decoding.
* `Turing.CounterProgram.WithCalls.Nums.enc_injective`: the encoding is injective.
* `Turing.CounterProgram.WithCalls.Nums.cons_lt`,
  `Turing.CounterProgram.WithCalls.Nums.size_enc_le`: the size of `cons` and of an encoded list.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls.Nums

/-- The binary digits of `v`, least significant first, as the base-`4` digits `2` and `3`. -/
def code (v : ℕ) : ℕ := if v = 0 then 0 else (2 + v % 2) + 4 * code (v / 2)
decreasing_by omega

/-- The number `v` in front of the encoded list `E`. -/
def cons (v E : ℕ) : ℕ := code v + 4 ^ Nat.size v * (1 + 4 * E)

/-- The encoding of a list of numbers. -/
def enc : List ℕ → ℕ
  | [] => 0
  | v :: l => cons v (enc l)

/-- The first number of an encoded list. -/
def hd (E : ℕ) : ℕ := if 2 ≤ E % 4 then (E % 4 - 2) + 2 * hd (E / 4) else 0
decreasing_by omega

/-- An encoded list without its first number. -/
def tl (E : ℕ) : ℕ := if 2 ≤ E % 4 then tl (E / 4) else E / 4
decreasing_by omega

/-- The encoded list `E` without its first `j` numbers. -/
def drop : ℕ → ℕ → ℕ
  | 0, E => E
  | j + 1, E => drop j (tl E)

/-- The number `j` of the encoded list `E`. -/
def nth (j E : ℕ) : ℕ := hd (drop j E)

theorem code_pos {v : ℕ} (h : v ≠ 0) : code v = (2 + v % 2) + 4 * code (v / 2) := by
  rw [code]; simp [h]

@[simp] theorem code_zero : code 0 = 0 := by rw [code]; simp

theorem cons_zero (E : ℕ) : cons 0 E = 1 + 4 * E := by simp [cons, Nat.size_zero]

theorem cons_pos {v : ℕ} (h : v ≠ 0) (E : ℕ) : cons v E = (2 + v % 2) + 4 * cons (v / 2) E := by
  rw [cons, cons, code_pos h, (Nat.size_div_two_add_one h).symm, pow_succ]
  ring

private theorem hd_tl_cons (v E : ℕ) : hd (cons v E) = v ∧ tl (cons v E) = E := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [cons_zero, hd, tl]
      have h1 : ¬ 2 ≤ (1 + 4 * E) % 4 := by omega
      simp only [h1, ↓reduceIte, true_and]
      omega
    · have h4 : ((2 + v % 2) + 4 * cons (v / 2) E) % 4 = 2 + v % 2 := by omega
      have hq : ((2 + v % 2) + 4 * cons (v / 2) E) / 4 = cons (v / 2) E := by omega
      obtain ⟨ih₁, ih₂⟩ := ih (v / 2) (by omega)
      have h2 : 2 ≤ 2 + v % 2 := by omega
      rw [cons_pos hv.ne', hd, tl, h4, hq]
      simp only [h2, ↓reduceIte, ih₁, ih₂, and_true]
      omega

@[simp] theorem hd_cons (v E : ℕ) : hd (cons v E) = v := (hd_tl_cons v E).1

@[simp] theorem tl_cons (v E : ℕ) : tl (cons v E) = E := (hd_tl_cons v E).2

@[simp] theorem drop_zero (E : ℕ) : drop 0 E = E := rfl

@[simp] theorem drop_succ_cons (j v E : ℕ) : drop (j + 1) (cons v E) = drop j E := by
  simp [drop]

@[simp] theorem nth_zero_cons (v E : ℕ) : nth 0 (cons v E) = v := by simp [nth]

@[simp] theorem nth_succ_cons (j v E : ℕ) : nth (j + 1) (cons v E) = nth j E := by
  simp [nth]

theorem drop_enc (j : ℕ) (l : List ℕ) : drop j (enc l) = enc (l.drop j) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil =>
      have h0 : ∀ i, drop i 0 = 0 := fun i => by
        induction i with
        | zero => rfl
        | succ i ih => rw [drop, show tl 0 = 0 by rw [tl]; simp, ih]
      exact h0 _
    | cons v l => simpa [enc] using ih l

theorem nth_enc (j : ℕ) (l : List ℕ) (h : j < l.length) : nth j (enc l) = l[j] := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons v l => simp [enc]
  | succ j ih =>
    cases l with
    | nil => simp at h
    | cons v l => simpa [enc] using ih l (by simpa using h)

theorem code_lt_pow_size (v : ℕ) : code v < 4 ^ Nat.size v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp
    · rw [code_pos hv.ne', (Nat.size_div_two_add_one hv.ne').symm, pow_succ]
      have := ih (v / 2) (by omega)
      omega

theorem cons_pos_lt (v E : ℕ) : 0 < cons v E := by
  unfold cons
  have : 0 < 4 ^ Nat.size v := by positivity
  have : 0 < 4 ^ Nat.size v * (1 + 4 * E) := Nat.mul_pos this (by omega)
  omega

theorem enc_eq_zero {l : List ℕ} : enc l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [enc]
  | cons v l => simp only [enc, reduceCtorEq, iff_false]; exact (cons_pos_lt v _).ne'

theorem enc_injective : Function.Injective enc := by
  intro l l' h
  induction l generalizing l' with
  | nil => exact (enc_eq_zero.mp h.symm).symm
  | cons v l ih =>
    cases l' with
    | nil => exact absurd h (cons_pos_lt _ _).ne'
    | cons v' l' =>
      have h₁ := congrArg hd h
      have h₂ := congrArg tl h
      simp only [enc, hd_cons, tl_cons] at h₁ h₂
      rw [h₁, ih h₂]

/-- **The size of `cons`**: the encoding grows by at most twice the digits of the number, plus
two. -/
theorem cons_lt {v E s t : ℕ} (hv : v < 2 ^ s) (hE : E < 2 ^ t) :
    cons v E < 2 ^ (2 * s + t + 2) := by
  have hl := Nat.size_le.mpr hv
  have hc := code_lt_pow_size v
  have h4 : 4 ^ Nat.size v ≤ 2 ^ (2 * s) := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact Nat.pow_le_pow_right (by omega) hl
  have h4' : 0 < 4 ^ Nat.size v := by positivity
  rw [show 2 * s + t + 2 = 2 * s + (t + 2) by omega, pow_add]
  unfold cons
  have : 1 + 4 * E + 1 ≤ 2 ^ (t + 2) := by rw [pow_add]; omega
  calc code v + 4 ^ Nat.size v * (1 + 4 * E) < 4 ^ Nat.size v * (1 + 4 * E + 1) := by nlinarith
    _ ≤ 2 ^ (2 * s) * 2 ^ (t + 2) := Nat.mul_le_mul h4 this

theorem hd_le (E : ℕ) : hd E ≤ E := by
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    rw [hd]
    split_ifs
    · have := ih (E / 4) (by omega)
      omega
    · omega

theorem tl_le (E : ℕ) : tl E ≤ E := by
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    rw [tl]
    split_ifs
    · have := ih (E / 4) (by omega)
      omega
    · omega

theorem drop_le (j E : ℕ) : drop j E ≤ E := by
  induction j generalizing E with
  | zero => exact le_rfl
  | succ j ih => exact (ih (tl E)).trans (tl_le E)

theorem nth_le (j E : ℕ) : nth j E ≤ E := (hd_le _).trans (drop_le j E)

theorem le_cons_left (v E : ℕ) : v ≤ cons v E := by simpa using nth_le 0 (cons v E)

theorem le_cons_right (v E : ℕ) : E ≤ cons v E := by simpa using tl_le (cons v E)

/-- The digits of `cons`: at most twice those of the number, plus two. -/
theorem size_cons_le (v E : ℕ) : Nat.size (cons v E) ≤ 2 * Nat.size v + Nat.size E + 2 :=
  Nat.size_le.mpr (cons_lt (Nat.lt_size_self v) (Nat.lt_size_self E))

/-- **The digits of an encoded list**: at most twice those of its numbers, plus two for each. -/
theorem size_enc_le (l : List ℕ) : Nat.size (enc l) ≤ 2 * (l.map Nat.size).sum + 2 * l.length := by
  induction l with
  | nil => simp [enc]
  | cons v l ih =>
    have := size_cons_le v (enc l)
    simp only [enc, List.map_cons, List.sum_cons, List.length_cons]
    omega

end Turing.CounterProgram.WithCalls.Nums
