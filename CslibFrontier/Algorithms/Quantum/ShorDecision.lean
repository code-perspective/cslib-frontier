/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Algorithms.Quantum.Shor
import CslibFrontier.Computability.Complexity.Classes.BQP.AdaptiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Factoring as a decision problem is in `BQP`

**Factoring as a decision problem** (`Cslib.Complexity.FACTORING`) asks, for natural numbers `N`
and `k` written in binary, whether `N` has a prime factor at most `k`. It is in `BQP`
(`Cslib.Complexity.FACTORING_mem_BQP`): Shor's search with small error
(`Cslib.Quantum.exists_uniformCircuitFamily_factor_pow`) factors `N` completely, and the prime
factors are compared with `k`.

The complete factorization is computed by the adaptive procedure of
`Cslib.Complexity.mem_BQP_of_adaptiveSearch`. It keeps a list of numbers still to be split and a
list of numbers set aside, starting from `[N]` and `[]`. Each round asks for a divisor other than
`1` and itself of the first number `m` still to be split. When the answer is such a divisor `d`,
`m` is replaced by `d` and `m / d`; otherwise `m` is set aside. The search finds such a divisor
whenever one exists, so the numbers set aside are `1` or prime (or `0` when `N = 0`): no primality
test is needed. With
`n` the length of the input, `2 n + 2` rounds split every number, since every round increases
twice the number of numbers set aside plus the number of numbers still to be split, and at most
`n + 1` numbers ever appear. For `N = 0` the answer is whether `k ≥ 2`.

**Scope.** Step 5 of the Shor plan (issue 20506): the `BQP` decision version of factoring, over
the binary encoding of pairs `(N, k)`. Discrete logarithms are a follow-up.

## Main definitions

* `Cslib.Complexity.FactorBoundInstance`, `Cslib.Complexity.encFactorBoundInstance`: instances
  `(N, k)` and their binary encoding.
* `Cslib.Complexity.FACTORING`: the instances `(N, k)` such that `N` has a prime factor at most
  `k`.

## Main results

* `Cslib.Complexity.FACTORING_mem_BQP`: factoring as a decision problem is in `BQP`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5 (arXiv:quant-ph/9508027v2, pp. 15–19); the source states
  factoring as a search problem, and the decision version is its standard corollary.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An instance of factoring as a decision problem: a number `N` and a bound `k`. -/
@[ext]
structure FactorBoundInstance where
  /-- The number to factor. -/
  N : ℕ
  /-- The bound on the prime factor. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The binary encoding of factoring instances: `N` in binary, least significant bit first and
framed, then `k` in binary (`encProd encNat encNat`). -/
enc_structure encFactorBoundInstance : FactorBoundInstance where
  N : encNat,
  k : encNat

private example (x : FactorBoundInstance) :
    encFactorBoundInstance x = encProd encNat encNat (x.N, x.k) := rfl

/-- **Factoring as a decision problem**: the instances `(N, k)` such that `N` has a prime factor
at most `k`. Every prime divides `0`, so `(0, k)` is a member exactly when `k ≥ 2`. -/
@[expose] def FACTORING : Set FactorBoundInstance := {x | ∃ p, p.Prime ∧ p ∣ x.N ∧ p ≤ x.k}

end Cslib.Complexity

namespace Cslib.Quantum.ShorDecision

open Cslib.BitString Turing.MultiTapeTM

/-- One round of the complete factorization of the numbers `s.1` still to be split, with the
numbers `s.2` set aside: the first number `m` still to be split is replaced by `d` and `m / d`
when `d` is a divisor of `m` other than `1` and `m`, and is set aside otherwise. -/
private def step (s : List ℕ × List ℕ) (d : ℕ) : List ℕ × List ℕ :=
  if s.1.isEmpty then s
  else if 1 < d ∧ d < s.1.headD 0 ∧ s.1.headD 0 % d = 0 then
    (d :: s.1.headD 0 / d :: s.1.tail, s.2)
  else (s.1.tail, s.1.headD 0 :: s.2)

private theorem step_nil (done : List ℕ) (d : ℕ) : step ([], done) d = ([], done) := rfl

private theorem step_cons (m : ℕ) (todo done : List ℕ) (d : ℕ) :
    step (m :: todo, done) d = if 1 < d ∧ d < m ∧ m % d = 0 then (d :: m / d :: todo, done)
      else (todo, m :: done) := rfl

/-- The numbers after the rounds with the answers `ys`, starting from `N`. -/
private def run (N : ℕ) (ys : List (List Bool)) : List ℕ × List ℕ :=
  (ys.map lsbValue).foldl step ([N], [])

/-- The question after the answers `ys`: the first number still to be split, or `0`, in binary
with as many digits as the input has. -/
private def query (a : ℕ × ℕ) (ys : List (List Bool)) : List Bool :=
  lowBits (encProd encNat encNat a).length ((run a.1 ys).1.headD 0)

/-- The decision after the answers `ys`: for `N = 0`, whether `2 ≤ k`; otherwise whether a number
set aside lies between `2` and `k`. -/
private def answer (a : ℕ × ℕ) (ys : List (List Bool)) : Bool :=
  if a.1 = 0 then decide (2 ≤ a.2)
  else (run a.1 ys).2.any fun p => decide (1 < p) && decide (p ≤ a.2)

/-- The invariant of every run: the numbers are at most `N`, `N` itself or at least `2`, multiply
to `N`, and there are at most `size N + 1` of them. -/
private def Inv (N : ℕ) (s : List ℕ × List ℕ) : Prop :=
  (∀ p ∈ s.1 ++ s.2, p ≤ N ∧ (p = N ∨ 2 ≤ p)) ∧ (s.1 ++ s.2).prod = N ∧
    (s.1 ++ s.2).length ≤ N.size + 1

private theorem inv_of_perm {N : ℕ} {s t : List ℕ × List ℕ} (h : (s.1 ++ s.2).Perm (t.1 ++ t.2))
    (hs : Inv N s) : Inv N t :=
  ⟨fun p hp => hs.1 p (h.mem_iff.mpr hp), h.prod_eq ▸ hs.2.1, h.length_eq ▸ hs.2.2⟩

/-- A split keeps the invariant. -/
private theorem inv_split {N m d : ℕ} {todo done : List ℕ} (hd : 1 < d ∧ d < m ∧ m % d = 0)
    (h : Inv N (m :: todo, done)) : Inv N (d :: m / d :: todo, done) := by
  obtain ⟨hmem, hprod, hlen⟩ := h
  dsimp only at hmem hprod hlen ⊢
  obtain ⟨hmN, -⟩ := hmem m (by simp)
  have hk : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd.2.2)
  have hk2 : 2 ≤ m / d := by
    by_contra hk1
    have : d * (m / d) ≤ d * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hkm : m / d ≤ m := Nat.div_le_self _ _
  have hmem' : ∀ p ∈ (d :: m / d :: todo) ++ done, p ≤ N ∧ 2 ≤ p := by
    intro p hp
    simp only [List.cons_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨by omega, hd.1⟩
    · exact ⟨by omega, hk2⟩
    · obtain ⟨h1, h2⟩ := hmem p (by simp [hp])
      exact ⟨h1, h2.elim (fun h => by omega) id⟩
  have hprod' : ((d :: m / d :: todo) ++ done).prod = N := by
    rw [← hprod]
    simp only [List.cons_append, List.prod_cons, ← mul_assoc, hk]
  refine ⟨fun p hp => ⟨(hmem' p hp).1, Or.inr (hmem' p hp).2⟩, hprod', ?_⟩
  have h2 : 2 ^ ((d :: m / d :: todo) ++ done).length ≤ N :=
    hprod' ▸ List.pow_length_le_prod _ _ fun p hp => (hmem' p hp).2
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h2.trans_lt (Nat.lt_size_self N))
  simp only [List.cons_append, List.length_cons, List.length_append] at hlen this ⊢
  omega

private theorem inv_step {N : ℕ} {s : List ℕ × List ℕ} (d : ℕ) (h : Inv N s) :
    Inv N (step s d) := by
  obtain ⟨_ | ⟨m, todo⟩, done⟩ := s
  · exact h
  rw [step_cons]
  split_ifs with hd
  · exact inv_split hd h
  · exact inv_of_perm (by simp [List.perm_middle.symm]) h

private theorem inv_run (N : ℕ) (ys : List (List Bool)) : Inv N (run N ys) := by
  have h0 : Inv N ([N], []) := ⟨by simp, by simp, by simp⟩
  unfold run
  generalize ([N], ([] : List ℕ)) = s at h0 ⊢
  induction ys.map lsbValue generalizing s with
  | nil => exact h0
  | cons d ds ih => exact ih _ (inv_step d h0)

private theorem size_le (a : ℕ × ℕ) : a.1.size ≤ (encProd encNat encNat a).length := by
  rw [length_encProd, encNat_apply, ← Nat.size_eq_bits_len]
  omega

private theorem lt_two_pow (a : ℕ × ℕ) : a.1 < 2 ^ (encProd encNat encNat a).length :=
  (Nat.lt_size_self a.1).trans_le (Nat.pow_le_pow_right (by norm_num) (size_le a))

/-- The binary numeral of the first number still to be split has value that number. -/
private theorem lsbValue_query (a : ℕ × ℕ) (ys : List (List Bool)) :
    lsbValue (query a ys) = (run a.1 ys).1.headD 0 := by
  refine lsbValue_lowBits ((?_ : _ ≤ a.1).trans_lt (lt_two_pow a))
  have hinv := inv_run a.1 ys
  rcases hs : run a.1 ys with ⟨_ | ⟨m, todo⟩, done⟩
  · simp
  · rw [hs] at hinv
    exact (hinv.1 m (by simp)).1

/-- A number `m` at least `2` and not prime has an answer. -/
private theorem exists_factorOk (a : ℕ × ℕ) (ys : List (List Bool)) {m : ℕ}
    (hm : (run a.1 ys).1.headD 0 = m) (h2 : 2 ≤ m) (hp : ¬ m.Prime) :
    ∃ y, factorOk (query a ys, y) = true := by
  have hmN : m < 2 ^ (encProd encNat encNat a).length := by
    rw [← hm, ← lsbValue_query]
    exact lsbValue_lt _ |>.trans_eq (by simp [query])
  have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
  refine ⟨lowBits (encProd encNat encNat a).length m.minFac, ?_⟩
  unfold factorOk
  rw [lsbValue_lowBits (hlt.trans hmN), lsbValue_query, hm]
  exact decide_eq_true ⟨(Nat.minFac_prime (by omega)).one_lt, hlt,
    Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)⟩

private theorem run_take_succ (N : ℕ) (ys : List (List Bool)) {j : ℕ} (hj : j < ys.length) :
    run N (ys.take (j + 1)) = step (run N (ys.take j)) (lsbValue ys[j]) := by
  rw [run, run, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.foldl_append]
  rfl

/-- **The run with valid answers**: the numbers set aside are `1` or prime or `0`, and every round
with a number still to be split increases twice the number of numbers set aside plus the number
of numbers still to be split. -/
private theorem run_valid (a : ℕ × ℕ) (ys : List (List Bool))
    (hv : AdaptiveSearch.Valid factorOk (query a) ys) {j : ℕ} (hj : j ≤ ys.length) :
    (∀ p ∈ (run a.1 (ys.take j)).2, p ≤ 1 ∨ p.Prime) ∧ ((run a.1 (ys.take j)).1 = [] ∨
      2 * (run a.1 (ys.take j)).2.length + (run a.1 (ys.take j)).1.length = j + 1) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    obtain ⟨hdone, hpot⟩ := ih (by omega)
    rw [run_take_succ _ _ (by omega)]
    rcases hs : run a.1 (ys.take j) with ⟨_ | ⟨m, todo⟩, done⟩
    · rw [hs] at hdone
      rw [step_nil]
      exact ⟨hdone, Or.inl rfl⟩
    rw [hs] at hdone hpot
    simp only [List.cons_ne_nil, false_or, List.length_cons] at hpot
    rw [step_cons]
    split_ifs with hd
    · exact ⟨hdone, Or.inr (by simp only [List.length_cons]; omega)⟩
    · refine ⟨fun p hp => ?_, Or.inr (by simp only [List.length_cons]; omega)⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · by_contra hpm
        push Not at hpm
        have hsol := exists_factorOk a (ys.take j) (by rw [hs]; rfl) (by omega) hpm.2
        have hok := hv j (by omega) hsol
        unfold factorOk at hok
        rw [lsbValue_query, hs] at hok
        exact hd (by simpa using hok)
      · exact hdone p hp

/-- **The procedure decides factoring** on valid answers to `2 n + 2` questions. -/
private theorem answer_eq_true_iff (a : ℕ × ℕ) (ys : List (List Bool))
    (hlen : ys.length = 2 * (encProd encNat encNat a).length + 2)
    (hv : AdaptiveSearch.Valid factorOk (query a) ys) :
    answer a ys = true ↔ ⟨a.1, a.2⟩ ∈ Cslib.Complexity.FACTORING := by
  obtain ⟨N, k⟩ := a
  simp only [answer, Cslib.Complexity.FACTORING, Set.mem_ofPred_eq]
  split_ifs with hN
  · subst hN
    simp only [decide_eq_true_eq, dvd_zero, true_and]
    exact ⟨fun h => ⟨2, Nat.prime_two, h⟩, fun ⟨p, hp, hpk⟩ => hp.two_le.trans hpk⟩
  obtain ⟨hdone, hpot⟩ := run_valid (N, k) ys hv le_rfl
  rw [List.take_of_length_le le_rfl] at hdone hpot
  obtain ⟨hmem, hprod, hl⟩ := inv_run N ys
  have hsize := size_le (N, k)
  rcases hs : run N ys with ⟨todo, done⟩
  rw [hs] at hmem hprod hl hdone hpot
  have htodo : todo = [] := by
    refine hpot.resolve_right fun h => ?_
    simp only [List.length_append] at hl
    simp only at h hsize
    omega
  subst htodo
  simp only [List.nil_append] at hmem hprod
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, h1, hpk⟩
    exact ⟨p, (hdone p hp).resolve_left (by omega), hprod ▸ List.dvd_prod hp, hpk⟩
  · rintro ⟨q, hq, hqN, hqk⟩
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_prod_iff).mp (hprod ▸ hqN)
    have hp1 : 1 ≤ p := by
      rcases (hmem p hp).2 with h | h <;> omega
    rcases hdone p hp with h | h
    · exact absurd (Nat.le_of_dvd (by omega) hqp) (by have := hq.two_le; omega)
    · rw [(Nat.prime_dvd_prime_iff_eq hq h).mp hqp] at hqk
      exact ⟨p, hp, h.one_lt, hqk⟩

/-! ### Polynomial time -/

open ComputableInPolyTime

private theorem computableInPolyTime_step :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => step p.1 p.2)
      (encProd (encProd (encList encNat) (encList encNat)) encNat)
      (encProd (encList encNat) (encList encNat)) := by
  polytime [step]

/-- The encoding of the numbers of a run has length at most quadratic in the input. -/
private theorem length_encProd_le {N : ℕ} {s : List ℕ × List ℕ} (h : Inv N s) :
    (encProd (encList encNat) (encList encNat) s).length ≤
      3 * (N.size + 1) * (2 * N.size + 1) + 1 := by
  obtain ⟨hmem, -, hlen⟩ := h
  have hel (l : List ℕ) (hl : ∀ p ∈ l, p ≤ N) (hlN : l.length ≤ N.size + 1) :
      (encList encNat l).length ≤ (N.size + 1) * (2 * N.size + 1) :=
    length_encList_le_mul encNat hlN fun p hp => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hl p hp)
  simp only [List.length_append] at hlen
  have h1 := hel s.1 (fun p hp => (hmem p (List.mem_append_left _ hp)).1) (by omega)
  have h2 := hel s.2 (fun p hp => (hmem p (List.mem_append_right _ hp)).1) (by omega)
  rw [length_encProd]
  nlinarith

private theorem computableInPolyTime_run :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => run p.1.1 p.2)
      (encProd (encProd encNat encNat) (encList encBits))
      (encProd (encList encNat) (encList encNat)) := by
  have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.2.map lsbValue)
      (encProd (encProd encNat encNat) (encList encBits)) (encList encNat) := by
    polytime
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) =>
      (([p.1.1], []) : List ℕ × List ℕ))
      (encProd (encProd encNat encNat) (encList encBits))
      (encProd (encList encNat) (encList encNat)) := by
    polytime
  refine foldl_inv hlist hinit computableInPolyTime_step (fun p s => Inv p.1.1 s)
    (fun p => ⟨by simp, by simp, by simp⟩) (fun p s d _ h => inv_step d h)
    (size := fun p => 9 * ((encProd (encProd encNat encNat) (encList encBits) p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 9 2 fun _ => le_rfl) fun p s h => ?_
  have hN : p.1.1.size ≤ (encProd (encProd encNat encNat) (encList encBits) p).length := by
    have := size_le p.1
    rw [length_encProd]
    omega
  have := length_encProd_le h
  nlinarith

private theorem computableInPolyTime_query :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => query p.1 p.2)
      (encProd (encProd encNat encNat) (encList encBits)) encBits := by
  have := computableInPolyTime_run
  polytime [query]

private theorem computableInPolyTime_answer :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => answer p.1 p.2)
      (encProd (encProd encNat encNat) (encList encBits)) encBool := by
  have := computableInPolyTime_run
  polytime [answer]

end Cslib.Quantum.ShorDecision

namespace Cslib.Complexity

open Quantum Quantum.ShorDecision Turing.MultiTapeTM Cslib.BitString

/-- `2 n + 2` questions with error `(1 / 3) ^ (n + 2)` each err with probability at most
`1 / 3`. -/
private theorem two_mul_add_two_mul_le (n : ℕ) :
    ((2 * n + 2 : ℕ) : ℝ) * (1 / 3) ^ (n + 2) ≤ 1 / 3 := by
  have h : 2 * n + 2 ≤ 3 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity), pow_succ]
  have : ((2 * n + 2 : ℕ) : ℝ) ≤ 3 ^ (n + 1) := by exact_mod_cast h
  linarith

/-- **Factoring as a decision problem is in `BQP`**: a polynomial-time uniform family of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates decides with bounded error whether `N`
has a prime factor at most `k`, for `N` and `k` in binary. -/
theorem FACTORING_mem_BQP : FACTORING ∈ BQP encFactorBoundInstance := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_factor_pow (c := fun n => n + 2) (by polytime)
  have hpair : ComputableInPolyTime (fun p : FactorBoundInstance × List (List Bool) =>
      ((p.1.N, p.1.k), p.2)) (encProd encFactorBoundInstance (encList encBits))
      (encProd (encProd encNat encNat) (encList encBits)) := ComputableInPolyTime.of_eq fun _ => rfl
  refine mem_BQP_of_adaptiveSearch F (ok := factorOk) (L := id)
    (T := fun n => 2 * n + 2) (Q := fun p => query (p.1.N, p.1.k) p.2)
    (dec := fun p => answer (p.1.N, p.1.k) p.2) (δ := fun n => (1 / 3) ^ (n + 2))
    (by polytime) (by polytime) (computableInPolyTime_query.comp hpair)
    (fun a ys => by simp [query]) (computableInPolyTime_answer.comp hpair)
    two_mul_add_two_mul_le (fun a ys hs => ?_)
    fun a ys hl _ hv => answer_eq_true_iff (a.N, a.k) ys hl hv
  obtain ⟨y, hy⟩ := hs
  unfold factorOk at hy
  obtain ⟨hy1, hlt, hmod⟩ := of_decide_eq_true hy
  dsimp only at hy1 hlt hmod
  have hq := hF (query (a.N, a.k) ys) (by omega) fun hp =>
    ((hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod)).resolve_left (by omega)).not_lt hlt
  have hql : (query (a.N, a.k) ys).length = (encFactorBoundInstance a).length := by
    simp [query]
  rw [UniformCircuitFamily.searchProb_factorOk]
  simpa only [hql] using hq

end Cslib.Complexity
