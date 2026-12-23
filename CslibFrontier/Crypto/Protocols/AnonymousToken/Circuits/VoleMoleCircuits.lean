/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Algebraic Circuit Gadgets for `VOLE-ACT` and `VOLE-IHAT` (`vole-mole-rs`)

Exact algebraic `↔` equivalences, witness encoders, `MvPolynomial` total-degree bounds, and
ring-homomorphism functoriality for all non-Keccak/non-UOV witness constraints in `vole-mole-rs`
([VoleMoleRs2026]):

1. **Booleanity, flag byte, and initial-token zero-credit guard (`src/act/spend.rs`)**:
   `bitConstraint`, `flagByteConstraints`, and `initZeroConstraints` (`is_init · t_j = 0`,
   degree `2`).
2. **Full `64`-bit ripple-carry balance conservation (`src/act/spend.rs::carries`,
   `add_balances`)**: `rippleCarries`, `rippleCarryResidual` (degree `2`), `rippleSumBit`
   (degree `1`), and `rippleBalanceConstraints`, proving exact non-wrapping `65`-bit equivalence
   `t + x = t_next + d` in `ℕ` with unique carry witnesses `k1 = rippleCarries t x` and
   `k2 = rippleCarries t_next d`.
3. **Degree-`9` `eq_hi` `16`-bit strict range check (`src/ihat/redeem.rs::cmp_pair`,
   `add_range_constraints`)**: `CmpFlag`, `cmpPair`, `cmpLeaf`, `cmpTree`, `encodeEqHi`, and
   `rangeCheck16Deg9`, proving exact equivalence `show_index < max_shows` over `u16` with degree-`8`
   equality constraint `eq_hi + e = 0` and degree-`9` strict inequality constraint
   `lt_hi + e * lt_lo + 1 = 0`.
4. **One-hot Anchor selector (`src/ihat/mod.rs::selector_bytes`, `encode_selector`,
   `add_selector_constraints`)**: `oneHotSelectorBytes n = (n + 7) / 8`, `encodeOneHot`,
   `prefixXor`, `oneHotSelectorConstraints`, and `oneHotSelect`, proving exact equivalence over any
   characteristic-`2` integral domain (in particular `ZMod 2` and `BinaryField 128`) with degree-`2`
   pairwise exclusion `pre_u * b_{u+1} = 0`, degree-`1` unit sum `pre_{n-1} + 1 = 0`, and degree
   `≤ d + 1` selection.

## Main definitions

* `bitsToNat`, `bitConstraint`, `flagByteConstraints`, `initZeroConstraints`: `ℕ`-valued
  little-endian `ZMod 2` decoding, quadratic booleanity, padded flag byte, and initial-token guard.
* `rippleCarries`, `rippleCarryIn`, `rippleCarryResidual`, `rippleSumBit`,
  `rippleBalanceConstraints`: degree-`2` ripple-carry `65`-bit balance-conservation gadget.
* `CmpFlag`, `cmpPair`, `cmpLeaf`, `cmpTree`, `encodeEqHi`, `rangeCheck16Deg9EqRes`,
  `rangeCheck16Deg9LtRes`, `rangeCheck16Deg9`: degree-`9` `eq_hi` `16`-bit strict comparator.
* `oneHotSelectorBytes`, `encodeOneHot`, `prefixXor`, `oneHotSelectorConstraints`, `oneHotSelect`:
  one-hot Anchor selector constraints and linear selector combinator.

## Main results

* `initZeroConstraints_iff_imp`, `initZeroConstraints_iff_nat`: exact initial-token guard.
* `rippleBalanceConstraints_iff`, `rippleBalance_exists_iff`, `rippleCarryResidual_totalDegree_le`,
  `rippleSumBit_totalDegree_le`: exact `65`-bit ripple-carry balance equivalence and degree bounds.
* `rangeCheck16Deg9_iff`, `rangeCheck16Deg9_exists_iff`, `rangeCheck16Deg9EqRes_totalDegree_le_8`,
  `rangeCheck16Deg9LtRes_totalDegree_le_9`: exact degree-`9` range-check equivalence and degree
  bounds.
* `oneHotSelectorConstraints_iff`, `oneHotSelect_eq`, `oneHotSelect_totalDegree_le`: exact
  one-hot selector equivalence over any characteristic-`2` domain and degree `≤ d + 1`.
* `map_rippleCarryResidual`, `map_rippleSumBit`, `map_rangeCheck16Deg9EqRes`,
  `map_rangeCheck16Deg9LtRes`, `map_prefixXor`, `map_oneHotSelect`: ring-homomorphism
  functoriality.

## References

* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026], Spending.
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], Redemption.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/act/spend.rs`, `src/ihat/mod.rs`, `src/ihat/redeem.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits

open MvPolynomial Cslib Cslib.BitString
open scoped BigOperators

/-! ### Little-endian binary encoding over `ZMod 2` -/

private lemma toNat_bitEquiv (x : ZMod 2) : (bitEquiv x).toNat = x.val := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;> rfl

/-- Little-endian natural-number value of an `n`-bit `ZMod 2` vector, as the `ℕ`-valued
(non-wrapping) projection of `Cslib.BitString.zmodEquivFin`. -/
@[expose] def bitsToNat (n : ℕ) (b : Fin n → ZMod 2) : ℕ :=
  (BitString.zmodEquivFin n b : ℕ)

/-- Explicit positional-sum formula for `bitsToNat`. -/
theorem bitsToNat_eq_sum (n : ℕ) (b : Fin n → ZMod 2) :
    bitsToNat n b = ∑ i : Fin n, (b i).val * 2 ^ i.val := by
  change (BitString.equivFin n (fun i => bitEquiv (b i)) : ℕ) = _
  rw [BitString.val_equivFin_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [toNat_bitEquiv]

/-- The empty `ZMod 2` bit vector decodes to `0`. -/
@[simp, scoped grind =] theorem bitsToNat_zero (b : Fin 0 → ZMod 2) : bitsToNat 0 b = 0 :=
  Nat.lt_one_iff.mp (BitString.zmodEquivFin 0 b).isLt

/-- Embedding a `BitString n` via `Cslib.BitString.bitVal (ZMod 2)` preserves its unsigned
little-endian value `Cslib.BitString.equivFin`. -/
theorem bitsToNat_bitVal (n : ℕ) (b : BitString n) :
    bitsToNat n (fun i => bitVal (ZMod 2) (b i)) = (BitString.equivFin n b : ℕ) := by
  change (BitString.equivFin n (fun i => bitEquiv (bitVal (ZMod 2) (b i))) : ℕ) = _
  simp only [← bitEquiv_symm_apply, RingEquiv.apply_symm_apply]

private lemma bitsToNat_add (m n : ℕ) (b : Fin (m + n) → ZMod 2) :
    bitsToNat (m + n) b = bitsToNat m (fun i => b (Fin.castAdd n i)) +
      2 ^ m * bitsToNat n (fun i => b (Fin.natAdd m i)) := by
  simp only [bitsToNat_eq_sum, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring)

/-- Every `n`-bit `ZMod 2` vector decodes to a natural number strictly less than `2 ^ n`. -/
theorem bitsToNat_lt (n : ℕ) (b : Fin n → ZMod 2) : bitsToNat n b < 2 ^ n :=
  (BitString.zmodEquivFin n b).isLt

/-- `bitsToNat` is injective on `Fin n → ZMod 2`. -/
theorem bitsToNat_injective (n : ℕ) : Function.Injective (bitsToNat n) :=
  Fin.val_injective.comp (BitString.zmodEquivFin n).injective

/-- A `ZMod 2` bit vector decodes to `0` iff every bit is `0`. -/
theorem bitsToNat_eq_zero_iff (n : ℕ) (b : Fin n → ZMod 2) :
    bitsToNat n b = 0 ↔ ∀ i : Fin n, b i = 0 := by
  simp only [bitsToNat_eq_sum, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero,
    (Nat.two_pow_pos _).ne', or_false, ZMod.val_eq_zero]

/-! ### Boolean flags and initial-token zero-credit constraints -/

/-- Quadratic booleanity constraint `x * (x + 1) = 0`. -/
@[expose] def bitConstraint {F : Type*} [Ring F] (x : F) : Prop := x * (x + 1) = 0

/-- Padded flag-byte constraints: every bit satisfies `bitConstraint` and bits `1..7` vanish. -/
@[expose] def flagByteConstraints {F : Type*} [Ring F] (flags : Fin 8 → F) : Prop :=
  (∀ i : Fin 8, bitConstraint (flags i)) ∧ (∀ i : Fin 8, 1 ≤ i.val → flags i = 0)

/-- Quadratic initial-token zero-credit constraint `∀ j, bInit * t j = 0`. -/
@[expose] def initZeroConstraints {F : Type*} [Ring F] {w : ℕ} (bInit : F) (t : Fin w → F) : Prop :=
  ∀ j : Fin w, bInit * t j = 0

section CharTwoNoZeroDivisors
variable {F : Type*} [Ring F] [NoZeroDivisors F] [CharP F 2]

/-- Exact soundness and completeness of `bitConstraint` over any characteristic-`2` domain. -/
theorem bitConstraint_iff (x : F) : bitConstraint x ↔ x = 0 ∨ x = 1 := by
  rw [bitConstraint, mul_eq_zero, CharTwo.add_eq_zero]

/-- Exact characterization of `flagByteConstraints` over any characteristic-`2` domain. -/
theorem flagByteConstraints_iff (flags : Fin 8 → F) :
    flagByteConstraints flags ↔
      (flags 0 = 0 ∨ flags 0 = 1) ∧ (∀ i : Fin 8, i ≠ 0 → flags i = 0) :=
  ⟨fun ⟨hb, hp⟩ => ⟨(bitConstraint_iff _).mp (hb 0),
      fun i hi => hp i (Nat.one_le_iff_ne_zero.mpr fun hv => hi (Fin.ext hv))⟩,
   fun ⟨h0, hp⟩ => ⟨fun i => if hi : i = 0 then hi ▸ (bitConstraint_iff _).mpr h0
      else (hp i hi).symm ▸ (bitConstraint_iff 0).mpr (Or.inl rfl),
      fun i hi => hp i (fun h => by subst h; omega)⟩⟩

/-- Under `bitConstraint bInit`, `∀ j, bInit * t j = 0` holds iff `bInit = 1 → ∀ j, t j = 0`. -/
theorem initZeroConstraints_iff_imp {w : ℕ} {bInit : F} (hb : bitConstraint bInit)
    (t : Fin w → F) : initZeroConstraints bInit t ↔ (bInit = 1 → ∀ j : Fin w, t j = 0) := by
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  rcases (bitConstraint_iff bInit).mp hb with rfl | rfl <;> simp [initZeroConstraints]

end CharTwoNoZeroDivisors

/-- Unsigned-integer characterization of `initZeroConstraints` on any `BitString w` over any
nontrivial ring `F`. -/
theorem initZeroConstraints_iff_nat {F : Type*} [Ring F] [Nontrivial F] {w : ℕ}
    (b : Bool) (t : BitString w) :
    initZeroConstraints (bitVal F b) (fun j : Fin w => bitVal F (t j)) ↔
      (b = true → (BitString.equivFin w t : ℕ) = 0) := by
  cases b with
  | false => simp [initZeroConstraints, bitVal_false]
  | true =>
    simp only [initZeroConstraints, bitVal_true, one_mul, forall_const, ← bitsToNat_bitVal,
      bitsToNat_eq_zero_iff]
    exact forall_congr' fun j => by cases t j <;> simp [bitVal]

/-! ### Full `w`-bit ripple-carry balance adder (`src/act/spend.rs::carries`, `add_balances`) -/

/-- Carry-in to bit `i : Fin w` from a witness carry vector `k : Fin w → R` (`0` at `i = 0`,
`k (i - 1)` for `i > 0`). -/
@[expose] def rippleCarryIn {R : Type*} [Zero R] {w : ℕ} (k : Fin w → R) (i : Fin w) : R :=
  if hi : 0 < i.val then k ⟨i.val - 1, by omega⟩ else 0

/-- Degree-`2` majority carry-consistency residual at bit `i : Fin w`:
`(a_i * b_i + a_i * k_{in} + b_i * k_{in}) + k_i` (`add_balances` in `src/act/spend.rs`). -/
@[expose] def rippleCarryResidual {R : Type*} [CommRing R] {w : ℕ}
    (a b k : Fin w → R) (i : Fin w) : R :=
  a i * b i + a i * rippleCarryIn k i + b i * rippleCarryIn k i + k i

/-- Degree-`1` sum bit `i : Fin (w + 1)` produced by `add_balances`:
`a_i + b_i + k_{in}` for `i < w`, and carry-out `k (w - 1)` (or `0` if `w = 0`) at `i = w`. -/
@[expose] def rippleSumBit {R : Type*} [CommRing R] {w : ℕ}
    (a b k : Fin w → R) (i : Fin (w + 1)) : R :=
  if hi : i.val < w then
    let idx : Fin w := ⟨i.val, hi⟩
    a idx + b idx + rippleCarryIn k idx
  else if hw : 0 < w then k ⟨w - 1, by omega⟩ else 0

/-- Canonical `w`-bit ripple-carry witness `k_1 .. k_w` for `a + b`
(`src/act/spend.rs::carries`). -/
def rippleCarries {w : ℕ} (a b : Fin w → ZMod 2) : Fin w → ZMod 2 :=
  fun i => go i.val i.isLt
where
  go : (j : ℕ) → j < w → ZMod 2
  | 0, hj => a ⟨0, hj⟩ * b ⟨0, hj⟩
  | j + 1, hj =>
      let prev := go j (by omega)
      a ⟨j + 1, hj⟩ * b ⟨j + 1, hj⟩ + a ⟨j + 1, hj⟩ * prev + b ⟨j + 1, hj⟩ * prev

/-- Unfolding of `rippleCarries` at bit `0`. -/
@[simp, scoped grind =] theorem rippleCarries_zero {w : ℕ} (hw : 0 < w) (a b : Fin w → ZMod 2) :
    rippleCarries a b ⟨0, hw⟩ = a ⟨0, hw⟩ * b ⟨0, hw⟩ := by rfl

/-- Inductive recurrence of `rippleCarries` at bit `j + 1`. -/
theorem rippleCarries_succ {w : ℕ} (a b : Fin w → ZMod 2) {j : ℕ} (hj : j + 1 < w) :
    rippleCarries a b ⟨j + 1, hj⟩ =
      a ⟨j + 1, hj⟩ * b ⟨j + 1, hj⟩ + a ⟨j + 1, hj⟩ * rippleCarries a b ⟨j, by omega⟩ +
        b ⟨j + 1, hj⟩ * rippleCarries a b ⟨j, by omega⟩ := by
  rfl

/-- `rippleCarries a b` uniquely zeroes `rippleCarryResidual a b`. -/
theorem rippleCarryResidual_eq_zero_iff {w : ℕ} (a b k : Fin w → ZMod 2) :
    (∀ i : Fin w, rippleCarryResidual a b k i = 0) ↔ k = rippleCarries a b := by
  constructor
  · intro h
    funext ⟨j, hj⟩
    induction j with
    | zero =>
      have h0 := CharTwo.add_eq_zero.mp (h ⟨0, hj⟩)
      simp only [rippleCarryIn, lt_irrefl, ↓reduceDIte, mul_zero, add_zero] at h0
      exact h0.symm
    | succ j ih =>
      have hj' := CharTwo.add_eq_zero.mp (h ⟨j + 1, hj⟩)
      simp only [rippleCarryIn, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hj'
      rw [← hj', ih (by omega)]
      rfl
  · rintro rfl ⟨j, hj⟩
    cases j with
    | zero =>
      unfold rippleCarryResidual
      simp only [rippleCarryIn, lt_irrefl, ↓reduceDIte, mul_zero, add_zero, rippleCarries_zero]
      exact CharTwo.add_self_eq_zero _
    | succ j =>
      unfold rippleCarryResidual
      simp only [rippleCarryIn, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      rw [rippleCarries_succ]
      exact CharTwo.add_self_eq_zero _

private lemma full_adder_nat (a b c : ZMod 2) :
    a.val + b.val + c.val = (a + b + c).val + 2 * (a * b + a * c + b * c).val := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one c with rfl | rfl <;> decide

/-- Exact `(w + 1)`-bit natural-number addition identity for `rippleCarries` and `rippleSumBit`. -/
theorem ripple_sum_nat_eq {w : ℕ} (a b : Fin w → ZMod 2) :
    bitsToNat w a + bitsToNat w b =
      bitsToNat (w + 1) (rippleSumBit a b (rippleCarries a b)) := by
  let k := rippleCarries a b
  have hprefix : ∀ m (hm : m ≤ w),
      (∑ i : Fin m, (a ⟨i.val, by omega⟩).val * 2 ^ i.val) +
      (∑ i : Fin m, (b ⟨i.val, by omega⟩).val * 2 ^ i.val) =
      (∑ i : Fin m, (rippleSumBit a b k ⟨i.val, by omega⟩).val * 2 ^ i.val) +
      (if h0 : 0 < m then (k ⟨m - 1, by omega⟩).val else 0) * 2 ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      have hcin : rippleCarryIn k ⟨m, by omega⟩ =
          if h0 : 0 < m then k ⟨m - 1, by omega⟩ else 0 := rfl
      have hk : k ⟨m, by omega⟩ =
          a ⟨m, by omega⟩ * b ⟨m, by omega⟩ +
            a ⟨m, by omega⟩ * rippleCarryIn k ⟨m, by omega⟩ +
            b ⟨m, by omega⟩ * rippleCarryIn k ⟨m, by omega⟩ := by
        have hres := CharTwo.add_eq_zero.mp ((rippleCarryResidual_eq_zero_iff a b k).mpr rfl
          ⟨m, by omega⟩)
        exact hres.symm
      have hsum : rippleSumBit a b k ⟨m, by omega⟩ =
          a ⟨m, by omega⟩ + b ⟨m, by omega⟩ + rippleCarryIn k ⟨m, by omega⟩ := by
        simp only [rippleSumBit, show m < w by omega, ↓reduceDIte]
      have hfa := full_adder_nat (a ⟨m, by omega⟩) (b ⟨m, by omega⟩) (rippleCarryIn k ⟨m, by omega⟩)
      rw [← hsum, ← hk] at hfa
      have hcinVal : (rippleCarryIn k ⟨m, by omega⟩).val =
          if h0 : 0 < m then (k ⟨m - 1, by omega⟩).val else 0 := by
        rw [hcin]
        split_ifs <;> rfl
      simp only [Fin.val_castSucc, Fin.val_last, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        pow_succ'] at hih ⊢
      have hmul : ((a ⟨m, by omega⟩).val + (b ⟨m, by omega⟩).val +
          (rippleCarryIn k ⟨m, by omega⟩).val) * 2 ^ m =
          ((rippleSumBit a b k ⟨m, by omega⟩).val + 2 * (k ⟨m, by omega⟩).val) * 2 ^ m :=
        congrArg (· * 2 ^ m) hfa
      rw [hcinVal] at hmul
      linarith
  rw [bitsToNat_eq_sum, bitsToNat_eq_sum, bitsToNat_eq_sum, Fin.sum_univ_castSucc]
  have hw := hprefix w (le_refl w)
  have hlast : rippleSumBit a b k (Fin.last w) = if h0 : 0 < w then k ⟨w - 1, by omega⟩ else 0 := by
    simp only [rippleSumBit, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hlastVal : (rippleSumBit a b k (Fin.last w)).val =
      if h0 : 0 < w then (k ⟨w - 1, by omega⟩).val else 0 := by
    rw [hlast]
    split_ifs <;> rfl
  change (∑ i : Fin w, (a ⟨i.val, i.isLt⟩).val * 2 ^ i.val) +
      (∑ i : Fin w, (b ⟨i.val, i.isLt⟩).val * 2 ^ i.val) =
      (∑ i : Fin w, (rippleSumBit a b k ⟨i.val, by omega⟩).val * 2 ^ i.val) +
      (rippleSumBit a b k (Fin.last w)).val * 2 ^ w
  rw [hlastVal]
  exact hw

/-- Full `64`-bit ripple-carry balance-conservation constraint system matching
`src/act/spend.rs::SpendRelation::constraints`: degree-`2` carry consistency for `t + x` (`k1`)
and `t_next + d` (`k2`), plus degree-`1` equality of all `65` sum bits. -/
@[expose] def rippleBalanceConstraints (t x tn d k1 k2 : Fin 64 → ZMod 2) : Prop :=
  (∀ i : Fin 64, rippleCarryResidual t x k1 i = 0) ∧
  (∀ i : Fin 64, rippleCarryResidual tn d k2 i = 0) ∧
  (∀ i : Fin 65, rippleSumBit t x k1 i + rippleSumBit tn d k2 i = 0)

/-- **Exact `65`-bit ripple-carry balance equivalence**: `rippleBalanceConstraints t x tn d k1 k2`
holds iff `t + x = tn + d` as exact (non-wrapping `65`-bit) natural numbers and
`k1 = rippleCarries t x`, `k2 = rippleCarries tn d`. -/
theorem rippleBalanceConstraints_iff (t x tn d k1 k2 : Fin 64 → ZMod 2) :
    rippleBalanceConstraints t x tn d k1 k2 ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tn + bitsToNat 64 d ∧
        k1 = rippleCarries t x ∧ k2 = rippleCarries tn d := by
  simp only [rippleBalanceConstraints, rippleCarryResidual_eq_zero_iff]
  constructor
  · rintro ⟨rfl, rfl, hsum⟩
    refine ⟨?_, rfl, rfl⟩
    rw [ripple_sum_nat_eq, ripple_sum_nat_eq]
    exact congrArg (bitsToNat 65) (funext fun i => CharTwo.add_eq_zero.mp (hsum i))
  · rintro ⟨heq, rfl, rfl⟩
    refine ⟨rfl, rfl, fun i => CharTwo.add_eq_zero.mpr ?_⟩
    rw [ripple_sum_nat_eq, ripple_sum_nat_eq] at heq
    exact congrFun (bitsToNat_injective 65 heq) i

/-- Existential corollary: carry witnesses `(k1, k2)` exist iff `t + x = tn + d` in `ℕ`. -/
theorem rippleBalance_exists_iff (t x tn d : Fin 64 → ZMod 2) :
    (∃ k1 k2 : Fin 64 → ZMod 2, rippleBalanceConstraints t x tn d k1 k2) ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tn + bitsToNat 64 d :=
  ⟨fun ⟨k1, k2, h⟩ => ((rippleBalanceConstraints_iff t x tn d k1 k2).mp h).1,
   fun h => ⟨rippleCarries t x, rippleCarries tn d,
     (rippleBalanceConstraints_iff _ _ _ _ _ _).mpr ⟨h, rfl, rfl⟩⟩⟩

/-- Every `rippleCarryResidual` polynomial has `totalDegree ≤ 2` on degree-`≤ 1` inputs. -/
theorem rippleCarryResidual_totalDegree_le {σ R : Type*} [CommRing R] {w : ℕ}
    (a b k : Fin w → MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hk : ∀ i, (k i).totalDegree ≤ 1) (i : Fin w) :
    (rippleCarryResidual a b k i).totalDegree ≤ 2 := by
  have hcin : (rippleCarryIn k i).totalDegree ≤ 1 := by
    unfold rippleCarryIn
    split_ifs
    · exact hk _
    · simp only [MvPolynomial.totalDegree_zero, Nat.zero_le]
  have := ha i
  have := hb i
  have := hk i
  unfold rippleCarryResidual
  total_degree

/-- Every `rippleSumBit` polynomial has `totalDegree ≤ 1` on degree-`≤ 1` inputs. -/
theorem rippleSumBit_totalDegree_le {σ R : Type*} [CommRing R] {w : ℕ}
    (a b k : Fin w → MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1)
    (hk : ∀ i, (k i).totalDegree ≤ 1) (i : Fin (w + 1)) :
    (rippleSumBit a b k i).totalDegree ≤ 1 := by
  unfold rippleSumBit
  split_ifs with hi hw
  · have hcin : (rippleCarryIn k ⟨i.val, hi⟩).totalDegree ≤ 1 := by
      unfold rippleCarryIn
      split_ifs
      · exact hk _
      · simp only [MvPolynomial.totalDegree_zero, Nat.zero_le]
    have := ha ⟨i.val, hi⟩
    have := hb ⟨i.val, hi⟩
    total_degree
  · exact hk _
  · simp only [MvPolynomial.totalDegree_zero, Nat.zero_le]

/-! ### Degree-`9` `eq_hi` `16`-bit strict range check (`src/ihat/redeem.rs`) -/

/-- Pair of strict-less-than and equality indicator wires for a balanced comparator node. -/
structure CmpFlag (R : Type*) where
  /-- Strict less-than indicator wire. -/
  lt : R
  /-- Equality indicator wire. -/
  eq : R

/-- Combine high and low `CmpFlag` nodes (`src/ihat/redeem.rs::cmp_pair`). -/
def cmpPair {R : Type*} [CommRing R] (hi lo : CmpFlag R) : CmpFlag R :=
  ⟨hi.lt + hi.eq * lo.lt, hi.eq * lo.eq⟩

/-- Single-bit comparator leaf comparing witness wire `c` against public bit `b`. -/
def cmpLeaf {R : Type*} [CommRing R] (c : R) (b : Bool) : CmpFlag R :=
  if b then ⟨c + 1, c⟩ else ⟨0, c + 1⟩

/-- Balanced `2 ^ k`-bit comparator tree combining `cmpLeaf` nodes via `cmpPair`. -/
def cmpTree {R : Type*} [CommRing R] :
    (k : ℕ) → (Fin (2 ^ k) → R) → BitString (2 ^ k) → CmpFlag R
  | 0, c, m => cmpLeaf (c 0) (m 0)
  | k + 1, c, m => cmpPair
      (cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩))
      (cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩))

/-- `lt` projection of `cmpPair`. -/
@[simp, scoped grind =] theorem cmpPair_lt {R : Type*} [CommRing R] (hi lo : CmpFlag R) :
    (cmpPair hi lo).lt = hi.lt + hi.eq * lo.lt := by rfl

/-- `eq` projection of `cmpPair`. -/
@[simp, scoped grind =] theorem cmpPair_eq {R : Type*} [CommRing R] (hi lo : CmpFlag R) :
    (cmpPair hi lo).eq = hi.eq * lo.eq := by rfl

/-- `cmpLeaf` at public bit `true`. -/
@[simp, scoped grind =] theorem cmpLeaf_true {R : Type*} [CommRing R] (c : R) :
    cmpLeaf c true = ⟨c + 1, c⟩ := by rfl

/-- `cmpLeaf` at public bit `false`. -/
@[simp, scoped grind =] theorem cmpLeaf_false {R : Type*} [CommRing R] (c : R) :
    cmpLeaf c false = ⟨0, c + 1⟩ := by rfl

/-- Base case of `cmpTree`. -/
@[simp, scoped grind =] theorem cmpTree_zero {R : Type*} [CommRing R]
    (c : Fin (2 ^ 0) → R) (m : BitString (2 ^ 0)) :
    cmpTree 0 c m = cmpLeaf (c 0) (m 0) := by rfl

/-- Inductive step of `cmpTree`. -/
@[simp, scoped grind =] theorem cmpTree_succ {R : Type*} [CommRing R] (k : ℕ)
    (c : Fin (2 ^ (k + 1)) → R) (m : BitString (2 ^ (k + 1))) :
    cmpTree (k + 1) c m = cmpPair
      (cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩))
      (cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
        (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩)) := by rfl

/-- High byte (`bits 8..15`) of a `16`-bit vector. -/
@[expose] def hiByte {α : Type*} (v : Fin 16 → α) : Fin 8 → α :=
  fun i => v ⟨8 + i.val, by omega⟩

/-- Low byte (`bits 0..7`) of a `16`-bit vector. -/
@[expose] def loByte {α : Type*} (v : Fin 16 → α) : Fin 8 → α :=
  fun i => v ⟨i.val, by omega⟩

/-- Degree-`8` high-byte equality residual `eq_hi + e` (`add_constraint::<8>` in
`src/ihat/redeem.rs::add_range_constraints`). -/
@[expose] def rangeCheck16Deg9EqRes {R : Type*} [CommRing R]
    (c : Fin 16 → R) (m : BitString 16) (e : R) : R :=
  (cmpTree 3 (hiByte c) (hiByte m)).eq + e

/-- Degree-`9` strict inequality residual `(lt_hi + e * lt_lo) + 1` (`add_constraint::<9>` in
`src/ihat/redeem.rs::add_range_constraints`). -/
@[expose] def rangeCheck16Deg9LtRes {R : Type*} [CommRing R]
    (c : Fin 16 → R) (m : BitString 16) (e : R) : R :=
  (cmpTree 3 (hiByte c) (hiByte m)).lt + e * (cmpTree 3 (loByte c) (loByte m)).lt + 1

/-- Canonical `1`-byte `eq_hi` witness encoding `((c >> 8) == (m >> 8))` in bit `0` and `0` in
bits `1..7` (`src/ihat/redeem.rs::encode_redeem_witness`). -/
@[expose] def encodeEqHi (c : Fin 16 → ZMod 2) (m : BitString 16) : Fin 8 → ZMod 2 :=
  fun i => if i = 0 then (cmpTree 3 (hiByte c) (hiByte m)).eq else 0

/-- Full degree-`9` `16`-bit range constraint system matching `src/ihat/redeem.rs`:
padded `eqByte` (`flagByteConstraints`), degree-`8` `eq_hi + e = 0`, and degree-`9`
`lt_hi + e * lt_lo + 1 = 0`. -/
@[expose] def rangeCheck16Deg9 {F : Type*} [CommRing F]
    (c : Fin 16 → F) (m : BitString 16) (eqByte : Fin 8 → F) : Prop :=
  flagByteConstraints eqByte ∧
  rangeCheck16Deg9EqRes c m (eqByte 0) = 0 ∧
  rangeCheck16Deg9LtRes c m (eqByte 0) = 0

private lemma cmpPair_spec {hi lo : CmpFlag (ZMod 2)} {aHi bHi aLo bLo B : ℕ}
    (ha : aLo < B) (hb : bLo < B)
    (hhi : hi.lt = (if aHi < bHi then 1 else 0) ∧ hi.eq = (if aHi = bHi then 1 else 0))
    (hlo : lo.lt = (if aLo < bLo then 1 else 0) ∧ lo.eq = (if aLo = bLo then 1 else 0)) :
    (cmpPair hi lo).lt = (if aLo + B * aHi < bLo + B * bHi then 1 else 0) ∧
    (cmpPair hi lo).eq = (if aLo + B * aHi = bLo + B * bHi then 1 else 0) := by
  rcases lt_trichotomy aHi bHi with h1 | rfl | h1
  · have : B * aHi + B ≤ B * bHi := by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left B h1
    simp [cmpPair, hhi, h1, ne_of_lt h1, show aLo + B * aHi < bLo + B * bHi by omega,
      show aLo + B * aHi ≠ bLo + B * bHi by omega]
  · rcases lt_trichotomy aLo bLo with h2 | h2 | h2 <;>
      simp [cmpPair, hhi, hlo, h2, ne_of_lt, ne_of_gt, not_lt_of_gt]
  · have : B * bHi + B ≤ B * aHi := by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left B h1
    simp [cmpPair, hhi, not_lt_of_gt h1, ne_of_gt h1,
      show ¬ (aLo + B * aHi < bLo + B * bHi) by omega, show aLo + B * aHi ≠ bLo + B * bHi by omega]

private lemma cmpTree_spec (k : ℕ) (c : Fin (2 ^ k) → ZMod 2) (m : BitString (2 ^ k)) :
    (cmpTree k c m).lt =
      (if bitsToNat (2 ^ k) c < (BitString.equivFin (2 ^ k) m : ℕ) then 1 else 0) ∧
    (cmpTree k c m).eq =
      (if bitsToNat (2 ^ k) c = (BitString.equivFin (2 ^ k) m : ℕ) then 1 else 0) := by
  induction k with
  | zero =>
    rw [← bitsToNat_bitVal]
    revert c m
    decide
  | succ k ih =>
    have hsplit (v : Fin (2 ^ (k + 1)) → ZMod 2) : bitsToNat (2 ^ (k + 1)) v =
        bitsToNat (2 ^ k) (fun i => v ⟨i.val, by rw [pow_succ]; omega⟩) +
        2 ^ (2 ^ k) * bitsToNat (2 ^ k) (fun i => v ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩) := by
      rw [show bitsToNat (2 ^ (k + 1)) v =
            bitsToNat (2 ^ k + 2 ^ k) (fun i => v ⟨i.val, by rw [pow_succ]; omega⟩) by
          simp only [bitsToNat_eq_sum]
          exact Finset.sum_equiv (finCongr (by rw [pow_succ]; omega))
            (fun _ => by simp) (fun _ _ => rfl),
        bitsToNat_add]
      rfl
    rw [← bitsToNat_bitVal, hsplit c, hsplit (fun i => bitVal (ZMod 2) (m i)),
      bitsToNat_bitVal, bitsToNat_bitVal]
    exact cmpPair_spec (bitsToNat_lt _ _) (BitString.equivFin _ _).isLt (ih _ _) (ih _ _)

private lemma bitsToNat_16_split (v : Fin 16 → ZMod 2) :
    bitsToNat 16 v = bitsToNat 8 (loByte v) + 256 * bitsToNat 8 (hiByte v) :=
  bitsToNat_add 8 8 v

/-- **Exact degree-`9` range-check equivalence**: `rangeCheck16Deg9 c m eqByte` holds iff
`bitsToNat 16 c < equivFin 16 m` (strict `u16` inequality) AND `eqByte = encodeEqHi c m`. -/
theorem rangeCheck16Deg9_iff (c : Fin 16 → ZMod 2) (m : BitString 16) (eqByte : Fin 8 → ZMod 2) :
    rangeCheck16Deg9 c m eqByte ↔
      bitsToNat 16 c < (BitString.equivFin 16 m : ℕ) ∧ eqByte = encodeEqHi c m := by
  have hhi := cmpTree_spec 3 (hiByte c) (hiByte m)
  have hlo := cmpTree_spec 3 (loByte c) (loByte m)
  have hcomb := cmpPair_spec (bitsToNat_lt 8 (loByte c)) (BitString.equivFin 8 (loByte m)).isLt
    hhi hlo
  simp only [Nat.reducePow] at hcomb
  have hc16 := bitsToNat_16_split c
  have hm16 : (BitString.equivFin 16 m : ℕ) =
      (BitString.equivFin 8 (loByte m) : ℕ) + 256 * (BitString.equivFin 8 (hiByte m) : ℕ) := by
    rw [← bitsToNat_bitVal 16 m, bitsToNat_16_split]
    change bitsToNat 8 (fun i => bitVal (ZMod 2) (loByte m i)) +
        256 * bitsToNat 8 (fun i => bitVal (ZMod 2) (hiByte m i)) = _
    rw [bitsToNat_bitVal, bitsToNat_bitVal]
  constructor
  · rintro ⟨hflag, heqRes, hltRes⟩
    have he : eqByte 0 = (cmpTree 3 (hiByte c) (hiByte m)).eq :=
      (CharTwo.add_eq_zero.mp heqRes).symm
    have hbyte : eqByte = encodeEqHi c m := by
      funext i
      by_cases hi : i = 0
      · subst hi; simpa only [encodeEqHi, ↓reduceIte] using he
      · simp only [encodeEqHi, hi, ↓reduceIte, ((flagByteConstraints_iff eqByte).mp hflag).2 i hi]
    have hlt1 : (cmpPair (cmpTree 3 (hiByte c) (hiByte m))
        (cmpTree 3 (loByte c) (loByte m))).lt = 1 := by
      rw [cmpPair_lt, ← he]
      exact CharTwo.add_eq_zero.mp hltRes
    rw [hcomb.1] at hlt1
    have hltNat : bitsToNat 8 (loByte c) + 256 * bitsToNat 8 (hiByte c) <
        (BitString.equivFin 8 (loByte m) : ℕ) + 256 * (BitString.equivFin 8 (hiByte m) : ℕ) := by
      by_contra hnot
      rw [ite_eq_right hnot] at hlt1
      exact zero_ne_one hlt1
    exact ⟨by rw [hc16, hm16]; exact hltNat, hbyte⟩
  · rintro ⟨hlt, rfl⟩
    refine ⟨(flagByteConstraints_iff _).mpr ⟨ZMod.eq_zero_or_one _, fun i hi => by
      simp only [encodeEqHi, hi, ↓reduceIte]⟩, ?_, ?_⟩
    · simp only [rangeCheck16Deg9EqRes, encodeEqHi, ↓reduceIte, CharTwo.add_self_eq_zero]
    · simp only [rangeCheck16Deg9LtRes, encodeEqHi, ↓reduceIte]
      have hlt' : bitsToNat 8 (loByte c) + 256 * bitsToNat 8 (hiByte c) <
          (BitString.equivFin 8 (loByte m) : ℕ) + 256 * (BitString.equivFin 8 (hiByte m) : ℕ) := by
        rwa [← hc16, ← hm16]
      have hval : (cmpPair (cmpTree 3 (hiByte c) (hiByte m))
          (cmpTree 3 (loByte c) (loByte m))).lt = 1 := by
        rw [hcomb.1, ite_eq_left hlt']
      rw [cmpPair_lt] at hval
      rw [hval, CharTwo.add_self_eq_zero]

/-- Existential corollary: an `eq_hi` byte witness exists iff `show_index < max_shows`. -/
theorem rangeCheck16Deg9_exists_iff (c : Fin 16 → ZMod 2) (m : BitString 16) :
    (∃ eqByte : Fin 8 → ZMod 2, rangeCheck16Deg9 c m eqByte) ↔
      bitsToNat 16 c < (BitString.equivFin 16 m : ℕ) :=
  ⟨fun ⟨eqByte, h⟩ => ((rangeCheck16Deg9_iff c m eqByte).mp h).1,
   fun h => ⟨encodeEqHi c m, (rangeCheck16Deg9_iff c m _).mpr ⟨h, rfl⟩⟩⟩

private lemma cmpTree_deg_le {σ R : Type*} [CommRing R] (k : ℕ)
    (c : Fin (2 ^ k) → MvPolynomial σ R) (m : BitString (2 ^ k))
    (hc : ∀ i, (c i).totalDegree ≤ 1) :
    (cmpTree k c m).lt.totalDegree ≤ 2 ^ k ∧ (cmpTree k c m).eq.totalDegree ≤ 2 ^ k := by
  induction k with
  | zero =>
    unfold cmpTree cmpLeaf
    split_ifs <;> dsimp only <;> exact ⟨by total_degree, by total_degree⟩
  | succ k ih =>
    have hhi := ih (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩) (fun _ => hc _)
    have hlo := ih (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩) (fun _ => hc _)
    simp only [cmpTree, cmpPair, pow_succ]
    exact ⟨by total_degree, by total_degree⟩

/-- `rangeCheck16Deg9EqRes` has `totalDegree ≤ 8` on degree-`≤ 1` witness bits. -/
theorem rangeCheck16Deg9EqRes_totalDegree_le_8 {σ R : Type*} [CommRing R]
    (c : Fin 16 → MvPolynomial σ R) (m : BitString 16) (e : MvPolynomial σ R)
    (hc : ∀ i, (c i).totalDegree ≤ 1) (he : e.totalDegree ≤ 1) :
    (rangeCheck16Deg9EqRes c m e).totalDegree ≤ 8 := by
  have := (cmpTree_deg_le 3 (hiByte c) (hiByte m) (fun _ => hc _)).2
  unfold rangeCheck16Deg9EqRes
  total_degree

/-- `rangeCheck16Deg9LtRes` has `totalDegree ≤ 9` on degree-`≤ 1` witness bits. -/
theorem rangeCheck16Deg9LtRes_totalDegree_le_9 {σ R : Type*} [CommRing R]
    (c : Fin 16 → MvPolynomial σ R) (m : BitString 16) (e : MvPolynomial σ R)
    (hc : ∀ i, (c i).totalDegree ≤ 1) (he : e.totalDegree ≤ 1) :
    (rangeCheck16Deg9LtRes c m e).totalDegree ≤ 9 := by
  have := (cmpTree_deg_le 3 (hiByte c) (hiByte m) (fun _ => hc _)).1
  have := (cmpTree_deg_le 3 (loByte c) (loByte m) (fun _ => hc _)).1
  unfold rangeCheck16Deg9LtRes
  total_degree

/-! ### One-hot Anchor selector (`src/ihat/mod.rs::add_selector_constraints`) -/

/-- Byte length `⌈n / 8⌉` of the padded one-hot Anchor selector (`selector_bytes`). -/
@[expose] def oneHotSelectorBytes (n : ℕ) : ℕ := (n + 7) / 8

/-- Canonical padded one-hot witness vector (`encode_selector`): bit `idx` is `1`, all other
`8 * ⌈n / 8⌉ - 1` bits (including trailing padding bits `≥ n`) are `0`. -/
@[expose] def encodeOneHot (n idx : ℕ) : Fin (8 * oneHotSelectorBytes n) → ZMod 2 :=
  fun u => if u.val = idx ∧ idx < n then 1 else 0

/-- Running XOR prefix sum `pre(u) = ∑_{j ≤ u} b(j)` computed by `add_selector_constraints`. -/
@[expose] def prefixXor {R : Type*} [AddCommMonoid R] {n : ℕ} (b : Fin n → R) (u : Fin n) : R :=
  ∑ j : Fin n, if j ≤ u then b j else 0

/-- Prefix-XOR step relation: `prefixXor b ⟨u + 1, h⟩ = prefixXor b ⟨u, _⟩ + b ⟨u + 1, h⟩`. -/
theorem prefixXor_succ {R : Type*} [AddCommMonoid R] {n : ℕ} (b : Fin n → R)
    {u : ℕ} (hu : u + 1 < n) :
    prefixXor b ⟨u + 1, hu⟩ = prefixXor b ⟨u, by omega⟩ + b ⟨u + 1, hu⟩ := by
  unfold prefixXor
  have hsplit : ∀ j : Fin n,
      (if j ≤ ⟨u + 1, hu⟩ then b j else 0) =
        (if j ≤ ⟨u, by omega⟩ then b j else 0) + (if j = ⟨u + 1, hu⟩ then b j else 0) := by
    intro j
    by_cases hle : j.val ≤ u
    · have h1 : j ≤ ⟨u + 1, hu⟩ := Nat.le_succ_of_le hle
      have h2 : j ≤ ⟨u, by omega⟩ := hle
      have h3 : j ≠ ⟨u + 1, hu⟩ := fun h => by
        have hv : j.val = u + 1 := congrArg Fin.val h
        omega
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
    · by_cases heq : j = ⟨u + 1, hu⟩
      · subst heq
        have hnot : ¬ (⟨u + 1, hu⟩ : Fin n) ≤ ⟨u, by omega⟩ := Nat.not_succ_le_self u
        simp only [le_refl, ↓reduceIte, hnot, zero_add]
      · have hjgt : u + 1 < j.val := by
          have : j.val ≠ u + 1 := fun h => heq (Fin.ext h)
          omega
        have h1 : ¬ (j ≤ ⟨u + 1, hu⟩) := Nat.not_le_of_gt hjgt
        have h2 : ¬ (j ≤ ⟨u, by omega⟩) := Nat.not_le_of_gt (Nat.lt_of_succ_lt hjgt)
        simp only [h1, h2, heq, ↓reduceIte, add_zero]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- One-hot Anchor-selector constraints matching `src/ihat/mod.rs::add_selector_constraints` over
any commutative ring `F`:
1. bits `0..n-1` satisfy `bitConstraint` (degree `2`),
2. padding bits `n..8*⌈n/8⌉-1` vanish (degree `1`),
3. running-prefix pairwise exclusion `pre(u) * b(u + 1) = 0` for all `u + 1 < n` (degree `2`),
4. unit sum `pre(n - 1) + 1 = 0` (degree `1`). -/
@[expose] def oneHotSelectorConstraints {F : Type*} [CommRing F] (n : ℕ) (hn : 0 < n)
    (b : Fin (8 * oneHotSelectorBytes n) → F) : Prop :=
  let bN : Fin n → F := fun u => b ⟨u.val, by unfold oneHotSelectorBytes; omega⟩
  (∀ u : Fin n, bitConstraint (bN u)) ∧
  (∀ u : Fin (8 * oneHotSelectorBytes n), n ≤ u.val → b u = 0) ∧
  (∀ (u : ℕ) (hu : u + 1 < n), prefixXor bN ⟨u, by omega⟩ * bN ⟨u + 1, hu⟩ = 0) ∧
  prefixXor bN ⟨n - 1, by omega⟩ + 1 = 0

/-- **Exact one-hot selector equivalence** over ANY characteristic-`2` domain `F` (including both
`ZMod 2` and `BinaryField 128`): `oneHotSelectorConstraints n hn b` holds iff there is a unique
index `idx < n` with `b u = 1` at `u = idx` and `0` everywhere else (including all padding bits). -/
theorem oneHotSelectorConstraints_iff {F : Type*} [CommRing F] [NoZeroDivisors F] [CharP F 2]
    (n : ℕ) (hn : 0 < n) (b : Fin (8 * oneHotSelectorBytes n) → F) :
    oneHotSelectorConstraints n hn b ↔
      ∃ idx : Fin n, ∀ u : Fin (8 * oneHotSelectorBytes n),
        b u = if u.val = idx.val then 1 else 0 := by
  classical
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  let bN : Fin n → F := fun u => b ⟨u.val, by unfold oneHotSelectorBytes; omega⟩
  constructor
  · rintro ⟨hbit, hpad, hpair, hsum⟩
    have hpre_zero : ∀ k (hk : k < n),
        (∀ j : Fin n, j.val ≤ k → bN j = 0) → prefixXor bN ⟨k, hk⟩ = 0 := fun k hk hzero => by
      unfold prefixXor
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · exact hzero j hj
      · rfl
    have hex : ∃ j : Fin n, bN j = 1 := by
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ j : Fin n, bN j = 0 := fun j =>
        ((bitConstraint_iff (bN j)).mp (hbit j)).resolve_right (hnone j)
      have h0 : prefixXor bN ⟨n - 1, by omega⟩ = 0 :=
        hpre_zero (n - 1) (by omega) fun j _ => hall0 j
      rw [h0, zero_add] at hsum
      exact one_ne_zero hsum
    have hmin_ex : ∃ m, ∃ hm : m < n, bN ⟨m, hm⟩ = 1 :=
      let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩
    let idxVal := Nat.find hmin_ex
    obtain ⟨hidxLt, hidx1⟩ := Nat.find_spec hmin_ex
    have hlt_zero : ∀ j : Fin n, j.val < idxVal → bN j = 0 := fun j hj => by
      have hne : bN j ≠ 1 := fun h1 => Nat.find_min hmin_ex hj ⟨j.isLt, h1⟩
      exact ((bitConstraint_iff (bN j)).mp (hbit j)).resolve_right hne
    have hpre_at_idx : prefixXor bN ⟨idxVal, hidxLt⟩ = 1 := by
      unfold prefixXor
      rw [Finset.sum_eq_single ⟨idxVal, hidxLt⟩]
      · rw [ite_eq_left (le_refl _)]
        exact hidx1
      · intro j _ hne
        split_ifs with hj
        · exact hlt_zero j (lt_of_le_of_ne hj (fun h => hne (Fin.ext h)))
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hgt_zero : ∀ m (hm : m < n), idxVal < m →
        bN ⟨m, hm⟩ = 0 ∧ prefixXor bN ⟨m, hm⟩ = 1 := by
      intro m
      induction m with
      | zero => intro _ hlt; omega
      | succ m ih =>
        intro hm hlt
        have hprev : prefixXor bN ⟨m, by omega⟩ = 1 := by
          by_cases heq : m = idxVal
          · subst heq; exact hpre_at_idx
          · exact (ih (by omega) (by omega)).2
        have hmul := hpair m hm
        change prefixXor bN ⟨m, by omega⟩ * bN ⟨m + 1, hm⟩ = 0 at hmul
        rw [hprev, one_mul] at hmul
        refine ⟨hmul, ?_⟩
        rw [prefixXor_succ bN hm, hprev, hmul, add_zero]
    refine ⟨⟨idxVal, hidxLt⟩, fun u => ?_⟩
    by_cases hu : u.val < n
    · by_cases heq : u.val = idxVal
      · simp only [heq, ↓reduceIte]
        exact (congrArg b (Fin.ext heq)).trans hidx1
      · simp only [heq, ↓reduceIte]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hlt_zero ⟨u.val, hu⟩ hlt
        · exact (hgt_zero u.val hu hgt).1
    · have hne : u.val ≠ idxVal := by omega
      simp only [hne, ↓reduceIte]
      exact hpad u (Nat.not_lt.mp hu)
  · rintro ⟨idx, hb⟩
    have hbN (u : Fin n) : bN u = if u = idx then 1 else 0 := by
      simpa only [bN, Fin.ext_iff] using hb ⟨u.val, by unfold oneHotSelectorBytes; omega⟩
    have hpre (u : Fin n) : prefixXor bN u = if idx ≤ u then 1 else 0 := by
      unfold prefixXor
      rw [Finset.sum_eq_single idx]
      · simp only [hbN idx, ↓reduceIte]
      · intro j _ hne
        simp only [hbN j, hne, ↓reduceIte, ite_self]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · change bitConstraint (bN u)
      rw [hbN u]
      split_ifs <;> simp only [bitConstraint, zero_mul, CharTwo.add_self_eq_zero, mul_zero]
    · simp only [hb u, show u.val ≠ idx.val by omega, ↓reduceIte]
    · change prefixXor bN ⟨u, by omega⟩ * bN ⟨u + 1, hu⟩ = 0
      rw [hpre ⟨u, by omega⟩, hbN ⟨u + 1, hu⟩]
      by_cases hle : idx ≤ ⟨u, by omega⟩
      · have hne : (⟨u + 1, hu⟩ : Fin n) ≠ idx := fun h => by
          have h1 : idx.val ≤ u := hle
          have h2 : u + 1 = idx.val := congrArg Fin.val h
          omega
        simp only [hle, hne, ↓reduceIte, mul_zero]
      · simp only [hle, ↓reduceIte, zero_mul]
    · change prefixXor bN ⟨n - 1, by omega⟩ + 1 = 0
      have hle : idx ≤ ⟨n - 1, by omega⟩ := Nat.le_sub_one_of_lt idx.isLt
      rw [hpre ⟨n - 1, by omega⟩, ite_eq_left hle, CharTwo.add_self_eq_zero]

/-- Linear one-hot selection `∑ u : Fin n, b u * vals u`. -/
@[expose] def oneHotSelect {R : Type*} [CommRing R] {n : ℕ} (b vals : Fin n → R) : R :=
  ∑ u : Fin n, b u * vals u

/-- Whenever `b` is one-hot at `idx : Fin n`, `oneHotSelect b vals = vals idx`. -/
theorem oneHotSelect_eq {R : Type*} [CommRing R] {n : ℕ} (b vals : Fin n → R) (idx : Fin n)
    (hb : ∀ u : Fin n, b u = if u = idx then 1 else 0) :
    oneHotSelect b vals = vals idx := by
  unfold oneHotSelect
  rw [Finset.sum_eq_single idx]
  · simp only [hb idx, ↓reduceIte, one_mul]
  · intro u _ hne
    simp only [hb u, hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `oneHotSelect` has `totalDegree ≤ d + 1` when selector bits have degree `≤ 1` and values have
degree `≤ d`. -/
theorem oneHotSelect_totalDegree_le {σ R : Type*} [CommRing R] {n d : ℕ}
    (b vals : Fin n → MvPolynomial σ R)
    (hb : ∀ u, (b u).totalDegree ≤ 1) (hv : ∀ u, (vals u).totalDegree ≤ d) :
    (oneHotSelect b vals).totalDegree ≤ d + 1 := by
  unfold oneHotSelect
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
  have := hb u
  have := hv u
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-! ### Ring-homomorphism functoriality for circuit builders -/

section RingHomMap
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Ring homomorphisms commute with `rippleCarryIn`. -/
theorem map_rippleCarryIn {w : ℕ} (k : Fin w → R) (i : Fin w) :
    f (rippleCarryIn k i) = rippleCarryIn (f ∘ k) i := by
  unfold rippleCarryIn
  split_ifs <;> simp only [map_zero, Function.comp_apply]

/-- Ring homomorphisms commute with `rippleCarryResidual`. -/
theorem map_rippleCarryResidual {w : ℕ} (a b k : Fin w → R) (i : Fin w) :
    f (rippleCarryResidual a b k i) = rippleCarryResidual (f ∘ a) (f ∘ b) (f ∘ k) i := by
  unfold rippleCarryResidual
  simp only [map_add, map_mul, map_rippleCarryIn, Function.comp_apply]

/-- Ring homomorphisms commute with `rippleSumBit`. -/
theorem map_rippleSumBit {w : ℕ} (a b k : Fin w → R) (i : Fin (w + 1)) :
    f (rippleSumBit a b k i) = rippleSumBit (f ∘ a) (f ∘ b) (f ∘ k) i := by
  unfold rippleSumBit
  split_ifs <;> simp only [map_add, map_zero, map_rippleCarryIn, Function.comp_apply]

private lemma map_cmpTree : ∀ (k : ℕ) (c : Fin (2 ^ k) → R) (m : BitString (2 ^ k)),
    f (cmpTree k c m).lt = (cmpTree k (f ∘ c) m).lt ∧
    f (cmpTree k c m).eq = (cmpTree k (f ∘ c) m).eq
  | 0, c, m => by
    unfold cmpTree cmpLeaf
    cases m 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_one, map_zero,
      Function.comp_apply, and_self]
  | k + 1, c, m => by
    have hhi := map_cmpTree k (fun i => c ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨2 ^ k + i.val, by rw [pow_succ]; omega⟩)
    have hlo := map_cmpTree k (fun i => c ⟨i.val, by rw [pow_succ]; omega⟩)
      (fun i => m ⟨i.val, by rw [pow_succ]; omega⟩)
    exact ⟨by simp only [cmpTree, cmpPair, map_add, map_mul, hhi.1, hhi.2, hlo.1]; rfl,
      by simp only [cmpTree, cmpPair, map_mul, hhi.2, hlo.2]; rfl⟩

/-- Ring homomorphisms commute with `rangeCheck16Deg9EqRes`. -/
theorem map_rangeCheck16Deg9EqRes (c : Fin 16 → R) (m : BitString 16) (e : R) :
    f (rangeCheck16Deg9EqRes c m e) = rangeCheck16Deg9EqRes (f ∘ c) m (f e) := by
  simp only [rangeCheck16Deg9EqRes, map_add]
  exact congrArg (· + f e) (map_cmpTree f 3 (hiByte c) (hiByte m)).2

/-- Ring homomorphisms commute with `rangeCheck16Deg9LtRes`. -/
theorem map_rangeCheck16Deg9LtRes (c : Fin 16 → R) (m : BitString 16) (e : R) :
    f (rangeCheck16Deg9LtRes c m e) = rangeCheck16Deg9LtRes (f ∘ c) m (f e) := by
  simp only [rangeCheck16Deg9LtRes, map_add, map_mul, map_one]
  rw [(map_cmpTree f 3 (hiByte c) (hiByte m)).1, (map_cmpTree f 3 (loByte c) (loByte m)).1]
  rfl

/-- Ring homomorphisms commute with `prefixXor`. -/
theorem map_prefixXor {n : ℕ} (b : Fin n → R) (u : Fin n) :
    f (prefixXor b u) = prefixXor (f ∘ b) u := by
  simp only [prefixXor, map_sum, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [map_zero]

/-- Ring homomorphisms commute with `oneHotSelect`. -/
theorem map_oneHotSelect {n : ℕ} (b vals : Fin n → R) :
    f (oneHotSelect b vals) = oneHotSelect (f ∘ b) (f ∘ vals) := by
  simp only [oneHotSelect, map_sum, map_mul, Function.comp_apply]

end RingHomMap

/-! ### Checked boundary and non-vacuity witnesses -/

private example :
    let z64 : Fin 64 → ZMod 2 := fun _ => 0
    let o64 : Fin 64 → ZMod 2 := fun _ => 1
    let one64 : Fin 64 → ZMod 2 := fun i => if i.val = 0 then 1 else 0
    let k1 := rippleCarries o64 one64
    let k2 := rippleCarries one64 o64
    rippleBalanceConstraints o64 one64 one64 o64 k1 k2 ∧
    ¬ rippleBalanceConstraints o64 one64 z64 z64 k1 (rippleCarries z64 z64) ∧
    (∀ m : BitString 16, m = (BitString.equivFin 16).symm ⟨1, by decide⟩ →
      rangeCheck16Deg9 (fun _ => (0 : ZMod 2)) m (encodeEqHi (fun _ => 0) m)) ∧
    ¬ (∃ eqByte : Fin 8 → ZMod 2, rangeCheck16Deg9 (fun _ => (0 : ZMod 2))
        ((BitString.equivFin 16).symm ⟨0, by decide⟩) eqByte) ∧
    oneHotSelectorConstraints 5 (by decide) (encodeOneHot 5 3) ∧
    ¬ oneHotSelectorConstraints 5 (by decide) (fun _ => (0 : ZMod 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rippleBalanceConstraints_iff _ _ _ _ _ _).mpr ⟨add_comm _ _, rfl, rfl⟩
  · intro h
    have heq := ((rippleBalanceConstraints_iff _ _ _ _ _ _).mp h).1
    have hpos : 0 < bitsToNat 64 (fun _ => 1) := by
      have hne : (fun _ : Fin 64 => (1 : ZMod 2)) ≠ fun _ => 0 := fun h0 =>
        one_ne_zero (congrFun h0 0)
      exact Nat.pos_of_ne_zero fun hz => hne (funext ((bitsToNat_eq_zero_iff 64 _).mp hz))
    have hz : bitsToNat 64 (fun _ => 0) = 0 := (bitsToNat_eq_zero_iff 64 _).mpr fun _ => rfl
    omega
  · intro m rfl
    exact (rangeCheck16Deg9_iff _ _ _).mpr ⟨by
      simp only [Equiv.apply_symm_apply, (bitsToNat_eq_zero_iff 16 _).mpr fun _ => rfl]; decide,
      rfl⟩
  · rw [rangeCheck16Deg9_exists_iff, Equiv.apply_symm_apply]
    exact Nat.not_lt_zero _
  · refine (oneHotSelectorConstraints_iff 5 (by decide) _).mpr ⟨⟨3, by decide⟩, fun u => ?_⟩
    simp only [encodeOneHot, show (3 : ℕ) < 5 by decide, and_true]
  · intro h
    obtain ⟨idx, hidx⟩ := (oneHotSelectorConstraints_iff 5 (by decide) _).mp h
    have h0 := hidx ⟨idx.val, by unfold oneHotSelectorBytes; omega⟩
    simp only [↓reduceIte] at h0
    exact zero_ne_one h0

end Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits
