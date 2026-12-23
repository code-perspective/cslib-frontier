/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Probability.Fooling.Sandwiching
import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal.Internal.AC0Collapse
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal.Internal.WholeTermCode
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation

/-!
# Multi-switching lemma, optimal-exponent `AC⁰` parity correlation, and linear-exponent fooling

This module formalizes Håstad's multi-switching lemma (J. Håstad, *On the correlation of parity and
small-depth circuits*, 2014) and its consequences for `AC⁰` parity correlation, Fourier tails
[Tal2017], and `k`-wise independent fooling and sandwiching [Braverman2010].

1. **Multi-shallow families and whole-term `8k`-alphabet multi-switching** (`MultiShallow`,
   `card_filter_not_multiShallow_le`): a restriction `ρ` makes a family `Fs : Fin M → BitString n →
   Bool` `(D, m)`-multi-shallow when a common decision tree `T` of depth at most `D` extends `ρ` on
   every input to a leaf restriction under which every `Fs i` is `m`-shallow. For `M` width-`k`
   DNFs (with variable-nodup terms) and `(32 * k + 1) * ℓ ≤ #ρ₀.free`, `a`-round whole-term
   encoding (in the encoding style of [Razborov1995]) over an alphabet of size `8 * k` shows that
   at most a `2 * M ^ a / (2 ^ m) ^ a` fraction of `ρ₀.extensions ℓ` fail to be
   `((a - 1) * (m + k - 1), m)`-multi-shallow.
2. **Optimal-exponent `AC⁰` parity correlation and Tal Fourier tail**
   (`abs_expect_signVal_mul_parity_le_hastad2014`, `sum_fourierCoeff_sq_le_tal`): for circuits of
   AND/OR depth (`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1`, iterating `d - 1`
   multi-switching stages (union-bounding over the at most `2 ^ D_{j-1}` leaves of the common tree
   partitioned by the leaf-compatible free intersection) followed by one single-gate top switching
   stage [Hastad1986] yields `|𝔼[signVal (C x) * signVal (parity n x)]| ≤ d / 2 ^ r` under
   `68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ n`, and
   `∑_{|U| > t} f̂(U)² ≤ 2 * d / 2 ^ r` under
   `272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ t + 1`
   [Tal2017], [LinialMansourNisan1993]. The explicit numerical constants (`32 * k + 1`, `68`,
   `272`, `340`) are our own formalization bounds rather than the tightest literature constants.
3. **Linear-depth-exponent Braverman fooling and sandwiching**
   (`fools_ac0_of_isKWiseIndependent_linearExp`, `isSandwiched_ac0_linearExp`): feeding
   `sum_fourierCoeff_sq_le_tal` into `Braverman.fools_of_isKWiseIndependent_of_tail` lowers the
   `k`-wise independence exponent for `AC⁰` circuits of depth at most `d` (counting negations,
   `Circuit.depth`), size at most `2 ^ q`, and fan-in at most `2 ^ q - 1` (`q ≥ 1`) from quadratic
   to linear in `d`, namely `(65536 * q) ^ (4 * d + 14)` [Braverman2010], [Tal2017] (our own
   explicit exponent and constant); Farkas LP duality (`isSandwiched_iff_forall_fools`) yields the
   matching sandwiching polynomials.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.MultiShallow`: common-decision-tree shallowness for a family of
  Boolean functions under a restriction.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.card_filter_not_multiShallow_le`: whole-term `8k`-alphabet
  multi-switching lemma.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_hastad2014`: optimal-exponent
  `AC⁰` parity correlation bound.
* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal`: Tal's optimal-exponent `AC⁰`
  high-degree Fourier tail bound.
* `Cslib.Circuits.Boolean.Unbounded.fools_ac0_of_isKWiseIndependent_linearExp`: linear-in-`d`
  exponent `k`-wise independent fooling for `AC⁰`.
* `Cslib.Circuits.Boolean.Unbounded.isSandwiched_ac0_linearExp`: linear-in-`d` exponent degree
  sandwiching polynomials for `AC⁰`.

## Implementation notes

The proof internals are split into three internal submodules under
`MultiSwitchingHastadTal/Internal/`: `WholeTermCode` (whole-term `8k`-alphabet encoding and
`multiTree`) and `AC0Collapse` (multi-stage induction and top-gate leaf stitching) are privately
imported here, while `LeafPartition` (leaf-binding evaluation and leaf union bounds built on
`PartialAssignment.Compatible` and `PartialAssignment.comp` from
`CslibFrontier.Computability.Circuit.Boolean.Restriction`) is privately imported by `AC0Collapse`.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, 2014.
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M d q k r t : ℕ}

/-- A restriction `ρ` makes a family `Fs` `(D, m)`-multi-shallow if there is a common decision
tree `T` of depth at most `D` whose leaf restriction `T.eval (ρ.fill x)` extends `ρ`, preserves
`ρ.fill x`, and makes every `Fs i` `m`-shallow. -/
@[expose] def MultiShallow (D m : ℕ) (ρ : PartialAssignment (Fin n))
    (Fs : Fin M → BitString n → Bool) : Prop :=
  ∃ T : DecisionTree (Fin n) (PartialAssignment (Fin n)), T.depth ≤ D ∧
    ∀ x : BitString n, (T.eval (ρ.fill x)).Extends ρ ∧ (T.eval (ρ.fill x)).fill x = ρ.fill x ∧
      ∀ i : Fin M, Shallow m (T.eval (ρ.fill x)) (Fs i)

open scoped Classical in
/-- **Håstad's whole-term `8k`-alphabet multi-switching lemma** (after J. Håstad, 2014): for `M`
width-`k` DNFs with variable-nodup terms, `1 ≤ k`, `1 ≤ m`, `a * (m + k - 1) ≤ ℓ`, and
`(32 * k + 1) * ℓ ≤ #ρ₀.free` (explicit formalization constant), at most a `2 * M ^ a / (2 ^ m) ^ a`
fraction of `ρ₀.extensions ℓ` fail to be `((a - 1) * (m + k - 1), m)`-multi-shallow. -/
theorem card_filter_not_multiShallow_le {m a ℓ : ℕ} (Fs : Fin M → DNF (Fin n))
    (ρ₀ : PartialAssignment (Fin n)) (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k) (hnd : ∀ i c, c ∈ Fs i → (c.map Prod.fst).Nodup)
    (haℓ : a * (m + k - 1) ≤ ℓ) (hfree : (32 * k + 1) * ℓ ≤ #ρ₀.free) :
    (2 ^ m) ^ a * #((ρ₀.extensions ℓ).filter fun ρ =>
      ¬ MultiShallow ((a - 1) * (m + k - 1)) m ρ (fun i x => (Fs i).eval x)) ≤
      2 * M ^ a * #(ρ₀.extensions ℓ) := by
  open MultiSwitchingHastadTal.Internal in
  refine (Nat.mul_le_mul_left _ (card_le_card fun ρ hρ => ?_)).trans
    (card_filter_exists_not_shallow_multiTree_le Fs ρ₀ hlen hnd haℓ hfree)
  obtain ⟨hρext, hnotMS⟩ := mem_filter.1 hρ
  exact mem_filter.2 ⟨hρext, not_forall.1 fun hgood => hnotMS ⟨multiTree Fs m (a - 1) ρ,
    depth_multiTree_le Fs hlen (a - 1) ρ, fun x =>
      ⟨(eval_multiTree_extends_and_fill Fs m (a - 1) ρ x).1,
       (eval_multiTree_extends_and_fill Fs m (a - 1) ρ x).2, hgood x⟩⟩⟩

/-- **Optimal-exponent `AC⁰` parity correlation bound** (J. Håstad, 2014): a circuit of AND/OR
depth (`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1` with at most `M` AND/OR gates
has parity correlation at most `d / 2 ^ r` whenever
`68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ n` (explicit formalization constants). -/
theorem abs_expect_signVal_mul_parity_le_hastad2014 (C : Cslib.Circuits.Circuit signature n 1)
    (hd : 1 ≤ d) (hdepth : C.depthWith andOrCost ≤ d)
    (hcard : #(univ.filter fun g : Fin C.size => (C.program.lines g).op ≠ .not) ≤ M)
    (hr : 68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ n) :
    |𝔼 x, signVal (C.eval interpretation x 0) * signVal (Cslib.parity n x)| ≤ (d : ℝ) / 2 ^ r := by
  obtain ⟨Q, s, -, -, hsℓ, hℓn, -, hbad⟩ :=
    MultiSwitchingHastadTal.Internal.card_filter_not_shallow_ac0_le C hd hdepth hcard hr
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) (n / Q)) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  refine (abs_expect_signVal_mul_parity_le_of_withFree
    (fun x => C.eval interpretation x 0) hsℓ hℓn).trans ?_
  rw [div_le_div_iff₀ hWpos (by positivity)]
  linarith [show (2 : ℝ) ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) (n / Q) |
      ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
      (d : ℝ) * #(PartialAssignment.withFree (Fin n) (n / Q)) by exact_mod_cast hbad]

/-- **Tal's optimal-exponent `AC⁰` Fourier tail bound** [Tal2017]: for a circuit of AND/OR depth
(`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1` and size at most `M`, whenever
`272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ t + 1` (explicit formalization constants),
the Fourier weight on sets of size greater than `t` is at most `2 * d / 2 ^ r`. -/
theorem sum_fourierCoeff_sq_le_tal (C : Cslib.Circuits.Circuit signature n 1) (hd : 1 ≤ d)
    (hdepth : C.depthWith andOrCost ≤ d) (hsize : C.size ≤ M)
    (ht : 272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * max 1 r ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x => signVal (C.eval interpretation x 0)) U ^ 2 ≤
      2 * d / 2 ^ r := by
  rcases le_or_gt n t with hnt | htn
  · rw [sum_eq_zero fun U hU => absurd ((mem_filter.1 hU).2.trans_le
      ((card_le_univ U).trans (by simpa using hnt))) (lt_irrefl t)]
    positivity
  obtain ⟨Q, s, hQpos, hrs, -, -, hQt, hbad⟩ :=
    MultiSwitchingHastadTal.Internal.card_filter_not_shallow_ac0_le C hd hdepth
      (((card_filter_le _ _).trans (by simp)).trans hsize) (by nlinarith only [ht, htn])
  have htail := sum_fourierCoeff_sq_le_of_not_shallow (f := fun x => C.eval interpretation x 0)
    (s := s) (q := Q) (t := t) (G := d * 2 ^ (s - r)) hQpos (hQt.trans ht) fun _ => by
      rw [show 2 ^ s = 2 ^ (s - r) * 2 ^ r by rw [← pow_add, Nat.sub_add_cancel hrs], mul_assoc]
      exact (Nat.mul_le_mul_left _ hbad).trans_eq (by ring)
  refine htail.trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ s = 2 ^ r * 2 ^ (s - r) by rw [← pow_add, Nat.add_sub_of_le hrs]]
  field_simp

private theorem poly_le_two_pow_five_mul {q : ℕ} (hq : 1 ≤ q) :
    q * (8 * q + 16) + 5 ≤ 2 ^ (5 * q) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
    rw [Nat.mul_succ 5, pow_add]
    nlinarith

private theorem linearExp_degree_bound {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    let A := q * (8 * q + 16)
    let r_W := 4 * (q + 1) * A ^ d + d + q + 6
    let t_W := 272 * (340 * (8 * q)) ^ (d + 5) * (r_W + 16 * q)
    2 * (A ^ d + t_W) ≤ (65536 * q) ^ (4 * d + 14) := by
  intro A r_W t_W
  set B := 65536 * q
  have hAd : A ^ d ≤ B ^ (2 * d) := pow_mul B 2 d ▸
    Nat.pow_le_pow_left (by
      nlinarith only [hq, show A = q * (8 * q + 16) from rfl, show B = 65536 * q from rfl]) d
  have hBd : 1 ≤ B ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have hdB : d ≤ B ^ (2 * d) := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega : 2 ≤ B) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h272 : 272 * (r_W + 16 * q) ≤ B ^ (2 * d + 1) := by
    rw [pow_succ']
    nlinarith only [hq, hAd, hBd, hdB, show B = 65536 * q from rfl,
      show r_W = 4 * (q + 1) * A ^ d + d + q + 6 from rfl]
  have htB : t_W ≤ B ^ (3 * d + 6) :=
    ((mul_assoc _ _ _).trans (mul_left_comm 272 _ _)).trans_le
      ((Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 340 * (8 * q) ≤ B) (d + 5)) h272).trans_eq
        (by rw [← pow_add, show d + 5 + (2 * d + 1) = 3 * d + 6 by omega]))
  exact (show 2 * (A ^ d + t_W) ≤ B * B ^ (3 * d + 6) by
      nlinarith only [htB, hAd.trans (Nat.pow_le_pow_right (by omega)
        (by omega : 2 * d ≤ 3 * d + 6)), show 65536 ≤ B by omega]).trans
    (pow_succ' B (3 * d + 6) ▸ Nat.pow_le_pow_right (by omega) (by omega))

/-- **Linear-depth-exponent Braverman fooling for `AC⁰`** [Braverman2010], [Tal2017]: every
`k`-wise independent distribution with `k ≥ (65536 * q) ^ (4 * d + 14)` fools every `AC⁰` circuit
of depth at most `d`, size at most `2 ^ q`, and fan-in at most `2 ^ q - 1` (`q ≥ 1`) with error
at most `1 / 2 ^ q`. The explicit exponent and constant are our own, and depth counts negations
(`Circuit.depth`). -/
theorem fools_ac0_of_isKWiseIndependent_linearExp {X : PMF (BitString n)} (hq : 1 ≤ q)
    (C : Cslib.Circuits.Circuit signature n 1) (hfan : C.FanInAtMost (2 ^ q - 1))
    (hsize : C.size ≤ 2 ^ q) (hdepth : C.depth ≤ d) (hk : (65536 * q) ^ (4 * d + 14) ≤ k)
    (hX : IsKWiseIndependent k X) :
    Fools X (1 / (2 : ℝ) ^ q) (fun x => bitVal ℝ (C.eval interpretation x 0)) := by
  set s := 8 * q + 16
  set A := q * s
  set r_W := 4 * (q + 1) * A ^ d + d + q + 6
  set t_W := 272 * (340 * (8 * q)) ^ (d + 5) * (r_W + 16 * q)
  have hq2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hM_W_size : C.size * ((A + 1) * (2 ^ q - 1 + 1) ^ 2 + 3) + 1 ≤ 2 ^ (8 * q) := by
    rw [Nat.sub_add_cancel hq2]
    have h1 : C.size * ((A + 1) * (2 ^ q) ^ 2 + 3) + 1 ≤ (A + 5) * 2 ^ (3 * q) := by
      have hstep := Nat.mul_le_mul_right ((A + 1) * (2 ^ q) ^ 2 + 3) hsize
      nlinarith only [hstep, hq2, show 2 ^ q * (2 ^ q) ^ 2 = 2 ^ (3 * q) by ring]
    exact h1.trans ((Nat.mul_le_mul_right _ (poly_le_two_pow_five_mul hq)).trans_eq
      (by rw [← pow_add, show 5 * q + 3 * q = 8 * q by omega]))
  have htail (W : Cslib.Circuits.Circuit signature n 1)
      (hWs : W.size ≤ C.size * ((A + 1) * (2 ^ q - 1 + 1) ^ 2 + 3) + 1) (hWd : W.depth ≤ d + 6) :
      ∑ U with t_W < #U,
          fourierCoeff (fun x => signVal (W.eval interpretation x 0)) U ^ 2 ≤
        2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W :=
    sum_fourierCoeff_sq_le_tal W (by omega)
      ((W.depthWith_le_depth andOrCost_le_one).trans hWd) (hWs.trans hM_W_size) (by
        rw [Nat.clog_pow 2 (8 * q) (by norm_num), show max 1 (8 * q) = 8 * q by omega,
          show d + 6 - 1 = d + 5 by omega]
        exact (Nat.mul_le_mul_left _ (by omega : max 1 r_W ≤ r_W + 16 * q)).trans (Nat.le_succ t_W))
  refine (Braverman.fools_of_isKWiseIndependent_of_tail (ℓ := q) (s := s) (r := 2 ^ q - 1)
    (d := d) (t := t_W) (k := k) (τ := 2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W)
    (by nlinarith only [hq, show s = 8 * q + 16 from rfl]) (Nat.sub_lt hq2 one_pos) C hfan hdepth
    htail ((linearExp_degree_bound hq d).trans hk) hX).mono ?_
  have h1 : 8 * (41 / 50 : ℝ) ^ s * C.size ≤ 1 / 2 / (2 : ℝ) ^ q := by
    have hp : (41 / 50 : ℝ) ^ s ≤ (1 / 2) ^ (2 * q + 4) :=
      (show s = 4 * (2 * q + 4) by omega) ▸ pow_mul (41 / 50 : ℝ) 4 (2 * q + 4) ▸
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 8))
      (by exact_mod_cast hsize : (C.size : ℝ) ≤ 2 ^ q) (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [one_div_pow, pow_add, pow_mul']
    field_simp
    ring
  set ε := 2 * (q + 1) * (A ^ d - 1)
  have hN : (2 ^ ε + 1) ^ 2 * (d + 6) * 2 ^ (q + 1) ≤ 2 ^ r_W := by
    have hE : (2 ^ ε + 1) ^ 2 ≤ 2 ^ (2 * ε + 2) :=
      (Nat.pow_le_pow_left (Nat.add_le_add_left Nat.one_le_two_pow _ |>.trans_eq
        (two_mul _).symm) 2).trans_eq (by ring)
    have hd6 : d + 6 ≤ 2 ^ (d + 3) := by
      have := Nat.lt_two_pow_self (n := d)
      rw [pow_add]
      omega
    have hε : 2 * ε ≤ 4 * (q + 1) * A ^ d :=
      (show 2 * ε = 4 * (q + 1) * (A ^ d - 1) by ring) ▸ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hE hd6)).trans
      ((show 2 ^ (2 * ε + 2) * 2 ^ (d + 3) * 2 ^ (q + 1) = 2 ^ (2 * ε + d + q + 6) by
        rw [← pow_add, ← pow_add, show 2 * ε + 2 + (d + 3) + (q + 1) = 2 * ε + d + q + 6 by
          omega]).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : ((2 : ℝ) ^ ε + 1) ^ 2 * (2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W) / 2 ≤
      1 / 2 / (2 : ℝ) ^ q := by
    have hR : ((2 : ℝ) ^ ε + 1) ^ 2 * ((d + 6 : ℕ) : ℝ) * 2 ^ (q + 1) ≤ (2 : ℝ) ^ r_W := by
      exact_mod_cast hN
    rw [pow_succ 2 q] at hR
    field_simp
    linarith
  linarith [show (1 : ℝ) / 2 / 2 ^ q + 1 / 2 / 2 ^ q = 1 / 2 ^ q by ring]

/-- **Linear-depth-exponent sandwiching polynomials for `AC⁰`**: every `AC⁰` circuit of depth at
most `d` (counting negations, `Circuit.depth`), size at most `2 ^ q`, and fan-in at most `2 ^ q - 1`
(`q ≥ 1`) is `(1 / 2 ^ q)`-sandwiched by real multilinear polynomials of degree at most
`(65536 * q) ^ (4 * d + 14)` (our own explicit exponent and constant). -/
theorem isSandwiched_ac0_linearExp (hq : 1 ≤ q)
    (C : Cslib.Circuits.Circuit signature n 1) (hfan : C.FanInAtMost (2 ^ q - 1))
    (hsize : C.size ≤ 2 ^ q) (hdepth : C.depth ≤ d) :
    IsSandwiched ((65536 * q) ^ (4 * d + 14)) (1 / (2 : ℝ) ^ q)
      (fun x => bitVal ℝ (C.eval interpretation x 0)) :=
  isSandwiched_iff_forall_fools.2 fun _ hX =>
    fools_ac0_of_isKWiseIndependent_linearExp hq C hfan hsize hdepth le_rfl hX

end Cslib.Circuits.Boolean.Unbounded

end
