/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational and Statistical Security of Word-Level Naor–Pinkas OPE

This module proves security for the word-level 1-out-of-`t` Naor–Pinkas oblivious polynomial
evaluation (OPE) constructions defined in
`CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme`, using only the standard
`PrimeOrderGroupFamily.DDH` assumption (zero new hardness assumptions):

1. **Unconditional statistical sender privacy in the scalar 1-out-of-`t` batch-OT hybrid model**
   (`closeTo_opeOTHybridReceiverView_sim`, `negligible_advantage_opeOTHybridSenderPrivacy`):
   given any sender polynomial `P` of degree `≤ dP`, any receiver hiding curve `(α, sTail)` of
   degree `≤ k` with `dP * k ≤ dR`, and any chaff rows and slot indices with
   `choices[i] ≤ chaffRows[i].length`, the OT-selected receiver view `opeOTHybridReceiverView` is
   within statistical distance `2 * dR / 2 ^ n` of the keyless strict-PPT simulator
   `opeSimEvalView` (depending only on `dR`, `pts`, and `P(α)`), bridging directly to
   `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_eq_simViewDist`.
2. **Unconditional statistical local `≤ k`-row receiver privacy and full-table boundary**
   (`closeTo_opeChaffTable_restrict_uniform`, `negligible_advantage_opeLocalReceiverPrivacy`,
   `opeChaffTable_full_ne_of_ne`): restricting the receiver's width-`t` chaff table
   `opeReceiverPrepare` (`0 < t`) to any subset `I` of at most `k` distinct nonzero coordinates
   (with `k < pts.length`) gives statistical distance at most `(k + (t - 1) * I.card) / 2 ^ n`
   from uniform on `I → Fin t → ZMod q` (independent of `α`), bridging directly to
   `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share`. In
   `negligible_advantage_opeLocalReceiverPrivacy`, the point-count, distinctness, nonzeroness, and
   `I.card ≤ k n` hypotheses are quantified over `d ∈ (setup n).support` so unbounded polynomially
   bounded schedules `k` are non-vacuously supported. Conversely, on `k + 1` or more distinct
   coordinates, distinct evaluation points `α₀ ≠ α₁` induce strictly distinct full chaff-table
   distributions (`opeChaffTable_full_ne_of_ne`).
3. **Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH`**
   (`closeTo_opeExpReceiverKeys_uniform`, `isPPT_opeExpToDDHDistinguisher`,
   `advantage_opeExpSenderPrivacy_le_of_le`, `advantage_opeExpSenderPrivacy_le`,
   `DDH.opeExpSenderPrivacy`): instantiating the `m` parallel 1-out-of-`t` OTs with additive-shift
   ElGamal/DDH-OT over a shared base `u = a • g`:
   * The receiver's `m` Round-2 base public keys `pk_{i,0} = rᵢ • g - cᵢ • u` are within
     statistical distance `m / 2 ^ n` of `m` independent uniform group elements regardless of
     choice indices (unconditional OT-layer choice-index privacy).
   * Against every uniform strict-PPT semi-honest receiver adversary choosing `(P, α, sTail, pts,
     chaffRows, choices, recvCoins)` within the degree and width-`t` bounds, the real plain-model
     ciphertext view is computationally indistinguishable from the keyless strict-PPT simulator
     `opeExpSimCiphertexts` (which receives only `F.encode d (P(α) • g)`), reducing directly to
     `PrimeOrderGroupFamily.DDH` via `MultiDDH`'s fixed-`u` rerandomization on `m * (t - 1)` pairs.

## Mathematical scope, Guruswami–Sudan threshold, and NPR limitation

In Naor–Pinkas OPE (STOC 1999; *SIAM Journal on Computing*, 2006), full `m`-row receiver privacy
for `m ≥ dP * k + 1 > k` (when `dP ≥ 1`) cannot hold information-theoretically (as formalized by
`opeChaffTable_full_ne_of_ne`). Computational full-table receiver privacy relies on the Noisy
Polynomial Interpolation / Reconstruction (NPI/NPR) assumption, which is intentionally not
introduced here as a novel stand-in assumption. Moreover, NPI/NPR itself is only plausible when
the chaff row width `t` keeps the total table size `N = t * m` above the Guruswami–Sudan
list-decoding barrier (`m ≤ √(k · t · m)`, equivalently `m ≤ t * k`; strictly `m < t * k` for
`m = dP * k + 1` whenever `t > dP` for `k ≥ 2`, or `t ≥ dP + 2` for `k = 1`). When `t = 2` and
`m ≥ 2 * k + 1` (covering every nonlinear polynomial `dP ≥ 2` and `k ≥ 1`), Guruswami–Sudan
recovers `S` and `α = S(0)` in PPT, so NPI/NPR is unconditionally false at `t = 2`. Instead, this
module proves:
* unconditional statistical `≤ k`-row receiver privacy (`closeTo_opeChaffTable_restrict_uniform`,
  `negligible_advantage_opeLocalReceiverPrivacy`),
* unconditional statistical OT-layer choice-index privacy (`closeTo_opeExpReceiverKeys_uniform`),
* unconditional OT-hybrid statistical sender privacy (`closeTo_opeOTHybridReceiverView_sim`,
  `negligible_advantage_opeOTHybridSenderPrivacy`), and
* plain-model computational sender privacy under `PrimeOrderGroupFamily.DDH`
  (`DDH.opeExpSenderPrivacy`).

These theorems are original standalone computational security formalizations in this library's
`PrimeOrderGroupFamily` framework following Naor–Pinkas (STOC 1999; SICOMP 2006); no proceedings
page or theorem locators are claimed.

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridReceiverView`: OT-hybrid receiver evaluation view.
* `Cslib.Crypto.ObliviousPolyEval.opeInsertSlot`: slot insertion helper on `Fin t`.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpValid`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderAdversary`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderRealGame`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderIdealGame`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderPrivacy`: plain-model exponent-domain semi-honest
  sender-privacy game and notion.
* `Cslib.Crypto.ObliviousPolyEval.opeExpToSingleSecretMultiDDH`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpToDDHDistinguisher`: executable PPT reductions to
  `PrimeOrderGroupFamily.DDH`.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeOTHybridReceiverView_sim`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeOTHybridSenderPrivacy`: unconditional
  statistical OT-hybrid sender privacy.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeChaffTable_restrict_uniform`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeLocalReceiverPrivacy`,
  `Cslib.Crypto.ObliviousPolyEval.opeChaffTable_full_ne_of_ne`: unconditional statistical
  `≤ k`-row receiver privacy and full-table non-hiding boundary.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeExpReceiverKeys_uniform`: unconditional OT-layer
  choice-index privacy.
* `Cslib.Crypto.ObliviousPolyEval.isPPT_opeExpToDDHDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderPrivacy_le_of_le`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderPrivacy_le`,
  `Cslib.Crypto.ObliviousPolyEval.DDH.opeExpSenderPrivacy`: plain-model computational sender
  privacy under `PrimeOrderGroupFamily.DDH`.
-/

public section

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
  Cslib.Crypto.Protocols.ObliviousPolyEval Turing.MultiTapeTM Polynomial
open scoped NNReal ENNReal

/-! ### Reusable `sampleExp` and slot-insertion helpers -/

private theorem closeTo_iid_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    CloseTo
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
        (v i : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simpa only [PMF.iid_map, PMF.iid_uniformOfFintype, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    mul_one_div] using (F.closeTo_uniform_sampleExp n d).symm.iid m

private theorem closeTo_replicate_sampleExp_list {α : Type*} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (f : List ℕ → α) (g : (Fin m → ZMod (F.order d)) → α)
    (hfg : ∀ v : Fin m → ℕ, f (List.ofFn v) = g (fun i => (v i : ZMod (F.order d)))) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map f)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map g)
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [ProbComp.eval_replicate_iid, PMF.map_comp,
    show f ∘ List.ofFn = g ∘ fun v i => (v i : ZMod (F.order d)) from funext hfg,
    ← PMF.map_comp]
  exact (closeTo_iid_sampleExp F n d m).map g

/-- Insert a distinguished value `y` at slot `min c (t - 1)` among `t - 1` chaff values
`cs : Fin (t - 1) → α`, producing a width-`t` row `Fin t → α`. -/
@[expose] def opeInsertSlot {α : Type*} {t : ℕ} (ht : 0 < t) (c : ℕ) (y : α)
    (cs : Fin (t - 1) → α) (j : Fin t) : α :=
  if hlt : j.val < min c (t - 1) then cs ⟨j.val, by have := j.isLt; omega⟩
  else if heq : j.val = min c (t - 1) then y
  else cs ⟨j.val - 1, by have := j.isLt; omega⟩

private def opeInsertSlotEquiv {α : Type*} {t : ℕ} (ht : 0 < t) (c : ℕ) :
    α × (Fin (t - 1) → α) ≃ (Fin t → α) where
  toFun p := opeInsertSlot ht c p.1 p.2
  invFun f :=
    (f ⟨min c (t - 1), by omega⟩,
      fun k => f ⟨if k.val < min c (t - 1) then k.val else k.val + 1, by
        have := k.isLt; split_ifs <;> omega⟩)
  left_inv := fun ⟨y, cs⟩ => Prod.ext (by simp [opeInsertSlot]) (funext fun k => by
    have hk := k.isLt
    dsimp only [opeInsertSlot]
    split_ifs <;> first | rfl | omega)
  right_inv f := funext fun j => by
    have hj := j.isLt
    dsimp only [opeInsertSlot]
    split_ifs
    all_goals first | rfl | omega | (congr 1; ext; dsimp only; omega)

private theorem opeInsertSlot_eq_getD_take_drop {q t : ℕ} (ht : 0 < t) {c : ℕ} (hc : c < t)
    (y : ℕ) (cs : Fin (t - 1) → ℕ) (j : Fin t) :
    ((((List.ofFn cs).map (· % q)).take c ++
        y :: ((List.ofFn cs).map (· % q)).drop c).getD j.val 0 : ZMod q) =
      opeInsertSlot ht c (y : ZMod q) (fun k => (cs k : ZMod q)) j := by
  let ys := (List.ofFn cs).map (· % q)
  have hj := j.isLt
  have hys_len : ys.length = t - 1 := by simp [ys]
  have htake_len : (ys.take c).length = c := by
    rw [List.length_take, hys_len]
    omega
  have hlen : (ys.take c ++ y :: ys.drop c).length = t := by
    rw [List.length_append, htake_len, List.length_cons, List.length_drop, hys_len]
    omega
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by
      change j.val < (ys.take c ++ y :: ys.drop c).length
      omega),
    Option.getD_some]
  simp only [opeInsertSlot, Nat.min_eq_left (by omega : c ≤ t - 1)]
  split_ifs with hlt heq
  · rw [List.getElem_append_left (by
      change j.val < (ys.take c).length
      omega), List.getElem_take]
    simp [ZMod.natCast_mod]
  · rw [List.getElem_append_right (by
      change (ys.take c).length ≤ j.val
      omega)]
    simp [heq, Nat.min_eq_left (by omega : c ≤ t - 1)]
  · rw [List.getElem_append_right (by
      change (ys.take c).length ≤ j.val
      omega)]
    have hidx : j.val - (ys.take c).length = (j.val - c - 1) + 1 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_drop, ys, List.getElem_map,
      List.getElem_ofFn, ZMod.natCast_mod]
    congr 2
    ext
    dsimp only
    omega

private theorem iid_eq_bind_opeInsertSlot {α : Type*} (μ : PMF α) {t : ℕ} (ht : 0 < t) (c : ℕ) :
    PMF.iid μ t = μ.bind fun y => (PMF.iid μ (t - 1)).map fun cs => opeInsertSlot ht c y cs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let e := opeInsertSlotEquiv (α := α) ht c
  ext f
  rw [show (μ.bind fun y => (PMF.iid μ (m.succ - 1)).map fun cs => opeInsertSlot ht c y cs) =
      (μ.bind fun y => (PMF.iid μ (m.succ - 1)).map (y, ·)).map e by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def, e, opeInsertSlotEquiv],
    ← e.apply_symm_apply f, PMF.map_apply_of_injective _ e.injective, PMF.bind_apply,
    tsum_eq_single (e.symm f).1 fun y hy => by
      simpa [PMF.map_apply] using Or.inr fun _ h => absurd (congrArg (·.1) h).symm hy,
    PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), PMF.iid_apply, PMF.iid_apply,
    e.apply_symm_apply, Fin.prod_univ_succAbove (fun j => μ (f j)) ⟨min c m, by omega⟩]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg (μ ∘ f) (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Nat.succ_sub_one]
  split_ifs <;> rfl

private theorem iid_mul_eq_map_iid {α : Type*} (μ : PMF α) (m w : ℕ) :
    PMF.iid (PMF.iid μ w) m =
      (PMF.iid μ (m * w)).map fun f (i : Fin m) (k : Fin w) => f (finProdFinEquiv (i, k)) := by
  let e : (Fin (m * w) → α) ≃ (Fin m → Fin w → α) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry _ _ _)
  ext g
  change (PMF.iid (PMF.iid μ w) m) g = ((PMF.iid μ (m * w)).map e) g
  conv_rhs => rw [← e.apply_symm_apply g]
  rw [PMF.map_apply_of_injective _ e.injective]
  simp only [PMF.iid_apply, ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin m × Fin w => μ (g p.1 p.2)) (fun j : Fin (m * w) => μ (e.symm g j))
    fun p => by simp [e, Function.uncurry]

/-! ### Section 1: Unconditional statistical sender privacy in the scalar OT-hybrid model -/

/-- The OT-hybrid receiver evaluation view: the sender runs `opeSenderRespond` on the receiver's
width-`t` chaff rows and ideal 1-out-of-`t` batch OT (`opeSelectOT`) delivers only the receiver's
chosen entries. -/
@[expose] noncomputable def opeOTHybridReceiverView (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (dR : ℕ) (pCoeffs : List ℕ) (α : ℕ) (sTail pts : List ℕ)
    (chaffRows : List (List ℕ)) (choices : List ℕ) : ProbComp (List ℕ) := do
  let rows := opeBuildChaffRows (F.order d) α sTail pts chaffRows choices
  let evalRows ← opeSenderRespond F n d dR pCoeffs pts rows
  return opeSelectOT choices evalRows

private theorem opePolyOfList_cons_ofFn (q : ℕ) [Fact q.Prime] (a : ℕ) {m : ℕ} (v : Fin m → ℕ) :
    opePolyOfList q (a :: List.ofFn v) =
      Shamir.Polynomial.sharingPolynomial (a : ZMod q)
        (Shamir.Polynomial.tailPolynomial m fun i => (v i : ZMod q)) := by
  have h (l : List ℕ) (hl : l.length = m) (hv : ∀ i : Fin m, l[i.val]'(hl.symm ▸ i.isLt) = v i) :
      Shamir.Polynomial.tailPolynomial l.length (fun i => (l[i] : ZMod q)) =
        Shamir.Polynomial.tailPolynomial m fun i => (v i : ZMod q) := by
    subst hl
    congr 1
    exact funext fun i => congrArg Nat.cast (hv i)
  rw [opePolyOfList_cons_eq_sharingPolynomial, h (List.ofFn v) List.length_ofFn (fun i => by simp)]

/-- **Unconditional statistical OT-hybrid sender privacy:** for any polynomial `pCoeffs` of degree
`≤ dP`, any receiver hiding curve `(α, sTail)` of degree `≤ k` with `dP * k ≤ dR`, and any
chaff rows and slot indices with `choices[i] ≤ chaffRows[i].length`, `opeOTHybridReceiverView` is
within statistical distance `2 * dR / 2 ^ n` of the keyless strict-PPT simulator
`opeSimEvalView`. -/
theorem closeTo_opeOTHybridReceiverView_sim (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR α : ℕ} {pCoeffs sTail pts : List ℕ} {chaffRows : List (List ℕ)} {choices : List ℕ}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hdeg : dP * k ≤ dR)
    (hchaff : pts.length ≤ chaffRows.length) (hchoices : pts.length ≤ choices.length)
    (hchoice_le : ∀ (i : ℕ) (hi : i < pts.length),
      choices[i]'(by omega) ≤ (chaffRows[i]'(by omega)).length) :
    CloseTo
      (ProbComp.eval (opeOTHybridReceiverView F n d dR pCoeffs α sTail pts chaffRows choices))
      (ProbComp.eval (opeSimEvalView F n d dR pts (opePolyEvalNat (F.order d) pCoeffs α)))
      ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  let P := opePolyOfList q pCoeffs
  let S := opePolyOfList q (α :: sTail)
  have hcomp : (P.comp S).degree < (dR + 1 : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le
      (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul
        ((natDegree_opePolyOfList_le q pCoeffs).trans (by omega))
        ((natDegree_opePolyOfList_le q (α :: sTail)).trans (by simp; omega))).trans hdeg))))
  have hS0 : S.eval 0 = (α : ZMod q) := by simp [S, opePolyOfList]
  game_trans [(simViewDist dR (fun i : Fin pts.length => (pts[i] : ZMod q))
    (P.eval (α : ZMod q))).map fun f => List.ofFn fun i => (f i).val]
  · rw [← hS0, ← evalViewDist_eq_simViewDist _ hcomp, evalViewDist_eq_map_evalPoint, PMF.map_comp]
    simp only [opeOTHybridReceiverView, opeSenderRespond, pmf_norm]
    refine closeTo_replicate_sampleExp_list F n d dR _ _ fun v => ?_
    rw [opeSelectOT_senderEvalRows_chaffRows _ _ _ _ _ _ _ _ hchaff hchoices hchoice_le]
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← ZMod.val_natCast_of_lt (a := opeEvalPointNat _ _ _ _ _)
        (Nat.mod_lt _ (F.prime_order d).pos),
      opeEvalPointNat_cast_eq, opePolyEvalNat_cast_eq, opePolyOfList_cons_ofFn]
    simp only [Shamir.Polynomial.sharingPolynomial, Nat.cast_zero, map_zero, zero_add, P, S, q]
    rfl
  · apply CloseTo.symm
    rw [simViewDist, simCurveDist, PMF.map_comp, PMF.map_comp]
    simp only [opeSimEvalView, pmf_norm]
    refine closeTo_replicate_sampleExp_list F n d dR _ _ fun v => ?_
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← ZMod.val_natCast_of_lt (opePolyEvalNat_lt (F.prime_order d).pos _ _),
      opePolyEvalNat_cast_eq, opePolyOfList_cons_ofFn]
    simp only [opePolyEvalNat_cast_eq, P, q]
    rfl
  · simp only [← ENNReal.coe_add, ← add_div, two_mul, Nat.cast_add, le_rfl]

/-- **Asymptotic unconditional OT-hybrid sender privacy:** for any setup law, any polynomially
bounded degree schedule `dR`, any family of valid inputs on `(setup n).support`, and any
(possibly unbounded) distinguisher `D`, distinguishing `opeOTHybridReceiverView` from
`opeSimEvalView` has negligible advantage. -/
theorem negligible_advantage_opeOTHybridSenderPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ)
    (hdR : ∃ c e, ∀ n, dR n ≤ c * (n + 1) ^ e)
    (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts : ℕ → F.Desc → List ℕ) (α : ℕ → F.Desc → ℕ)
    (chaffRows : ℕ → F.Desc → List (List ℕ)) (choices : ℕ → F.Desc → List ℕ)
    (hP : ∀ n, ∀ d ∈ (setup n).support, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n, ∀ d ∈ (setup n).support, (sTail n d).length ≤ k n)
    (hchaff : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (chaffRows n d).length)
    (hchoices : ∀ n, ∀ d ∈ (setup n).support, (pts n d).length ≤ (choices n d).length)
    (hchoice_le : ∀ n, ∀ (d : F.Desc) (hd : d ∈ (setup n).support) (i : ℕ)
      (hi : i < (pts n d).length),
      (choices n d)[i]'(by have := hchoices n d hd; omega) ≤
        ((chaffRows n d)[i]'(by have := hchaff n d hd; omega)).length)
    (D : ℕ → (d : F.Desc) → List ℕ → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
          (pts n d) (chaffRows n d) (choices n d))).bind (D n d))
      ((setup n).bind fun d =>
        (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
          (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) := by
  obtain ⟨c, e, hc⟩ := hdR
  negligible using fun n => by
    have hle : (((2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) ≤ (2 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) / 2 ^ n := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      gcongr
      exact_mod_cast hc n
    exact (Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
      ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
        (closeTo_opeOTHybridReceiverView_sim F n d (hP n d hd) (hS n d hd) (hdeg n)
          (hchaff n d hd) (hchoices n d hd) (hchoice_le n d hd)) (D n d))).trans hle

/-! ### Section 2: Unconditional statistical local `≤ k`-row receiver privacy and boundary -/

/-- Projecting `m` rows of `t - 1` sampled chaff values modulo `F.order d` onto any index subset
`I : Finset (Fin m)` is within statistical distance `(I.card * (t - 1)) / 2 ^ n` of exact uniform
on `I → Fin (t - 1) → ZMod (F.order d)`. -/
theorem closeTo_project_replicate_chaffRows (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m t : ℕ} (I : Finset (Fin m)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m
        (OracleComp.replicate (t - 1) (F.sampleExp n d)))).map fun rows (i : I) (k : Fin (t - 1)) =>
          ((rows.getD i.val.val []).getD k.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (I → Fin (t - 1) → ZMod (F.order d)))
      ((((I.card * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let rowMap (l : List ℕ) (k : Fin (t - 1)) : ZMod (F.order d) :=
    (l.getD k.val 0 : ZMod (F.order d))
  let μ := (ProbComp.eval (OracleComp.replicate (t - 1) (F.sampleExp n d))).map rowMap
  have hrow : CloseTo μ (PMF.uniformOfFintype (Fin (t - 1) → ZMod (F.order d)))
      (((t - 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    simpa only [μ, rowMap, PMF.map_id] using
      closeTo_replicate_sampleExp_list F n d (t - 1) rowMap id fun v => funext fun k => by
        simp [rowMap]
  have hunif : PMF.uniformOfFintype (I → Fin (t - 1) → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin I.card → Fin (t - 1) → ZMod (F.order d))).map (· ∘ e.symm) := by
    relabel_uniform (Equiv.arrowCongr e (Equiv.refl (Fin (t - 1) → ZMod (F.order d))))
  have hiid := (hrow.iid I.card).map (· ∘ e.symm)
  rw [PMF.iid_uniformOfFintype, ← hunif] at hiid
  convert hiid using 1
  · rw [ProbComp.eval_replicate_iid, PMF.map_comp,
      show ((fun (rows : List (List ℕ)) (i : I) (k : Fin (t - 1)) =>
          ((rows.getD i.val.val []).getD k.val 0 : ZMod (F.order d))) ∘ List.ofFn) =
        (fun (f : Fin m → Fin (t - 1) → ZMod (F.order d)) (i : I) => f i.val) ∘
          (fun (v : Fin m → List ℕ) (j : Fin m) => rowMap (v j)) from
        funext fun _ => funext fun _ => funext fun _ => by simp [rowMap],
      ← PMF.map_comp, ← PMF.iid_map, PMF.iid_eq_pi, PMF.iid_eq_pi,
      ← PMF.pi_map_comp_subtypeEquiv (· ∈ I) (fun _ : Fin m => μ) e, PMF.map_comp]
    congr 1; funext f i; simp
  · simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_div_assoc, Nat.cast_mul]

/-- Decomposition of the restricted `I`-coordinate view of `opeReceiverPrepare` (width `t > 0`)
into independent secret-polynomial sampling, chaff-row sampling, and choice-index sampling. -/
theorem opeChaffTable_restrict_eq_bind (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t k α : ℕ} {pts : List ℕ} (ht : 0 < t) (I : Finset (Fin pts.length)) :
    let q := F.order d
    let combine (v : I → ZMod q) (u : I → Fin (t - 1) → ZMod q) (choices : List ℕ) :
        I → Fin t → ZMod q :=
      fun i => opeInsertSlot ht (choices.getD i.val.val 0) (v i) (u i)
    ((ProbComp.eval (opeReceiverPrepare F n d t k α pts)).map fun res (i : I) (j : Fin t) =>
      ((res.2.getD i.val.val []).getD j.val 0 : ZMod q)) =
    ((ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).map fun sTail (i : I) =>
      (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q)).bind fun v =>
      ((ProbComp.eval (OracleComp.replicate pts.length
          (OracleComp.replicate (t - 1) (F.sampleExp n d)))).map
        fun rows (i : I) (r : Fin (t - 1)) =>
          ((rows.getD i.val.val []).getD r.val 0 : ZMod q)).bind fun u =>
        (ProbComp.eval (OracleComp.replicate pts.length
          (ProbComp.sampleModIndex (n + t) t))).map (combine v u) := by
  dsimp only
  simp only [opeReceiverPrepare, pmf_norm, ProbComp.sampleModIndex_eq_sampleModNat _ ht]
  peel_binds sTail
  refine PMF.bind_congr_on_support _ _ _ fun chaffRows hchaff => ?_
  refine PMF.bind_congr_on_support _ _ _ fun choices hchoices => ?_
  rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hchaff hchoices
  obtain ⟨chaffFn, hchaffFn, rfl⟩ := hchaff
  obtain ⟨choiceFn, hchoiceFn, rfl⟩ := hchoices
  rw [PMF.mem_support_iid_iff] at hchaffFn hchoiceFn
  refine congrArg PMF.pure (funext fun i => funext fun j => ?_)
  have hrowSup := hchaffFn i.val
  rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hrowSup
  obtain ⟨rowFn, _, hrowFn⟩ := hrowSup
  have hc : choiceFn i.val < t := ProbComp.lt_of_mem_support_sampleModNat ht (hchoiceFn i.val)
  have hi : i.val.val < (opeBuildChaffRows (F.order d) α sTail pts (List.ofFn chaffFn)
      (List.ofFn choiceFn)).length := by simp [opeBuildChaffRows]
  rw [List.getD_eq_getElem?_getD (l := opeBuildChaffRows _ _ _ _ _ _),
    List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [opeBuildChaffRows, List.getElem_map, List.getElem_zip, List.getElem_ofFn, ← hrowFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.getD_some]
  simpa only [opePolyEvalNat_cast_eq, List.getD_eq_getElem?_getD, Fin.eta, Fin.getElem_fin] using
    opeInsertSlot_eq_getD_take_drop (q := F.order d) ht hc
      (opePolyEvalNat (F.order d) (α :: sTail) pts[i.val.val]) rowFn j

/-- **Unconditional statistical local `≤ k`-row receiver privacy:** restricting the receiver's
width-`t` (`0 < t`) chaff table `opeReceiverPrepare` to any subset `I` of at most `k` distinct
nonzero evaluation coordinates (with `k < pts.length`) yields statistical distance at most
`(k + (t - 1) * I.card) / 2 ^ n` from exact uniform on `I → Fin t → ZMod (F.order d)`, completely
independent of `α`. -/
theorem closeTo_opeChaffTable_restrict_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t k α : ℕ} {pts : List ℕ} (ht : 0 < t) (hklt : k < pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (I : Finset (Fin pts.length)) (hI : I.card ≤ k) :
    CloseTo
      ((ProbComp.eval (opeReceiverPrepare F n d t k α pts)).map fun res (i : I) (j : Fin t) =>
        ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (I → Fin t → ZMod (F.order d)))
      ((((k + (t - 1) * I.card : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let params : Shamir.Params (ZMod q) (Fin pts.length) :=
    { threshold := k
      threshold_lt_card := by simpa using hklt
      point := fun i => (pts[i] : ZMod q)
      point_nonzero := fun i => hnonzero pts[i] (List.getElem_mem i.isLt)
      point_injective := fun i j hij => Fin.ext (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hpts (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
          (by simpa using hij))) }
  let combine (v : I → ZMod q) (u : I → Fin (t - 1) → ZMod q) (choices : List ℕ) :
      I → Fin t → ZMod q :=
    fun i => opeInsertSlot ht (choices.getD i.val.val 0) (v i) (u i)
  let choicePMF := ProbComp.eval (OracleComp.replicate pts.length
    (ProbComp.sampleModIndex (n + t) t))
  have hideal : ((PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
      (PMF.uniformOfFintype (I → Fin (t - 1) → ZMod q)).bind fun u =>
        choicePMF.map (combine v u)) =
      PMF.uniformOfFintype (I → Fin t → ZMod q) := by
    rw [← PMF.bind_const choicePMF (PMF.uniformOfFintype (I → Fin t → ZMod q))]
    pmf_swap with choices
    let e : (I → ZMod q) × (I → Fin (t - 1) → ZMod q) ≃ (I → Fin t → ZMod q) :=
      (Equiv.arrowProdEquivProdArrow I (fun _ => ZMod q) (fun _ => Fin (t - 1) → ZMod q)).symm.trans
        (Equiv.piCongrRight fun i => opeInsertSlotEquiv ht (choices.getD i.val.val 0))
    relabel_uniform e
  rw [opeChaffTable_restrict_eq_bind F n d ht I, ← hideal]
  game_trans [(PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
    ((ProbComp.eval (OracleComp.replicate pts.length
        (OracleComp.replicate (t - 1) (F.sampleExp n d)))).map
      fun rows (i : I) (r : Fin (t - 1)) =>
        ((rows.getD i.val.val []).getD r.val 0 : ZMod q)).bind fun u =>
      choicePMF.map (combine v u)]
  · have h1 := closeTo_replicate_sampleExp_list F n d k
      (fun sTail (i : I) => (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q))
      (fun c (i : I) => Shamir.share params c (α : ZMod q) i.val) fun v => funext fun i => by
        simp only [opePolyOfList_cons_ofFn, Shamir.share]
        rfl
    rw [Shamir.uniformOfFintype_map_restrict_share params I hI (α : ZMod q)] at h1
    exact h1.bind_left _
  · peel_binds v
    exact (closeTo_project_replicate_chaffRows F n d I).bind_left _
  · simp only [← ENNReal.coe_add, ← add_div, Nat.cast_add, Nat.cast_mul, mul_comm, le_rfl]

/-- **Asymptotic unconditional local `≤ k`-row receiver privacy:** for any polynomially bounded
positive row-width schedule `t` and curve-degree schedule `k`, any two secret inputs `α₀, α₁`, and
any unbounded distinguisher seeing at most `k n` distinct nonzero rows of the chaff table (with
point-count, distinctness, nonzeroness, and `|I n d| ≤ k n` required on `(setup n).support`), the
distinguishing advantage is negligible. -/
theorem negligible_advantage_opeLocalReceiverPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (t k : ℕ → ℕ)
    (ht_pos : ∀ n, 0 < t n)
    (ht : ∃ c e, ∀ n, t n ≤ c * (n + 1) ^ e)
    (hk : ∃ c e, ∀ n, k n ≤ c * (n + 1) ^ e)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (hklt : ∀ n, ∀ d ∈ (setup n).support, k n < (pts n d).length)
    (hpts : ∀ n, ∀ d ∈ (setup n).support,
      ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n, ∀ d ∈ (setup n).support, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length))
    (hI : ∀ n, ∀ d ∈ (setup n).support, (I n d).card ≤ k n)
    (D : ∀ n d, (I n d → Fin (t n) → ZMod (F.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (t n) (k n) (α₀ n d) (pts n d))).map
          fun res (i : I n d) (j : Fin (t n)) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d))
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (t n) (k n) (α₁ n d) (pts n d))).map
          fun res (i : I n d) (j : Fin (t n)) =>
            ((res.2.getD i.val.val []).getD j.val 0 : ZMod (F.order d))).bind (D n d)) := by
  obtain ⟨c₁, e₁, htc⟩ := ht
  obtain ⟨c₂, e₂, hkc⟩ := hk
  negligible using fun n => by
    refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
    have htri := Game.coe_advantage_bind_le_of_closeTo
      ((closeTo_opeChaffTable_restrict_uniform F n d (ht_pos n) (hklt n d hd) (hpts n d hd)
        (hnonzero n d hd) (I n d) (hI n d hd) (α := α₀ n d)).trans
       (closeTo_opeChaffTable_restrict_uniform F n d (ht_pos n) (hklt n d hd) (hpts n d hd)
        (hnonzero n d hd) (I n d) (hI n d hd) (α := α₁ n d)).symm) (D n d)
    rw [← ENNReal.coe_add] at htri
    have hle : (((k n + (t n - 1) * (I n d).card : ℕ) : ℝ≥0) / 2 ^ n +
        ((k n + (t n - 1) * (I n d).card : ℕ) : ℝ≥0) / 2 ^ n) ≤
        ((2 * (c₁ * c₂) : ℕ) : ℝ≥0) * ((n + 1 : ℝ≥0) ^ (e₁ + e₂)) / 2 ^ n := by
      have hn1 : ((n : ℝ≥0) + 1) = ((n + 1 : ℕ) : ℝ≥0) := by
        push_cast
        rfl
      rw [← add_div, ← Nat.cast_add, hn1, ← Nat.cast_pow, ← Nat.cast_mul]
      gcongr
      have hIn := hI n d hd
      have hpos := ht_pos n
      have h1 : k n + (t n - 1) * (I n d).card ≤ t n * k n := by
        calc k n + (t n - 1) * (I n d).card
            ≤ 1 * k n + (t n - 1) * k n := by
              rw [one_mul]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hIn) _
          _ = (1 + (t n - 1)) * k n := (add_mul 1 (t n - 1) (k n)).symm
          _ = t n * k n := by rw [Nat.add_sub_of_le hpos]
      have h2 : t n * k n ≤ (c₁ * c₂) * (n + 1) ^ (e₁ + e₂) := by
        calc t n * k n ≤ (c₁ * (n + 1) ^ e₁) * (c₂ * (n + 1) ^ e₂) :=
              Nat.mul_le_mul (htc n) (hkc n)
          _ = (c₁ * c₂) * (n + 1) ^ (e₁ + e₂) := by
              rw [pow_add]
              ring
      exact_mod_cast (by
        have h3 := h1.trans h2
        rw [mul_assoc]
        omega :
        (k n + (t n - 1) * (I n d).card) + (k n + (t n - 1) * (I n d).card) ≤
          2 * (c₁ * c₂) * (n + 1) ^ (e₁ + e₂))
    exact (ENNReal.coe_le_coe.mp htri).trans hle

/-- **Sharp full-table non-hiding boundary:** for any positive row width `0 < t`, on `k + 1` or
more distinct evaluation coordinates modulo prime `F.order d`, any two secrets `α₀, α₁` with
`(α₀ : ZMod (F.order d)) ≠ α₁` induce strictly distinct full chaff-table distributions. Full
`m`-row hiding for `m ≥ dP * k + 1 > k` cannot hold information-theoretically, and computational
hiding under NPI/NPR additionally requires `m ≤ t * k` to stay below the Guruswami–Sudan
list-decoding threshold (so `t = 2` is unconditionally broken in PPT for all `dP ≥ 2, k ≥ 1`). -/
theorem opeChaffTable_full_ne_of_ne (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {t k α₀ α₁ : ℕ} {pts : List ℕ} (ht : 0 < t)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : k + 1 ≤ pts.length)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (ProbComp.eval (opeReceiverPrepare F n d t k α₀ pts)).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare F n d t k α₁ pts)).map Prod.snd := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  have hconst_mem : List.replicate pts.length (List.replicate t (α₁ % q)) ∈
      ((ProbComp.eval (opeReceiverPrepare F n d t k α₁ pts)).map Prod.snd).support := by
    have hpoly : opePolyOfList q (α₁ :: List.replicate k 0) = Polynomial.C (α₁ : ZMod q) := by
      ext m
      cases m <;> simp [opePolyOfList_coeff]
    simp only [opeReceiverPrepare, pmf_norm, ProbComp.eval_replicate_iid,
      ProbComp.sampleModIndex_eq_sampleModNat _ ht, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, PMF.mem_support_iid_iff, PMF.mem_support_map_iff]
    refine ⟨fun _ => 0, fun _ => F.mem_support_sampleExp_of_lt n d (F.prime_order d).pos,
      fun _ => List.replicate (t - 1) (α₁ % q), fun _ => ⟨fun _ => α₁ % q,
        fun _ => F.mem_support_sampleExp_of_lt n d (Nat.mod_lt α₁ (F.prime_order d).pos),
        by simp [List.ofFn_const]⟩,
      fun _ => 0, fun _ => by simpa [ProbComp.eval_sampleModNat] using ⟨0, Nat.zero_mod t⟩,
      List.ext_getElem (by simp [opeBuildChaffRows]) fun i hi₁ _ => ?_⟩
    have hi : i < pts.length := by simpa using hi₁
    have hev : opePolyEvalNat q (α₁ :: List.replicate k 0) pts[i] = α₁ % q := by
      rw [← ZMod.val_natCast_of_lt (opePolyEvalNat_lt (F.prime_order d).pos _ _),
        ← ZMod.val_natCast_of_lt (Nat.mod_lt α₁ (F.prime_order d).pos),
        opePolyEvalNat_cast_eq, hpoly, Polynomial.eval_C, ZMod.natCast_mod]
    simp only [opeBuildChaffRows, List.getElem_map, List.getElem_zip, List.ofFn_const, hev,
      List.map_replicate, Nat.mod_mod, List.take_zero, List.drop_zero, List.nil_append,
      List.getElem_replicate, q]
    conv_lhs => rw [← Nat.sub_add_cancel ht, List.replicate_succ]
  intro heq
  rw [← heq] at hconst_mem
  simp only [opeReceiverPrepare, pmf_norm, ProbComp.eval_replicate_iid,
    ProbComp.sampleModIndex_eq_sampleModNat _ ht, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, PMF.mem_support_iid_iff] at hconst_mem
  obtain ⟨sTail, _, chaffRows, hchaffSup, choices, hchoiceSup, htbl⟩ := hconst_mem
  have hS₀eq : opePolyOfList q (α₀ :: List.ofFn sTail) = Polynomial.C (α₁ : ZMod q) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (pts.map (Nat.cast : ℕ → ZMod q)).toFinset ?_ fun x hx => ?_
    · rw [List.toFinset_card_of_nodup hpts, List.length_map]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
        (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((natDegree_opePolyOfList_le q _).trans_lt
            (by simpa [Nat.add_sub_cancel] using Nat.lt_of_succ_le hcard))))
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < pts.length))))
    · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpt
      have hrow := congrArg (·[i]?) htbl.symm
      simp only [opeBuildChaffRows, List.getElem?_eq_getElem, List.length_map, List.length_zip,
        List.length_ofFn, min_self, hi, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
        List.length_replicate, List.getElem_replicate, Option.some.injEq] at hrow
      obtain ⟨_, _, hrowLen⟩ := by simpa [PMF.mem_support_map_iff] using hchaffSup ⟨i, hi⟩
      have hc := ProbComp.lt_of_mem_support_sampleModNat ht (hchoiceSup ⟨i, hi⟩)
      have hci : choices ⟨i, hi⟩ ≤ ((chaffRows ⟨i, hi⟩).map (· % q)).length := by
        simpa [← hrowLen] using Nat.le_sub_one_of_lt hc
      have hslot := congrArg (·[choices ⟨i, hi⟩]?) hrow
      rw [← List.insertIdx_eq_take_append_cons_drop _ hci,
        List.getElem?_eq_getElem ((List.length_insertIdx_of_le_length hci _).symm ▸
          Nat.lt_succ_of_le hci),
        List.getElem_insertIdx_self, List.getElem?_eq_getElem (List.length_replicate ▸ hc),
        List.getElem_replicate] at hslot
      rw [Polynomial.eval_C, ← opePolyEvalNat_cast_eq, Option.some.inj hslot, ZMod.natCast_mod]
  exact hne (by simpa [opePolyOfList] using congrArg (fun p => p.eval 0) hS₀eq)

/-! ### Section 3: Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH` -/

/-- **Unconditional statistical OT-layer choice-index privacy:** for any sender Round-1 base `u`
and any choice index vector `choices` of length `m`, the receiver's `m` Round-2 base public keys
`opeExpReceiverKeys` (`pk_{i,0} = rᵢ • g - cᵢ • u` with `recvCoins ← replicate m (F.sampleExp n d)`)
are within statistical distance `m / 2 ^ n` of `m` independent uniform encoded group elements,
completely independent of `choices`. -/
theorem closeTo_opeExpReceiverKeys_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) (choices : List ℕ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate choices.length (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) choices))
      ((PMF.uniformOfFintype (Fin choices.length → ZMod (F.order d))).map fun r =>
        List.ofFn fun i => F.encode d (r i • F.generator d))
      (((choices.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := F.smul_generator_surjective d u
  let e : (Fin choices.length → ZMod (F.order d)) ≃ (Fin choices.length → ZMod (F.order d)) :=
    Equiv.piCongrRight fun i => Equiv.subRight ((choices[i] : ZMod (F.order d)) * a)
  have hunif : (PMF.uniformOfFintype (Fin choices.length → ZMod (F.order d))).map
      (fun r => List.ofFn fun i => F.encode d (r i • F.generator d)) =
      (PMF.uniformOfFintype (Fin choices.length → ZMod (F.order d))).map
        (fun r => List.ofFn fun i => F.encode d ((e r i) • F.generator d)) := by
    relabel_uniform ← e
  rw [hunif]
  refine closeTo_replicate_sampleExp_list F n d choices.length _ _ fun v => ?_
  refine List.ext_getElem (by simp [opeExpReceiverKeys]) fun i hi₁ _ => ?_
  have hi : i < choices.length := by simpa [opeExpReceiverKeys] using hi₁
  simp only [opeExpReceiverKeys, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    ← ha, F.smul_encode, F.wordSub_encode, smul_smul, ← sub_smul, e,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.subRight_apply, Fin.getElem_fin]

/-- Semi-honest environment choice record for plain-model exponent-domain 1-out-of-`t` OPE sender
privacy. -/
structure OPEExpSenderChoice where
  /-- Sender polynomial coefficients `[p₀, …, p_{dP}]`. -/
  pCoeffs : List ℕ
  /-- Receiver secret evaluation point `α`. -/
  secret : ℕ
  /-- Receiver hiding curve tail coefficients `sTail`. -/
  sTail : List ℕ
  /-- Public evaluation x-coordinates `pts`. -/
  pts : List ℕ
  /-- Receiver chaff rows `chaffRows` (each of length `t - 1`). -/
  chaffRows : List (List ℕ)
  /-- Receiver 1-out-of-`t` OT slot choices `choices` (unary-encoded, each `< t`). -/
  choices : List ℕ
  /-- Receiver OT secret exponents `recvCoins`. -/
  recvCoins : List ℕ
  /-- Auxiliary distinguisher state passed from `choose` to `guess`. -/
  state : List Bool

/-- Canonical encoding for `OPEExpSenderChoice`. -/
enc_structure encOPEExpSenderChoice : OPEExpSenderChoice where
  pCoeffs : (encList encNat),
  secret : encNat,
  sTail : (encList encNat),
  pts : (encList encNat),
  chaffRows : encOPENatRows,
  choices : encOPEChoices,
  recvCoins : (encList encNat),
  state : encBits

/-- Decidable validity predicate on `OPEExpSenderChoice`: positive row width `1 ≤ t`, degree
bounds `pCoeffs.length ≤ dP + 1` and `sTail.length ≤ k`, row-count agreement `pts.length =
chaffRows.length = choices.length = recvCoins.length = m`, every chaff row has length `t - 1`,
and every slot index satisfies `c < t`. -/
@[expose] def OPEExpValid (dP k m t : ℕ) (ch : OPEExpSenderChoice) : Bool :=
  decide (1 ≤ t) &&
  decide (ch.pCoeffs.length ≤ dP + 1) &&
  decide (ch.sTail.length ≤ k) &&
  decide (ch.pts.length = m) &&
  decide (ch.chaffRows.length = m) &&
  ch.chaffRows.all (fun row => decide (row.length = t - 1)) &&
  decide (ch.choices.length = m) &&
  ch.choices.all (fun c => decide (c < t)) &&
  decide (ch.recvCoins.length = m)

/-- Input record for the second stage (`guess`) of an `OPEExpSenderAdversary`. -/
structure OPEExpSenderGuessIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Distinguisher state saved from `choose`. -/
  state : List Bool
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Sender's Round-3 width-`t` ciphertext rows. -/
  ctRows : List (List OPEExpOTCiphertext)

/-- Canonical encoding for `OPEExpSenderGuessIn`. -/
enc_structure encOPEExpSenderGuessIn (F : PrimeOrderGroupFamily) : OPEExpSenderGuessIn F where
  secParam : encUnary,
  desc : F.encDesc,
  state : encBits,
  senderKey : encBits,
  ctRows : encOPEExpOTRows

/-- Two-stage semi-honest receiver adversary for plain-model exponent-domain OPE sender privacy. -/
structure OPEExpSenderAdversary (F : PrimeOrderGroupFamily) where
  /-- Stage 1: given `(1^n, d)`, choose all protocol inputs, receiver coins, and state. -/
  choose : ℕ → F.Desc → ProbComp OPEExpSenderChoice
  /-- Stage 2: given `(1^n, d, state, uWord, ctRows)`, output a distinguishing bit. -/
  guess : ℕ → F.Desc → List Bool → List Bool → List (List OPEExpOTCiphertext) → ProbComp Bool

/-- Uniform strict-PPT predicate for `OPEExpSenderAdversary`. -/
def OPEExpSenderAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : OPEExpSenderAdversary F) : Prop :=
  IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encOPEExpSenderGuessIn F) encBool
    (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctRows)

/-- Characterization of `OPEExpSenderAdversary.IsPPT` in terms of `IsPPTOn`. -/
@[simp] theorem OPEExpSenderAdversary.isPPT_iff {F : PrimeOrderGroupFamily}
    (A : OPEExpSenderAdversary F) :
    A.IsPPT ↔
      IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
      IsPPTOn (encOPEExpSenderGuessIn F) encBool
        (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctRows) :=
  Iff.rfl

/-- Real game of plain-model exponent-domain 1-out-of-`t` OPE sender privacy. -/
@[expose] noncomputable def opeExpSenderRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game :=
  do
    let d ← setup n
    let ch ← ProbComp.eval (A.choose n d)
    if OPEExpValid (dP n) (k n) (m n) (t n) ch then
      let a ← ProbComp.eval (F.sampleExp n d)
      let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
      let rows := opeBuildChaffRows (F.order d) ch.secret ch.sTail ch.pts ch.chaffRows ch.choices
      let pk0s := opeExpReceiverKeys F d uWord ch.choices ch.recvCoins
      let ctRows ← ProbComp.eval
        (opeExpSenderReply F n d (t n) (dR n) ch.pCoeffs ch.pts rows uWord pk0s)
      ProbComp.eval (A.guess n d ch.state uWord ctRows)
    else PMF.pure false

/-- Ideal game of plain-model exponent-domain 1-out-of-`t` OPE sender privacy: replaces
`opeExpSenderReply` with the keyless simulator `opeExpSimCiphertexts` taking only
`F.encode d (P(α) • g)`. -/
@[expose] noncomputable def opeExpSenderIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game :=
  do
    let d ← setup n
    let ch ← ProbComp.eval (A.choose n d)
    if OPEExpValid (dP n) (k n) (m n) (t n) ch then
      let a ← ProbComp.eval (F.sampleExp n d)
      let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
      let targetElem :=
        F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
          F.generator d)
      let ctRows ← ProbComp.eval
        (opeExpSimCiphertexts F n d (t n) (dR n) ch.pts targetElem ch.choices ch.recvCoins)
      ProbComp.eval (A.guess n d ch.state uWord ctRows)
    else PMF.pure false

/-- Plain-model computational semi-honest sender privacy of exponent-domain 1-out-of-`t`
Naor–Pinkas OPE: every uniform strict-PPT `OPEExpSenderAdversary` has negligible advantage between
`opeExpSenderRealGame` and `opeExpSenderIdealGame`. -/
@[expose] def OPEExpSenderPrivacy (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m t : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (opeExpSenderRealGame F setup dP k dR m t)
    (opeExpSenderIdealGame F setup dP k dR m t) OPEExpSenderAdversary.IsPPT

/-- Embed `m * (t - 1)` word-encoded DDH pairs into plain-model 1-out-of-`t` OT ciphertext rows by
encrypting each chosen slot `c` honestly under `r • g` and embedding `(v, w)` into each unchosen
slot `j ≠ c` via the additive shift `(j - c) • u`. -/
def opeExpEmbedDDHPairs (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (ch : OPEExpSenderChoice) (rTail tChosen : List ℕ)
    (ddhWords : List (List Bool × List Bool)) : List (List OPEExpOTCiphertext) :=
  let gW := F.encode d (F.generator d)
  let rows := opeBuildChaffRows (F.order d) ch.secret ch.sTail ch.pts ch.chaffRows ch.choices
  let evalRows := opeSenderEvalRows (F.order d) ch.pCoeffs rTail ch.pts rows
  ((evalRows.zip (ch.choices.zip ch.recvCoins)).zip tChosen).zipIdx.map
    fun (((evalRow, (c, r)), tC), i) =>
      let ddhRow := (ddhWords.drop (i * (t - 1))).take (t - 1)
      let qChosen := evalRow.getD c 0
      let ctC := opeExpEncryptBranch F d (F.smul (d, r, gW)) qChosen tC
      let unchosenQs := evalRow.take c ++ evalRow.drop (c + 1)
      let ctsU := (unchosenQs.zip ddhRow).zipIdx.map fun ((qU, (vW, wW)), k) =>
        let base := F.add (d, F.smul (d, qU, gW), F.smul (d, r, vW))
        let body :=
          if k < c then F.wordSub d base (F.smul (d, c - k, wW))
          else F.add (d, base, F.smul (d, k + 1 - c, wW))
        ⟨vW, body⟩
      ctsU.take c ++ ctC :: ctsU.drop c

/-- Reduction from plain-model exponent-domain 1-out-of-`t` OPE sender privacy to single-secret
Multi-DDH (I) with `m * (t - 1)` pairs: given `(u, ddhPairs)`, encrypts each chosen slot honestly
and embeds each `(v, w)` into the corresponding unchosen slot via additive shift. -/
@[expose] noncomputable def opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.SingleSecretMultiDDHDistinguisher :=
  fun n d u ddhPairs => do
    let ch ← A.choose n d
    if OPEExpValid (dP n) (k n) (m n) (t n) ch then
      let rTail ← OracleComp.replicate (dR n) (F.sampleExp n d)
      let tChosen ← OracleComp.replicate (m n) (F.sampleExp n d)
      let ddhWords := ddhPairs.map fun p => (F.encode d p.1, F.encode d p.2)
      let ctRows := opeExpEmbedDDHPairs F d (t n) ch rTail tChosen ddhWords
      A.guess n d ch.state (F.encode d u) ctRows
    else pure false

/-- Direct executable PPT reduction from plain-model exponent-domain 1-out-of-`t` OPE sender
privacy to `PrimeOrderGroupFamily.DDH`, obtained by composing `opeExpToSingleSecretMultiDDH` with
`PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher` on `m n * (t n - 1)` pairs. -/
@[expose] noncomputable def opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.DDHDistinguisher :=
  F.singleSecretMultiDDHToDDHDistinguisher (fun n => m n * (t n - 1))
    (opeExpToSingleSecretMultiDDH F dP k dR m t A)

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_pairs_polyTime

/-- `OPEExpValid` is computable in polynomial time whenever the degree, row-count, and row-width
schedules are computable in unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpValid {dP k m t : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {ch : α → OPEExpSenderChoice}
    (hn : ComputableInPolyTime n enc encUnary)
    (hch : ComputableInPolyTime ch enc encOPEExpSenderChoice) :
    ComputableInPolyTime (fun a => OPEExpValid (dP (n a)) (k (n a)) (m (n a)) (t (n a)) (ch a))
      enc encBool := by
  have hall_rows : ComputableInPolyTime
      (fun a => (ch a).chaffRows.all fun row => decide (row.length = t (n a) - 1)) enc encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  have hall_choices : ComputableInPolyTime
      (fun a => (ch a).choices.all fun c => decide (c < t (n a))) enc encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  realize_ppt [OPEExpValid]

/-- `opeExpEmbedDDHPairs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpEmbedDDHPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {t : α → ℕ} {ch : α → OPEExpSenderChoice}
    {rTail tChosen : α → List ℕ} {ddhWords : α → List (List Bool × List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (ht : ComputableInPolyTime t enc encUnary)
    (hch : ComputableInPolyTime ch enc encOPEExpSenderChoice)
    (hr : ComputableInPolyTime rTail enc (encList encNat))
    (htc : ComputableInPolyTime tChosen enc (encList encNat))
    (hw : ComputableInPolyTime ddhWords enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime
      (fun a => opeExpEmbedDDHPairs F (d a) (t a) (ch a) (rTail a) (tChosen a) (ddhWords a))
      enc encOPEExpOTRows := by
  realize_ppt [opeExpEmbedDDHPairs, opeExpEncryptBranch]

/-- `opeExpToSingleSecretMultiDDH` is uniform strict PPT whenever the parameter schedules are
computable in polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily) {dP k dR m t : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToSingleSecretMultiDDH F dP k dR m t A).IsPPT := by
  obtain ⟨hchoose, hguess⟩ := hA
  have hguess' : IsPPTOn
      (encProd encUnary (encProd F.encDesc
        (encProd encBits (encProd encBits encOPEExpOTRows))))
      encBool (fun p => A.guess p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
    hguess.preprocess
      (prepare := fun p : ℕ × F.Desc × List Bool × List Bool × List (List OPEExpOTCiphertext) =>
        ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
      (by realize_ppt)
  have hddh : ComputableInPolyTime
      (fun x : F.SingleSecretMultiDDHInput =>
        x.pairs.map fun q => (F.encode x.groupParameters q.1, F.encode x.groupParameters q.2))
      F.encSingleSecretMultiDDHInput (encList (encProd encBits encBits)) :=
    .of_enc_eq (F.encSingleSecretMultiDDHInput_pairs_polyTime (by realize_ppt)) fun x =>
      (F.encList_encCarrierPair x.groupParameters x.pairs).symm
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  realize_ppt [opeExpToSingleSecretMultiDDH]

/-- `opeExpToDDHDistinguisher` is uniform strict PPT whenever `dP, k, dR, m, t` are computable in
polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily) {dP k dR m t : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToDDHDistinguisher F dP k dR m t A).IsPPT :=
  F.isPPT_singleSecretMultiDDHToDDHDistinguisher (by realize_ppt)
    (isPPT_opeExpToSingleSecretMultiDDH F hdP hk hdR hm ht hA)

private theorem opeExpValid_iff {dP k m t : ℕ} {ch : OPEExpSenderChoice} :
    OPEExpValid dP k m t ch = true ↔
      1 ≤ t ∧ ch.pCoeffs.length ≤ dP + 1 ∧ ch.sTail.length ≤ k ∧
      ch.pts.length = m ∧ ch.chaffRows.length = m ∧
      (∀ row ∈ ch.chaffRows, row.length = t - 1) ∧
      ch.choices.length = m ∧ (∀ c ∈ ch.choices, c < t) ∧ ch.recvCoins.length = m := by
  simp [OPEExpValid, and_assoc]

private def opeExpShiftSgn (q c k : ℕ) : ZMod q :=
  if k < c then -(↑(c - k) : ZMod q) else (↑(k + 1 - c) : ZMod q)

private theorem opeExpUnchosenBody_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (qU r c k : ℕ) (tv tw : ZMod (F.order d)) :
    let gW := F.encode d (F.generator d)
    let base := F.add (d, F.smul (d, qU, gW), F.smul (d, r, F.encode d (tv • F.generator d)))
    let wW := F.encode d (tw • F.generator d)
    (if k < c then F.wordSub d base (F.smul (d, c - k, wW))
     else F.add (d, base, F.smul (d, k + 1 - c, wW))) =
    F.encode d (((qU : ZMod (F.order d)) + (r : ZMod (F.order d)) * tv +
      opeExpShiftSgn (F.order d) c k * tw) • F.generator d) := by
  intro gW base wW
  split_ifs with hlt
  · simp only [opeExpShiftSgn, hlt, ↓reduceIte, base, gW, wW, F.smul_encode, F.add_encode,
      F.wordSub_encode, smul_smul, ← add_smul, ← sub_smul]
    exact congrArg (F.encode d) (congrArg (· • F.generator d) (by ring))
  · simp only [opeExpShiftSgn, hlt, ↓reduceIte, base, gW, wW, F.smul_encode, F.add_encode,
      smul_smul, ← add_smul]

private theorem opeExpReal_row_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {t : ℕ}
    (ht : 0 < t) {evalRow : List ℕ} (heval : evalRow.length = t) {c : ℕ} (hc : c < t)
    (r : ℕ) (a : ZMod (F.order d)) (tC : ℕ) (tU : Fin (t - 1) → ℕ) :
    let gW := F.encode d (F.generator d)
    let uWord := F.encode d (a • F.generator d)
    let pk0 := F.wordSub d (F.smul (d, r, gW)) (F.smul (d, c, uWord))
    let randRow := List.ofFn (opeInsertSlot ht c tC tU)
    let ddhRow := List.ofFn fun k : Fin (t - 1) =>
      (F.encode d ((tU k : ZMod (F.order d)) • F.generator d),
       F.encode d ((a * (tU k : ZMod (F.order d))) • F.generator d))
    let ctC := opeExpEncryptBranch F d (F.smul (d, r, gW)) (evalRow.getD c 0) tC
    let unchosenQs := evalRow.take c ++ evalRow.drop (c + 1)
    let ctsU := (unchosenQs.zip ddhRow).zipIdx.map fun ((qU, (vW, wW)), k) =>
      let base := F.add (d, F.smul (d, qU, gW), F.smul (d, r, vW))
      let body :=
        if k < c then F.wordSub d base (F.smul (d, c - k, wW))
        else F.add (d, base, F.smul (d, k + 1 - c, wW))
      ⟨vW, body⟩
    ((evalRow.zip randRow).zipIdx.map fun ((qVal, tVal), j) =>
        opeExpEncryptBranch F d (F.add (d, pk0, F.smul (d, j, uWord))) qVal tVal) =
      ctsU.take c ++ ctC :: ctsU.drop c := by
  intro gW uWord pk0 randRow ddhRow ctC unchosenQs ctsU
  have huc_eq : unchosenQs = evalRow.eraseIdx c := (List.eraseIdx_eq_take_drop_succ evalRow c).symm
  have hctsU : ctsU.length = t - 1 := by
    simp [ctsU, ddhRow, huc_eq, List.length_eraseIdx_of_lt (heval.symm ▸ hc), heval]
  rw [← List.insertIdx_eq_take_append_cons_drop _ (by omega : c ≤ ctsU.length)]
  refine List.ext_getElem (by simp [List.length_insertIdx_of_le_length (by omega : c ≤ ctsU.length),
    randRow, heval, hctsU, Nat.sub_add_cancel ht]) fun j hj₁ _ => ?_
  have hj : j < t := by simpa [randRow, heval] using hj₁
  simp only [randRow, pk0, uWord, gW, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
    List.getElem_ofFn, Nat.zero_add, opeInsertSlot, Nat.min_eq_left (by omega : c ≤ t - 1),
    opeExpEncryptBranch, F.smul_encode, F.wordSub_encode, F.add_encode, List.getElem_insertIdx]
  split_ifs with hlt heq
  · simp only [ctsU, ddhRow, gW, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
      List.getElem_ofFn, Nat.zero_add, huc_eq, List.getElem_eraseIdx, hlt, ↓reduceIte, ↓reduceDIte,
      F.smul_encode, F.wordSub_encode, F.add_encode, Nat.cast_sub hlt.le, smul_smul, ← add_smul,
      ← sub_smul]
    exact OPEExpOTCiphertext.ext rfl <| congrArg (F.encode d) (congrArg (· • _) (by ring))
  · subst heq
    simp [ctC, opeExpEncryptBranch, gW, F.smul_encode, F.add_encode, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j < evalRow.length)]
  · simp only [ctsU, ddhRow, gW, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
      List.getElem_ofFn, Nat.zero_add, huc_eq, List.getElem_eraseIdx, show ¬ j - 1 < c by omega,
      ↓reduceIte, ↓reduceDIte, show j - 1 + 1 = j by omega, F.smul_encode, F.add_encode,
      Nat.cast_sub (by omega : c ≤ j), smul_smul, ← add_smul, ← sub_smul]
    exact OPEExpOTCiphertext.ext rfl <| congrArg (F.encode d) (congrArg (· • _) (by ring))

private theorem take_drop_ofFn_finProd {α : Type*} {m w : ℕ} (f : Fin (m * w) → α)
    {i : ℕ} (hi : i < m) :
    ((List.ofFn f).drop (i * w)).take w =
      List.ofFn fun r : Fin w => f (finProdFinEquiv (⟨i, hi⟩, r)) := by
  refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right w hi
      rw [Nat.add_mul, one_mul] at hmul; omega) fun r _ hr₂ => ?_
  have hval : i * w + r = (finProdFinEquiv (⟨i, hi⟩, ⟨r, by simpa using hr₂⟩)).val := by
    simp [finProdFinEquiv, add_comm, mul_comm]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hval]

private theorem opeExpEncryptBranch_smul_gen (F : PrimeOrderGroupFamily) (d : F.Desc)
    (r qC tC : ℕ) :
    opeExpEncryptBranch F d (F.smul (d, r, F.encode d (F.generator d))) qC tC =
      ⟨F.encode d ((tC : ZMod (F.order d)) • F.generator d),
       F.encode d ((qC : ZMod (F.order d)) • F.generator d +
         (tC : ZMod (F.order d)) • ((r : ZMod (F.order d)) • F.generator d))⟩ := by
  simp [opeExpEncryptBranch, F.smul_encode, F.add_encode]

private theorem opeExpEvalRow_length {q t c y : ℕ} {pCoeffs rTail chaffRow : List ℕ} {x : ℕ}
    (hc : c < t) (hrow : chaffRow.length = t - 1) :
    (((chaffRow.map (· % q)).take c ++ y :: (chaffRow.map (· % q)).drop c).map
      (opeEvalPointNat q pCoeffs rTail x)).length = t := by
  rw [List.length_map, ← List.insertIdx_eq_take_append_cons_drop _ (by simp [hrow]; omega),
    List.length_insertIdx_of_le_length (by simp [hrow]; omega), List.length_map, hrow]
  omega

private theorem opeExpReal_eq_split (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m t : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m t ch = true) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
      let rows := opeBuildChaffRows (F.order d) ch.secret ch.sTail ch.pts ch.chaffRows ch.choices
      let pk0s := opeExpReceiverKeys F d uWord ch.choices ch.recvCoins
      (ProbComp.eval (opeExpSenderReply F n d t dR ch.pCoeffs ch.pts rows uWord pk0s)).map
        (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun a =>
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) (m * (t - 1))).map
        fun v (i : Fin (m * (t - 1))) => (v i : ZMod (F.order d))).bind fun tU =>
        (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
            let ddhWords := List.ofFn fun i : Fin (m * (t - 1)) =>
              (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d t ch rTail tCList ddhWords) := by
  obtain ⟨ht, _, _, hpts, hchaff, hchaffRow, hchoices, hchoiceLt, hcoins⟩ := opeExpValid_iff.mp hv
  let μ := ProbComp.eval (F.sampleExp n d)
  have h1 := PMF.piFin_bind (fun _ : Fin m => μ) (fun i tC =>
    (PMF.iid μ (t - 1)).map fun tU => opeInsertSlot ht (ch.choices[i.val]'(by omega)) tC tU)
  simp only [PMF.piFin_map, PMF.piFin_const, iid_mul_eq_map_iid] at h1
  simp only [opeExpSenderReply, pmf_norm, ProbComp.eval_replicate_iid, hpts,
    show ProbComp.eval (F.sampleExp n d) = μ from rfl]
  peel_binds a
  rw [PMF.iid_map (g := List.ofFn), (PMF.piFin_const (PMF.iid μ t) m).symm,
    congrArg PMF.piFin (funext fun i => iid_eq_bind_opeInsertSlot μ ht _), ← h1]
  simp only [pmf_norm]
  pmf_swap with tU rTail tC
  refine congrArg PMF.pure (Prod.ext rfl <| List.ext_getElem
    (by simp [opeExpSenderReplyWithCoins, opeExpEmbedDDHPairs, opeExpReceiverKeys,
      opeSenderEvalRows, opeBuildChaffRows, hpts, hchaff, hchoices, hcoins]) fun i _ hi₂ => ?_)
  have hi : i < m := (by simpa [opeExpEmbedDDHPairs] using hi₂ : _ ∧ _ ∧ _ ∧ i < m).2.2.2
  have hc : ch.choices[i]'(by omega) < t := hchoiceLt _ (List.getElem_mem _)
  simp only [opeExpSenderReplyWithCoins, opeExpEmbedDDHPairs, opeSenderEvalRows, opeBuildChaffRows,
    opeExpReceiverKeys, List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_ofFn,
    Nat.zero_add, take_drop_ofFn_finProd _ hi]
  exact opeExpReal_row_eq F d ht (opeExpEvalRow_length hc (hchaffRow _ (List.getElem_mem
    (by omega : i < ch.chaffRows.length)))) hc (ch.recvCoins[i]'(by omega))
    (a : ZMod (F.order d)) (tC ⟨i, hi⟩) (fun r => tU (finProdFinEquiv (⟨i, hi⟩, r)))

private theorem closeTo_opeExpReal_multiDDHReal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m t : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m t ch = true) :
    CloseTo
      ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let rows := opeBuildChaffRows (F.order d) ch.secret ch.sTail ch.pts ch.chaffRows ch.choices
        let pk0s := opeExpReceiverKeys F d uWord ch.choices ch.recvCoins
        (ProbComp.eval (opeExpSenderReply F n d t dR ch.pCoeffs ch.pts rows uWord pk0s)).map
          (uWord, ·))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRealTupleLaw d (Fin (m * (t - 1))) a).bind fun tuple =>
          (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d t ch rTail tChosen ddhWords))
      ((((1 + m * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [opeExpReal_eq_split F n d hv]
  refine CloseTo.mono (((F.closeTo_uniform_sampleExp n d).symm.bind_left _).trans
    (δ := ((((m * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) ?_) ?_
  · peel_binds a
    conv =>
      arg 2
      simp only [PrimeOrderGroupFamily.multiDDHRealTupleLaw, PMF.bind_map, List.map_ofFn,
        Function.comp_def]
    exact (closeTo_iid_sampleExp F n d (m * (t - 1))).bind_left _
  · simp only [← ENNReal.coe_add, ← add_div, Nat.cast_add, Nat.cast_one, le_rfl]

private def opeExpBuildFrom (F : PrimeOrderGroupFamily) (d : F.Desc) {m t : ℕ}
    (choices recvCoins : List ℕ) (hchoices : choices.length = m) (hcoins : recvCoins.length = m)
    (a : ZMod (F.order d)) (qChosen : List ℕ) (tC : Fin m → ℕ)
    (tU zU : Fin (m * (t - 1)) → ZMod (F.order d)) :
    List Bool × List (List OPEExpOTCiphertext) :=
  let q := F.order d
  (F.encode d (a • F.generator d),
    List.ofFn fun i : Fin m =>
      let c := choices[i.val]'(by omega)
      let r := recvCoins[i.val]'(by omega)
      let qC := qChosen.getD i.val 0
      let ctC : OPEExpOTCiphertext :=
        ⟨F.encode d ((tC i : ZMod q) • F.generator d),
         F.encode d ((qC : ZMod q) • F.generator d +
           (tC i : ZMod q) • ((r : ZMod q) • F.generator d))⟩
      let ctsU : List OPEExpOTCiphertext := List.ofFn fun k : Fin (t - 1) =>
        ⟨F.encode d (tU (finProdFinEquiv (i, k)) • F.generator d),
         F.encode d (zU (finProdFinEquiv (i, k)) • F.generator d)⟩
      ctsU.take c ++ ctC :: ctsU.drop c)

private theorem opeExpShiftSgn_ne_zero {q t c k : ℕ} [Fact q.Prime] (htq : t ≤ q) (hc : c < t)
    (hk : k < t - 1) : opeExpShiftSgn q c k ≠ 0 := by
  have hcast_ne {a : ℕ} (ha0 : 0 < a) (haq : a < q) : ((a : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha0 haq
  unfold opeExpShiftSgn
  split_ifs with hlt
  · exact neg_ne_zero.mpr (hcast_ne (by omega) (by omega))
  · exact hcast_ne (by omega) (by omega)

private theorem opeExpMultiRand_unchosen_row_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    {t c r : ℕ} (htq : t ≤ F.order d) (hc : c < t) {evalRow : List ℕ} (helen : evalRow.length = t)
    (tU z : Fin (t - 1) → ZMod (F.order d)) :
    let q := F.order d
    let gW := F.encode d (F.generator d)
    let unchosenQs := evalRow.take c ++ evalRow.drop (c + 1)
    let baseOf (k : Fin (t - 1)) : ZMod q :=
      (unchosenQs.getD k.val 0 : ZMod q) + (r : ZMod q) * tU k
    let ddhRow := List.ofFn fun k : Fin (t - 1) =>
      (F.encode d (tU k • F.generator d),
       F.encode d (((opeExpShiftSgn q c k.val)⁻¹ * (z k - baseOf k)) • F.generator d))
    ((unchosenQs.zip ddhRow).zipIdx.map fun ((qU, (vW, wW)), k) =>
      let base := F.add (d, F.smul (d, qU, gW), F.smul (d, r, vW))
      OPEExpOTCiphertext.mk vW
        (if k < c then F.wordSub d base (F.smul (d, c - k, wW))
         else F.add (d, base, F.smul (d, k + 1 - c, wW)))) =
    List.ofFn fun k : Fin (t - 1) =>
      OPEExpOTCiphertext.mk (F.encode d (tU k • F.generator d))
        (F.encode d (z k • F.generator d)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro q gW unchosenQs baseOf ddhRow
  have huc : unchosenQs.length = t - 1 := by
    simp [unchosenQs, ← List.eraseIdx_eq_take_drop_succ,
      List.length_eraseIdx_of_lt (helen.symm ▸ hc), helen]
  refine List.ext_getElem (by simp [ddhRow, huc]) fun k _ hk₂ => ?_
  have hk : k < t - 1 := by simpa using hk₂
  simp only [ddhRow, gW, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
    List.getElem_ofFn, Nat.zero_add]
  refine OPEExpOTCiphertext.ext rfl ((opeExpUnchosenBody_encode ..).trans <|
    congrArg (F.encode d) (congrArg (· • F.generator d) ?_))
  simp [q, mul_inv_cancel_left₀ (opeExpShiftSgn_ne_zero htq hc hk), baseOf,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < unchosenQs.length)]

private noncomputable def opeExpShiftEquiv {q N : ℕ} [Fact q.Prime]
    (sgn : Fin N → ZMod q) (hsgn : ∀ j, sgn j ≠ 0) (baseOf : Fin N → ZMod q → ZMod q) :
    (Fin N → ZMod q) × (Fin N → ZMod q) ≃ (Fin N → ZMod q × ZMod q) where
  toFun p j := (p.1 j, (sgn j)⁻¹ * (p.2 j - baseOf j (p.1 j)))
  invFun f := (fun j => (f j).1, fun j => baseOf j (f j).1 + sgn j * (f j).2)
  left_inv := fun ⟨_, _⟩ => Prod.ext rfl <| funext fun j => by simp [mul_inv_cancel_left₀ (hsgn j)]
  right_inv _ := funext fun j => Prod.ext rfl <| by simp [inv_mul_cancel_left₀ (hsgn j)]

private theorem opeExpMultiRand_eq_otHybrid (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m t : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m t ch = true)
    (htq : t ≤ F.order d) :
    have hchoices : ch.choices.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2.2.2.2
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRandomTupleLaw d (Fin (m * (t - 1)))).bind fun tuple =>
        (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
            let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d t ch rTail tChosen ddhWords)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (opeOTHybridReceiverView F n d dR ch.pCoeffs ch.secret ch.sTail ch.pts
        ch.chaffRows ch.choices)).bind fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          (PMF.uniformOfFintype (Fin (m * (t - 1)) → ZMod (F.order d))).bind fun tU =>
            (PMF.uniformOfFintype (Fin (m * (t - 1)) → ZMod (F.order d))).map fun zU =>
              opeExpBuildFrom F d ch.choices ch.recvCoins hchoices hcoins a qChosen tC tU zU := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨ht1, _, _, hpts, hchaff, hchaffRow, hchoices, hchoiceLt, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, opeOTHybridReceiverView,
    opeSenderRespond, pmf_norm, ProbComp.eval_replicate_iid]
  peel_binds a
  pmf_swap with rTail tC
  let evalRows := opeSenderEvalRows q ch.pCoeffs (List.ofFn rTail) ch.pts
    (opeBuildChaffRows q ch.secret ch.sTail ch.pts ch.chaffRows ch.choices)
  let sgn (j : Fin (m * (t - 1))) :=
    opeExpShiftSgn q (ch.choices[(finProdFinEquiv.symm j).1.val]'(by omega))
      (finProdFinEquiv.symm j).2.val
  have hsgn_ne (j : Fin (m * (t - 1))) : sgn j ≠ 0 :=
    opeExpShiftSgn_ne_zero htq (hchoiceLt _ (List.getElem_mem _)) (finProdFinEquiv.symm j).2.isLt
  let baseOf (j : Fin (m * (t - 1))) (tv : ZMod q) : ZMod q :=
    let (i, k) := finProdFinEquiv.symm j
    let c := ch.choices[i.val]'(by omega)
    (((evalRows.getD i.val []).take c ++ (evalRows.getD i.val []).drop (c + 1)).getD
      k.val 0 : ZMod q) + (ch.recvCoins[i.val]'(by omega) : ZMod q) * tv
  relabel_uniform ← (opeExpShiftEquiv sgn hsgn_ne baseOf) with p
  rcases p with ⟨tU, z⟩
  refine congrArg PMF.pure (Prod.ext rfl <| List.ext_getElem (by
    simp [opeExpEmbedDDHPairs, opeExpBuildFrom, opeSenderEvalRows, opeBuildChaffRows,
      hpts, hchaff, hchoices, hcoins]) fun i _ hi₂ => ?_)
  have hi : i < m := by simpa [opeExpBuildFrom] using hi₂
  have hc : ch.choices[i]'(by omega) < t := hchoiceLt _ (List.getElem_mem _)
  have heval_i : i < evalRows.length := by
    simp [evalRows, opeSenderEvalRows, opeBuildChaffRows, hpts, hchaff, hchoices, hi]
  have heval_len : (evalRows[i]'heval_i).length = t := by
    simp only [evalRows, opeSenderEvalRows, opeBuildChaffRows, List.getElem_map, List.getElem_zip]
    exact opeExpEvalRow_length hc
      (hchaffRow _ (List.getElem_mem (by omega : i < ch.chaffRows.length)))
  simp only [opeExpEmbedDDHPairs, opeExpBuildFrom, List.getElem_map, List.getElem_zipIdx,
    List.getElem_zip, List.getElem_ofFn, Nat.zero_add, List.map_ofFn, Function.comp_def,
    opeExpShiftEquiv, Equiv.coe_fn_mk]
  rw [take_drop_ofFn_finProd _ hi, opeExpEncryptBranch_smul_gen]
  have hrow := opeExpMultiRand_unchosen_row_eq F d htq hc heval_len
    (r := ch.recvCoins[i]'(by omega)) (fun rIdx => tU (finProdFinEquiv (⟨i, hi⟩, rIdx)))
    (fun rIdx => z (finProdFinEquiv (⟨i, hi⟩, rIdx)))
  simp only [sgn, baseOf, finProdFinEquiv.symm_apply_apply, opeSelectOT, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [opeSenderEvalRows, opeBuildChaffRows, hpts, hchaff,
      hchoices, hi] : i < ((ch.choices.zip (opeSenderEvalRows (F.order d) ch.pCoeffs
        (List.ofFn rTail) ch.pts (opeBuildChaffRows (F.order d) ch.secret ch.sTail ch.pts
          ch.chaffRows ch.choices))).map fun p => p.2[p.1]?.getD 0).length),
    List.getElem?_eq_getElem heval_i, Option.getD_some, List.getElem_map, List.getElem_zip,
    evalRows] at hrow ⊢
  rw [hrow]

private theorem opeExpIdeal_eq_simEval (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m t : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m t ch = true) :
    have hchoices : ch.choices.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2.2.2.2
    let q := F.order d
    let targetElem := F.encode d ((opePolyEvalNat q ch.pCoeffs ch.secret : ZMod q) • F.generator d)
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod q) • F.generator d)
      (ProbComp.eval
        (opeExpSimCiphertexts F n d t dR ch.pts targetElem ch.choices ch.recvCoins)).map
          (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun a =>
      (ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))).bind
        fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          ((PMF.iid (ProbComp.eval (F.sampleExp n d)) (m * (t - 1))).map
            fun v (i : Fin (m * (t - 1))) => (v i : ZMod q)).bind fun tU =>
            ((PMF.iid (ProbComp.eval (F.sampleExp n d)) (m * (t - 1))).map
              fun v (i : Fin (m * (t - 1))) => (v i : ZMod q)).map fun zU =>
              opeExpBuildFrom F d ch.choices ch.recvCoins hchoices hcoins a qChosen tC tU zU := by
  obtain ⟨_, _, _, hpts, _, _, hchoices, _, hcoins⟩ := opeExpValid_iff.mp hv
  let μ := ProbComp.eval (F.sampleExp n d)
  have hpair_iid : PMF.iid (PMF.iid (μ.bind fun a => μ.bind fun b => PMF.pure (a, b)) (t - 1)) m =
      (PMF.iid μ (m * (t - 1))).bind fun tU => (PMF.iid μ (m * (t - 1))).map
        fun zU (i : Fin m) (r : Fin (t - 1)) =>
          (tU (finProdFinEquiv (i, r)), zU (finProdFinEquiv (i, r))) := by
    rw [iid_mul_eq_map_iid]
    have h1 := PMF.piFin_bind (fun _ : Fin (m * (t - 1)) => μ) (fun _ a => μ.map fun b => (a, b))
    simp only [PMF.piFin_map, PMF.piFin_const] at h1
    change (PMF.iid (μ.bind fun a => μ.map fun b => (a, b)) (m * (t - 1))).map _ = _
    rw [← h1, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def]
  dsimp only
  simp only [opeExpSimCiphertexts, opeSimEvalView, pmf_norm, ProbComp.eval_replicate_iid, hpts,
    show ProbComp.eval (F.sampleExp n d) = μ from rfl]
  peel_binds a uTail tC
  rw [PMF.iid_map (g := List.ofFn), PMF.bind_map, hpair_iid]
  simp only [pmf_norm]
  peel_binds tU zU
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  dsimp only [opeExpSimCiphertextsWithCoins]
  refine List.ext_getElem (by simp [opeExpBuildFrom, hpts, hchoices, hcoins]) fun i _ hi₂ => ?_
  have hi : i < m := by simpa [opeExpBuildFrom] using hi₂
  simp only [opeExpBuildFrom, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    F.smul_encode, F.add_encode, List.getD_eq_getElem?_getD, List.map_ofFn, Function.comp_def]
  rw [List.getElem?_eq_getElem (by simp [hpts, hi]), Option.getD_some, List.getElem_map]
  simp [opePolyEvalNat_cast_eq, opePolyOfList, add_smul]

private theorem closeTo_multiDDHRandom_opeExpIdeal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m t : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m t ch = true)
    (hdeg : dP * k ≤ dR) (htq : t ≤ F.order d) :
    let multiRandLaw : PMF (List Bool × List (List OPEExpOTCiphertext)) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRandomTupleLaw d (Fin (m * (t - 1)))).bind fun tuple =>
          (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d t ch rTail tChosen ddhWords)
    let idealLaw : PMF (List Bool × List (List OPEExpOTCiphertext)) :=
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let targetElem :=
          F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
            F.generator d)
        (ProbComp.eval
          (opeExpSimCiphertexts F n d t dR ch.pts targetElem ch.choices ch.recvCoins)).map
            (uWord, ·)
    CloseTo multiRandLaw idealLaw
      ((((1 + 2 * (m * (t - 1)) + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨_, hP, hS, hpts, hchaff, hchaffRow, hchoices, hchoiceLt, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  let bld := opeExpBuildFrom F d (t := t) ch.choices ch.recvCoins hchoices hcoins
  let simQ := ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))
  let sampA := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
  let sampM := (PMF.iid (ProbComp.eval (F.sampleExp n d)) (m * (t - 1))).map
    fun v (i : Fin (m * (t - 1))) => (v i : ZMod q)
  let unifM := PMF.uniformOfFintype (Fin (m * (t - 1)) → ZMod q)
  let wrap (μA : PMF (ZMod q)) (μQ : PMF (List ℕ)) (μT μZ : PMF (Fin (m * (t - 1)) → ZMod q)) :=
    μA.bind fun a => μQ.bind fun qChosen =>
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
        μT.bind fun tU => μZ.map fun zU => bld a qChosen tC tU zU
  have hchoice_le : ∀ (i : ℕ) (hi : i < ch.pts.length),
      ch.choices[i]'(by omega) ≤ (ch.chaffRows[i]'(by omega)).length := fun i hi => by
    have h1 := hchoiceLt _ (List.getElem_mem (by omega : i < ch.choices.length))
    have h2 := hchaffRow _ (List.getElem_mem (by omega : i < ch.chaffRows.length))
    omega
  dsimp only
  rw [opeExpMultiRand_eq_otHybrid F n d hv htq, opeExpIdeal_eq_simEval F n d hv]
  game_trans [wrap (PMF.uniformOfFintype (ZMod q)) simQ unifM unifM,
    wrap sampA simQ unifM unifM, wrap sampA simQ sampM unifM]
  · dsimp only [wrap]
    peel_binds a
    exact (closeTo_opeOTHybridReceiverView_sim F n d (α := ch.secret) hP hS hdeg
      (hchaff.trans hpts.symm).ge (hchoices.trans hpts.symm).ge hchoice_le).bind_left _
  · exact (F.closeTo_uniform_sampleExp n d).bind_left _
  · dsimp only [wrap]
    peel_binds a qChosen tC
    exact (closeTo_iid_sampleExp F n d (m * (t - 1))).symm.bind_left _
  · dsimp only [wrap]
    peel_binds a qChosen tC tU
    exact (closeTo_iid_sampleExp F n d (m * (t - 1))).symm.map _
  · simp only [← ENNReal.coe_add, ← add_div, ENNReal.coe_le_coe]
    exact le_of_eq (congrArg (· / 2 ^ n) (by push_cast; ring))

private theorem advantage_opeExp_multiDDH_pointwise (F : PrimeOrderGroupFamily)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) (d : F.Desc)
    (tupleLaw : ZMod (F.order d) → PMF (Fin (m n * (t n - 1)) → F.Carrier d × F.Carrier d))
    (bodyLaw : OPEExpSenderChoice → PMF (List Bool × List (List OPEExpOTCiphertext)))
    {ε : ℝ≥0}
    (hclose : ∀ ch, OPEExpValid (dP n) (k n) (m n) (t n) ch = true →
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (tupleLaw a).bind fun tuple =>
            (ProbComp.eval (OracleComp.replicate (dR n) (F.sampleExp n d))).bind fun rTail =>
              (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).map fun tC =>
                let ddhW := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
                (F.encode d (a • F.generator d), opeExpEmbedDDHPairs F d (t n) ch rTail tC ddhW))
        (bodyLaw ch) (ε : ℝ≥0∞)) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (tupleLaw a).bind fun tuple =>
          ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m t A n d (a • F.generator d)
            (List.ofFn tuple)))
      ((ProbComp.eval (A.choose n d)).bind fun ch =>
        if OPEExpValid (dP n) (k n) (m n) (t n) ch then
          (bodyLaw ch).bind fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)
        else PMF.pure false) ≤ ε := by
  simp only [opeExpToSingleSecretMultiDDH, ProbComp.eval_bind]
  peel_binds ch
  by_cases hv : OPEExpValid (dP n) (k n) (m n) (t n) ch = true
  · simp only [hv, ↓reduceIte, pmf_norm]
    simpa only [pmf_norm] using ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
      (hclose ch hv) (fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)))
  · simp [hv, PMF.bind_const]

private theorem advantage_opeExpReal_multiDDHReal_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) :
    Game.advantage
      (F.singleSecretMultiDDHRealGame setup (fun n => m n * (t n - 1))
        (opeExpToSingleSecretMultiDDH F dP k dR m t A) n)
      (opeExpSenderRealGame F setup dP k dR m t A n) ≤
      (((1 + m n * (t n - 1) : ℕ) : ℝ≥0) / 2 ^ n) := by
  simpa only [PrimeOrderGroupFamily.singleSecretMultiDDHRealGame, opeExpSenderRealGame, pmf_norm]
    using Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
      advantage_opeExp_multiDDH_pointwise F dP k dR m t A n d
        (fun a => F.multiDDHRealTupleLaw d (Fin (m n * (t n - 1))) a) _
        fun ch hv => (closeTo_opeExpReal_multiDDHReal F n d hv).symm

/-- **Quantitative plain-model exponent-domain OPE sender-privacy reduction to DDH (when
`t n ≤ F.order d` on `(setup n).support`):** bounds the distinguishing advantage by the DDH
advantage of `opeExpToDDHDistinguisher` plus the expected inverse group order and sampling loss
`(2 + 7 * (m n * (t n - 1)) + 2 * dR n) / 2 ^ n`. -/
theorem advantage_opeExpSenderPrivacy_le_of_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) (hdeg : dP n * k n ≤ dR n)
    (htq : ∀ d ∈ (setup n).support, t n ≤ F.order d) :
    Game.advantage (opeExpSenderRealGame F setup dP k dR m t A n)
      (opeExpSenderIdealGame F setup dP k dR m t A n) ≤
    Game.advantage
      (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n)
      (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (((2 + 7 * (m n * (t n - 1)) + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
  let D := opeExpToSingleSecretMultiDDH F dP k dR m t A
  have h1 := advantage_opeExpReal_multiDDHReal_le F setup dP k dR m t A n
  have h2 := F.advantage_singleSecretMultiDDHGame_le setup (fun n => m n * (t n - 1)) D n
  have h3 : Game.advantage (F.singleSecretMultiDDHRandomGame setup (fun n => m n * (t n - 1)) D n)
      (opeExpSenderIdealGame F setup dP k dR m t A n) ≤
      (((1 + 2 * (m n * (t n - 1)) + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
    simpa only [PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame, opeExpSenderIdealGame,
      pmf_norm] using Game.advantage_bind_le_of_support (setup n) _ _ fun d hd =>
        advantage_opeExp_multiDDH_pointwise F dP k dR m t A n d
          (fun _ => F.multiDDHRandomTupleLaw d (Fin (m n * (t n - 1)))) _
          fun ch hv => closeTo_multiDDHRandom_opeExpIdeal F n d hv hdeg (htq d hd)
  game_trans [F.singleSecretMultiDDHRealGame setup (fun n => m n * (t n - 1)) D n,
    F.singleSecretMultiDDHRandomGame setup (fun n => m n * (t n - 1)) D n] using [h1, h2, h3]
  dsimp only [opeExpToDDHDistinguisher, D]
  exact le_of_eq (by push_cast; ring)

/-- **Quantitative plain-model exponent-domain OPE sender-privacy reduction to DDH (general
setup):** for any setup law, parameter schedules with `dP n * k n ≤ dR n`, and adversary `A`, the
distinguishing advantage between `opeExpSenderRealGame` and `opeExpSenderIdealGame` is bounded by
the DDH advantage of `opeExpToDDHDistinguisher` plus `(t n + 1)` times the expected inverse group
order and sampling loss `(2 + 7 * (m n * (t n - 1)) + 2 * dR n) / 2 ^ n`. -/
theorem advantage_opeExpSenderPrivacy_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m t : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) (hdeg : dP n * k n ≤ dR n) :
    Game.advantage (opeExpSenderRealGame F setup dP k dR m t A n)
      (opeExpSenderIdealGame F setup dP k dR m t A n) ≤
    Game.advantage
      (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n)
      (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n) +
      ((t n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (((2 + 7 * (m n * (t n - 1)) + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
  let D := opeExpToSingleSecretMultiDDH F dP k dR m t A
  have h1 := advantage_opeExpReal_multiDDHReal_le F setup dP k dR m t A n
  have h2 := F.advantage_singleSecretMultiDDHGame_le setup (fun n => m n * (t n - 1)) D n
  let ε₃ : ℝ≥0 := ((1 + 2 * (m n * (t n - 1)) + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n
  have h3 : Game.advantage (F.singleSecretMultiDDHRandomGame setup (fun n => m n * (t n - 1)) D n)
      (opeExpSenderIdealGame F setup dP k dR m t A n) ≤
      (t n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + ε₃ := by
    let g₁ (d : F.Desc) : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRandomTupleLaw d (Fin (m n * (t n - 1)))).bind fun tuple =>
          ProbComp.eval (D n d (a • F.generator d) (List.ofFn tuple))
    let g₂ (d : F.Desc) : Game :=
      (ProbComp.eval (A.choose n d)).bind fun ch =>
        if OPEExpValid (dP n) (k n) (m n) (t n) ch then
          ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
            let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
            let targetElem := F.encode d
              ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
                F.generator d)
            (ProbComp.eval (opeExpSimCiphertexts F n d (t n) (dR n) ch.pts targetElem
              ch.choices ch.recvCoins)).map (uWord, ·)).bind fun res =>
            ProbComp.eval (A.guess n d ch.state res.1 res.2)
        else PMF.pure false
    rw [← ENNReal.coe_le_coe]
    have hpt (d : F.Desc) : setup n d * (Game.advantage (g₁ d) (g₂ d) : ℝ≥0∞) ≤
        setup n d * ((t n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) + setup n d * (ε₃ : ℝ≥0∞) := by
      rw [← mul_add]
      gcongr
      by_cases hle : t n ≤ F.order d
      · exact (ENNReal.coe_le_coe.mpr (advantage_opeExp_multiDDH_pointwise F dP k dR m t A n d
          (fun _ => F.multiDDHRandomTupleLaw d (Fin (m n * (t n - 1)))) _
          fun ch hv => closeTo_multiDDHRandom_opeExpIdeal F n d hv hdeg hle)).trans le_add_self
      · have h1le : (1 : ℝ≥0∞) ≤ (t n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
          rw [← div_eq_mul_inv,
            ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))
              (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
          exact_mod_cast (by omega : F.order d ≤ t n)
        exact ((ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans h1le).trans
          le_self_add
    have hfin : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (tsum_le_tsum fun d => (mul_le_mul_right (ENNReal.inv_le_one.mpr (by
          exact_mod_cast (F.prime_order d).one_le)) _).trans_eq (mul_one _)).trans_eq
          (setup n).tsum_coe
    refine (show (Game.advantage _ _ : ℝ≥0∞) ≤ _ by
      simpa only [PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame,
        opeExpSenderIdealGame, g₁, g₂, pmf_norm] using
        Game.coe_advantage_bind_le_tsum (setup n) g₁ g₂).trans ((tsum_le_tsum hpt).trans ?_)
    rw [tsum_add, ENNReal.tsum_mul_right, (setup n).tsum_coe,
      one_mul, show (fun d => setup n d * ((t n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) =
        fun d => (t n : ℝ≥0∞) * (setup n d * (F.order d : ℝ≥0∞)⁻¹) from funext fun _ => by ring,
      ENNReal.tsum_mul_left, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_toNNReal hfin]
  game_trans [F.singleSecretMultiDDHRealGame setup (fun n => m n * (t n - 1)) D n,
    F.singleSecretMultiDDHRandomGame setup (fun n => m n * (t n - 1)) D n] using [h1, h2, h3]
  dsimp only [opeExpToDDHDistinguisher, D, ε₃]
  refine le_of_eq ?_
  push_cast
  ring

/-- **Plain-model exponent-domain 1-out-of-`t` Naor–Pinkas OPE sender privacy under
`PrimeOrderGroupFamily.DDH`:** for any setup law satisfying `F.DDH setup` and any polynomial-time
unary parameter schedules `dP, k, dR, m, t` with `dP n * k n ≤ dR n`, the plain-model parallel
1-out-of-`t` DDH-OT OPE protocol satisfies `OPEExpSenderPrivacy` with keyless strict-PPT simulator
`opeExpSimCiphertexts` (zero new hardness assumptions). -/
theorem DDH.opeExpSenderPrivacy {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {dP k dR m t : ℕ → ℕ} (hDDH : F.DDH setup)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m t := by
  intro A hA
  have hddh := hDDH _ (isPPT_opeExpToDDHDistinguisher F hdP hk hdR hm ht hA)
  have hord := hDDH.negligible_expected_inv_order
  have hord_mul : Negligible fun n =>
      ((t n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    obtain ⟨c, e, htc⟩ := ht.polyBounded_length.exists_le
    refine hord.polynomiallyBounded_mul (polynomiallyBounded_iff_le.2 ⟨c + 1, e, fun n => ?_⟩)
    have h1 := htc n
    simp only [encUnary_apply, List.length_replicate] at h1
    have hpow : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hbound (n : ℕ) :
      Game.advantage (opeExpSenderRealGame F setup dP k dR m t A n)
        (opeExpSenderIdealGame F setup dP k dR m t A n) ≤
      Game.advantage
        (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n)
        (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m t A) n) +
        ((t n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (((2 + 7 * (m n * t n) + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) :=
    (advantage_opeExpSenderPrivacy_le F setup dP k dR m t A n (hdeg n)).trans (by
      gcongr
      exact Nat.sub_le (t n) 1)
  negligible using fun n => by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hbound n

end Cslib.Crypto.ObliviousPolyEval
