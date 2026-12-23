/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Params
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Native `MultiTapeTM` deterministic BFNW `CAPP` estimator (internal)

Certifies the padded seed-averaging BFNW estimator in `ComputableInPolyTime`, bounds its unpadded
runtime by `2 ^ Nat.nthRoot r m` for all sufficiently large `m` via `bfnwPadExp_le`
(`exists_bfnw_det_estimator`), and provides the shared polynomial circuit-encoding length envelopes
(`length_encBooleanCircuit_le_poly`, `length_encExtCircuit_le_poly`).
-/

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity.DepthPreservingBFNW.Internal

open Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.HardnessEncoding Cslib.Crypto.PRG.NisanWigderson

/-! ### Circuit encoding length envelopes -/

theorem length_encCircuit_le_poly {m d k s K L : ℕ}
    (hsz : s ≤ (m + 1) ^ d) (hK : K ≤ 2 * (m + 1) ^ k)
    (h1 : L ≤ 2 * m + 1 + 32 * (K + 1) * (m + s + 1) * (s + 2)) :
    L ≤ 600 * (m + 1) ^ (2 * d + k + 2) := by
  set P := (m + 1) ^ (d + 1)
  set Q := (m + 1) ^ k
  have hm1 : m + 1 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero d) _
  have hd : (m + 1) ^ d ≤ P := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ d)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1Q : 1 ≤ Q := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1QP : 1 ≤ Q * P := Nat.mul_pos h1Q h1P
  have hpow : P * (Q * P) = (m + 1) ^ (2 * d + k + 2) := by
    dsimp only [P, Q]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hprod : 32 * (K + 1) * (m + s + 1) * (s + 2) ≤ 576 * (P * (Q * P)) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (by omega : K + 1 ≤ 3 * Q))
      (by omega : m + s + 1 ≤ 2 * P)) (by omega : s + 2 ≤ 3 * P)).trans_eq (by ring)
  nlinarith only [h1, hprod, hpow, hm1, h1QP]

public section

/-- Polynomial encoding-length envelope for size-bounded De Morgan circuits. -/
theorem length_encBooleanCircuit_le_poly {m d : ℕ} (c : Circuit Boolean.signature m 1)
    (hsz : c.size ≤ (m + 1) ^ d) :
    (Boolean.encCircuit 1 ⟨m, c⟩).length ≤ 600 * (m + 1) ^ (2 * d + 2) := by
  have h1 := Boolean.length_encCode_le c
  have hpair : (Boolean.encCircuit 1 ⟨m, c⟩).length =
      2 * m + 1 + (Boolean.encCode c.code).length := by
    rw [Boolean.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  exact length_encCircuit_le_poly (k := 0) (K := 2) hsz (by simp) (by nlinarith)

/-- Polynomial encoding-length envelope for fan-in-bounded `TC⁰` circuits. -/
theorem length_encExtCircuit_le_poly {m d : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hsz : c.size ≤ (m + 1) ^ d) (hfan : c.FanInAtMost ((m + 1) ^ d)) :
    (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤ 600 * (m + 1) ^ (3 * d + 2) := by
  simpa only [show 2 * d + d + 2 = 3 * d + 2 by omega] using
    length_encCircuit_le_poly (k := d) hsz (by omega)
      (Unbounded.length_encExtCircuit_le_of_fanInAtMost c hfan)

end

/-! ### List-level BFNW evaluation and polynomial-time certification -/

open ComputableInPolyTime

def evalBFNWG0 (tab : List (List (List Bool))) (w b u : ℕ) (E pts : List (List Bool))
    (blk : List Bool) : Bool :=
  BitString.listDot ((blk.drop (u * w)).take w)
    (ldeVal tab w b u E pts ((List.range u).map fun i => (blk.drop (i * w)).take w))

def evalBFNWCore (tab : List (List (List Bool))) (w b u t : ℕ) (E pts : List (List Bool))
    (arg : List Bool) : Bool :=
  let n₀ := u * w + w
  (List.range t).foldl
    (fun acc a => acc ^^ evalBFNWG0 tab w b u E pts ((arg.drop (a * n₀)).take n₀))
    false

theorem evalBFNWG0_ofFn_eq_aux {K b u w : ℕ} (hw2 : 2 ≤ w) (hbw : b ≤ w)
    (hKu : K ≤ u * b) {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (Y : BitString (u * w + w)) :
    let hw : w ≠ 0 := by omega
    evalBFNWG0 (fieldTable w) w b u (BitString.enumList b)
      ((BitString.enumList (u * b)).filter fun z => gL (z.take K)) (List.ofFn Y) =
      hardnessEncode (BinaryField.equivBits hw).toEquiv (BinaryField.embed hw hbw)
        (fun z : BitString (u * b) => L.slice K fun i => z (Fin.castLE hKu i)) Y := by
  intro hw
  let L_pad : Language Bool := {z | z.take K ∈ L}
  have hslice : L_pad.slice (u * b) =
      fun z : BitString (u * b) => L.slice K fun i => z (Fin.castLE hKu i) := funext fun z => by
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have htake : (List.ofFn z).take K = List.ofFn fun i : Fin K => z (Fin.castLE hKu i) :=
      List.ext_getElem (by simp [hKu]) fun j _ h₂ => by
        simp only [List.length_ofFn] at h₂
        simp
    change (List.ofFn z).take K ∈ L ↔ _
    rw [htake, ← Language.slice_eq_true_iff]
  have hpts_eq : ((BitString.enumList (u * b)).filter fun z => gL (z.take K)) =
      ((BitString.enumList (u * b)).filter fun z => gL ((z.take (u * b)).take K)) :=
    List.filter_congr fun z _ => by simp only [List.take_take, Nat.min_eq_left hKu]
  have hY : ∀ k, Y k = (List.ofFn Y).getD k false := fun k =>
    (List.getD_ofFn_of_lt Y k.isLt false).symm
  rw [evalBFNWG0, hpts_eq, drop_take_eq_ofFn hY (by rw [List.length_ofFn]), listDot_fieldOfBits hw,
    fieldOfBits_ldeVal hw2 hbw (L := L_pad) (gL := fun z => gL (z.take K))
      (fun z => hgL (z.take K)),
    hslice, hardnessEncode]
  refine congrArg (· ⬝ᵥ _) (congrArg (BinaryField.equivBits hw)
    (congrArg (truthTableExtension _ _) (funext fun i => ?_)))
  rw [List.getD_map_range _ [] i.isLt, fieldOfBits_drop_take hw hY i]

theorem evalBFNWCore_ofFn_eq {K m : ℕ} {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (X : BitString (bfnwNg K m)) :
    evalBFNWCore (fieldTable (bfnwW K)) (bfnwW K) (bfnwB K) (bfnwU K) (bfnwT K m)
      (BitString.enumList (bfnwB K))
      ((BitString.enumList (bfnwU K * bfnwB K)).filter fun z => gL (z.take K)) (List.ofFn X) =
      bfnwHardFn K m (L.slice K) X := by
  let X' : BitString (bfnwT K m * bfnwN0 K) := X
  change evalBFNWCore _ _ _ _ _ _ _ (List.ofFn X') = xorPower (bfnwG0 K (L.slice K)) (bfnwT K m) X'
  rw [evalBFNWCore, BitString.foldl_xor_range, Bool.add_eq_xor, Bool.false_xor, xorPower_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [show ((List.ofFn X').drop ((a : ℕ) * (bfnwU K * bfnwW K + bfnwW K))).take
      (bfnwU K * bfnwW K + bfnwW K) = List.ofFn (BitString.block X' a) from
    BitString.listBlock_ofFn X' a]
  exact evalBFNWG0_ofFn_eq_aux (bfnwW_ge_two K) (bfnwB_le_bfnwW K) (bfnw_K_le_ub K) hgL _

def bfnwPaddedEst {σ : Signature} (evalC : (Σ n, Circuit σ n 1) → List Bool → Bool)
    (gL : List Bool → Bool) (c_E E : ℕ) (inp : (Σ n, Circuit σ n 1) × ℕ) : ℚ :=
  let c := inp.1
  let m := c.1
  let logP := Nat.log 2 inp.2
  let K := min (bfnwKOf E m) (Nat.nthRoot (max c_E 1) logP)
  let b := min (bfnwB K) logP
  let u := bfnwU K
  let w := min (bfnwW K) logP
  let t := bfnwT K m
  let a := bfnwA m
  let ℓ := min (bfnwSeed K m) logP
  let ub := min (u * b) logP
  let ng := t * (u * w + w)
  let gen := listGenerator (evalBFNWCore (fieldTable w) w b u t (BitString.enumList b)
    ((BitString.enumList ub).filter fun z => gL (z.take K))) ng ((greedyMasks ℓ ng a).take m)
  (((BitString.enumList ℓ).countP fun z => evalC c (gen z) : ℕ) : ℚ) / ((2 ^ ℓ : ℕ) : ℚ)

theorem bfnwPaddedEst_eq_seedAvg {σ : Signature} {I : Interpretation σ Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ∀ (c : Σ n, Circuit σ n 1) (y : BitString c.1),
      evalC c (List.ofFn y) = c.2.eval I y 0)
    {L : Language Bool} {gL : List Bool → Bool} (hgL : ∀ z, z ∈ L ↔ gL z = true)
    (c_E E : ℕ) (c : Σ n, Circuit σ n 1) (K : ℕ) (hK : bfnwKOf E c.1 = K) :
    bfnwPaddedEst evalC gL c_E E (c, 2 ^ bfnwPadExp c_E E c.1) =
      (#{z : BitString (bfnwSeed K c.1) |
          c.2.eval I
            (generator (Design.greedy (bfnwSeed K c.1) (bfnwNg K c.1) (bfnwA c.1) c.1
              (bfnw_greedy_length_ge K c.1)) (bfnwHardFn K c.1 (L.slice K)) z) 0 = true} : ℚ) /
        ((2 ^ bfnwSeed K c.1 : ℕ) : ℚ) := by
  subst hK
  set K := bfnwKOf E c.1
  set logP := bfnwPadExp c_E E c.1
  have hlogP : (K + 1) ^ max c_E 1 + bfnwSeed K c.1 + bfnwU K * bfnwB K + bfnwW K ≤ logP :=
    Nat.le_add_right _ 4
  have hK_min : min (bfnwKOf E c.1) (Nat.nthRoot (max c_E 1) logP) = K :=
    Nat.min_eq_left <| (Nat.le_nthRoot_iff (by omega)).2 <|
      (Nat.pow_le_pow_left (Nat.le_add_right K 1) _).trans (by omega)
  have hb_min : min (bfnwB K) logP = bfnwB K := Nat.min_eq_left <|
    (Nat.le_mul_of_pos_left _ (bfnwU_pos K)).trans (by omega)
  have hw_min : min (bfnwW K) logP = bfnwW K := Nat.min_eq_left (by omega)
  have hℓ_min : min (bfnwSeed K c.1) logP = bfnwSeed K c.1 := Nat.min_eq_left (by omega)
  have hub_min : min (bfnwU K * bfnwB K) logP = bfnwU K * bfnwB K := Nat.min_eq_left (by omega)
  unfold bfnwPaddedEst
  dsimp only
  rw [Nat.log_pow Nat.one_lt_two logP, hK_min, hb_min, hw_min, hℓ_min, hub_min]
  refine congrArg (fun n : ℕ => (n : ℚ) / ((2 ^ bfnwSeed K c.1 : ℕ) : ℚ)) ?_
  change ((BitString.enumList (bfnwSeed K c.1)).countP fun z =>
    evalC c (listGenerator _ (bfnwNg K c.1) ((greedyMasks _ (bfnwNg K c.1) _).take c.1) z)) = _
  rw [BitString.enumList_eq_map_ofFn (bfnwSeed K c.1), List.countP_map,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((BitString.nodup_enum (bfnwSeed K c.1)).filter _)]
  refine congrArg Finset.card (Finset.ext fun z => ?_)
  simp only [List.mem_toFinset, List.mem_filter, BitString.mem_enum, true_and, mem_filter,
    mem_univ, Function.comp_apply]
  rw [listGenerator_take_greedyMasks (bfnw_greedy_length_ge K c.1), hevalC,
    show (fun X => evalBFNWCore (fieldTable (bfnwW K)) (bfnwW K) (bfnwB K) (bfnwU K) (bfnwT K c.1)
        (BitString.enumList (bfnwB K))
        ((BitString.enumList (bfnwU K * bfnwB K)).filter fun z => gL (z.take K)) (List.ofFn X)) =
      bfnwHardFn K c.1 (L.slice K) from funext fun X => evalBFNWCore_ofFn_eq hgL X]

theorem computableInPolyTime_bfnwParams (c_E E : ℕ) (hE : 1 ≤ E) :
    ComputableInPolyTime (bfnwKOf E) encUnary encUnary ∧
    ComputableInPolyTime bfnwB encUnary encUnary ∧
    ComputableInPolyTime bfnwU encUnary encUnary ∧
    ComputableInPolyTime bfnwW encUnary encUnary ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => bfnwT p.1 p.2) (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime bfnwA encUnary encUnary ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => bfnwSeed p.1 p.2) (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime (bfnwPadExp c_E E) encUnary encUnary := by
  have hclog_pt : ComputableInPolyTime (Nat.clog 2) encUnary encUnary :=
    binary_clog_two.comp unary_to_binary
  have hnr : ComputableInPolyTime (fun m : ℕ => Nat.nthRoot E m) encUnary encUnary :=
    binary_to_unary_bounded (binary_nthRoot' (const E) unary_to_binary) id' fun m =>
      (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega)))
  have hK : ComputableInPolyTime (bfnwKOf E) encUnary encUnary := by polytime [bfnwKOf]
  have hB : ComputableInPolyTime bfnwB encUnary encUnary := by polytime [bfnwB]
  have hU : ComputableInPolyTime bfnwU encUnary encUnary := by polytime [bfnwU]
  have h2B : ComputableInPolyTime (fun K => 2 ^ bfnwB K) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hB) (by polytime) bfnwB_le_two_mul
  have hW : ComputableInPolyTime bfnwW encUnary encUnary := by polytime [bfnwW, bfnwD]
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwT p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [bfnwT, bfnwNDelta, bfnwD]
  have hNg : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwNg p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [bfnwNg, bfnwN0]
  have hSeed : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwSeed p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    simp only [bfnwSeed, pow_two]
    polytime
  exact ⟨hK, hB, hU, hW, hT, by polytime [bfnwA], hSeed, by polytime [bfnwPadExp]⟩

structure BFNWCoreInput where
  tab : List (List (List Bool))
  w : ℕ
  b : ℕ
  u : ℕ
  t : ℕ
  nodes : List (List Bool)
  pts : List (List Bool)
  arg : List Bool

private enc_structure encBFNWCoreInput : BFNWCoreInput where
  tab : encTable, w : encUnary, b : encUnary, u : encUnary, t : encUnary,
  nodes : (encList encBits), pts : (encList encBits), arg : encBits

structure BFNWAccInput (σ : Signature) where
  circuit : Σ n, Circuit σ n 1
  tab : List (List (List Bool))
  w : ℕ
  b : ℕ
  u : ℕ
  t : ℕ
  nodes : List (List Bool)
  pts : List (List Bool)
  masks : List (List Bool)
  seeds : List (List Bool)

private enc_structure encBFNWAccInput (σ : Signature) (encOp : σ.Op ↪ List Bool) :
    BFNWAccInput σ where
  circuit : (Circuit.encCircuit encOp 1), tab : encTable, w : encUnary, b : encUnary,
  u : encUnary, t : encUnary, nodes : (encList encBits), pts : (encList encBits),
  masks : (encList encBits), seeds : (encList encBits)

theorem computableInPolyTime_evalBFNWCore :
    ComputableInPolyTime
      (fun p : BFNWCoreInput => evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts p.arg)
      encBFNWCoreInput encBool := by
  let encS := encProd encBFNWCoreInput encUnary
  let blk (p : BFNWCoreInput) (a : ℕ) : List Bool :=
    (p.arg.drop (a * (p.u * p.w + p.w))).take (p.u * p.w + p.w)
  have hxsS : ComputableInPolyTime
      (fun s : BFNWCoreInput × ℕ =>
        (List.range s.1.u).map fun i => ((blk s.1 s.2).drop (i * s.1.w)).take s.1.w)
      encS (encList encBits) := mapWithInput (by polytime) (by polytime [blk])
  have hblk_g0 : ComputableInPolyTime
      (fun s : BFNWCoreInput × ℕ =>
        evalBFNWG0 s.1.tab s.1.w s.1.b s.1.u s.1.nodes s.1.pts (blk s.1 s.2))
      encS encBool := by
    have _ := computableInPolyTime_ldeVal' (input := encS)
      (tab := fun s => s.1.tab) (w := fun s => s.1.w) (b := fun s => s.1.b)
      (M := fun s => s.1.u) (E := fun s => s.1.nodes) (pts := fun s => s.1.pts)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) hxsS
    polytime [evalBFNWG0, blk]
  have hstep : ComputableInPolyTime
      (fun s : (BFNWCoreInput × Bool) × ℕ =>
        s.1.2 ^^ evalBFNWG0 s.1.1.tab s.1.1.w s.1.1.b s.1.1.u s.1.1.nodes s.1.1.pts
          (blk s.1.1 s.2))
      (encProd (encProd encBFNWCoreInput encBool) encUnary) encBool := by
    have _ := hblk_g0.comp (((fst encBFNWCoreInput encBool).comp (fst _ _)).prod (snd _ _))
    polytime
  exact (foldlWithInput_of_bounded_growth (encIn := encBFNWCoreInput) (encA := encUnary)
    (encB := encBool) (list := fun p : BFNWCoreInput => List.range p.t) (init := fun _ => false)
    (step := fun p acc a => acc ^^ evalBFNWG0 p.tab p.w p.b p.u p.nodes p.pts (blk p a))
    (by polytime) ⟨by polytime, hstep, inferInstance, inferInstance⟩
    (growth := fun _ => 1) ⟨PolyBounded.const 1, fun _ _ _ _ => by simp⟩).of_enc_eq fun _ => rfl

theorem computableInPolyTime_bfnwAccCount {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool) :
    ComputableInPolyTime
      (fun p : BFNWAccInput σ =>
        let ng := p.t * (p.u * p.w + p.w)
        p.seeds.countP fun z =>
          evalC p.circuit
            (listGenerator (evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts) ng p.masks z))
      (encBFNWAccInput σ encOp) encUnary := by
  let encP := encBFNWAccInput σ encOp
  let ng (p : BFNWAccInput σ) : ℕ := p.t * (p.u * p.w + p.w)
  let core (p : BFNWAccInput σ) : List Bool → Bool :=
    evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts
  have hrestrict : ComputableInPolyTime (fun p : List Bool × List Bool => restrictMask p.1 p.2)
      (encProd encBits encBits) encBits := by
    unfold restrictMask
    fun_prop
  have hcore := computableInPolyTime_evalBFNWCore.comp (show ComputableInPolyTime
      (fun q : (BFNWAccInput σ × List Bool) × List Bool =>
        BFNWCoreInput.mk q.1.1.tab q.1.1.w q.1.1.b q.1.1.u q.1.1.t q.1.1.nodes q.1.1.pts
          ((restrictMask q.2 q.1.2).take (ng q.1.1)))
      (encProd (encProd encP encBits) encBits) encBFNWCoreInput by polytime [ng])
  have hgen := mapToBitsWithInput
    (list := fun q : BFNWAccInput σ × List Bool => q.1.masks)
    (f := fun (q : BFNWAccInput σ × List Bool) (mask : List Bool) =>
      core q.1 ((restrictMask mask q.2).take (ng q.1)))
    (by polytime) hcore
  have htest := hevalC.comp (show ComputableInPolyTime
    (fun q : BFNWAccInput σ × List Bool => (q.1.circuit, listGenerator (core q.1) (ng q.1)
      q.1.masks q.2))
    (encProd encP encBits) (encProd (Circuit.encCircuit encOp 1) encBits) by polytime)
  exact countPWithInput
    (test := fun (p : BFNWAccInput σ) (z : List Bool) =>
      evalC p.circuit (listGenerator (core p) (ng p) p.masks z))
    (by polytime) htest

theorem polyBounded_two_pow_min_log {α : Type} (encA : α ↪ List Bool) (f : α × ℕ → ℕ) :
    PolyBounded (fun p : α × ℕ => (encProd encA encUnary p).length)
      (fun p => 2 ^ min (f p) (Nat.log 2 p.2)) :=
  PolyBounded.of_forall_le 1 1 fun p => by
    have h1 := Nat.pow_le_pow_right Nat.two_pos (min_le_right (f p) (Nat.log 2 p.2))
    have h2 := Nat.pow_log_le_add_one 2 p.2
    have h3 : p.2 ≤ (encProd encA encUnary p).length := by enc_len
    simp only [one_mul, pow_one]
    omega

theorem computableInPolyTime_gL_take_padded {α : Type} {encA : α ↪ List Bool}
    {gL : List Bool → Bool} {c_E : ℕ}
    (hgL : ComputableInOWithOutput gL encBits encBool (fun y => 2 ^ y.length ^ c_E)
      fun y => 2 ^ y.length ^ c_E)
    {KOf : α × ℕ → ℕ}
    (hK : ComputableInPolyTime KOf (encProd encA encUnary) encUnary)
    (hK_le : ∀ p, KOf p ≤ Nat.nthRoot (max c_E 1) (Nat.log 2 p.2)) :
    ComputableInPolyTime (fun q : (α × ℕ) × List Bool => gL (q.2.take (KOf q.1)))
      (encProd (encProd encA encUnary) encBits) encBool := by
  refine ComputableInOWithOutput.computableInPolyTime_take
    (fun _ _ h => Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_left h c_E)) hgL hK
    (PolyBounded.of_forall_le 2 1 fun p => ?_)
  have hpow_le : (KOf p) ^ c_E ≤ Nat.log 2 p.2 + 1 := by
    rcases Nat.eq_zero_or_pos (KOf p) with hk0 | hkpos
    · rcases Nat.eq_zero_or_pos c_E with rfl | hcpos
      · simp [hk0]
      · simp [hk0, Nat.zero_pow hcpos]
    · exact (((Nat.pow_le_pow_right hkpos (le_max_left c_E 1)).trans
        (Nat.pow_le_pow_left (hK_le p) _)).trans
        (Nat.pow_nthRoot_le (Or.inl (by omega)))).trans (Nat.le_succ _)
  have h2log := Nat.pow_log_le_add_one 2 p.2
  have hp_len : p.2 ≤ (encProd encA encUnary p).length := by enc_len
  have hle := (Nat.pow_le_pow_right Nat.two_pos hpow_le).trans_eq (pow_succ' 2 _)
  simp only [pow_one]
  omega

theorem computableInPolyTime_bfnwPaddedEst {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    {gL : List Bool → Bool} {c_E : ℕ}
    (hgL : ComputableInOWithOutput gL encBits encBool (fun y => 2 ^ y.length ^ c_E)
      fun y => 2 ^ y.length ^ c_E)
    (E : ℕ) (hE : 1 ≤ E) :
    ComputableInPolyTime (bfnwPaddedEst evalC gL c_E E)
      (encProd (Circuit.encCircuit encOp 1) encUnary) encRat := by
  let encC := Circuit.encCircuit encOp 1
  let encIn := encProd encC encUnary
  let KOf (p : (Σ n, Circuit σ n 1) × ℕ) : ℕ :=
    min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))
  obtain ⟨hK_pt, hB_pt, hU_pt, hW_pt, hT_pt, hA_pt, hSeed_pt, _⟩ :=
    computableInPolyTime_bfnwParams c_E E hE
  have hm : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => p.1.1) encIn encUnary :=
    (Circuit.computableInPolyTime_arity_code encOp 1).fst'.comp (fst encC encUnary)
  have hnr_logP : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ => Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))
      encIn encUnary :=
    binary_to_unary_bounded (binary_nthRoot' (const (max c_E 1)) (by polytime)) (by polytime)
      fun p => (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega)))
  have hmin {f : (Σ n, Circuit σ n 1) × ℕ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun p => min (f p) (Nat.log 2 p.2)) encIn encUnary := by polytime
  have hK : ComputableInPolyTime KOf encIn encUnary := by polytime [KOf]
  have hu := hU_pt.comp hK
  have hb := hmin (hB_pt.comp hK)
  have hw := hmin (hW_pt.comp hK)
  have ht := hT_pt.comp (hK.prod hm)
  have hℓ := hmin (hSeed_pt.comp (hK.prod hm))
  have hub := hmin (unary_mul' hu hb)
  have hpowW : ComputableInPolyTime (fun p => 2 ^ (min (bfnwW (KOf p)) (Nat.log 2 p.2) + 1))
      encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (by polytime))
      (show ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => 2 * p.2 + 2)
        encIn encUnary by polytime) fun p => by
      have h1 := Nat.pow_le_pow_right Nat.two_pos (min_le_right (bfnwW (KOf p)) (Nat.log 2 p.2))
      have h2 := Nat.pow_log_le_add_one 2 p.2
      rw [pow_succ]
      omega
  have htab := computableInPolyTime_powerMulTable.comp
    (computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp (hpowW.prod hw)))
  have hE_nodes := bitsEnumList_of_polyBounded hb (polyBounded_two_pow_min_log encC _)
  have hpts := filterWithInput (test := fun a z => gL (z.take (KOf a)))
    (bitsEnumList_of_polyBounded hub (polyBounded_two_pow_min_log encC _))
    (computableInPolyTime_gL_take_padded hgL hK fun _ => min_le_right _ _)
  have hmasks := listTakeWithInput
    (computableInPolyTime_greedyMasks hℓ (unary_mul' ht (unary_add' (unary_mul' hu hw) hw))
      (hA_pt.comp hm) (polyBounded_two_pow_min_log encC _)) hm
  have hE_seeds := bitsEnumList_of_polyBounded hℓ (polyBounded_two_pow_min_log encC _)
  have hcount := (computableInPolyTime_bfnwAccCount (encOp := encOp) hevalC).comp
    (encBFNWAccInput_mk_polyTime σ encOp (fst encC encUnary) htab hw hb hu ht hE_nodes
      hpts hmasks hE_seeds)
  exact (rat_div' (rat_natCast.comp (unary_to_binary.comp hcount))
    (rat_natCast.comp (binary_two_pow.comp hℓ))).of_enc_eq fun _ => rfl

public section

/-- Unpadded deterministic BFNW estimator running in time `O(2 ^ Nat.nthRoot r m)` on circuits of
polynomial encoding length for all sufficiently large `m ≥ (K_time + 2) ^ E`, and matching the
BFNW seed average at every `m = (K + 2) ^ E` (`K ≥ K_time`). -/
theorem exists_bfnw_det_estimator {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC_pt : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    (hevalC_eq : ∀ (c : Σ n, Circuit σ n 1) (y : BitString c.1),
      evalC c (List.ofFn y) = c.2.eval I y 0)
    {L : Language Bool} {c_E : ℕ}
    (hL : (L : Set (List Bool)) ∈ DTIME encBits fun n => 2 ^ n ^ c_E)
    {r d_enc C_enc : ℕ} (hr : 1 ≤ r) :
    let E := r * (max c_E 13 + 1)
    ∃ (est : (Σ n, Circuit σ n 1) → ℚ) (T S : (Σ n, Circuit σ n 1) → ℕ) (K_time : ℕ),
      ComputableInOWithOutput est (Circuit.encCircuit encOp 1) encRat T S ∧
      (∀ (m : ℕ), (K_time + 2) ^ E ≤ m → ∀ c : Circuit σ m 1,
        (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C_enc * (m + 1) ^ d_enc →
        T ⟨m, c⟩ ≤ 2 ^ Nat.nthRoot r m) ∧
      ∀ (K m : ℕ), K ≥ K_time → m = (K + 2) ^ E → ∀ c : Circuit σ m 1,
        (est ⟨m, c⟩ : ℝ) =
          (#{z : BitString (bfnwSeed K m) |
              c.eval I
                (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
                  (bfnw_greedy_length_ge K m)) (bfnwHardFn K m (L.slice K)) z) 0 = true} : ℝ) /
            2 ^ bfnwSeed K m := by
  intro E
  have hE1 : 1 ≤ E := Nat.mul_pos hr (Nat.succ_pos _)
  have hE0 : E ≠ 0 := by omega
  obtain ⟨gL, hgL, hgLO⟩ := exists_computableInO_of_mem_DTIME hL
  obtain ⟨_, _, _, _, _, _, _, hPadExp⟩ := computableInPolyTime_bfnwParams c_E E hE1
  obtain ⟨C_pad, D_pad, hpadO⟩ :=
    (computableInPolyTime_bfnwPaddedEst (encOp := encOp) hevalC_pt hgLO E hE1)
      |>.exists_computableInO_pad
        (hPadExp.comp (Circuit.computableInPolyTime_arity_code encOp 1).fst')
  set M := max c_E 13
  obtain ⟨cF, hcF⟩ := (show PolynomiallyBounded
      (fun K => C_pad * (C_enc * ((K + 3) ^ E) ^ d_enc + 1) ^ D_pad) by
    fun_prop).exists_le_two_pow_log
  let C_pad_coef : ℕ := 10 * (576 * (E + 7)) ^ 2 + 12
  refine ⟨fun c => bfnwPaddedEst evalC gL c_E E (c, 2 ^ bfnwPadExp c_E E c.1),
    _, _, D_pad * C_pad_coef + 2 * cF, hpadO, fun m hm c hclen => ?_, fun K m _ hm_eq c => ?_⟩
  · change C_pad * 2 ^ (D_pad * bfnwPadExp c_E E m) *
        ((Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1) ^ D_pad ≤ 2 ^ Nat.nthRoot r m
    set K := bfnwKOf E m
    have hnr_ge : D_pad * C_pad_coef + 2 * cF + 2 ≤ Nat.nthRoot E m :=
      (Nat.le_nthRoot_iff hE0).2 hm
    have hK2 : K + 2 = Nat.nthRoot E m := Nat.sub_add_cancel (by omega)
    have hm_succ : m + 1 ≤ (K + 3) ^ E := by
      rw [show K + 3 = Nat.nthRoot E m + 1 by omega]
      exact Nat.lt_pow_nthRoot_add_one hE0 m
    have hnr_m : (K + 2) ^ (M + 1) ≤ Nat.nthRoot r m :=
      (Nat.le_nthRoot_iff (by omega : r ≠ 0)).2 <| by
        rw [← pow_mul, mul_comm (M + 1) r, hK2]
        exact Nat.pow_nthRoot_le (Or.inl hE0)
    have hclen_K : (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C_enc * ((K + 3) ^ E) ^ d_enc :=
      hclen.trans (Nat.mul_le_mul_left C_enc (Nat.pow_le_pow_left hm_succ d_enc))
    have hF_bd := (Nat.mul_le_mul_left C_pad
      (Nat.pow_le_pow_left (Nat.add_le_add_right hclen_K 1) D_pad)).trans (hcF K)
    rw [mul_comm C_pad, mul_assoc]
    refine ((Nat.mul_le_mul_left _ hF_bd).trans_eq (pow_add _ _ _).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos (le_trans ?_ hnr_m))
    have hDpad := Nat.mul_le_mul_left D_pad (bfnwPadExp_le c_E E m hE1)
    have hlog_pow : cF * Nat.log 2 (K + 2) + cF ≤ 2 * cF * (K + 2) ^ M := by
      have hlogK := Nat.log_lt_self 2 (show K + 2 ≠ 0 by omega)
      have hK2_pow : K + 2 ≤ (K + 2) ^ M := Nat.le_self_pow (by omega) _
      have h1p : 1 ≤ (K + 2) ^ M := Nat.one_le_pow _ _ (by omega)
      nlinarith only [hlogK, hK2_pow, h1p]
    have h1 := Nat.mul_le_mul_right ((K + 2) ^ M)
      (show D_pad * C_pad_coef + 2 * cF ≤ K + 2 by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at h1
    rw [pow_succ']
    dsimp only [K, M, C_pad_coef] at hDpad h1 hlog_pow ⊢
    omega
  · subst hm_eq
    have hEq := bfnwPaddedEst_eq_seedAvg hevalC_eq hgL c_E E ⟨(K + 2) ^ E, c⟩ K (bfnwKOf_pow hE1 K)
    dsimp only at hEq ⊢
    rw [hEq]
    push_cast
    rfl

end

end Cslib.Complexity.DepthPreservingBFNW.Internal
