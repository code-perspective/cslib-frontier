/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Predicates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.PolyTime

/-!
# Unconditional Deterministic Subexponential `CAPP` for `AC⁰` via Braverman's Theorem

This module proves an unconditional zero-advice deterministic infinitely-often subexponential
`±1/12`-`CAPP` algorithm for polynomial-size, polynomial-fan-in, constant-depth `AC⁰` circuits
([Braverman2010]; [Vadhan2012], Section 3.5.5). Evaluating the `k`-wise independent polynomial
hash (`Braverman.polyHashPRG`) over `BinaryField w` with `k = Braverman.ac0Independence d Δ m`,
`w = Braverman.ac0FieldWidth m`, and seed length `Braverman.seedLen d Δ m` fools every admitted
`AC⁰` circuit to additive error `≤ 1 / 2 ^ ac0ParamQ d m ≤ 1 / 12` (`Braverman.polyHashPRG_fools`,
`Braverman.one_div_two_pow_ac0ParamQ_le`) in quasipolynomial time
`2 ^ polylog(m) ≪ 2 ^ Nat.nthRoot r m`.

## Main definitions

* `Cslib.Complexity.HasIOSubexpDetCAPPForAC0`: zero-advice infinitely-often subexponential
  deterministic `±1/12`-`CAPP` predicate for polynomial-fan-in `AC⁰` circuits.

## Main results

* `Cslib.Complexity.hasIOSubexpDetCAPP_AC0_unconditional`: unconditional zero-advice deterministic
  subexponential `CAPP` for `AC⁰` via Braverman's theorem.

## References

* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5.5][Vadhan2012]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for polynomial-fan-in `AC⁰`. -/
@[expose] def HasIOSubexpDetCAPPForAC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpDetCAPPAt Unbounded.interpretation Unbounded.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Padded polynomial-time `AC⁰`-`CAPP` estimator enumerating all `2 ^ Braverman.seedLen d Δ m`
seeds of the Braverman `k`-wise independent polynomial hash over `BinaryField w`. -/
private def ac0CappPad (d Δ : ℕ) (p : (Σ n, Circuit Unbounded.signature n 1) × ℕ) : ℚ :=
  let m := p.1.1
  let c := p.1.2
  let N := Nat.log 2 p.2
  let k := Braverman.ac0Independence d Δ m
  let w := Braverman.ac0FieldWidth m
  let w' := min w N
  let kw' := min (Braverman.seedLen d Δ m) N
  let tab := fieldTable w'
  let acc := ((BitString.enumList kw').filter fun seed =>
    c.eval Unbounded.interpretation
      (BitString.ofList m
        (Braverman.polyHashBits tab m w' (Braverman.seedCoeffs k w' seed))) 0).length
  (acc : ℚ) / ((2 ^ kw' : ℕ) : ℚ)

private theorem computableInPolyTime_evalAC0Circuit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit Unbounded.signature n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (Unbounded.encCircuit 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval Unbounded.interpretation (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool := by
  open ComputableInPolyTime in
  have hop : ComputableInPolyTime Unbounded.ExtOp.ac Unbounded.encOp Unbounded.encExtOp := by
    have _ : ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
      of_enc_eq (f := id) (id' (encIn := Unbounded.encOp)) fun _ => rfl
    have _ := unary_mod
    have _ := unary_div_const 2
    refine (show ComputableInPolyTime (fun op : Unbounded.Op =>
        let t := op.toNat
        if t = 0 then 0 else if t % 2 = 1 then 3 * (t / 2) + 1 else 3 * ((t - 1) / 2) + 2)
      Unbounded.encOp encUnary by polytime).of_enc_eq fun op => ?_
    cases op with
    | not => rfl
    | and k =>
      simp [Unbounded.encExtOp, Unbounded.Op.toNat, Unbounded.ExtOp.toNat,
        show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    | or k =>
      simp [Unbounded.encExtOp, Unbounded.Op.toNat, Unbounded.ExtOp.toNat]
      omega
  have hc_pair := (Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature)
    Unbounded.encOp 1).comp hc
  have _ : ComputableInPolyTime (fun a => (c a).1) encIn encUnary := hc_pair.fst'
  have _ : ComputableInPolyTime (fun a => (c a).2.code) encIn
      (Circuit.encCode Unbounded.encOp) := hc_pair.snd'
  have hlifted : ComputableInPolyTime
      (fun a => (⟨(c a).1, (c a).2.mapOp Unbounded.toExt⟩ :
        Σ n, Circuit Unbounded.extSignature n 1))
      encIn (Unbounded.encExtCircuit 1) := by
    refine (show ComputableInPolyTime
        (fun a => ((c a).1,
          ((c a).2.code.1.map fun g => (Unbounded.ExtOp.ac g.1, g.2)), (c a).2.code.2))
        encIn (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) by polytime).of_enc_eq
      fun a => by
        rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, Circuit.code_mapOp]
        rfl
  exact (Unbounded.computableInPolyTime_evalExtMajorityCircuit hlifted hx).of_enc_eq fun a =>
    congrArg encBool (congrFun (Circuit.eval_mapOp (φ := Unbounded.toExt) (c a).2
      (BitString.ofList (c a).1 (x a))) 0).symm

private theorem computableInPolyTime_ac0CappPad (d Δ : ℕ) :
    ComputableInPolyTime (ac0CappPad d Δ)
      (encProd (Unbounded.encCircuit 1) encUnary) encRat := by
  open ComputableInPolyTime in
  let In := (Σ n, Circuit Unbounded.signature n 1) × ℕ
  let encIn := encProd (Unbounded.encCircuit 1) encUnary
  let encIB := encProd encIn encBits
  have hm : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    ((Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature)
      Unbounded.encOp 1).fst').comp (fst _ _)
  have hk := (Braverman.computableInPolyTime_ac0Independence d Δ).comp hm
  have hw := Braverman.computableInPolyTime_ac0FieldWidth.comp hm
  have hN : ComputableInPolyTime (fun p : In => Nat.log 2 p.2) encIn encUnary := by polytime
  have hw' : ComputableInPolyTime
      (fun p : In => min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)) encIn encUnary :=
    unary_min' hw hN
  have hkw' : ComputableInPolyTime
      (fun p : In => min (Braverman.seedLen d Δ p.1.1) (Nat.log 2 p.2)) encIn encUnary :=
    unary_min' ((Braverman.computableInPolyTime_seedLen d Δ).comp hm) hN
  have h2powLog (n : ℕ) : 2 ^ Nat.log 2 n ≤ n + 1 :=
    (Nat.pow_le_pow_right Nat.two_pos (Nat.log_mono_right (Nat.le_succ n))).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  have hpowW : ComputableInPolyTime
      (fun p : In => 2 ^ (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2) + 1))
      encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (by polytime))
      (show ComputableInPolyTime (fun p : In => 2 * p.2 + 2) encIn encUnary by polytime) fun p => by
      have h1 := Nat.pow_le_pow_right Nat.two_pos
        (min_le_right (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2))
      have h2 := h2powLog p.2
      rw [pow_succ]; omega
  have htab : ComputableInPolyTime
      (fun p : In => fieldTable (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)))
      encIn encTable :=
    computableInPolyTime_powerMulTable.comp (computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp (hpowW.prod hw')))
  have hbits : ComputableInPolyTime
      (fun p : In × List Bool =>
        Braverman.polyHashBits
          (fieldTable (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2)))
          p.1.1.1 (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2))
          (Braverman.seedCoeffs (Braverman.ac0Independence d Δ p.1.1.1)
            (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2)) p.2))
      encIB encBits :=
    Braverman.computableInPolyTime_polyHashBits' (htab.comp (fst _ _)) (hm.comp (fst _ _))
      (hw'.comp (fst _ _))
      (Braverman.computableInPolyTime_seedCoeffs' (hk.comp (fst _ _)) (hw'.comp (fst _ _))
        (snd _ _))
  have heval := computableInPolyTime_evalAC0Circuit ((fst _ _).comp (fst encIn encBits)) hbits
  have henum := bitsEnumList_of_polyBounded hkw'
    ((unary_add' (snd _ _) (const 1)).polyBounded.mono
      fun p => (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (h2powLog p.2))
  have hacc := (length encBits).comp (filterWithInput
    (test := fun (p : In) (seed : List Bool) =>
      p.1.2.eval Unbounded.interpretation
        (BitString.ofList p.1.1
          (Braverman.polyHashBits
            (fieldTable (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)))
            p.1.1 (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2))
            (Braverman.seedCoeffs (Braverman.ac0Independence d Δ p.1.1)
              (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)) seed))) 0)
    henum (heval.of_enc_eq fun _ => rfl))
  exact (rat_div' (rat_natCast.comp (unary_to_binary.comp hacc))
    (rat_natCast.comp (binary_two_pow.comp hkw'))).of_enc_eq fun p =>
    congrArg encRat (by dsimp only [ac0CappPad, Function.comp_apply])

/-- Asymptotic quasipolynomial-vs-subexponential runtime domination for Braverman's `AC⁰` `CAPP`. -/
private theorem eventually_ac0_braverman_time {d Δ r C_pad D_pad : ℕ} (hr0 : r ≠ 0)
    {E : ℕ → ℕ} (hE_pb : PolynomiallyBounded E) :
    ∀ᶠ m : ℕ in atTop,
      C_pad * 2 ^ (D_pad * Braverman.seedLen d Δ m) *
        (E m + 1) ^ D_pad ≤ 2 ^ Nat.nthRoot r m := by
  let E_brav : ℕ := (2 * Δ + 3) * (Δ + 7) + 1
  have hkw_qp : QuasipolynomiallyBounded
      (fun m => 2 ^ (D_pad * Braverman.seedLen d Δ m)) := by
    refine ⟨D_pad * (2 * (64 * (d + 4)) ^ E_brav), E_brav + 1, fun m =>
      Nat.pow_le_pow_right Nat.two_pos ?_⟩
    have hlog : Nat.log 2 (m + 1) + 1 ≤ Nat.log 2 (m + 2) + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    calc D_pad * Braverman.seedLen d Δ m
        ≤ D_pad * (2 * (64 * (d + 4)) ^ E_brav * (Nat.log 2 (m + 1) + 1) ^ (E_brav + 1)) :=
          Nat.mul_le_mul_left D_pad (Braverman.seedLen_le d Δ m)
      _ ≤ D_pad * (2 * (64 * (d + 4)) ^ E_brav * (Nat.log 2 (m + 2) + 1) ^ (E_brav + 1)) :=
          Nat.mul_le_mul_left D_pad (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _))
      _ = D_pad * (2 * (64 * (d + 4)) ^ E_brav) * (Nat.log 2 (m + 2) + 1) ^ (E_brav + 1) := by
          ring
  exact (((QuasipolynomiallyBounded.const C_pad).mul hkw_qp).mul
    (.of_polynomiallyBounded (by fun_prop))).eventually_le_two_pow_nthRoot (Nat.pos_of_ne_zero hr0)

/-- Braverman `k`-wise independent polynomial-hash soundness bound for `ac0CappPad`. -/
private theorem ac0CappPad_err_le_one_twelfth {d Δ m : ℕ} (c : Circuit Unbounded.signature m 1)
    (hc : c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ) :
    |ac0CappPad d Δ (⟨m, c⟩, 2 ^ Braverman.seedLen d Δ m) -
      (c.satCount Unbounded.interpretation : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12 := by
  set k := Braverman.ac0Independence d Δ m
  set w := Braverman.ac0FieldWidth m
  have hk1 : 1 ≤ k := (by decide : 1 ≤ 4).trans (Braverman.four_le_ac0Independence d Δ m)
  have hpad_eq : ac0CappPad d Δ (⟨m, c⟩, 2 ^ Braverman.seedLen d Δ m) =
      (#{z : BitString (Braverman.seedLen d Δ m) |
          c.eval Unbounded.interpretation
            (BitString.ofList m (Braverman.polyHashPRG d Δ m (List.ofFn z))) 0 = true} : ℚ) /
        ((2 ^ Braverman.seedLen d Δ m : ℕ) : ℚ) := by
    dsimp only [ac0CappPad, Braverman.seedLen, Braverman.polyHashPRG]
    rw [Nat.log_pow Nat.one_lt_two _, min_eq_left (Nat.le_mul_of_pos_left w hk1), min_self,
      ← List.countP_eq_length_filter, BitString.countP_enumList]
    rfl
  rw [hpad_eq]
  exact Rat.cast_le (K := ℝ).1 (by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      (Braverman.polyHashPRG_fools c hc.1 hc.2).trans
        ((Braverman.one_div_two_pow_ac0ParamQ_le d m).trans
          ((min_le_left _ _).trans (by norm_num))))

/-- **Unconditional zero-advice deterministic infinitely-often subexponential `AC⁰`-`CAPP`**
([Braverman2010]; [Vadhan2012], Section 3.5.5).

The exported Lean conclusion (`HasIOSubexpDetCAPPForAC0`) gives, for every `d, Δ` and root `r ≥ 1`,
a zero-advice deterministic `±1/12`-`CAPP` algorithm running in time `O(2 ^ Nat.nthRoot r m)` on
all sufficiently large input arities (`∀ᶠ m in atTop`) and succeeding with error `≤ 1 / 12` on
infinitely many input arities (`∃ᶠ m in atTop`) for all `AC⁰` circuits of size `≤ (m + 1) ^ d`,
depth `≤ Δ`, and fan-in `≤ (m + 1) ^ d`. Internally, the proof establishes the stronger
almost-everywhere (`∀ᶠ m in atTop`) quasipolynomial time bound
`2 ^ polylog(m) ≤ 2 ^ Nat.nthRoot r m` via `eventually_ac0_braverman_time` and `±1/12` accuracy for
all `m ≥ 1`, and weakens the accuracy quantifier to `HasIOSubexpDetCAPPForAC0`. -/
theorem hasIOSubexpDetCAPP_AC0_unconditional : HasIOSubexpDetCAPPForAC0 := by
  intro d Δ r hr
  have hr0 : r ≠ 0 := by omega
  let ν (p : Σ n, Circuit Unbounded.signature n 1) : ℕ :=
    Braverman.seedLen d Δ p.1
  have hν_pt : ComputableInPolyTime ν (Unbounded.encCircuit 1) encUnary :=
    (Braverman.computableInPolyTime_seedLen d Δ).comp
      ((Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature)
        Unbounded.encOp 1).fst')
  obtain ⟨C_pad, D_pad, hpadO⟩ :=
    (computableInPolyTime_ac0CappPad d Δ).exists_computableInO_pad hν_pt
  let E_ac0 (m : ℕ) : ℕ :=
    2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2)
  have htime_ev := eventually_ac0_braverman_time (d := d) (Δ := Δ) (C_pad := C_pad) (D_pad := D_pad)
    hr0 (E := E_ac0) (by dsimp only [E_ac0]; fun_prop)
  refine ⟨fun p => ac0CappPad d Δ (p, 2 ^ ν p), _, _, 1, hpadO, ?_,
    (eventually_ge_atTop 1).frequently.mono fun m _ c hc =>
      ac0CappPad_err_le_one_twelfth c ⟨hc.1, hc.2.1⟩⟩
  refine htime_ev.mono fun m htime_m c hc => ?_
  have hclen : (Unbounded.encCircuit 1 ⟨m, c⟩).length ≤ E_ac0 m :=
    (Unbounded.length_encCircuit_le_of_fanInAtMost c hc.2.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := hc.1; omega))
        (by have := hc.1; omega)) _)
  have hstep :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hclen 1) D_pad)).trans htime_m
  dsimp only [ν] at hstep ⊢; omega

end Cslib.Complexity
