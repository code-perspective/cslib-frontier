/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
import CslibFrontier.Computability.Circuit.Boolean.NCCollapse
import CslibFrontier.Computability.Circuit.Boolean.TC0.DeMorganCompiler
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.IKWNecessity
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Sufficiency
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# `NEXP` lower bounds and infinitely-often nondeterministic additive CAPP

Proves the exact two-way derandomization-versus-circuit-lower-bound equivalences characterizing
`NEXP` lower bounds across `P/poly`, `TC⁰`, `NCᵏ` (`k ≥ 1`), and `NC/poly = ⋃ k, NC k`
([ImpagliazzoKabanetsWigderson2002]; [Williams2016]). Successful nondeterministic branches need only
return accurate `±1/12` estimates and are not required to be single-valued.

## Main results

* `Cslib.Complexity.not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ P/poly ↔ HasIOSubexpNondetCAPPForPPoly`.
* `Cslib.Complexity.not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ TC⁰ ↔ HasIOSubexpNondetCAPPForTC0`.
* `Cslib.Complexity.not_NEXP_subset_NC_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ NCᵏ ↔ HasIOSubexpNondetCAPPForNC k` for all `k ≥ 1`.
* `Cslib.Complexity.not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP`:
  `NEXP ⊄ ⋃ k, NC k ↔ ∀ k ≥ 1, HasIOSubexpNondetCAPPForNC k`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private theorem HasIOSubexpDetCAPPAt.toNondet {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    (hdet : HasIOSubexpDetCAPPAt I encOp P_adm)
    (hpoly : ∃ E : ℕ → ℕ, PolynomiallyBounded E ∧ ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ E m) :
    HasIOSubexpNondetCAPPAt I encOp P_adm := by
  intro r hr
  obtain ⟨est, T, S, C₀, hO, htime, hfreq⟩ := hdet r hr
  obtain ⟨E, hE_pb, hE⟩ := hpoly
  have hV := (ComputableInDegree.optionSome (enc₁ := encRat) (enc := encOption encRat)).inO_one
    |>.comp_linear (hO.comp (encNondetCAPPInput_circuit_inO σ encOp))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((QuasipolynomiallyBounded.of_polynomiallyBounded
      (show PolynomiallyBounded fun m => 2 * m + 2 * E m + 5 by fun_prop))
      |>.eventually_le_two_pow_nthRoot (by omega : 0 < r))
  refine ⟨fun inp => some (est inp.circuit), _, _, fun _ => [], C₀ + 4, hV,
    fun _ => Nat.zero_le _,
    (hfreq.and_eventually (htime.and (eventually_ge_atTop M₀))).mono
      fun m ⟨hgood, htm, hm⟩ c hc => ?_⟩
  have hT := htm c hc
  have herr := hgood c hc
  refine ⟨⟨[], Nat.zero_le _, rfl⟩, fun π hπ => ⟨?_, fun μ hμ => Option.some.inj hμ ▸ herr⟩⟩
  have henc : (encNondetCAPPInput σ encOp ⟨m, [], ⟨m, c⟩, π⟩).length ≤
      2 * m + 2 * (Circuit.encCircuit encOp 1 ⟨m, c⟩).length + π.length + 5 := by
    enc_len [encNondetCAPPInput_apply, encNondetCAPPInputFields]
  have hclen := hE m c hc
  have h2n := hM₀ m hm
  have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
      C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
  dsimp only
  omega

private theorem HasIOSubexpDetCAPPForPPoly.toNondet (h : HasIOSubexpDetCAPPForPPoly) :
    HasIOSubexpNondetCAPPForPPoly := fun d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc⟩

private theorem HasIOSubexpDetCAPPForNC.toNondet {k : ℕ} (h : HasIOSubexpDetCAPPForNC k) :
    HasIOSubexpNondetCAPPForNC k := fun d c_d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d c_d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc.1⟩

private abbrev extCircuitEncBound (d m : ℕ) : ℕ :=
  2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2)

private theorem length_encExtCircuit_le_extCircuitEncBound {d m : ℕ}
    (c : Circuit Unbounded.extSignature m 1) (hsz : c.size ≤ (m + 1) ^ d)
    (hfan : c.FanInAtMost ((m + 1) ^ d)) :
    (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤ extCircuitEncBound d m :=
  (Unbounded.length_encExtCircuit_le_of_fanInAtMost c hfan).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) _)

private theorem HasIOSubexpDetCAPPForTC0.toNondet (h : HasIOSubexpDetCAPPForTC0) :
    HasIOSubexpNondetCAPPForTC0 := fun d Δ =>
  (h d Δ).toNondet ⟨extCircuitEncBound d, by fun_prop,
    fun _ c hc => length_encExtCircuit_le_extCircuitEncBound c hc.1 hc.2.2⟩

private theorem computableInO_mapNondetCAPP_majorityToDeMorgan :
    ∃ (C_c d_c : ℕ),
      ComputableInOWithOutput
        (fun inp : NondetCAPPInput Unbounded.extSignature =>
          (⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩ :
            NondetCAPPInput Boolean.signature))
        (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp)
        (encNondetCAPPInput Boolean.signature Boolean.encOp)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c) := by
  obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ :=
    computableInPolyTime_compileMajorityToDeMorgan.exists_computableInO
  obtain ⟨C, d, hCd⟩ := (hTc.add hSc).exists_le
  have hbd (c : Σ n, Circuit Unbounded.extSignature n 1) :
      Tc c + Sc c ≤ 1 * ((C + 1) * ((Unbounded.encExtCircuit 1 c).length + 1) ^ d + 1) := by
    rw [one_mul]
    exact (hCd c).trans ((Nat.mul_le_mul_right _ (Nat.le_succ C)).trans (Nat.le_succ _))
  have hmk := encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp
    (encNondetCAPPInput_arity_inO Unbounded.extSignature Unbounded.encExtOp)
    (encNondetCAPPInput_advice_inO Unbounded.extSignature Unbounded.encExtOp)
    ((hcO.mono 1 (fun c => (Nat.le_add_right _ _).trans (hbd c))
      (fun c => (Nat.le_add_left _ _).trans (hbd c))).comp
      (encNondetCAPPInput_circuit_inO Unbounded.extSignature Unbounded.encExtOp))
    (encNondetCAPPInput_witness_inO Unbounded.extSignature Unbounded.encExtOp)
  refine ⟨C + 1, d, hmk.mono 16 (fun _ => ?_) (fun _ => ?_)⟩ <;> omega

private theorem hasIOSubexpNondetCAPP_TC0_of_PPoly
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForTC0 := by
  intro d Δ r hr
  obtain ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h (3 * d + 3) r hr
  obtain ⟨Cc, dc, hmapO⟩ := computableInO_mapNondetCAPP_majorityToDeMorgan
  let mapInp (inp : NondetCAPPInput Unbounded.extSignature) : NondetCAPPInput Boolean.signature :=
    ⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩
  let P_poly (m : ℕ) : ℕ :=
    3 * m + 2 * extCircuitEncBound d m + 5 + Cc * (extCircuitEncBound d m + 1) ^ dc
  have hev_poly : ∀ᶠ m : ℕ in atTop, P_poly m ≤ 2 ^ Nat.nthRoot r m :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded
      (show PolynomiallyBounded P_poly by fun_prop)).eventually_le_two_pow_nthRoot (by omega)
  refine ⟨V ∘ mapInp, _, _, α, C₀ + 4, hVO.comp hmapO, hα,
    (hfreq.and_eventually (hev_poly.and (eventually_ge_atTop 4))).mono
      fun m ⟨hgood, hPm, hm4⟩ c ⟨hc_sz, _, hc_fan⟩ => ?_⟩
  obtain ⟨hsz', _, hsat'⟩ := compileMajorityToDeMorganCircuit_spec c hc_fan
  have hc'_sz : (compileMajorityToDeMorganCircuit c).size ≤ (m + 1) ^ (3 * d + 3) := by
    have h1 : ((m + 1) ^ d) ^ 2 + (m + 1) ^ d + 2 ≤ 4 * (m + 1) ^ (2 * d) := by
      have hsq : ((m + 1) ^ d) ^ 2 = (m + 1) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      have hle : (m + 1) ^ d ≤ (m + 1) ^ (2 * d) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
      have h1p : 1 ≤ (m + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega
    have h4le : 4 ≤ (m + 1) ^ 3 :=
      (by decide : 4 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)
    calc (compileMajorityToDeMorganCircuit c).size
        ≤ (m + 1) ^ d * (4 * (m + 1) ^ (2 * d)) := hsz'.trans (Nat.mul_le_mul hc_sz h1)
      _ = 4 * (m + 1) ^ (3 * d) := by
          rw [show 3 * d = d + 2 * d by omega, pow_add]
          ring
      _ ≤ (m + 1) ^ 3 * (m + 1) ^ (3 * d) := Nat.mul_le_mul_right _ h4le
      _ = (m + 1) ^ (3 * d + 3) := by rw [← pow_add, add_comm 3]
  have hclen := length_encExtCircuit_le_extCircuitEncBound c hc_sz hc_fan
  have hmap_eq (π : List Bool) :
      mapInp ⟨m, α m, ⟨m, c⟩, π⟩ = ⟨m, α m, ⟨m, compileMajorityToDeMorganCircuit c⟩, π⟩ := by
    dsimp only [mapInp]
    rw [compileMajorityToDeMorgan_eq c]
  obtain ⟨⟨π₀, hπ₀_len, hπ₀_some⟩, hall⟩ := hgood (compileMajorityToDeMorganCircuit c) hc'_sz
  refine ⟨⟨π₀, hπ₀_len, by simpa only [Function.comp_apply, hmap_eq π₀] using hπ₀_some⟩,
    fun π hπ => ?_⟩
  obtain ⟨hT, herr⟩ := hall π hπ
  refine ⟨?_, fun μ hμ => hsat' ▸ herr μ (by rwa [Function.comp_apply, hmap_eq π] at hμ)⟩
  have hαm : (α m).length ≤ m := (hα m).trans (Nat.nthRoot_le_self (by omega) m)
  have hinp_len :
      (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp ⟨m, α m, ⟨m, c⟩, π⟩).length ≤
        4 * m + 2 * (Unbounded.encExtCircuit 1 ⟨m, c⟩).length + π.length + 5 := by
    enc_len [encNondetCAPPInput_apply, encNondetCAPPInputFields, Unbounded.encExtCircuit]
  have hCpow : Cc * ((Unbounded.encExtCircuit 1 ⟨m, c⟩).length + 1) ^ dc ≤
      Cc * (extCircuitEncBound d m + 1) ^ dc :=
    Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (by omega) dc)
  have hT' : T (mapInp ⟨m, α m, ⟨m, c⟩, π⟩) ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ := hmap_eq π ▸ hT
  have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
      C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
  dsimp only [Function.comp_apply, P_poly, mapInp] at hPm hT' ⊢
  omega

private theorem hasIOSubexpNondetCAPP_NC_of_PPoly (k : ℕ)
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForNC k := fun d _ r hr =>
  let ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h d r hr
  ⟨V, T, S, α, C₀, hVO, hα, hfreq.mono fun _ hm c hc => hm c hc.1⟩

/-- **Exact two-way `NEXP ⊄ P/poly` equivalence** ([ImpagliazzoKabanetsWigderson2002];
[Williams2016]): `NEXP` fails to have polynomial-size Boolean circuits if and only if `P/poly`
admits infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with
`≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ↔
      HasIOSubexpNondetCAPPForPPoly := by
  refine ⟨fun ⟨L, hL, hnotL⟩ => ?_, exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP⟩
  have hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits) := fun hsub =>
    hnotL (mem_PPolyOn_encBits_iff.mp (hsub hL))
  by_cases hEXP : EXP encBits ⊆ PPolyOn encBits
  · exact hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
  · exact (hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly fun h =>
      hEXP fun L hL => mem_PPolyOn_encBits_iff.mpr (h L hL)).toNondet

private theorem not_NEXP_subset_of_det_or_PPoly {C : Set (Language Bool)} {P : Prop}
    (hdet : (¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ C) → P)
    (hPP : HasIOSubexpNondetCAPPForPPoly → P)
    (hsep : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ C) : P := by
  obtain ⟨L, hL, hnotL⟩ := hsep
  by_cases hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly
  · exact hdet fun h => hnotL (h L ((NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly encBits).subset hL))
  · push Not at hPPoly
    exact hPP (not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP.1 hPPoly)

/-- **Exact two-way `NEXP ⊄ TC⁰` equivalence** ([Williams2016]): `NEXP` fails to lie in `TC⁰` if
and only if Muroga-normalized `TC⁰` circuits admit infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0) ↔
      HasIOSubexpNondetCAPPForTC0 :=
  ⟨not_NEXP_subset_of_det_or_PPoly
    (fun h => (hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0 h).toNondet)
    hasIOSubexpNondetCAPP_TC0_of_PPoly, exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP⟩

/-- **Exact two-way `NEXP ⊄ NCᵏ` equivalence** (`k ≥ 1`, [Williams2016]): `NEXP` fails to lie in
`NCᵏ` if and only if `NCᵏ` circuits admit infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_NC_iff_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k) ↔
      HasIOSubexpNondetCAPPForNC k :=
  ⟨not_NEXP_subset_of_det_or_PPoly
    (fun h => (hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC hk h).toNondet)
    (hasIOSubexpNondetCAPP_NC_of_PPoly k), exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP hk⟩

/-- **Exact two-way `NEXP ⊄ NC/poly` (`⋃ k, NC k`) equivalence** ([Williams2016]): `NEXP` fails to
lie in `⋃ k, NC k` if and only if every level `NCᵏ` (`k ≥ 1`) admits infinitely-often
subexponential nondeterministic `CAPP`. -/
theorem not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k) ↔
      ∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k := by
  refine ⟨fun ⟨L, hL, hnotL⟩ k hk => (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP hk).1
      ⟨L, hL, fun hNC => hnotL (Set.mem_iUnion.2 ⟨k, hNC⟩)⟩, fun hCAPP => ?_⟩
  by_contra hAll
  push Not at hAll
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 (hAll circuitEvalLanguage
    (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))))
  have hEq : NCPoly = NC (max k₀ 1) :=
    (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC (NC_mono (le_max_left k₀ 1) hk₀)).2
  obtain ⟨L, hL, hnotL⟩ := (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP (le_max_right k₀ 1)).2
    (hCAPP (max k₀ 1) (le_max_right k₀ 1))
  exact hnotL (hEq ▸ mem_NCPoly_iff.mpr (Set.mem_iUnion.1 (hAll L hL)))

end Cslib.Complexity
