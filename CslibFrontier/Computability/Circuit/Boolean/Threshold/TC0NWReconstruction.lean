/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.WorstCase
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth.Closure
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.BitString.MajorityVote
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField.Bits
import CslibFrontier.Probability.SmallBias.DeterministicPRG
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constant-depth threshold-circuit Nisan–Wigderson reconstruction

This module gives an original library formalization of a constant-depth (`+18`) `TC⁰`
Nisan–Wigderson reconstruction pipeline for the multilinear low-degree extension + Hadamard +
`k`-fold XOR hardness encoding, built after the techniques of
Babai–Fortnow–Nisan–Wigderson [BabaiFortnowNisanWigderson1993], Yao [Yao1982],
Nisan–Wigderson [NisanWigderson1994], Impagliazzo [Impagliazzo1995],
Shaltiel–Viola [ShaltielViola2010], and Chen–Tell [ChenTell2019] (see also [AroraBarak09],
Chapters 19–20). The specific 4-stage composition, exact additive depth constants (`+6`, `+5`,
`+3`, `+4`, `+18`), and explicit polynomial wire bounds are original to this library rather than
verbatim bounds from those references.

Instead of list-decoding Reed–Muller codes via Berlekamp–Welch linear algebra (which requires
logarithmic depth), we amplify the inner Hadamard-of-LDE encoding with a `k`-fold XOR
(`Cslib.Circuits.Boolean.xorPower`), so every reconstruction stage stays in constant depth:

1. **Stage 1 — Multilinear LDE Lagrange line self-correction
   (`thrComputable_of_approx_truthTableExtension`):** from a `1 / (16 * (ℓ₀ + 1))`-approximate
   evaluator `G` of `truthTableExtension` over `BinaryField w`, line interpolation
   (`Cslib.Code.lagrangeDecode`) with `2 * (ℓ₀ + 1)` fixed directions recovers `f` everywhere on
   the Boolean hypercube at `+6` depth.
2. **Stage 2 — Hadamard unique decoder
   (`exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode`):** from a
   `1 - 1 / (1024 * (ℓ₀ + 1))`-approximate evaluator of `hardnessEncode`, Markov's inequality,
   two-query Hadamard self-correction (`Cslib.BitString.card_filter_selfCorrect_ne_le`), and a
   flat `strictMajority (2 * k_H)` gate recover `G` at `+5` depth and `O(k_H * W + k_H)` wires.
3. **Stage 3 — Threshold-circuit Impagliazzo hard-core + Yao XOR lemma
   (`exists_thrComputable_of_approx_xorPower`):** instantiates the library's abstract
   `exists_hardCoreMeasure_of_strictMajority_closed` and
   `IsHardCoreMeasureFor.card_eq_xorPower_div_le` for `ThrComputable`, turning a distinguisher for
   `xorPower f k` into a `(1 - δ)`-approximator of `f` at `+3` depth.
4. **Stage 4 — Threshold-circuit Nisan–Wigderson reconstruction
   (`exists_thrComputable_of_nw_distinguisher`):** compiling each `a`-junta from
   `NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq` as a depth-`≤ 3` DNF
   with shared input negations adds `+4` depth and `≤ M * ((a + 1) * 2 ^ a + a) + 1` wires.
5. **Combined `TC⁰` reconstruction (`exists_thrCircuit_of_nw_distinguisher_multilinearXor`):**
   chaining Stages 4 → 3 → 2 → 1 turns any depth-`d₀`, wire-`W` threshold distinguisher with
   advantage `≥ 1 / 6` against `NisanWigderson.generator D (multilinearXorFun f M)` into an exact
   threshold circuit for `f` of depth `≤ d₀ + 18` and explicit polynomial wire count.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.ThrComputable`: computability by a `Threshold.signature`
  circuit with explicit depth and `totalFanIn` bounds.
* `Cslib.Circuits.Boolean.Threshold.asUnitBlocks`,
  `Cslib.Circuits.Boolean.Threshold.MultilinearXorParams`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorParams`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorInputLen`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorFun`: parameters and Boolean function of the
  multilinear-LDE + Hadamard + XOR encoding.
* `Cslib.Circuits.Boolean.Threshold.multilinearHardnessBlock`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorProgram`: explicit bit-list evaluator for
  `multilinearXorFun`.

## Main results

In `Cslib.Circuits.Boolean.Threshold`:

* `Threshold.thrComputable_of_approx_truthTableExtension`
* `Threshold.exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode`
* `Threshold.exists_thrComputable_of_approx_xorPower`
* `Threshold.exists_thrComputable_of_nw_distinguisher`
* `Threshold.exists_thrCircuit_of_nw_distinguisher_multilinearXor`
* `Threshold.multilinearXorProgram_eq`

## References

* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [R. Shaltiel, E. Viola, *Hardness Amplification Proofs Require Majority*][ShaltielViola2010]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapters 19–20
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Code
open Cslib.Crypto.PRG

/-! ### Threshold-circuit computability and elementary combinators -/

/-- A Boolean function on `n` bits is computable by a `Threshold.signature` circuit of depth at
most `d` and wire count (`totalFanIn`) at most `W`. -/
@[expose] def ThrComputable (n d W : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ C : Circuit Threshold.signature n 1,
    C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ C.totalFanIn ≤ W

private theorem ThrComputable.mono {n d d' W W' : ℕ} {f : BooleanFunction n}
    (hf : ThrComputable n d W f) (hd : d ≤ d') (hW : W ≤ W') :
    ThrComputable n d' W' f :=
  let ⟨C, hC, hCd, hCW⟩ := hf
  ⟨C, hC, hCd.trans hd, hCW.trans hW⟩

/-- Constant Boolean functions are computable in depth `1` and `0` wires. -/
private theorem thrComputable_const {n : ℕ} (b : Bool) :
    ThrComputable n 1 0 (fun _ => b) :=
  ⟨Unbounded.constCircuit Threshold.ofUnbounded b,
    Circuit.computes_single_iff.2 fun _ => by rw [Unbounded.eval_constCircuit],
    Unbounded.depth_constCircuit_le (φ := Threshold.ofUnbounded) b,
    by cases b <;> simp [Unbounded.constCircuit, Unbounded.signature]⟩

/-- Optional negation of a `Threshold.signature` circuit costs `+1` depth and `+1` wire. -/
private theorem thrComputable_xor_const {n d W : ℕ} {f : BooleanFunction n}
    (hf : ThrComputable n d W f) (b : Bool) :
    ThrComputable n (d + 1) (W + 1) (fun x => f x ^^ b) := by
  obtain ⟨C, hC, hCd, hCW⟩ := hf
  refine ⟨(Threshold.negIf b).comp C, Circuit.computes_single_iff.2 fun x => ?_,
    by circuit_bound, ?_⟩
  · rw [Circuit.eval_comp, Threshold.eval_negIf, Circuit.computes_single_iff.1 hC, Bool.xor_comm]
  · simp only [Circuit.totalFanIn_comp, Threshold.totalFanIn_negIf]
    exact Nat.add_le_add hCW (Bool.toNat_le b)

/-- Composing a threshold-computable outer function with `m` parallel threshold-computable inputs
costs additive depth and `m * W + W'` wires. -/
private theorem thrComputable_comp_pi {n m d d' W W' : ℕ} {g : BooleanFunction m}
    {fs : Fin m → BooleanFunction n}
    (hg : ThrComputable m d' W' g) (hfs : ∀ i, ThrComputable n d W (fs i)) :
    ThrComputable n (d + d') (m * W + W') (fun x => g (fun i => fs i x)) := by
  classical
  obtain ⟨G, hG, hGd, hGW⟩ := hg
  choose Cs hCs using hfs
  refine ⟨G.comp (Circuit.pi Cs), Circuit.computes_single_iff.2 fun x => ?_, ?_, ?_⟩
  · simp only [Circuit.eval_comp, Circuit.computes_single_iff.1 hG, Circuit.eval_pi]
    exact congrArg g (funext fun i => Circuit.computes_single_iff.1 (hCs i).1 x)
  · have (i : Fin m) : (Cs i).depth ≤ d := (hCs i).2.1
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi]
    have hsum := sum_le_card_nsmul (univ : Finset (Fin m)) _ W fun i _ => (hCs i).2.2
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega

/-- Taking `strictMajority m` of `m` threshold-computable functions costs `+1` depth and
`m * W + m` wires. -/
private theorem thrComputable_strictMajority {n m d W : ℕ} {fs : Fin m → BooleanFunction n}
    (hfs : ∀ i, ThrComputable n d W (fs i)) :
    ThrComputable n (d + 1) (m * W + m) (fun x => strictMajority m (fun i => fs i x)) :=
  thrComputable_comp_pi
    ⟨Circuit.oneGate (σ := Threshold.signature) (.threshold m (m / 2 + 1)) id,
      Circuit.computes_single_iff.2 fun _ => rfl,
      (Circuit.depth_oneGate _ _).le,
      (Circuit.totalFanIn_oneGate (σ := Threshold.signature) (.threshold m (m / 2 + 1)) id).le⟩
    hfs

/-- Source substitution for `ThrComputable` via `Unbounded.exists_comp_sources`: `+1` depth and
`+0` wires. -/
private theorem thrComputable_substitute {n N d W : ℕ} {f : BooleanFunction N}
    (hf : ThrComputable N d W f) (ρ : Fin N → Fin n ⊕ Bool) :
    ThrComputable n (d + 1) W (fun x => f (substitute ρ x)) := by
  obtain ⟨C, hC, hCd, hCW⟩ := hf
  obtain ⟨D, hDeval, hDd, _, hDw⟩ :=
    Unbounded.exists_comp_sources (I := Threshold.interpretation) Threshold.ofUnbounded C ρ
  exact ⟨D, Circuit.computes_single_iff.2 fun x => by
    rw [congrFun (hDeval x) 0, Circuit.computes_single_iff.1 hC], by omega, by omega⟩

/-! ### Piece 1: Pure-`ℕ` flat-`MAJ` error amplification -/

/-- Pure-`ℕ` flat-`MAJ` error amplification: if `g : V → Bool` disagrees with `b` on at most a
`1 / 16` fraction of `V`, then `strictMajority (2 * k)` over `2 * k` samples disagrees with `b` on
at most a `4 ^ (-k)` fraction of `V ^ (2 * k)`. -/
private theorem four_pow_mul_card_strictMajority_ne_le {V : Type*} [Fintype V]
    (g : V → Bool) (b : Bool) (hg : 16 * #{v | g v ≠ b} ≤ Fintype.card V) (k : ℕ) :
    4 ^ k * #{vs : Fin (2 * k) → V | strictMajority (2 * k) (fun s => g (vs s)) ≠ b} ≤
      (Fintype.card V) ^ (2 * k) := by
  have h := (BitString.pow_mul_card_strictMajority_ne_le g b hg (2 * k)).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  rw [show 2 * k - (2 * k) / 2 = k by omega,
    show (16 : ℕ) ^ k = 4 ^ k * 4 ^ k from mul_pow 4 4 k,
    show (2 : ℕ) ^ (2 * k) = 4 ^ k from pow_mul 2 2 k, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-! ### Piece 2: Stage 1 — Multilinear LDE Lagrange line self-correction in `Threshold.signature` -/

/-- Combinatorial flat-`strictMajority` Reed–Muller line self-correction: if `G` disagrees with
`truthTableExtension (BinaryField.embed hw _) f` on at most a `1 / (16 * (ℓ₀ + 1))` fraction of
`F ^ ℓ₀`, then there exist `2 * (ℓ₀ + 1)` fixed line directions whose `strictMajority` of Lagrange
line decodings recovers `f` on every Boolean input. -/
private theorem exists_directions_strictMajority_lagrangeDecode {ℓ₀ w : ℕ}
    (hw : w ≠ 0) (hq : ℓ₀ + 2 ≤ 2 ^ w) (f : BooleanFunction (ℓ₀ * 1))
    (G : (Fin ℓ₀ → BinaryField w) → BinaryField w)
    (hG_err : 16 * (ℓ₀ + 1) *
      #{x : Fin ℓ₀ → BinaryField w |
        G x ≠ truthTableExtension (BinaryField.embed hw (Nat.pos_of_ne_zero hw)) f x} ≤
        (2 ^ w) ^ ℓ₀) :
    let ν := Code.nonzeroNodes ((BinaryField.card hw).symm ▸ hq)
    ∃ vs : Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → BinaryField w),
      ∀ x : BitString (ℓ₀ * 1),
        strictMajority (2 * (ℓ₀ + 1))
          (fun s => BinaryField.equivBits hw
            (lagrangeDecode ν G
              (fun t => BinaryField.embed hw (Nat.pos_of_ne_zero hw) (BitString.block x t)) (vs s))
            ⟨0, Nat.pos_of_ne_zero hw⟩) = f x := by
  intro ν
  let h := BinaryField.embed hw (Nat.pos_of_ne_zero hw)
  let eval (x : BitString (ℓ₀ * 1)) (v : Fin ℓ₀ → BinaryField w) : Bool :=
    BinaryField.equivBits hw (lagrangeDecode ν G (fun t => h (BitString.block x t)) v)
      ⟨0, Nat.pos_of_ne_zero hw⟩
  obtain ⟨vs, _, hvs⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.biUnion fun x : BitString (ℓ₀ * 1) =>
      univ.filter fun vs : Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → BinaryField w) =>
        strictMajority (2 * (ℓ₀ + 1)) (fun s => eval x (vs s)) ≠ f x)
    (t := univ) <| Nat.lt_of_mul_lt_mul_left (a := 4 ^ (ℓ₀ + 1)) <| by
      calc _ ≤ 2 ^ ℓ₀ * ((2 ^ w) ^ ℓ₀) ^ (2 * (ℓ₀ + 1)) :=
            ((Nat.mul_le_mul_left _ card_biUnion_le).trans_eq (mul_sum ..)).trans <|
              (sum_le_sum fun x _ => four_pow_mul_card_strictMajority_ne_le (eval x) (f x) (by
                have hsub : #{v | eval x v ≠ f x} ≤
                    #{v | lagrangeDecode ν G (fun t => h (BitString.block x t)) v ≠
                      truthTableExtension h f (fun t => h (BitString.block x t))} :=
                  card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, fun heq =>
                    (mem_filter.1 hv).2 <| by
                      simp only [eval, heq, truthTableExtension_block,
                        BinaryField.equivBits_ite_one_zero hw]⟩
                have hline := card_lagrangeDecode_ne_le ν
                  (Code.nonzeroNodes_ne_zero ((BinaryField.card hw).symm ▸ hq))
                  (by simpa only [Nat.mul_one, show 2 ^ 1 - 1 = 1 by decide] using
                    truthTableExtension_mem_reedMuller h f) G (fun t => h (BitString.block x t))
                simp only [Fintype.card_fun, BinaryField.card hw, Fintype.card_fin]
                exact (Nat.mul_le_mul_left 16 (hsub.trans hline)).trans (by rwa [← mul_assoc]))
                (ℓ₀ + 1)).trans_eq (by simp [BinaryField.card hw])
        _ < _ := by
            simp only [card_univ, Fintype.card_fun, Fintype.card_fin, BinaryField.card hw]
            exact Nat.mul_lt_mul_of_pos_right
              ((Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self ℓ₀)).trans_le
                (Nat.pow_le_pow_left (by decide) (ℓ₀ + 1))) (by positivity)
  exact ⟨vs, fun x => by_contra fun hne => hvs <|
    mem_biUnion.2 ⟨x, mem_univ x, mem_filter.2 ⟨mem_univ vs, hne⟩⟩⟩

/-- Stage 1 (original library constant-depth bound, after [BabaiFortnowNisanWigderson1993]):
multilinear LDE Lagrange line self-correction in `Threshold.signature`. If
`G : (Fin ℓ₀ → BinaryField w) → BinaryField w` has each of its `w` output bits computable by a
depth-`≤ d`, wire-`≤ W` threshold circuit and disagrees with `truthTableExtension h f` on at most a
`1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`, then `f` is computed exactly on all of
`BitString (ℓ₀ * 1)` by a threshold circuit of depth `≤ d + 6` and explicit wire count
`2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀`. -/
theorem thrComputable_of_approx_truthTableExtension {ℓ₀ w d W : ℕ}
    (hw : w ≠ 0) (hq : ℓ₀ + 2 ≤ 2 ^ w)
    (f : BooleanFunction (ℓ₀ * 1))
    (G : (Fin ℓ₀ → BinaryField w) → BinaryField w)
    (hG_thr : ∀ j : Fin w, ThrComputable (ℓ₀ * w) d W
      (fun y => BinaryField.equivBits hw
        (G ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)) j))
    (hG_err : 16 * (ℓ₀ + 1) *
      #{x : Fin ℓ₀ → BinaryField w |
        G x ≠ truthTableExtension (BinaryField.embed hw (Nat.pos_of_ne_zero hw)) f x} ≤
        (2 ^ w) ^ ℓ₀) :
    ThrComputable (ℓ₀ * 1) (d + 6)
      (2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀) f := by
  classical
  let enc := (BinaryField.equivBits hw).toEquiv
  let ν := Code.nonzeroNodes ((BinaryField.card hw).symm ▸ hq)
  obtain ⟨vs, hvs⟩ := exists_directions_strictMajority_lagrangeDecode hw hq f G hG_err
  let S : Finset (Fin (ℓ₀ + 1) × Fin w) := univ.filter fun q =>
    BinaryField.equivBits hw (lagrangeWeight ν q.1 * BinaryField.basis hw q.2)
      ⟨0, Nat.pos_of_ne_zero hw⟩ = true
  have hmS_le : #S ≤ (ℓ₀ + 1) * w := (card_le_card (subset_univ S)).trans_eq (by simp)
  let eS : Fin #S ≃ S := S.equivFin.symm
  let lineSub (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) :
      Fin (ℓ₀ * w) → Fin (ℓ₀ * 1 + ℓ₀ * 1) ⊕ Bool := fun idx =>
    let q := finProdFinEquiv.symm idx
    let c := BinaryField.equivBits hw (ν i * vs s q.1) q.2
    if (q.2 : ℕ) = 0 then .inl (if c then Fin.natAdd (ℓ₀ * 1) (finProdFinEquiv (q.1, (0 : Fin 1)))
      else Fin.castAdd (ℓ₀ * 1) (finProdFinEquiv (q.1, (0 : Fin 1)))) else .inr c
  have hlineSub_eval (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) (x : BitString (ℓ₀ * 1)) :
      substitute (lineSub s i)
        ((Threshold.dualInputCircuit (ℓ₀ * 1)).eval Threshold.interpretation x) =
      BitString.pointBits enc ((fun t => BinaryField.embed hw (Nat.pos_of_ne_zero hw)
        (BitString.block x t)) + ν i • vs s) := by
    funext idx
    set q := finProdFinEquiv.symm idx with hq_def
    simp only [substitute, lineSub, BitString.pointBits, BitString.blocksEquiv_symm_apply,
      Function.comp_apply, ← hq_def, enc, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, Bool.add_eq_xor, BinaryField.embed_apply,
      AddEquiv.apply_symm_apply]
    by_cases hb0 : (q.2 : ℕ) = 0
    · rw [ite_eq_left hb0, dite_eq_left (by omega : (q.2 : ℕ) < 1), Sum.elim_inl,
        BitString.block_apply, Subsingleton.elim (⟨(q.2 : ℕ), by omega⟩ : Fin 1) 0]
      cases BinaryField.equivBits hw (ν i * vs s q.1) q.2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Threshold.eval_dualInputCircuit_castAdd,
          Threshold.eval_dualInputCircuit_natAdd, Bool.xor_false, Bool.xor_true]
    · simp [hb0, show ¬(q.2 : ℕ) < 1 by omega]
  obtain ⟨topC, htop_c, htop_d, htop_w⟩ := thrComputable_strictMajority (d := d + 4) fun s =>
    (thrComputable_comp_pi
      ⟨Threshold.parityCircuit #S, Threshold.computes_parityCircuit,
        Threshold.depth_parityCircuit_le, Threshold.totalFanIn_parityCircuit_le #S⟩
      fun t => thrComputable_substitute (hG_thr (eS t).val.2) (lineSub s (eS t).val.1)).mono
      (by omega)
      (by nlinarith [Nat.mul_le_mul_right W hmS_le, Nat.pow_le_pow_left hmS_le 2] :
        #S * W + (#S ^ 2 + 2 * #S) ≤ (ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w) ^ 2 + 2 * ((ℓ₀ + 1) * w))
  refine ⟨topC.comp (Threshold.dualInputCircuit (ℓ₀ * 1)),
    Circuit.computes_single_iff.2 fun x => ?_, by circuit_bound, ?_⟩
  · rw [Circuit.eval_comp, Circuit.computes_single_iff.1 htop_c, ← hvs x]
    refine congrArg (strictMajority _) (funext fun s => ?_)
    rw [lagrangeDecode, BinaryField.equivBits_sum_mul_eq_parityOn hw, parity, parityOn_eq_sum,
      parityOn_eq_sum, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv eS _ _ fun t => by
      rw [hlineSub_eval s (eS t).val.1 x, BitString.pointEquiv_symm_pointBits]
  · simp only [Circuit.totalFanIn_comp, Threshold.totalFanIn_dualInputCircuit, Nat.mul_one]
    nlinarith

/-! ### Piece 3: Stage 2 — Hadamard unique decoder in `Threshold.signature` -/

/-- Combinatorial Hadamard unique decoding with flat-`strictMajority` amplification: from a Boolean
function `H_circ` agreeing with `hardnessEncode enc h f` on at least a `1 - 1 / (1024 * (ℓ₀ + 1))`
fraction of inputs, there exist `2 * k_H` fixed Hadamard query masks `ys` whose `strictMajority` of
two-query self-corrections recovers `truthTableExtension h f` on all but at most a
`1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`. -/
private theorem exists_hadamard_selfCorrect_tuple {ℓ₀ w b : ℕ} (hw : w ≠ 0) (hbw : b ≤ w)
    (f : BooleanFunction (ℓ₀ * b)) (H_circ : BooleanFunction (ℓ₀ * w + w))
    (hH_agree : 1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1)) ≤
      (#{y | H_circ y = hardnessEncode (BinaryField.equivBits hw).toEquiv
        (BinaryField.embed hw hbw) f y} : ℝ) / 2 ^ (ℓ₀ * w + w)) :
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    let enc := (BinaryField.equivBits hw).toEquiv
    ∃ ys : Fin (2 * kH) → BitString w,
      16 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → BinaryField w |
        enc.symm (fun j : Fin w => strictMajority (2 * kH) fun t =>
          BitString.selfCorrect (fun r => H_circ (Fin.append (BitString.pointBits enc x) r))
            (Pi.single j true) (ys t)) ≠
          truthTableExtension (BinaryField.embed hw hbw) f x} ≤ (2 ^ w) ^ ℓ₀ := by
  classical
  intro kH enc
  let F := BinaryField w
  let p : (Fin ℓ₀ → F) → F := truthTableExtension (BinaryField.embed hw hbw) f
  let Hx (x : Fin ℓ₀ → F) (r : BitString w) := H_circ (Fin.append (BitString.pointBits enc x) r)
  let err (x : Fin ℓ₀ → F) : ℕ := hammingDist (Hx x) (BitString.hadamardCode (enc (p x)))
  have hE_all_bound : 1024 * (ℓ₀ + 1) * ∑ x : Fin ℓ₀ → F, err x ≤ (2 ^ w) ^ ℓ₀ * 2 ^ w := by
    have hE_eq_sum : #{y | H_circ y ≠ hardnessEncode enc (BinaryField.embed hw hbw) f y} =
        ∑ x : Fin ℓ₀ → F, err x := by
      let e := (Equiv.prodCongr (BitString.pointEquiv enc) (Equiv.refl (BitString w))).trans
        (Fin.appendEquiv (ℓ₀ * w) w)
      simp only [card_filter, err, hammingDist]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun r _ => ?_
      simp only [show e (x, r) = Fin.append (BitString.pointBits enc x) r from rfl,
        hardnessEncode_append, BitString.pointEquiv_symm_pointBits, Hx,
        BitString.hadamardCode_apply, p]
      rfl
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString (ℓ₀ * w + w))))
      fun y => H_circ y = hardnessEncode enc (BinaryField.embed hw hbw) f y
    rw [card_univ, BitString.card, hE_eq_sum] at hsplit
    field_simp at hH_agree
    rw [← pow_mul, mul_comm w ℓ₀, ← pow_add]
    exact Nat.cast_le (α := ℝ).1 (by cast_nlinarith)
  let BadX : Finset (Fin ℓ₀ → F) := univ.filter fun x => 2 ^ w < 32 * err x
  have hBadX : 32 * (ℓ₀ + 1) * #BadX ≤ (2 ^ w) ^ ℓ₀ := Nat.le_of_mul_le_mul_right (by
    calc 32 * (ℓ₀ + 1) * #BadX * 2 ^ w
        = 32 * (ℓ₀ + 1) * (#BadX • 2 ^ w) := by rw [smul_eq_mul, mul_assoc]
      _ ≤ 32 * (ℓ₀ + 1) * ∑ x : Fin ℓ₀ → F, 32 * err x := Nat.mul_le_mul_left _ <|
          (card_nsmul_le_sum BadX _ _ fun x hx => (mem_filter.1 hx).2.le).trans
            (sum_le_sum_of_subset (subset_univ _))
      _ ≤ (2 ^ w) ^ ℓ₀ * 2 ^ w := by
          rw [← mul_sum]
          exact (by ring : 32 * (ℓ₀ + 1) * (32 * ∑ x, err x) =
            1024 * (ℓ₀ + 1) * ∑ x, err x).le.trans hE_all_bound) (Nat.two_pow_pos w)
  let Gys (ys : Fin (2 * kH) → BitString w) (x : Fin ℓ₀ → F) : F :=
    enc.symm fun j : Fin w =>
      strictMajority (2 * kH) fun t => BitString.selfCorrect (Hx x) (Pi.single j true) (ys t)
  have hgood_x (x : Fin ℓ₀ → F) (hx : x ∉ BadX) :
      4 ^ kH * #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x} ≤ w * (2 ^ w) ^ (2 * kH) := by
    have herr_x : 32 * err x ≤ 2 ^ w := not_lt.1 fun h => hx (mem_filter.2 ⟨mem_univ x, h⟩)
    have hsub : #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x} ≤
        ∑ j : Fin w, #{ys : Fin (2 * kH) → BitString w | strictMajority (2 * kH) (fun t =>
          BitString.selfCorrect (Hx x) (Pi.single j true) (ys t)) ≠ enc (p x) j} :=
      (card_le_card fun ys hys => by
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, Gys, ne_eq] at hys ⊢
        by_contra! hall
        exact hys (enc.injective (by simp [funext hall]))).trans card_biUnion_le
    refine ((Nat.mul_le_mul_left _ hsub).trans_eq (mul_sum ..)).trans <|
      (sum_le_sum fun j _ => four_pow_mul_card_strictMajority_ne_le _ (enc (p x) j) (by
        have h1 := BitString.card_filter_selfCorrect_ne_le (Hx x) {i | enc (p x) i = true}
          (Pi.single j true)
        rw [← BitString.hadamardCode_eq_parityOn, BitString.hadamardCode_single] at h1
        linarith [BitString.card (n := w)]) kH).trans_eq (by simp)
  have havg : ∑ ys : Fin (2 * kH) → BitString w,
      32 * w * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤
      ∑ _ : Fin (2 * kH) → BitString w, w * (2 ^ w) ^ ℓ₀ := by
    rw [← mul_sum]
    calc _ ≤ 4 ^ kH * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x} :=
          Nat.mul_le_mul_right _ ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans
            (Nat.pow_le_pow_left (by decide) kH))
      _ = ∑ x ∈ univ \ BadX, 4 ^ kH * #{ys | Gys ys x ≠ p x} := by
          simp only [card_filter, mul_sum]
          exact sum_comm
      _ ≤ #(univ \ BadX) * (w * (2 ^ w) ^ (2 * kH)) :=
          (sum_le_sum fun x hx => hgood_x x (mem_sdiff.1 hx).2).trans_eq (by simp)
      _ ≤ _ := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            smul_eq_mul]
          have hcard : #(univ \ BadX) ≤ (2 ^ w) ^ ℓ₀ :=
            (card_le_card (subset_univ _)).trans_eq (by simp [F, BinaryField.card hw])
          exact (Nat.mul_le_mul_right _ hcard).trans_eq (by ring)
  obtain ⟨ys, _, hys_w⟩ := exists_le_of_sum_le univ_nonempty havg
  have hys_good : 32 * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤ (2 ^ w) ^ ℓ₀ :=
    Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.pos_of_ne_zero hw)
  have hsub : #{x | Gys ys x ≠ p x} ≤ #BadX + #{x ∈ univ \ BadX | Gys ys x ≠ p x} :=
    (card_le_card fun x hx => by by_cases hB : x ∈ BadX <;> simp_all).trans (card_union_le _ _)
  exact ⟨ys, by nlinarith⟩

/-- Stage 2 (original library constant-depth bound, after [BabaiFortnowNisanWigderson1993]):
Hadamard unique decoder in `Threshold.signature`. From a depth-`≤ d`, wire-`≤ W` threshold circuit
`H_circ` agreeing with `hardnessEncode enc h f` on at least a `1 - 1 / (1024 * (ℓ₀ + 1))` fraction
of its inputs, Markov's inequality, two-query Hadamard self-correction, and a single
`strictMajority (2 * k_H)` gate produce `G : (Fin ℓ₀ → BinaryField w) → BinaryField w` whose `w`
bits each lie in `ThrComputable (ℓ₀ * w) (d + 5) (4 * k_H * W + 18 * k_H)` and which errs on at
most a `1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`. -/
theorem exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode
    {ℓ₀ w b d W : ℕ} (hw : w ≠ 0) (hbw : b ≤ w)
    (f : BooleanFunction (ℓ₀ * b))
    (H_circ : BooleanFunction (ℓ₀ * w + w))
    (hH_thr : ThrComputable (ℓ₀ * w + w) d W H_circ)
    (hH_agree : 1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1)) ≤
      (#{y | H_circ y = hardnessEncode (BinaryField.equivBits hw).toEquiv
        (BinaryField.embed hw hbw) f y} : ℝ) / 2 ^ (ℓ₀ * w + w)) :
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    ∃ G : (Fin ℓ₀ → BinaryField w) → BinaryField w,
      (∀ j : Fin w, ThrComputable (ℓ₀ * w) (d + 5) (4 * kH * W + 18 * kH)
        (fun y => BinaryField.equivBits hw
          (G ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)) j)) ∧
      16 * (ℓ₀ + 1) *
        #{x : Fin ℓ₀ → BinaryField w | G x ≠ truthTableExtension (BinaryField.embed hw hbw) f x} ≤
          (2 ^ w) ^ ℓ₀ := by
  classical
  intro kH
  let enc := (BinaryField.equivBits hw).toEquiv
  obtain ⟨ys, hys_err⟩ := exists_hadamard_selfCorrect_tuple hw hbw f H_circ hH_agree
  let G (x : Fin ℓ₀ → BinaryField w) : BinaryField w := enc.symm fun j : Fin w =>
    strictMajority (2 * kH) fun t => BitString.selfCorrect
      (fun r => H_circ (Fin.append (BitString.pointBits enc x) r)) (Pi.single j true) (ys t)
  refine ⟨G, fun j => ?_, hys_err⟩
  convert (thrComputable_strictMajority fun t => thrComputable_comp_pi (m := 2)
    ⟨Threshold.parityCircuit 2, Threshold.computes_parityCircuit,
      Threshold.depth_parityCircuit_le, Threshold.totalFanIn_parityCircuit_le 2⟩
    (fs := ![fun y => H_circ (substitute (appendInputs (ys t)) y),
      fun y => H_circ (substitute (appendInputs (Pi.single j true + ys t)) y)])
    fun b => by fin_cases b <;> exact thrComputable_substitute hH_thr _).mono
    (d' := d + 5) (W' := 4 * kH * W + 18 * kH) (by omega)
    (le_of_eq <| by
      dsimp only [kH]
      ring) using 1
  funext y
  exact (congrFun (enc.apply_symm_apply _) j).trans <| by
    dsimp only [enc, kH]
    rw [BitString.pointBits_pointEquiv_symm]
    simp [BitString.selfCorrect, substitute_appendInputs, parity, parityOn_eq_sum,
      Fin.sum_univ_two, Bool.add_eq_xor]

/-! ### Piece 4: Stage 3 — Threshold-circuit Impagliazzo hard-core + Yao XOR lemma -/

/-- Stage 3 (original library threshold-circuit instantiation of Yao's XOR lemma and Impagliazzo's
hard-core lemma, after [Yao1982] and [Impagliazzo1995]): instantiates
`exists_hardCoreMeasure_of_strictMajority_closed` and
`IsHardCoreMeasureFor.card_eq_xorPower_div_le` for `ThrComputable`. If a `ThrComputable (k * n) d W`
function `g` agrees with `xorPower f k` on strictly more than a
`1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k` fraction of inputs (for any `δ > 0`, `ε > 0` with
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`), then there exists a `ThrComputable n (d + 3) (T * (W + 1) + T)`
function `h'` agreeing with `f` on strictly more than a `1 - δ` fraction of inputs. -/
theorem exists_thrComputable_of_approx_xorPower {n k d W T : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction (k * n)} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hg : ThrComputable (k * n) d W g)
    (hagree : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k <
      (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n)) :
    ∃ h' : BooleanFunction n, ThrComputable n (d + 3) (T * (W + 1) + T) h' ∧
      1 - δ < (#{x | h' x = f x} : ℝ) / 2 ^ n := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ⟨fun _ => false, (thrComputable_const false).mono (by omega) (Nat.zero_le _),
      by linarith [show (0 : ℝ) ≤ (#{x | false = f x} : ℝ) / 2 ^ n by positivity]⟩
  rcases le_or_gt ε (1 / 2) with hε' | hε'
  · by_contra! hall
    obtain ⟨M, hM⟩ := exists_hardCoreMeasure_of_strictMajority_closed (f := f)
      (Small := ThrComputable n (d + 2) (W + 1))
      (Large := ThrComputable n (d + 3) (T * (W + 1) + T))
      hδ hε hT
      (fun _ _ hjT _ hgs =>
        (thrComputable_strictMajority hgs).mono le_rfl
          (Nat.add_le_add (Nat.mul_le_mul_right _ hjT.le) hjT.le))
      hall
    have hbound := hM.card_eq_xorPower_div_le hε' k (g := g) fun i t b => by
      let ρ : Fin (k * n) → Fin n ⊕ Bool := fun p =>
        let q := finProdFinEquiv.symm p
        if q.1 = i then .inl q.2 else .inr (t q.1 q.2)
      convert thrComputable_xor_const (thrComputable_substitute hg ρ) b using 1
      funext y
      congr 2
      funext p
      simp only [BitString.blocksEquiv_symm_apply, substitute, ρ, finProdFinEquiv_symm_apply]
      split_ifs with hq <;> simp [hq]
    exact not_lt_of_ge hbound hagree
  · have hpow : (1 - δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hfrac : (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast ((card_le_card (subset_univ _)).trans_eq (by simp)))
        (by positivity)
    nlinarith

/-! ### Piece 5: Stage 4 — Threshold-circuit Nisan–Wigderson reconstruction -/

/-- Any `a`-junta (`DependsOn h S` with `#S ≤ a`) is computed by a depth-`≤ 3` DNF threshold
circuit using at most `(a + 1) * 2 ^ a + a` wires (sharing the `≤ a` variable negations). -/
private theorem thrComputable_junta {n a : ℕ} {h : BooleanFunction n} {S : Finset (Fin n)}
    (hS : #S ≤ a) (hdep : DependsOn h S) :
    ThrComputable n 3 ((a + 1) * 2 ^ a + a) h := by
  classical
  let e : Fin #S ≃ S := S.equivFin.symm
  let pos : Fin #S → Fin n := fun t => (e t).val
  let hRed : BitString #S → Bool := fun v =>
    h fun q => if hq : q ∈ S then v (e.symm ⟨q, hq⟩) else false
  have h_eq_red (x : BitString n) : h x = hRed (fun t => x (pos t)) :=
    hdep fun q hq => by simp [Finset.mem_coe.1 hq, pos]
  let Tset : Finset (BitString #S) := univ.filter fun v => hRed v = true
  let eT : Fin #Tset ≃ Tset := Tset.equivFin.symm
  let litLayer : Circuit Threshold.signature n (#S + #S) :=
    (Circuit.wiring Threshold.signature pos).append
      (Circuit.pi fun t : Fin #S => Circuit.oneGate (σ := Threshold.signature) .not fun _ => pos t)
  let minterm (idx : Fin #Tset) : Circuit Threshold.signature (#S + #S) 1 :=
    Circuit.oneGate (σ := Threshold.signature) (.threshold #S #S)
      fun t : Fin #S => if (eT idx).val t then Fin.castAdd #S t else Fin.natAdd #S t
  refine ⟨(Circuit.oneGate (σ := Threshold.signature) (.threshold #Tset 1) id).comp
      ((Circuit.pi minterm).comp litLayer), Circuit.computes_single_iff.2 fun x => ?_,
    by circuit_bound [litLayer, minterm], ?_⟩
  · have hmin_iff (idx : Fin #Tset) :
        (∀ t : Fin #S, litLayer.eval Threshold.interpretation x
          (if (eT idx).val t then Fin.castAdd #S t else Fin.natAdd #S t) = true) ↔
          (fun t => x (pos t)) = (eT idx).val :=
      (forall_congr' fun t => by
        cases (eT idx).val t <;> cases hxt : x (pos t) <;>
          simp only [litLayer, circuit_simps, Threshold.interpretation_not, hxt, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]).trans
        funext_iff.symm
    simp only [circuit_simps, minterm, Threshold.interpretation_threshold, id_eq,
      threshold_one_right, threshold_self, h_eq_red x]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [decide_eq_true_iff, hmin_iff]
    exact ⟨fun ⟨idx, hidx⟩ => hidx ▸ (mem_filter.1 (eT idx).property).2,
      fun htrue => ⟨eT.symm ⟨fun t => x (pos t), mem_filter.2 ⟨mem_univ _, htrue⟩⟩, by simp⟩⟩
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi, Circuit.totalFanIn_append,
      Circuit.totalFanIn_wiring, Circuit.totalFanIn_oneGate, litLayer, minterm,
      Threshold.Op.arity, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right hS 1)
      (((card_le_card (subset_univ Tset)).trans_eq BitString.card).trans
        (Nat.pow_le_pow_right (by decide) hS))]

/-- Stage 4 (original library threshold-circuit bound, after [NisanWigderson1994] and
[AroraBarak09, Chapter 20]): any depth-`≤ d₀`, wire-`≤ W` threshold distinguisher with advantage
`≥ ε` (of either sign) against `NisanWigderson.generator D g` yields a
`ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 1)` predictor agreeing with `g`
on at least a `1 / 2 + ε / M` fraction of inputs. -/
theorem exists_thrComputable_of_nw_distinguisher {ℓ_seed n_xor a M d₀ W : ℕ}
    (D : NisanWigderson.Design ℓ_seed n_xor a M) (hM : 0 < M)
    (g : BooleanFunction n_xor)
    (T : Circuit Threshold.signature M 1) (hd₀ : T.depth ≤ d₀) (hW : T.totalFanIn ≤ W)
    {ε : ℝ}
    (hε : ε ≤ (NisanWigderson.generator D g).advantage
      (fun y => PMF.pure (T.eval Threshold.interpretation y 0))) :
    ∃ g' : BooleanFunction n_xor,
      ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 1) g' ∧
      1 / 2 + ε / M ≤ (#{x | g' x = g x} : ℝ) / 2 ^ n_xor := by
  classical
  let test : (Fin M → Bool) → Bool := fun y => T.eval Threshold.interpretation y 0
  obtain ⟨flipT, hflip⟩ := (NisanWigderson.generator D g).exists_xor_advantage_pure_eq test
  obtain ⟨i, s, bit, r, u, hscard, hdep, hagree⟩ :=
    NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq
      D g (fun y => test y ^^ flipT) hM (hε.trans_eq hflip)
  refine ⟨_, ?_, hagree⟩
  convert (thrComputable_comp_pi
    (thrComputable_xor_const ⟨T, Circuit.computes_single_iff.2 fun _ => rfl, hd₀, hW⟩
      (flipT ^^ !r))
    (fs := fun j x => if hji : (j : ℕ) < i then bit ⟨j, hji⟩ x else if j = i then r else u j)
    fun j => by
      by_cases hji : (j : ℕ) < i
      · simpa only [dite_eq_left hji] using thrComputable_junta (hscard ⟨j, hji⟩) (hdep ⟨j, hji⟩)
      · simpa only [dite_eq_right hji] using
          (thrComputable_const (if j = i then r else u j)).mono (by decide) (Nat.zero_le _)).mono
    (d' := d₀ + 4) (W' := W + M * ((a + 1) * 2 ^ a + a) + 1) (by omega) (by omega) using 1
  funext x
  simp only [nextBitGuess, test]
  cases T.eval Threshold.interpretation _ 0 <;> cases flipT <;> cases r <;> rfl

/-! ### Piece 6: Multilinear-LDE + Hadamard + XOR parameters and reconstruction -/

/-- Reindex a Boolean function on `ℓ₀` bits to `ℓ₀ * 1` bits for multilinear LDE encoding. -/
@[expose] def asUnitBlocks {ℓ₀ : ℕ} (f : BooleanFunction ℓ₀) : BooleanFunction (ℓ₀ * 1) :=
  fun x => f (x ∘ Fin.cast (Nat.mul_one ℓ₀).symm)

/-- Parameters of the multilinear-LDE + Hadamard + XOR hardness encoding on `ℓ₀`-bit functions for
an `M`-bit Nisan–Wigderson generator. -/
structure MultilinearXorParams where
  /-- Degree of the explicit binary field `BinaryField w`. -/
  w : ℕ
  /-- Number of XOR repetitions. -/
  k : ℕ
  /-- Input length `ℓ₀ * w + w` of a single LDE+Hadamard block. -/
  nH : ℕ

/-- Explicit parameter choice for `multilinearXorFun` on `ℓ₀`-bit truth-table inputs and an
`M`-bit Nisan–Wigderson generator. -/
@[expose] def multilinearXorParams (ℓ₀ M : ℕ) : MultilinearXorParams :=
  let w := max 2 (Nat.log 2 (ℓ₀ + 2) + 1)
  let k := 1024 * (ℓ₀ + 1) * (Nat.log 2 (12 * M) + 1)
  { w := w, k := k, nH := ℓ₀ * w + w }

/-- Total input length of `multilinearXorFun f M`. -/
abbrev multilinearXorInputLen (ℓ₀ M : ℕ) : ℕ :=
  (multilinearXorParams ℓ₀ M).k *
    (ℓ₀ * (multilinearXorParams ℓ₀ M).w + (multilinearXorParams ℓ₀ M).w)

/-- Elementary bounds on the field degree `w = (multilinearXorParams ℓ₀ M).w`. -/
theorem multilinearXorParams_w_bounds (ℓ₀ M : ℕ) :
    2 ≤ (multilinearXorParams ℓ₀ M).w ∧
    ℓ₀ + 2 ≤ 2 ^ (multilinearXorParams ℓ₀ M).w ∧
    2 ^ (multilinearXorParams ℓ₀ M).w ≤ 4 * (ℓ₀ + 2) ∧
    (multilinearXorParams ℓ₀ M).w ≤ ℓ₀ + 2 := by
  dsimp only [multilinearXorParams]
  have hlog_le := Nat.pow_log_le_self 2 (show ℓ₀ + 2 ≠ 0 by omega)
  have hlog_lt := Nat.log_lt_self 2 (show ℓ₀ + 2 ≠ 0 by omega)
  refine ⟨le_max_left _ _,
    (Nat.lt_pow_succ_log_self one_lt_two _).le.trans
      (Nat.pow_le_pow_right two_pos (le_max_right _ _)), ?_, max_le (by omega) (by omega)⟩
  rw [Monotone.map_max (f := (2 ^ ·)) fun _ _ h => Nat.pow_le_pow_right two_pos h]
  refine max_le (by omega) ?_
  rw [pow_succ']
  omega

/-- The multilinear-LDE + Hadamard + `k`-fold XOR encoding of `f : BooleanFunction ℓ₀` for an
`M`-bit Nisan–Wigderson generator. -/
@[expose] noncomputable def multilinearXorFun {ℓ₀ : ℕ} (f : BooleanFunction ℓ₀) (M : ℕ) :
    BooleanFunction (multilinearXorInputLen ℓ₀ M) :=
  have hw : (multilinearXorParams ℓ₀ M).w ≠ 0 := by
    have := (multilinearXorParams_w_bounds ℓ₀ M).1
    omega
  have h1w : 1 ≤ (multilinearXorParams ℓ₀ M).w := by
    have := (multilinearXorParams_w_bounds ℓ₀ M).1
    omega
  xorPower (hardnessEncode (BinaryField.equivBits hw).toEquiv (BinaryField.embed hw h1w)
    (asUnitBlocks f)) (multilinearXorParams ℓ₀ M).k

/-- Pure-`ℕ` polynomial wire-count bound assembling Stages 4 → 3 → 2 → 1. -/
private theorem multilinearXor_wire_bound {ℓ₀ M a W w : ℕ} (hM : 1 ≤ M) (hw_le : w ≤ ℓ₀ + 2) :
    let W4 := W + M * ((a + 1) * 2 ^ a + a) + 1
    let Thc := 48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2
    let W3 := Thc * (W4 + 1) + Thc
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    let W2 := 4 * kH * W3 + 18 * kH
    2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀ ≤
      2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2) := by
  intro W4 Thc W3 kH W2
  set B : ℕ := W + M * (a + 1) * 2 ^ a + 2
  have hW4 : W4 + 2 ≤ 3 * B := by
    dsimp only [W4, B]
    nlinarith [le_mul_of_le_of_one_le (Nat.le_succ a) (Nat.one_le_two_pow (n := a))]
  have hThc : Thc ≤ 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 := by
    have : 48 * 1024 ^ 2 ≤ 2 ^ 26 := by decide
    dsimp only [Thc]
    gcongr <;> omega
  have hW3 : W3 ≤ 3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B := by
    dsimp only [W3]
    nlinarith [Nat.mul_le_mul hThc hW4]
  have hkH : kH ≤ 5 * (ℓ₀ + 2) := by
    have hpow : 32 * w * (ℓ₀ + 1) ≤ 2 ^ (5 + (ℓ₀ + 2) + (ℓ₀ + 2)) := by
      rw [pow_add, pow_add]
      nlinarith [Nat.mul_le_mul (Nat.lt_two_pow_self.le : ℓ₀ + 2 ≤ 2 ^ (ℓ₀ + 2))
        (Nat.lt_two_pow_self.le : ℓ₀ + 2 ≤ 2 ^ (ℓ₀ + 2))]
    have := (Nat.log_mono_right hpow).trans_eq (Nat.log_pow one_lt_two _)
    omega
  have hW2 : W2 ≤ 330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B := by
    have h22 : W2 ≤ 22 * kH * W3 := by
      dsimp only [W2]
      nlinarith [Nat.le_mul_of_pos_right (18 * kH) (show 0 < W3 by positivity)]
    exact (h22.trans (by gcongr : 22 * kH * W3 ≤
      22 * (5 * (ℓ₀ + 2)) * (3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B))).trans_eq (by ring)
  have hpw : (ℓ₀ + 1) * w ≤ (ℓ₀ + 2) ^ 2 := by nlinarith
  have hsq : ((ℓ₀ + 1) * w + 1) ^ 2 ≤ 4 * (ℓ₀ + 2) ^ 4 :=
    (Nat.pow_le_pow_left (by nlinarith : (ℓ₀ + 1) * w + 1 ≤ 2 * (ℓ₀ + 2) ^ 2) 2).trans_eq (by ring)
  have htail : (ℓ₀ + 2) ^ 5 ≤ (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B := by
    nlinarith [Nat.le_mul_of_pos_right ((ℓ₀ + 2) ^ 6) (show 0 < (M + 2) ^ 2 * B by positivity),
      Nat.pow_le_pow_right (by omega : 1 ≤ ℓ₀ + 2) (show 5 ≤ 6 by decide)]
  calc 2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀
      ≤ 2 * (ℓ₀ + 2) * ((ℓ₀ + 2) ^ 2 * (330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B) +
          4 * (ℓ₀ + 2) ^ 4) + (ℓ₀ + 2) ^ 5 := by
        gcongr
        · omega
        · exact (Nat.le_succ _).trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
    _ = 660 * 2 ^ 26 * ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) + 9 * (ℓ₀ + 2) ^ 5 := by ring
    _ ≤ (660 * 2 ^ 26 + 9) * ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 htail) _
    _ ≤ 2 ^ 36 * ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

/-- Combined constant-depth `TC⁰` Nisan–Wigderson reconstruction (original library composition and
explicit wire/depth constants, built after [BabaiFortnowNisanWigderson1993], [Yao1982],
[NisanWigderson1994], [Impagliazzo1995], [ShaltielViola2010], and [ChenTell2019]).

If a threshold circuit `T` of depth `≤ d₀` and wire count `≤ W` distinguishes
`NisanWigderson.generator D (multilinearXorFun f M)` from uniform with advantage at least `1 / 6`
(which automatically implies `1 ≤ M`), then `f` is computed exactly by a threshold circuit of depth
at most `d₀ + 18` and wire count at most
`2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2)`.

**Regime note:** relative to the brute-force `O(ℓ₀ * 2 ^ ℓ₀)` DNF circuit bound on `ℓ₀`-bit
functions, the wire bound is nontrivial in the standard NW parameter regime where
`W + M * (a + 1) * 2 ^ a ≪ 2 ^ ℓ₀ / (2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2)` (for example,
`a = O(log M)` and polynomial `M, W` vs. superpolynomial `2 ^ ℓ₀`, or `2 ^ ℓ₀ = n ^ (1 + Ω(1))`
with small-overlap designs). -/
theorem exists_thrCircuit_of_nw_distinguisher_multilinearXor
    {ℓ₀ M ℓ_seed a d₀ W : ℕ}
    (f : BooleanFunction ℓ₀)
    (D : NisanWigderson.Design ℓ_seed (multilinearXorInputLen ℓ₀ M) a M)
    (T : Circuit Threshold.signature M 1) (hd₀ : T.depth ≤ d₀) (hW : T.totalFanIn ≤ W)
    (hadv : (1 / 6 : ℝ) ≤ (NisanWigderson.generator D (multilinearXorFun f M)).advantage
      (fun y => PMF.pure (T.eval Threshold.interpretation y 0))) :
    ∃ C : Circuit Threshold.signature ℓ₀ 1,
      C.Computes Threshold.interpretation (single f) ∧
      C.depth ≤ d₀ + 18 ∧
      C.totalFanIn ≤ 2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2) := by
  classical
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun hM0 => by
    subst hM0
    rw [show (fun y => PMF.pure (T.eval Threshold.interpretation y 0)) =
        fun _ => PMF.pure (T.eval Threshold.interpretation Fin.elim0 0) from
      funext fun y => by rw [Subsingleton.elim y Fin.elim0], Generator.advantage_const] at hadv
    norm_num at hadv
  obtain ⟨hw2, hq, _, hw_le⟩ := multilinearXorParams_w_bounds ℓ₀ M
  set p := multilinearXorParams ℓ₀ M
  have hw0 : p.w ≠ 0 := by omega
  obtain ⟨g', hg'_thr, hg'_agree⟩ := exists_thrComputable_of_nw_distinguisher
    D hM (multilinearXorFun f M) T hd₀ hW hadv
  let N : ℕ := 1024 * (ℓ₀ + 1)
  let δ : ℝ := 1 / (N : ℝ)
  let ε : ℝ := 1 / (12 * (M : ℝ))
  have hThc : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * ((48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2 : ℕ) : ℝ) := by
    dsimp only [ε, δ, N]
    push_cast
    field_simp
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h1sub : 0 ≤ 1 - δ := sub_nonneg.2 (div_le_one_of_le₀ hN1 (by positivity))
  have hpow_le : (1 - δ) ^ p.k ≤ ε := by
    rw [show p.k = N * (Nat.log 2 (12 * M) + 1) from rfl, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg h1sub N)
      ((Real.one_sub_div_pow_le_exp_neg hN1).trans Real.exp_neg_one_lt_half.le) _).trans ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (12 * M)).le
  obtain ⟨H_circ, hH_thr, hH_agree⟩ := exists_thrComputable_of_approx_xorPower
    (one_div_pos.2 (by positivity) : 0 < δ) (one_div_pos.2 (by positivity) : 0 < ε)
    hThc hg'_thr (lt_of_lt_of_le (by
      have hε_pos : (0 : ℝ) < ε := one_div_pos.2 (by positivity)
      have h2ε : (1 / 6 : ℝ) / (M : ℝ) = 2 * ε := by
        dsimp only [ε]
        ring
      nlinarith [pow_nonneg h1sub p.k]) hg'_agree)
  obtain ⟨G, hG_thr, hG_err⟩ :=
    exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode
      hw0 (Nat.pos_of_ne_zero hw0) (asUnitBlocks f) H_circ hH_thr (by
        simpa only [δ, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
          hH_agree.le)
  obtain ⟨C1, hC1_comp, hC1_d, hC1_w⟩ :=
    thrComputable_of_approx_truthTableExtension hw0 hq (asUnitBlocks f) G hG_thr hG_err
  refine ⟨C1.comp (Circuit.wiring Threshold.signature (Fin.cast (Nat.mul_one ℓ₀))),
    Circuit.computes_single_iff.2 fun x => ?_, by circuit_bound,
    by simpa using hC1_w.trans (multilinearXor_wire_bound hM hw_le)⟩
  rw [Circuit.eval_comp, Circuit.computes_single_iff.1 hC1_comp, asUnitBlocks]
  congr 1

/-! ### Piece 7: Explicit bit-list evaluator for `multilinearXorFun` -/

/-- One Hadamard-of-multilinear-LDE block of `multilinearXorProgram`, given a precomputed binary
field multiplication table `tab`, field degree `w`, dimension `ℓ₀`, and accepted `ℓ₀`-bit inputs
`pts`. -/
@[expose] def multilinearHardnessBlock (tab : List (List (List Bool))) (w ℓ₀ : ℕ)
    (pts : List (List Bool)) (blk : List Bool) : Bool :=
  Cslib.BitString.listDot ((blk.drop (ℓ₀ * w)).take w)
    (Cslib.HardnessEncoding.ldeVal tab w 1 ℓ₀ (BitString.enumList 1) pts
      ((List.range ℓ₀).map fun i => (blk.drop (i * w)).take w))

/-- Explicit bit-list program for `multilinearXorFun (L.slice ℓ₀) M`, given a decider `gL` of
`L`. Precomputes `BinaryField.fieldTable w` and the accepted `ℓ₀`-bit inputs once, then folds
`xor` over the `k` blocks of length `nH`. -/
@[expose] def multilinearXorProgram (gL : List Bool → Bool) (ℓ₀ M : ℕ) (y : List Bool) : Bool :=
  let p := multilinearXorParams ℓ₀ M
  let tab := BinaryField.fieldTable p.w
  let pts := (BitString.enumList ℓ₀).filter gL
  (List.range p.k).foldl (fun acc j =>
    xor acc (multilinearHardnessBlock tab p.w ℓ₀ pts ((y.drop (j * p.nH)).take p.nH))) false

/-- On a single block `List.ofFn x`, `multilinearHardnessBlock` computes `hardnessEncode` of
`asUnitBlocks (L.slice ℓ₀)`. -/
private theorem multilinearHardnessBlock_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) {w : ℕ} (hw2 : 2 ≤ w) (ℓ₀ : ℕ)
    (x : BitString (ℓ₀ * w + w)) :
    multilinearHardnessBlock (BinaryField.fieldTable w) w ℓ₀
        ((BitString.enumList ℓ₀).filter gL) (List.ofFn x) =
      hardnessEncode (BinaryField.equivBits (by omega : w ≠ 0)).toEquiv
        (BinaryField.embed (by omega : w ≠ 0) (by omega : 1 ≤ w))
        (asUnitBlocks (L.slice ℓ₀)) x := by
  have hw0 : w ≠ 0 := by omega
  have h1w : 1 ≤ w := by omega
  have hpts_eq : (BitString.enumList ℓ₀).filter gL =
      (BitString.enumList ℓ₀).filter fun z => gL (z.take ℓ₀) :=
    List.filter_congr fun z hz => by
      rw [List.take_of_length_le (BitString.length_of_mem_enumList hz).le]
  let xs : List (List Bool) :=
    (List.range ℓ₀).map fun i => ((List.ofFn x).drop (i * w)).take w
  have hY : ∀ k, x k = (List.ofFn x).getD k false := fun k => by simp
  have hslice : L.slice (ℓ₀ * 1) = asUnitBlocks (L.slice ℓ₀) := funext fun z => by
    have hlist : List.ofFn z = List.ofFn (z ∘ Fin.cast (Nat.mul_one ℓ₀).symm) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    simp only [asUnitBlocks, Language.slice, decide_eq_decide]
    rw [hlist]
  have hlde : BinaryField.fieldOfBits (BinaryField.basis hw0)
      (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable w) w 1 ℓ₀ (BitString.enumList 1)
        ((BitString.enumList ℓ₀).filter gL) xs) =
      truthTableExtension (BinaryField.embed hw0 h1w) (L.slice (ℓ₀ * 1))
        fun i => BinaryField.fieldOfBits (BinaryField.basis hw0) (xs.getD i []) := by
    rw [hpts_eq]
    simpa only [Nat.mul_one] using
      Cslib.HardnessEncoding.fieldOfBits_ldeVal (w := w) hw2 (M := ℓ₀) (b := 1) h1w hgL xs
  rw [multilinearHardnessBlock, Cslib.HardnessEncoding.drop_take_eq_ofFn hY (by simp),
    Cslib.HardnessEncoding.listDot_fieldOfBits hw0, hlde, hslice, hardnessEncode]
  exact congrArg (· ⬝ᵥ _) <| congrArg (BinaryField.equivBits hw0) <|
    congrArg (truthTableExtension (BinaryField.embed hw0 h1w) (asUnitBlocks (L.slice ℓ₀))) <|
    funext fun i => by
      rw [List.getD_map_range _ [] i.isLt, Cslib.HardnessEncoding.fieldOfBits_drop_take hw0 hY i]

/-- Correctness of `multilinearXorProgram`: for any decider `gL` of `L` and any bitstring
`y : BitString (multilinearXorInputLen ℓ₀ M)`, `multilinearXorProgram gL ℓ₀ M (List.ofFn y)`
equals `multilinearXorFun (L.slice ℓ₀) M y`. -/
theorem multilinearXorProgram_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (ℓ₀ M : ℕ)
    (y : BitString (multilinearXorInputLen ℓ₀ M)) :
    multilinearXorProgram gL ℓ₀ M (List.ofFn y) = multilinearXorFun (L.slice ℓ₀) M y := by
  set p := multilinearXorParams ℓ₀ M
  rw [multilinearXorProgram, multilinearXorFun, xorPower, BitString.foldl_xor_range,
    Bool.add_eq_xor, Bool.false_xor, parity, parityOn_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ((List.ofFn y).drop ((j : ℕ) * p.nH)).take p.nH = List.ofFn (BitString.block y j) from
      BitString.listBlock_ofFn y j,
    multilinearHardnessBlock_eq hgL (multilinearXorParams_w_bounds ℓ₀ M).1 ℓ₀]

end Cslib.Circuits.Boolean.Threshold
