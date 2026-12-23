/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Fully Linear Proofs (FLP) for Arithmetic Validity Circuits

Intermediate formalization of a quotient-polynomial Fully Linear Proof (FLP) system for depth-1
affine arithmetic validity circuits, motivated by Boneh, Boyle, Corrigan-Gibbs, Gilboa, and Ishai
(CRYPTO 2019, *Zero-Knowledge Proofs on Secret-Shared Data via Fully Linear PCPs*) and the IRTF
CFRG Internet-Draft `draft-irtf-cfrg-vdaf` (background context only; locators not verified;
tracking issue `#18077`).

An arithmetic validity circuit `ValidityCircuit F inputLen numMul` specifies `numMul` quadratic
constraints `L_k(x) * R_k(x) = T_k(x)` where `L_k`, `R_k`, `T_k` are affine forms in the input
vector `x : Fin inputLen → F`. Given `numMul + 1` distinct evaluation nodes `pts : Fin (numMul + 1)
→ F`, the prover blinds the interpolated wire polynomials `f`, `g` at `pts 0` with uniform field
elements `(b_f, b_g) ←$ F × F` and outputs the quotient polynomial `q = (f * g - t) / Z` in
monomial coefficients, where `Z` vanishes on the `numMul` gate nodes `gatePts k = pts k.succ`.

Splitting each affine wire into its strictly linear part and its public constant shift yields a
linear query map `FLP.query r x π` (`query_add`, `query_sum`) so aggregators evaluate `FLP.query`
directly on additive secret shares without interaction, and then sum their query shares before
running `FLP.decide`.

## Scope

This module is an intermediate information-theoretic building block (`#18077`); no primary-source
draft revision, section/page locators, or `CslibFrontierResults/` entries are claimed, and
`draft-irtf-cfrg-vdaf` and Boneh–Boyle–Corrigan-Gibbs–Gilboa–Ishai (CRYPTO 2019) are cited only as
background context (locators not verified). Specifically, `FLP` formalizes a quotient-polynomial
depth-1 affine-circuit FLP (`q = (f * g - t) / Z` in monomial coefficients, without general
multi-input gadgets, NTT evaluation-domain gadget outputs, or public `joint_rand`), which is
algebraically equivalent to the 2-input multiplication-gate FLP core (`h = t + Z * q`) while
differing in proof encoding and challenge-domain specification from `draft-irtf-cfrg-vdaf` and
BBCGI19.

## Main definitions

* `Cslib.Crypto.Protocols.VDAF.ValidityCircuit`,
  `Cslib.Crypto.Protocols.VDAF.ValidityCircuit.Valid`: arithmetic validity circuits with `numMul`
  quadratic constraints over a field `F`.
* `Cslib.Crypto.Protocols.VDAF.FLP`, `Cslib.Crypto.Protocols.VDAF.FLPProof`,
  `Cslib.Crypto.Protocols.VDAF.FLPVerifierMsg`: FLP instance, proof record, and linear verifier
  message record.
* `Cslib.Crypto.Protocols.VDAF.FLP.prove`, `Cslib.Crypto.Protocols.VDAF.FLP.query`,
  `Cslib.Crypto.Protocols.VDAF.FLP.decide`, `Cslib.Crypto.Protocols.VDAF.FLP.simVerifier`,
  `Cslib.Crypto.Protocols.VDAF.FLP.forgeProof`: FLP proof generation, linear query evaluation,
  decision predicate, zero-knowledge simulator, and known-challenge forgery construction.
* `Cslib.Crypto.Protocols.VDAF.FLP.soundnessError`,
  `Cslib.Crypto.Protocols.VDAF.FLP.verifyGame`,
  `Cslib.Crypto.Protocols.VDAF.FLP.honestVerifyGame`: FLP soundness error and verification games.
* `Cslib.Crypto.Protocols.VDAF.prio3CountCircuit`,
  `Cslib.Crypto.Protocols.VDAF.prio3SumCircuit`: concrete validity circuits motivated by
  `Prio3Count` (`x * (x - 1) = 0`) and `Prio3Sum` (`∑ b_i 2^i = x` with `b_i * (b_i - 1) = 0`).

## Main results

* `Cslib.Crypto.Protocols.VDAF.FLP.query_sum`: strict additivity of `FLP.query` across additive
  secret shares.
* `Cslib.Crypto.Protocols.VDAF.FLP.flp_complete`: exact completeness (`Pr[honestVerifyGame] = 1`).
* `Cslib.Crypto.Protocols.VDAF.FLP.flp_soundness_le`: Schwartz–Zippel soundness bound
  `Pr[verifyGame x π] ≤ 2 * numMul / (|F| - numMul)` ([Schwartz1980], [Zippel1979]).
* `Cslib.Crypto.Protocols.VDAF.FLP.flp_zk`: exact single-query perfect zero-knowledge against
  every challenge `r` outside the gate evaluation domain.
* `Cslib.Crypto.Protocols.VDAF.prio3CountCircuit_valid_iff`,
  `Cslib.Crypto.Protocols.VDAF.prio3SumCircuit_valid_iff`: validity characterizations for
  `Prio3Count` and `Prio3Sum`.

## References

* D. Boneh, E. Boyle, H. Corrigan-Gibbs, N. Gilboa, Y. Ishai,
  *Zero-Knowledge Proofs on Secret-Shared Data via Fully Linear PCPs*, CRYPTO 2019
  (background context; locator not verified).
* R. Barnes, D. Cook, C. Patton, P. Schoppmann,
  *Verifiable Distributed Aggregation Functions* (`draft-irtf-cfrg-vdaf`, background context;
  locator not verified).
* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980].
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979].
-/

public section

namespace Cslib.Crypto.Protocols.VDAF

open Cslib.Crypto Cslib.Probability Polynomial
open scoped BigOperators NNReal

/-! ### Arithmetic validity circuits -/

/-- Arithmetic validity circuit with `inputLen` input field elements and `numMul` multiplication
constraints `L_k(x) * R_k(x) = T_k(x)` where `L_k`, `R_k`, `T_k` are affine in `x`. -/
structure ValidityCircuit (F : Type) (inputLen numMul : ℕ) where
  /-- Constant offsets of the left multiplication-gate input wires. -/
  leftConst : Fin numMul → F
  /-- Linear coefficients of the left multiplication-gate input wires. -/
  leftCoeff : Fin numMul → Fin inputLen → F
  /-- Constant offsets of the right multiplication-gate input wires. -/
  rightConst : Fin numMul → F
  /-- Linear coefficients of the right multiplication-gate input wires. -/
  rightCoeff : Fin numMul → Fin inputLen → F
  /-- Constant offsets of the target output wires. -/
  targetConst : Fin numMul → F
  /-- Linear coefficients of the target output wires. -/
  targetCoeff : Fin numMul → Fin inputLen → F

namespace ValidityCircuit

variable {F : Type} {inputLen numMul : ℕ}

/-- Linear part of the `k`-th left multiplication-gate input wire. -/
@[expose] def leftLin [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  ∑ i : Fin inputLen, c.leftCoeff k i * x i

/-- Full affine value of the `k`-th left multiplication-gate input wire. -/
@[expose] def leftWire [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  c.leftConst k + c.leftLin k x

/-- Linear part of the `k`-th right multiplication-gate input wire. -/
@[expose] def rightLin [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  ∑ i : Fin inputLen, c.rightCoeff k i * x i

/-- Full affine value of the `k`-th right multiplication-gate input wire. -/
@[expose] def rightWire [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  c.rightConst k + c.rightLin k x

/-- Linear part of the `k`-th target output wire. -/
@[expose] def targetLin [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  ∑ i : Fin inputLen, c.targetCoeff k i * x i

/-- Full affine value of the `k`-th target output wire. -/
@[expose] def targetWire [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x : Fin inputLen → F) : F :=
  c.targetConst k + c.targetLin k x

/-- An input vector `x` is valid for `c` iff every multiplication constraint holds. -/
@[expose] def Valid [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (x : Fin inputLen → F) : Prop :=
  ∀ k : Fin numMul, c.leftWire k x * c.rightWire k x = c.targetWire k x

private theorem leftLin_add [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x y : Fin inputLen → F) :
    c.leftLin k (x + y) = c.leftLin k x + c.leftLin k y := by
  simp only [leftLin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem rightLin_add [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x y : Fin inputLen → F) :
    c.rightLin k (x + y) = c.rightLin k x + c.rightLin k y := by
  simp only [rightLin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem targetLin_add [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) (x y : Fin inputLen → F) :
    c.targetLin k (x + y) = c.targetLin k x + c.targetLin k y := by
  simp only [targetLin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem leftLin_zero [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) : c.leftLin k 0 = 0 := by
  simp only [leftLin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem rightLin_zero [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) : c.rightLin k 0 = 0 := by
  simp only [rightLin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem targetLin_zero [Semiring F] (c : ValidityCircuit F inputLen numMul)
    (k : Fin numMul) : c.targetLin k 0 = 0 := by
  simp only [targetLin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

end ValidityCircuit

/-! ### FLP proof and verifier message records -/

/-- FLP proof record for a circuit with `numMul` multiplication gates: blinding values `(b_f, b_g)`
for the two wire polynomials at `pts 0` and the `numMul + 1` coefficients of the quotient
polynomial `q(X) = (f(X) * g(X) - t(X)) / Z(X)`. -/
@[ext]
structure FLPProof (F : Type) (numMul : ℕ) where
  /-- Blinding evaluation `f(pts 0)` of the left wire polynomial. -/
  blindLeft : F
  /-- Blinding evaluation `g(pts 0)` of the right wire polynomial. -/
  blindRight : F
  /-- Coefficients of the quotient polynomial of degree at most `numMul`. -/
  quotCoeffs : Fin (numMul + 1) → F

namespace FLPProof

variable {F : Type} {numMul : ℕ}

/-- Equivalence between `FLPProof F numMul` and its underlying product of field coordinates. -/
@[expose] def equivProd (F : Type) (numMul : ℕ) :
    FLPProof F numMul ≃ F × F × (Fin (numMul + 1) → F) where
  toFun π := (π.blindLeft, π.blindRight, π.quotCoeffs)
  invFun
    | (bL, bR, qC) => ⟨bL, bR, qC⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance [DecidableEq F] : DecidableEq (FLPProof F numMul) :=
  (equivProd F numMul).decidableEq

instance [Nonempty F] : Nonempty (FLPProof F numMul) :=
  (equivProd F numMul).nonempty

instance [Fintype F] : Fintype (FLPProof F numMul) :=
  Fintype.ofEquiv _ (equivProd F numMul).symm

instance [Zero F] : Zero (FLPProof F numMul) :=
  ⟨⟨0, 0, 0⟩⟩

instance [Add F] : Add (FLPProof F numMul) :=
  ⟨fun a b => ⟨a.blindLeft + b.blindLeft, a.blindRight + b.blindRight, a.quotCoeffs + b.quotCoeffs⟩⟩

instance [Neg F] : Neg (FLPProof F numMul) :=
  ⟨fun a => ⟨-a.blindLeft, -a.blindRight, -a.quotCoeffs⟩⟩

instance [Sub F] : Sub (FLPProof F numMul) :=
  ⟨fun a b => ⟨a.blindLeft - b.blindLeft, a.blindRight - b.blindRight, a.quotCoeffs - b.quotCoeffs⟩⟩

/-- Addition of `FLPProof` values adds `blindLeft` coordinatewise. -/
@[simp] theorem add_blindLeft [Add F] (a b : FLPProof F numMul) :
    (a + b).blindLeft = a.blindLeft + b.blindLeft := rfl

/-- Addition of `FLPProof` values adds `blindRight` coordinatewise. -/
@[simp] theorem add_blindRight [Add F] (a b : FLPProof F numMul) :
    (a + b).blindRight = a.blindRight + b.blindRight := rfl

/-- Addition of `FLPProof` values adds `quotCoeffs` coordinatewise. -/
@[simp] theorem add_quotCoeffs [Add F] (a b : FLPProof F numMul) :
    (a + b).quotCoeffs = a.quotCoeffs + b.quotCoeffs := rfl

/-- Zero `FLPProof` has `blindLeft = 0`. -/
@[simp] theorem zero_blindLeft [Zero F] :
    (0 : FLPProof F numMul).blindLeft = 0 := rfl

/-- Zero `FLPProof` has `blindRight = 0`. -/
@[simp] theorem zero_blindRight [Zero F] :
    (0 : FLPProof F numMul).blindRight = 0 := rfl

/-- Zero `FLPProof` has `quotCoeffs = 0`. -/
@[simp] theorem zero_quotCoeffs [Zero F] :
    (0 : FLPProof F numMul).quotCoeffs = 0 := rfl

/-- Subtraction of `FLPProof` values subtracts `blindLeft` coordinatewise. -/
@[simp] theorem sub_blindLeft [Sub F] (a b : FLPProof F numMul) :
    (a - b).blindLeft = a.blindLeft - b.blindLeft := rfl

/-- Subtraction of `FLPProof` values subtracts `blindRight` coordinatewise. -/
@[simp] theorem sub_blindRight [Sub F] (a b : FLPProof F numMul) :
    (a - b).blindRight = a.blindRight - b.blindRight := rfl

/-- Subtraction of `FLPProof` values subtracts `quotCoeffs` coordinatewise. -/
@[simp] theorem sub_quotCoeffs [Sub F] (a b : FLPProof F numMul) :
    (a - b).quotCoeffs = a.quotCoeffs - b.quotCoeffs := rfl

instance [AddCommGroup F] : AddCommGroup (FLPProof F numMul) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := FLPProof.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := FLPProof.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := FLPProof.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel a := FLPProof.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := FLPProof.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b :=
    FLPProof.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

end FLPProof

/-- Linear verifier message produced by `FLP.query r x π` (and reconstructed by summing per-share
queries across aggregators). -/
@[ext]
structure FLPVerifierMsg (F : Type) where
  /-- Linear part of the left wire polynomial evaluated at `r`. -/
  leftEval : F
  /-- Linear part of the right wire polynomial evaluated at `r`. -/
  rightEval : F
  /-- Linear part of `t(r) + Z(r) * q(r)`. -/
  checkEval : F

namespace FLPVerifierMsg

variable {F : Type}

/-- Equivalence between `FLPVerifierMsg F` and `F × F × F`. -/
@[expose] def equivProd (F : Type) : FLPVerifierMsg F ≃ F × F × F where
  toFun m := (m.leftEval, m.rightEval, m.checkEval)
  invFun
    | (l, r, c) => ⟨l, r, c⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance [DecidableEq F] : DecidableEq (FLPVerifierMsg F) :=
  (equivProd F).decidableEq

instance [Nonempty F] : Nonempty (FLPVerifierMsg F) :=
  (equivProd F).nonempty

instance [Fintype F] : Fintype (FLPVerifierMsg F) :=
  Fintype.ofEquiv _ (equivProd F).symm

instance [Zero F] : Zero (FLPVerifierMsg F) :=
  ⟨⟨0, 0, 0⟩⟩

instance [Add F] : Add (FLPVerifierMsg F) :=
  ⟨fun a b => ⟨a.leftEval + b.leftEval, a.rightEval + b.rightEval, a.checkEval + b.checkEval⟩⟩

instance [Neg F] : Neg (FLPVerifierMsg F) :=
  ⟨fun a => ⟨-a.leftEval, -a.rightEval, -a.checkEval⟩⟩

instance [Sub F] : Sub (FLPVerifierMsg F) :=
  ⟨fun a b => ⟨a.leftEval - b.leftEval, a.rightEval - b.rightEval, a.checkEval - b.checkEval⟩⟩

/-- Addition of `FLPVerifierMsg` values adds `leftEval` coordinatewise. -/
@[simp] theorem add_leftEval [Add F] (a b : FLPVerifierMsg F) :
    (a + b).leftEval = a.leftEval + b.leftEval := rfl

/-- Addition of `FLPVerifierMsg` values adds `rightEval` coordinatewise. -/
@[simp] theorem add_rightEval [Add F] (a b : FLPVerifierMsg F) :
    (a + b).rightEval = a.rightEval + b.rightEval := rfl

/-- Addition of `FLPVerifierMsg` values adds `checkEval` coordinatewise. -/
@[simp] theorem add_checkEval [Add F] (a b : FLPVerifierMsg F) :
    (a + b).checkEval = a.checkEval + b.checkEval := rfl

/-- Zero `FLPVerifierMsg` has `leftEval = 0`. -/
@[simp] theorem zero_leftEval [Zero F] :
    (0 : FLPVerifierMsg F).leftEval = 0 := rfl

/-- Zero `FLPVerifierMsg` has `rightEval = 0`. -/
@[simp] theorem zero_rightEval [Zero F] :
    (0 : FLPVerifierMsg F).rightEval = 0 := rfl

/-- Zero `FLPVerifierMsg` has `checkEval = 0`. -/
@[simp] theorem zero_checkEval [Zero F] :
    (0 : FLPVerifierMsg F).checkEval = 0 := rfl

instance [AddCommGroup F] : AddCommGroup (FLPVerifierMsg F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := FLPVerifierMsg.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := FLPVerifierMsg.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := FLPVerifierMsg.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel a := FLPVerifierMsg.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := FLPVerifierMsg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b :=
    FLPVerifierMsg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

end FLPVerifierMsg

/-! ### Fully Linear Proof (FLP) system -/

/-- A Fully Linear Proof system over a finite field `F` for an arithmetic validity circuit with
`numMul + 1` distinct interpolation nodes (`pts 0` for zero-knowledge blinding and `pts k.succ` for
the `numMul` multiplication gates). -/
structure FLP (F : Type) (inputLen numMul : ℕ) where
  /-- Underlying arithmetic validity circuit. -/
  circuit : ValidityCircuit F inputLen numMul
  /-- Distinct evaluation nodes (`pts 0` is the blinding point; `pts k.succ` are gate nodes). -/
  pts : Fin (numMul + 1) → F
  /-- All `numMul + 1` evaluation nodes are pairwise distinct. -/
  pts_injective : Function.Injective pts

namespace FLP

variable {F : Type} {inputLen numMul : ℕ}

/-- The `numMul` multiplication-gate evaluation nodes `k ↦ pts k.succ`. -/
@[expose] def gatePts (flp : FLP F inputLen numMul) : Fin numMul → F :=
  fun k => flp.pts k.succ

private theorem gatePts_injective (flp : FLP F inputLen numMul) :
    Function.Injective flp.gatePts :=
  fun _ _ h => Fin.succ_injective _ (flp.pts_injective h)

/-- Verifier challenge domain for this quotient-polynomial FLP: field elements outside the `numMul`
gate evaluation nodes (always nonempty because `flp.pts 0` belongs to it; differs in
challenge-domain specification from the NTT evaluation-domain formulation in
`draft-irtf-cfrg-vdaf` / BBCGI19, locators not verified). -/
abbrev Challenge (flp : FLP F inputLen numMul) : Type :=
  { r : F // ∀ k : Fin numMul, r ≠ flp.gatePts k }

instance (flp : FLP F inputLen numMul) : Nonempty flp.Challenge :=
  ⟨⟨flp.pts 0, fun k h => Fin.succ_ne_zero k (flp.pts_injective h.symm)⟩⟩

instance [Fintype F] [DecidableEq F] (flp : FLP F inputLen numMul) :
    Fintype flp.Challenge :=
  Subtype.fintype (fun r : F => ∀ k : Fin numMul, r ≠ flp.gatePts k)

private theorem numMul_lt_card [Fintype F] (flp : FLP F inputLen numMul) :
    numMul < Fintype.card F := by
  have hle : Fintype.card (Fin (numMul + 1)) ≤ Fintype.card F :=
    Fintype.card_le_of_injective flp.pts flp.pts_injective
  simp only [Fintype.card_fin] at hle
  omega

private theorem card_challenge [Fintype F] [DecidableEq F] (flp : FLP F inputLen numMul) :
    Fintype.card flp.Challenge = Fintype.card F - numMul := by
  let S : Finset F := Finset.univ.image flp.gatePts
  have hS_card : S.card = numMul := by
    rw [Finset.card_image_of_injective _ flp.gatePts_injective, Finset.card_univ, Fintype.card_fin]
  have hfilter : Finset.univ.filter (fun r : F => ∀ k : Fin numMul, r ≠ flp.gatePts k) =
      Finset.univ \ S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S,
      Finset.mem_image, not_exists]
    exact ⟨fun h k hk => h k hk.symm, fun h k hk => h k hk.symm⟩
  rw [Fintype.card_subtype, hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, hS_card]

section Construction

variable [Field F]

private noncomputable def vanishingPoly (flp : FLP F inputLen numMul) : F[X] :=
  Lagrange.nodal Finset.univ flp.gatePts

private noncomputable def wireBasis (flp : FLP F inputLen numMul) (i : Fin (numMul + 1)) : F[X] :=
  Lagrange.basis Finset.univ flp.pts i

private noncomputable def gateBasis (flp : FLP F inputLen numMul) (k : Fin numMul) : F[X] :=
  Lagrange.basis Finset.univ flp.gatePts k

private noncomputable def leftPoly (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_f : F) : F[X] :=
  Lagrange.interpolate Finset.univ flp.pts (Fin.cons b_f (fun k => flp.circuit.leftWire k x))

private noncomputable def rightPoly (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_g : F) : F[X] :=
  Lagrange.interpolate Finset.univ flp.pts (Fin.cons b_g (fun k => flp.circuit.rightWire k x))

private noncomputable def targetPoly (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) : F[X] :=
  Lagrange.interpolate Finset.univ flp.gatePts (fun k => flp.circuit.targetWire k x)

private noncomputable def quotPoly (_flp : FLP F inputLen numMul)
    (π : FLPProof F numMul) : F[X] :=
  ∑ d : Fin (numMul + 1), C (π.quotCoeffs d) * X ^ d.val

private noncomputable def leftConstEval (flp : FLP F inputLen numMul) (r : F) : F :=
  ∑ k : Fin numMul, flp.circuit.leftConst k * (flp.wireBasis k.succ).eval r

private noncomputable def rightConstEval (flp : FLP F inputLen numMul) (r : F) : F :=
  ∑ k : Fin numMul, flp.circuit.rightConst k * (flp.wireBasis k.succ).eval r

private noncomputable def targetConstEval (flp : FLP F inputLen numMul) (r : F) : F :=
  ∑ k : Fin numMul, flp.circuit.targetConst k * (flp.gateBasis k).eval r

private noncomputable def proveWithBlinds (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_f b_g : F) : FLPProof F numMul :=
  let q := (flp.leftPoly x b_f * flp.rightPoly x b_g - flp.targetPoly x) / flp.vanishingPoly
  { blindLeft := b_f
    blindRight := b_g
    quotCoeffs := fun d => q.coeff d.val }

/-- Strictly linear FLP query evaluated at challenge `r` on input share `x` and proof share `π`. -/
noncomputable def query (flp : FLP F inputLen numMul)
    (r : F) (x : Fin inputLen → F) (π : FLPProof F numMul) : FLPVerifierMsg F :=
  { leftEval := π.blindLeft * (flp.wireBasis 0).eval r +
      ∑ k : Fin numMul, flp.circuit.leftLin k x * (flp.wireBasis k.succ).eval r
    rightEval := π.blindRight * (flp.wireBasis 0).eval r +
      ∑ k : Fin numMul, flp.circuit.rightLin k x * (flp.wireBasis k.succ).eval r
    checkEval :=
      (∑ k : Fin numMul, flp.circuit.targetLin k x * (flp.gateBasis k).eval r) +
      flp.vanishingPoly.eval r * (flp.quotPoly π).eval r }

/-- FLP verifier decision predicate checking `f(r) * g(r) = t(r) + Z(r) * q(r)` after adding
the public constant wire shifts. -/
noncomputable def decide [DecidableEq F] (flp : FLP F inputLen numMul)
    (r : F) (msg : FLPVerifierMsg F) : Bool :=
  Decidable.decide
    ((msg.leftEval + flp.leftConstEval r) * (msg.rightEval + flp.rightConstEval r) =
      msg.checkEval + flp.targetConstEval r)

/-! #### Linearity of `FLP.query` -/

private theorem quotPoly_add (flp : FLP F inputLen numMul) (π₁ π₂ : FLPProof F numMul) :
    flp.quotPoly (π₁ + π₂) = flp.quotPoly π₁ + flp.quotPoly π₂ := by
  simp only [quotPoly, FLPProof.add_quotCoeffs, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

private theorem quotPoly_zero (flp : FLP F inputLen numMul) :
    flp.quotPoly 0 = 0 := by
  simp only [quotPoly, FLPProof.zero_quotCoeffs, Pi.zero_apply, map_zero, zero_mul,
    Finset.sum_const_zero]

/-- `FLP.query` is strictly additive in `(x, π)`. -/
theorem query_add (flp : FLP F inputLen numMul) (r : F)
    (x₁ x₂ : Fin inputLen → F) (π₁ π₂ : FLPProof F numMul) :
    flp.query r (x₁ + x₂) (π₁ + π₂) = flp.query r x₁ π₁ + flp.query r x₂ π₂ := by
  ext
  · simp only [query, FLPVerifierMsg.add_leftEval, FLPProof.add_blindLeft,
      ValidityCircuit.leftLin_add, add_mul, Finset.sum_add_distrib]
    ring
  · simp only [query, FLPVerifierMsg.add_rightEval, FLPProof.add_blindRight,
      ValidityCircuit.rightLin_add, add_mul, Finset.sum_add_distrib]
    ring
  · simp only [query, FLPVerifierMsg.add_checkEval, ValidityCircuit.targetLin_add,
      quotPoly_add, eval_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring

/-- `FLP.query` maps `(0, 0)` to `0`. -/
theorem query_zero (flp : FLP F inputLen numMul) (r : F) :
    flp.query r 0 0 = 0 := by
  ext
  · simp only [query, FLPVerifierMsg.zero_leftEval, FLPProof.zero_blindLeft,
      ValidityCircuit.leftLin_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [query, FLPVerifierMsg.zero_rightEval, FLPProof.zero_blindRight,
      ValidityCircuit.rightLin_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [query, FLPVerifierMsg.zero_checkEval, ValidityCircuit.targetLin_zero,
      quotPoly_zero, eval_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

/-- `FLP.query` commutes with subtraction. -/
theorem query_sub (flp : FLP F inputLen numMul) (r : F)
    (x₁ x₂ : Fin inputLen → F) (π₁ π₂ : FLPProof F numMul) :
    flp.query r (x₁ - x₂) (π₁ - π₂) = flp.query r x₁ π₁ - flp.query r x₂ π₂ := by
  have h := flp.query_add r (x₁ - x₂) x₂ (π₁ - π₂) π₂
  rw [sub_add_cancel, sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- `FLP.query` commutes with finite sums over additive secret shares. -/
theorem query_sum {ι : Type*} (flp : FLP F inputLen numMul) (r : F)
    (s : Finset ι) (xs : ι → Fin inputLen → F) (πs : ι → FLPProof F numMul) :
    ∑ j ∈ s, flp.query r (xs j) (πs j) = flp.query r (∑ j ∈ s, xs j) (∑ j ∈ s, πs j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, query_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, flp.query_add]

/-! #### Algebraic identities connecting `FLP.query` and wire polynomials -/

private theorem query_leftEval_add_const (flp : FLP F inputLen numMul) (r : F)
    (x : Fin inputLen → F) (π : FLPProof F numMul) :
    (flp.query r x π).leftEval + flp.leftConstEval r =
      (flp.leftPoly x π.blindLeft).eval r := by
  simp only [query, leftConstEval, leftPoly, wireBasis, Lagrange.interpolate_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ValidityCircuit.leftWire, eval_add,
    eval_finsetSum, eval_mul, eval_C, add_mul, Finset.sum_add_distrib]
  ring

private theorem query_rightEval_add_const (flp : FLP F inputLen numMul) (r : F)
    (x : Fin inputLen → F) (π : FLPProof F numMul) :
    (flp.query r x π).rightEval + flp.rightConstEval r =
      (flp.rightPoly x π.blindRight).eval r := by
  simp only [query, rightConstEval, rightPoly, wireBasis, Lagrange.interpolate_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ValidityCircuit.rightWire, eval_add,
    eval_finsetSum, eval_mul, eval_C, add_mul, Finset.sum_add_distrib]
  ring

private theorem query_checkEval_add_const (flp : FLP F inputLen numMul) (r : F)
    (x : Fin inputLen → F) (π : FLPProof F numMul) :
    (flp.query r x π).checkEval + flp.targetConstEval r =
      (flp.targetPoly x + flp.vanishingPoly * flp.quotPoly π).eval r := by
  simp only [query, targetConstEval, targetPoly, gateBasis, Lagrange.interpolate_apply,
    ValidityCircuit.targetWire, eval_add, eval_finsetSum, eval_mul, eval_C, add_mul,
    Finset.sum_add_distrib]
  ring

private theorem decide_query_iff [DecidableEq F] (flp : FLP F inputLen numMul) (r : F)
    (x : Fin inputLen → F) (π : FLPProof F numMul) :
    flp.decide r (flp.query r x π) = true ↔
      (flp.leftPoly x π.blindLeft * flp.rightPoly x π.blindRight).eval r =
        (flp.targetPoly x + flp.vanishingPoly * flp.quotPoly π).eval r := by
  simp only [decide, decide_eq_true_eq, query_leftEval_add_const, query_rightEval_add_const,
    query_checkEval_add_const, eval_mul]

private theorem natDegree_interpolate_le {n : ℕ} (v : Fin n → F) (f : Fin n → F) :
    (Lagrange.interpolate Finset.univ v f).natDegree ≤ n - 1 := by
  rw [← Lagrange.ringInterpolate_eq_interpolate, natDegree_le_iff_coeff_eq_zero]
  have h := (degree_lt_iff_coeff_zero _ _).mp
    (Lagrange.degree_ringInterpolate_lt (s := Finset.univ) (v := v) f)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact fun m hm => h m (by omega)

private theorem natDegree_leftPoly_le (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_f : F) :
    (flp.leftPoly x b_f).natDegree ≤ numMul := by
  simpa only [leftPoly, Nat.add_sub_cancel] using natDegree_interpolate_le flp.pts
    (Fin.cons b_f (fun k => flp.circuit.leftWire k x))

private theorem natDegree_rightPoly_le (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_g : F) :
    (flp.rightPoly x b_g).natDegree ≤ numMul := by
  simpa only [rightPoly, Nat.add_sub_cancel] using natDegree_interpolate_le flp.pts
    (Fin.cons b_g (fun k => flp.circuit.rightWire k x))

private theorem natDegree_targetPoly_le (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) :
    (flp.targetPoly x).natDegree ≤ numMul - 1 :=
  natDegree_interpolate_le flp.gatePts (fun k => flp.circuit.targetWire k x)

private theorem natDegree_quotPoly_le (flp : FLP F inputLen numMul)
    (π : FLPProof F numMul) :
    (flp.quotPoly π).natDegree ≤ numMul := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun d _ => ?_)
  exact (natDegree_C_mul_X_pow_le (π.quotCoeffs d) d.val).trans (Nat.lt_succ_iff.mp d.isLt)

private theorem eval_leftPoly_gate (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_f : F) (k : Fin numMul) :
    (flp.leftPoly x b_f).eval (flp.gatePts k) = flp.circuit.leftWire k x := by
  have h := Lagrange.eval_interpolate_at_node
    (Fin.cons b_f (fun k => flp.circuit.leftWire k x))
    flp.pts_injective.injOn (Finset.mem_univ k.succ)
  simpa only [leftPoly, gatePts, Fin.cons_succ] using h

private theorem eval_rightPoly_gate (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (b_g : F) (k : Fin numMul) :
    (flp.rightPoly x b_g).eval (flp.gatePts k) = flp.circuit.rightWire k x := by
  have h := Lagrange.eval_interpolate_at_node
    (Fin.cons b_g (fun k => flp.circuit.rightWire k x))
    flp.pts_injective.injOn (Finset.mem_univ k.succ)
  simpa only [rightPoly, gatePts, Fin.cons_succ] using h

private theorem eval_targetPoly_gate (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (k : Fin numMul) :
    (flp.targetPoly x).eval (flp.gatePts k) = flp.circuit.targetWire k x :=
  Lagrange.eval_interpolate_at_node (fun k => flp.circuit.targetWire k x)
    flp.gatePts_injective.injOn (Finset.mem_univ k)

private theorem eval_vanishingPoly_gate (flp : FLP F inputLen numMul) (k : Fin numMul) :
    flp.vanishingPoly.eval (flp.gatePts k) = 0 :=
  Lagrange.eval_nodal_at_node (Finset.mem_univ k)

private theorem gatePts_pairwise_isUnit (flp : FLP F inputLen numMul) :
    Set.Pairwise ((Finset.univ : Finset (Fin numMul)) : Set (Fin numMul))
      fun i j => IsUnit (flp.gatePts i - flp.gatePts j) :=
  fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h =>
    hij (flp.gatePts_injective h))

private theorem poly_eq_sum_coeffs {p : F[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) :
    ∑ d : Fin (n + 1), C (p.coeff d.val) * X ^ d.val = p := by
  rw [Fin.sum_univ_eq_sum_range (fun d => C (p.coeff d) * X ^ d)]
  exact (Polynomial.as_sum_range_C_mul_X_pow' p (lt_of_le_of_lt hdeg (Nat.lt_succ_self n))).symm

private theorem query_proveWithBlinds_eq (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) (b_f b_g r : F) :
    ((flp.query r x (flp.proveWithBlinds x b_f b_g)).leftEval + flp.leftConstEval r) *
      ((flp.query r x (flp.proveWithBlinds x b_f b_g)).rightEval + flp.rightConstEval r) =
      (flp.query r x (flp.proveWithBlinds x b_f b_g)).checkEval + flp.targetConstEval r := by
  rw [query_leftEval_add_const, query_rightEval_add_const, query_checkEval_add_const, ← eval_mul]
  set diff : F[X] := flp.leftPoly x b_f * flp.rightPoly x b_g - flp.targetPoly x
  have hdvd : flp.vanishingPoly ∣ diff := by
    rw [vanishingPoly, Lagrange.nodal_dvd_iff_eval_eq_zero flp.gatePts_pairwise_isUnit]
    intro k _
    simp only [diff, eval_sub, eval_mul, eval_leftPoly_gate, eval_rightPoly_gate,
      eval_targetPoly_gate, hx k, sub_self]
  set q : F[X] := diff / flp.vanishingPoly
  have hmul : flp.vanishingPoly * q = diff := EuclideanDomain.mul_div_cancel'
    (Lagrange.nodal_monic.ne_zero) hdvd
  have hdiff_deg : diff.natDegree ≤ 2 * numMul := by
    have h1 := flp.natDegree_leftPoly_le x b_f
    have h2 := flp.natDegree_rightPoly_le x b_g
    have h3 := flp.natDegree_targetPoly_le x
    dsimp only [diff]
    compute_degree!
    omega
  have hq_deg : q.natDegree ≤ numMul := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hmon : flp.vanishingPoly.Monic := Lagrange.nodal_monic
      have hdeg_mul := hmon.natDegree_mul' hq0
      rw [hmul, vanishingPoly, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
        at hdeg_mul
      omega
  have hq_eq : flp.quotPoly (flp.proveWithBlinds x b_f b_g) = q :=
    poly_eq_sum_coeffs hq_deg
  rw [hq_eq]
  change (flp.leftPoly x b_f * flp.rightPoly x b_g).eval r =
    (flp.targetPoly x + flp.vanishingPoly * q).eval r
  have hident : flp.leftPoly x b_f * flp.rightPoly x b_g =
      flp.targetPoly x + flp.vanishingPoly * q := by
    rw [hmul]
    simp only [diff, add_sub_cancel]
  exact congrArg (eval r) hident

private theorem decide_query_proveWithBlinds [DecidableEq F] (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) (b_f b_g r : F) :
    flp.decide r (flp.query r x (flp.proveWithBlinds x b_f b_g)) = true := by
  simp only [decide, decide_eq_true_eq]
  exact flp.query_proveWithBlinds_eq hx b_f b_g r

/-- Construct a cheating FLP proof tailored to a known field element `r` using a constant quotient
polynomial. When `r : flp.Challenge`, `flp.decide r.val` accepts this proof for any measurement
`x`, valid or invalid (`FLP.decide_query_forgeProof`). -/
noncomputable def forgeProof (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (r : F) : FLPProof F numMul where
  blindLeft := 0
  blindRight := 0
  quotCoeffs := fun d =>
    if d.val = 0 then
      ((flp.leftPoly x 0 * flp.rightPoly x 0 - flp.targetPoly x).eval r) /
        flp.vanishingPoly.eval r
    else
      0

/-- Knowing the verifier challenge `r : flp.Challenge` suffices for `flp.forgeProof x r.val` to
pass `flp.decide r.val` on any measurement `x` (including invalid `x`). -/
theorem decide_query_forgeProof [DecidableEq F] (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (r : flp.Challenge) :
    flp.decide r.val (flp.query r.val x (flp.forgeProof x r.val)) = true := by
  rw [decide_query_iff]
  have hz : flp.vanishingPoly.eval r.val ≠ 0 := by
    simp only [vanishingPoly, Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro k _
    exact sub_ne_zero.mpr (r.property k)
  have hq : flp.quotPoly (flp.forgeProof x r.val) =
      C (((flp.leftPoly x 0 * flp.rightPoly x 0 - flp.targetPoly x).eval r.val) /
        flp.vanishingPoly.eval r.val) := by
    simp only [quotPoly, forgeProof]
    rw [Finset.sum_eq_single (0 : Fin (numMul + 1))]
    · simp only [Fin.val_zero, ↓reduceIte, pow_zero, mul_one]
    · intro d _ hd
      simp only [Fin.val_eq_zero_iff.not.mpr hd, ↓reduceIte, map_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [hq]
  simp only [forgeProof, eval_add, eval_mul, eval_C, mul_div_cancel₀ _ hz, eval_sub,
    add_sub_cancel]

end Construction

/-! ### Probabilistic FLP algorithms, completeness, soundness, and zero-knowledge -/

section SoundnessError

/-- FLP soundness error `(2 * numMul) / (|F| - numMul)` as an `ℝ≥0` bound. -/
@[expose] noncomputable def soundnessError [Fintype F] (_flp : FLP F inputLen numMul) : ℝ≥0 :=
  (2 * numMul : ℝ≥0) / ((Fintype.card F - numMul : ℕ) : ℝ≥0)

/-- Real value of `flp.soundnessError` is `(2 * numMul : ℝ) / (|F| - numMul)`. -/
theorem coe_soundnessError [Fintype F] (flp : FLP F inputLen numMul) :
    (flp.soundnessError : ℝ) = (2 * numMul : ℝ) / (Fintype.card F - numMul) := by
  have hlt : numMul < Fintype.card F := flp.numMul_lt_card
  simp only [soundnessError, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    Nat.cast_sub (le_of_lt hlt)]

end SoundnessError

section Probabilistic

variable [Field F] [Fintype F]

/-- Probabilistic FLP prover sampling uniform blinding values `(b_f, b_g) ←$ F × F`. -/
noncomputable def prove (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) : ProbComp (FLPProof F numMul) := do
  let b_f ← $ᵗ F
  let b_g ← $ᵗ F
  pure (flp.proveWithBlinds x b_f b_g)

/-- Zero-knowledge simulator for the verifier's linear query message at challenge `r`. -/
noncomputable def simVerifier (flp : FLP F inputLen numMul)
    (r : F) : ProbComp (FLPVerifierMsg F) := do
  let v_f ← $ᵗ F
  let v_g ← $ᵗ F
  let v_h := (v_f + flp.leftConstEval r) * (v_g + flp.rightConstEval r) - flp.targetConstEval r
  pure ⟨v_f, v_g, v_h⟩

/-- Every proof in the support of `flp.prove x` passes `flp.decide` at every challenge `r : F`
whenever `x` satisfies `flp.circuit.Valid`. -/
theorem decide_query_of_mem_support_prove [DecidableEq F] (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) {π : FLPProof F numMul}
    (hπ : π ∈ (ProbComp.eval (flp.prove x)).support) (r : F) :
    flp.decide r (flp.query r x π) = true := by
  simp only [prove, pmf_norm, ProbComp.eval_uniform] at hπ
  rw [PMF.mem_support_bind_iff] at hπ
  rcases hπ with ⟨b_f, _, hπ⟩
  rw [PMF.mem_support_bind_iff] at hπ
  rcases hπ with ⟨b_g, _, hπ⟩
  rw [PMF.mem_support_pure_iff] at hπ
  subst hπ
  exact flp.decide_query_proveWithBlinds hx b_f b_g r

/-- Boolean FLP verification game for a fixed input `x` and candidate proof `π` over a uniformly
random challenge `r ←$ flp.Challenge`. -/
@[expose] noncomputable def verifyGame [DecidableEq F] (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) (π : FLPProof F numMul) : Game :=
  ProbComp.eval do
    let r ← $ᵗ flp.Challenge
    pure (flp.decide r.val (flp.query r.val x π))

/-- Boolean FLP honest verification game: sample `π ← flp.prove x` and `r ←$ flp.Challenge`, then
run `FLP.decide`. -/
@[expose] noncomputable def honestVerifyGame [DecidableEq F] (flp : FLP F inputLen numMul)
    (x : Fin inputLen → F) : Game :=
  ProbComp.eval do
    let π ← flp.prove x
    let r ← $ᵗ flp.Challenge
    pure (flp.decide r.val (flp.query r.val x π))

/-- **FLP Completeness**: every valid input passes honest FLP proving and verification with exact
probability `1`. -/
theorem flp_complete [DecidableEq F] (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) :
    Pr[flp.honestVerifyGame x] = 1 := by
  have heq : flp.honestVerifyGame x = PMF.pure true := by
    simp only [honestVerifyGame, prove, pmf_norm, ProbComp.eval_uniform]
    have hconst : ∀ b_f b_g : F,
        (PMF.uniformOfFintype flp.Challenge).bind
          (fun r => PMF.pure (flp.decide r.val (flp.query r.val x (flp.proveWithBlinds x b_f b_g))))
        = PMF.pure true := by
      intro b_f b_g
      simp only [flp.decide_query_proveWithBlinds hx b_f b_g, PMF.bind_const]
    simp only [hconst, PMF.bind_const]
  rw [heq]
  simp

/-- **FLP Soundness** (`ℝ≥0` form): for any invalid input `x` and any cheating proof `π`, the
acceptance probability over uniform `r ←$ flp.Challenge` is at most `flp.soundnessError`. -/
theorem succProbability_verifyGame_le [DecidableEq F] (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : ¬ flp.circuit.Valid x) (π : FLPProof F numMul) :
    Game.succProbability (flp.verifyGame x π) ≤ flp.soundnessError := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, coe_soundnessError]
  have hmap : flp.verifyGame x π =
      (fun r : flp.Challenge => Decidable.decide
        (r ∈ {r : flp.Challenge | flp.decide r.val (flp.query r.val x π) = true})) <$>
        (PMF.uniformOfFintype flp.Challenge) := by
    simp only [verifyGame, pmf_norm, ProbComp.eval_uniform]
    change (PMF.uniformOfFintype flp.Challenge).bind
        (PMF.pure ∘ fun r : flp.Challenge => flp.decide r.val (flp.query r.val x π)) = _
    rw [← PMF.map]
    congr 1
  rw [hmap, PMF.probability_map_decide_mem, PMF.toOuterMeasure_uniformOfFintype_toReal,
    card_challenge, Nat.cast_sub (le_of_lt flp.numMul_lt_card)]
  simp only [Set.mem_ofPred_eq]
  refine div_le_div_of_nonneg_right ?_
    (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt flp.numMul_lt_card)))
  set P : F[X] := flp.leftPoly x π.blindLeft * flp.rightPoly x π.blindRight
  set Q : F[X] := flp.targetPoly x + flp.vanishingPoly * flp.quotPoly π
  have hne : P ≠ Q := fun hPQ => hx fun k => by
    have hev := congrArg (eval (flp.gatePts k)) hPQ
    simpa only [P, Q, eval_mul, eval_add, eval_leftPoly_gate, eval_rightPoly_gate,
      eval_targetPoly_gate, eval_vanishingPoly_gate, zero_mul, add_zero] using hev
  have hP_deg : P.natDegree ≤ 2 * numMul := by
    have h1 := flp.natDegree_leftPoly_le x π.blindLeft
    have h2 := flp.natDegree_rightPoly_le x π.blindRight
    dsimp only [P]
    compute_degree!
    omega
  have hQ_deg : Q.natDegree ≤ 2 * numMul := by
    have h1 := flp.natDegree_targetPoly_le x
    have h2 : flp.vanishingPoly.natDegree = numMul := by
      simp only [vanishingPoly, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    have h3 := flp.natDegree_quotPoly_le π
    dsimp only [Q]
    compute_degree!
    omega
  let badCh : Finset flp.Challenge :=
    Finset.univ.filter (fun r : flp.Challenge => flp.decide r.val (flp.query r.val x π) = true)
  let badF : Finset F := Finset.univ.filter (fun r : F => P.eval r = Q.eval r)
  have hcard_le : badCh.card ≤ badF.card := by
    rw [← Finset.card_image_of_injective badCh Subtype.val_injective]
    refine Finset.card_le_card fun r hr => ?_
    rcases Finset.mem_image.mp hr with ⟨rc, hrc, rfl⟩
    simp only [badCh, Finset.mem_filter, Finset.mem_univ, true_and, decide_query_iff] at hrc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩
  have hbadF_le : badF.card ≤ max P.natDegree Q.natDegree :=
    not_lt.mp fun hlt => hne <| eq_of_natDegree_lt_card_of_eval_eq' P Q badF
      (fun t ht => (Finset.mem_filter.mp ht).2) hlt
  exact_mod_cast hcard_le.trans (hbadF_le.trans (max_le hP_deg hQ_deg))

/-- **FLP Schwartz–Zippel Soundness**: for any invalid input `x` and any cheating proof `π`, the
probability over uniform `r ←$ flp.Challenge` that `FLP.decide` accepts is at most
`2 * numMul / (|F| - numMul)` ([Schwartz1980], [Zippel1979]). -/
theorem flp_soundness_le [DecidableEq F] (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : ¬ flp.circuit.Valid x) (π : FLPProof F numMul) :
    Pr[flp.verifyGame x π] ≤ (2 * numMul : ℝ) / (Fintype.card F - numMul) := by
  have h := NNReal.coe_le_coe.mpr (flp.succProbability_verifyGame_le hx π)
  rwa [Game.coe_succProbability, coe_soundnessError] at h

/-- **FLP Perfect Zero-Knowledge**: on any valid input `x` and any challenge `r : flp.Challenge`
outside the gate evaluation domain, the verifier message `FLP.query r.val x π` induced by
`π ← flp.prove x` has the exact same distribution as `flp.simVerifier r.val`, independent of `x`. -/
theorem flp_zk (flp : FLP F inputLen numMul)
    {x : Fin inputLen → F} (hx : flp.circuit.Valid x) (r : flp.Challenge) :
    ProbComp.eval (do
      let π ← flp.prove x
      pure (flp.query r.val x π)) =
    ProbComp.eval (flp.simVerifier r.val) := by
  have hc : (flp.wireBasis 0).eval r.val ≠ 0 :=
    Lagrange.eval_basis_ne_zero flp.pts_injective.injOn (Finset.mem_univ 0)
      (fun j _ hj => Fin.cases (fun h => absurd rfl h) (fun k _ => r.property k) j hj)
  set c : F := (flp.wireBasis 0).eval r.val
  set a_f : F := ∑ k : Fin numMul, flp.circuit.leftLin k x * (flp.wireBasis k.succ).eval r.val
  set a_g : F := ∑ k : Fin numMul, flp.circuit.rightLin k x * (flp.wireBasis k.succ).eval r.val
  let e : F × F ≃ F × F :=
    { toFun := fun p => (p.1 * c + a_f, p.2 * c + a_g)
      invFun := fun q => ((q.1 - a_f) * c⁻¹, (q.2 - a_g) * c⁻¹)
      left_inv := fun ⟨b_f, b_g⟩ => by
        ext <;> simp [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hc]
      right_inv := fun ⟨v_f, v_g⟩ => by
        ext <;> simp [mul_assoc, inv_mul_cancel₀ hc, sub_add_cancel] }
  simp only [prove, simVerifier, pmf_norm, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype F).bind (fun a =>
      (PMF.uniformOfFintype F).map (fun b => flp.query r.val x (flp.proveWithBlinds x a b))) =
    (PMF.uniformOfFintype F).bind (fun a =>
      (PMF.uniformOfFintype F).map (fun b =>
        ⟨a, b, (a + flp.leftConstEval r.val) * (b + flp.rightConstEval r.val) -
          flp.targetConstEval r.val⟩))
  rw [PMF.uniformOfFintype_bind_map (α := F) (β := F),
    PMF.uniformOfFintype_bind_map (α := F) (β := F)]
  relabel_uniform e with p
  have hdec := flp.query_proveWithBlinds_eq hx p.1 p.2 r.val
  have hcheck :
      (flp.query r.val x (flp.proveWithBlinds x p.1 p.2)).checkEval =
        ((flp.query r.val x (flp.proveWithBlinds x p.1 p.2)).leftEval + flp.leftConstEval r.val) *
          ((flp.query r.val x (flp.proveWithBlinds x p.1 p.2)).rightEval +
            flp.rightConstEval r.val) -
          flp.targetConstEval r.val :=
    eq_sub_of_add_eq hdec.symm
  ext
  · rfl
  · rfl
  · exact hcheck

/-- For any `1`-gate FLP, the honest prover's support on `x = 0` contains a proof `π` whose
`leftEval` linearly reveals the verifier challenge `r`:
`flp.pts 1 + (flp.pts 0 - flp.pts 1) * (flp.query r 0 π).leftEval = r` for every `r : F`. -/
theorem exists_mem_support_prove_zero_recover_challenge (flp : FLP F inputLen 1) :
    ∃ π ∈ (ProbComp.eval (flp.prove 0)).support,
      ∀ r : F, flp.pts 1 + (flp.pts 0 - flp.pts 1) * (flp.query r 0 π).leftEval = r := by
  refine ⟨flp.proveWithBlinds 0 1 0, ?_, fun r => ?_⟩
  · simp only [prove, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.mem_support_bind_iff]
    refine ⟨1, ?_, ?_⟩
    · simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
    · rw [PMF.mem_support_bind_iff]
      refine ⟨0, ?_, by simp only [PMF.support_pure, Set.mem_singleton_iff]⟩
      simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
  · have hne : flp.pts 0 - flp.pts 1 ≠ 0 :=
      sub_ne_zero.mpr fun h => Fin.zero_ne_one (flp.pts_injective h)
    have hbasis : (flp.wireBasis 0).eval r = (flp.pts 0 - flp.pts 1)⁻¹ * (r - flp.pts 1) := by
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      simp only [wireBasis, Lagrange.basis, Lagrange.basisDivisor, herase, Finset.prod_singleton,
        eval_mul, eval_C, eval_sub, eval_X]
    simp only [query, proveWithBlinds, ValidityCircuit.leftLin_zero, zero_mul,
      Finset.sum_const_zero, add_zero, one_mul, hbasis, ← mul_assoc, mul_inv_cancel₀ hne,
      add_sub_cancel]

end Probabilistic

end FLP

/-! ### Concrete `Prio3Count` and `Prio3Sum` validity circuits -/

section Prio3Circuits

variable (F : Type) [Ring F]

/-- `Prio3Count` validity circuit (motivated by `draft-irtf-cfrg-vdaf`; locator not verified): a
single 1-bit measurement `x 0` constrained by `x 0 * (x 0 - 1) = 0`. -/
@[expose] def prio3CountCircuit : ValidityCircuit F 1 1 where
  leftConst := fun _ => 0
  leftCoeff := fun _ _ => 1
  rightConst := fun _ => -1
  rightCoeff := fun _ _ => 1
  targetConst := fun _ => 0
  targetCoeff := fun _ _ => 0

/-- `Prio3Count` validity holds iff `x 0 ∈ {0, 1}`. -/
theorem prio3CountCircuit_valid_iff {F : Type} [Ring F] [NoZeroDivisors F] (x : Fin 1 → F) :
    (prio3CountCircuit F).Valid x ↔ x 0 = 0 ∨ x 0 = 1 := by
  simp only [ValidityCircuit.Valid, ValidityCircuit.leftWire, ValidityCircuit.rightWire,
    ValidityCircuit.targetWire, ValidityCircuit.leftLin, ValidityCircuit.rightLin,
    ValidityCircuit.targetLin, prio3CountCircuit, Fin.forall_fin_one, Fin.sum_univ_one,
    one_mul, zero_add, zero_mul, add_zero, mul_eq_zero, neg_add_eq_zero, eq_comm (a := (1 : F))]

/-- `Prio3Sum` validity circuit (motivated by `draft-irtf-cfrg-vdaf`; locator not verified) for
`bits`-bit unsigned integers represented as `(value, b_0, ..., b_{bits-1}) : Fin (bits + 1) → F`:
* Gate `0`: `1 * (∑ i, 2^i * b_i) = value` (bit-decomposition consistency),
* Gate `i.succ`: `b_i * (b_i - 1) = 0` (each `b_i ∈ {0, 1}`).

Note: encoding `(value, b_0, ..., b_{bits-1})` in `Fin (bits + 1) → F` with an explicit
bit-decomposition gate `0` differs from the `draft-irtf-cfrg-vdaf` `Prio3Sum` encoding, which
encodes only the `bits`-element bit vector and folds `∑ i, 2^i * b_i` into `truncate`. -/
@[expose] def prio3SumCircuit (bits : ℕ) :
    ValidityCircuit F (bits + 1) (bits + 1) where
  leftConst := Fin.cases 1 (fun _ => 0)
  leftCoeff := Fin.cases (fun _ => 0) (fun i j => if j = i.succ then 1 else 0)
  rightConst := Fin.cases 0 (fun _ => -1)
  rightCoeff := Fin.cases (Fin.cases 0 (fun i => (2 : F) ^ i.val))
    (fun i j => if j = i.succ then 1 else 0)
  targetConst := fun _ => 0
  targetCoeff := Fin.cases (Fin.cases 1 (fun _ => 0)) (fun _ _ => 0)

/-- `Prio3Sum` validity holds iff `x 0 = ∑ i, 2^i * x i.succ` and every bit `x i.succ ∈ {0, 1}`. -/
theorem prio3SumCircuit_valid_iff {F : Type} [Ring F] [NoZeroDivisors F]
    (bits : ℕ) (x : Fin (bits + 1) → F) :
    (prio3SumCircuit F bits).Valid x ↔
      (∑ i : Fin bits, (2 : F) ^ i.val * x i.succ) = x 0 ∧
      ∀ i : Fin bits, x i.succ = 0 ∨ x i.succ = 1 := by
  simp only [ValidityCircuit.Valid, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · simp only [ValidityCircuit.leftWire, ValidityCircuit.rightWire, ValidityCircuit.targetWire,
      ValidityCircuit.leftLin, ValidityCircuit.rightLin, ValidityCircuit.targetLin,
      prio3SumCircuit, Fin.cases_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      one_mul, Fin.sum_univ_succ, Fin.cases_succ]
  · simp only [ValidityCircuit.leftWire, ValidityCircuit.rightWire, ValidityCircuit.targetWire,
      ValidityCircuit.leftLin, ValidityCircuit.rightLin, ValidityCircuit.targetLin,
      prio3SumCircuit, Fin.cases_succ, zero_add, zero_mul, Finset.sum_const_zero, ite_mul,
      one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_eq_zero, neg_add_eq_zero,
      eq_comm (a := (1 : F))]

end Prio3Circuits

end Cslib.Crypto.Protocols.VDAF
