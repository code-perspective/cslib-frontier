/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BatchVerify.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity
import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.GPVSignature.Concrete
import CslibFrontier.Crypto.Computational.GPVSignature.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig.Concrete
import CslibFrontier.Crypto.Protocols.Threshold.DKGConcrete
import CslibFrontier.Crypto.Protocols.UndeniableSig.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive signature, batch verification, advanced signature, and DKG boundary tests

Consolidated concrete non-vacuity and boundary witnesses for adaptive Full Boneh–Boyen,
idealized GPV salted signatures, batch verification, DVS/undeniable/CL broken-oracle refutations,
and threshold DKG refutations.
-/

set_option linter.privateModule false

/-! ## BonehBoyenFullAdaptive -/

section BonehBoyenFullAdaptiveSection

namespace CslibFrontierTests.Crypto.BonehBoyenFullAdaptive

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-- Prime descriptor `q = 11` for `primePairing`. -/
abbrev d11 : PrimeDesc := ⟨11, by decide⟩

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem bind_eq_one_of_support {α : Type*} (μ : PMF α) (f : α → Game)
    (h : ∀ x ∈ μ.support, f x true = 1) : (μ.bind f) true = 1 := by
  refine le_antisymm (PMF.coe_le_one _ true) ?_
  rw [show (1 : ℝ≥0∞) = (μ.bind fun _ => PMF.pure true) true by simp [PMF.pure_apply]]
  exact PMF.bind_apply_mono_on_support μ true fun x hx => by simp [h x hx, PMF.pure_apply]

private theorem bind_eq_zero_of_support {α : Type*} (μ : PMF α) (f : α → Game)
    (h : ∀ x ∈ μ.support, f x true = 0) : (μ.bind f) true = 0 := by
  refine le_antisymm ?_ zero_le
  rw [show (0 : ℝ≥0∞) = (μ.bind fun _ => PMF.pure false) true by simp [PMF.pure_apply]]
  exact PMF.bind_apply_mono_on_support μ true fun x hx => by simp [h x hx, PMF.pure_apply]

private theorem eval_runLog_pure {Q R α : Type} (a : α) (O : Q → ProbComp R) :
    ProbComp.eval ((pure a : ProbOracleComp (fun _ : Q => R) α).runLog O) = PMF.pure (a, []) := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.runState, StateT.run, interp_norm]
  exact ProbComp.eval_pure (a, [])

private theorem eval_runLog_query_pure {Q R α : Type} (q : Q) (f : R → α) (O : Q → ProbComp R) :
    ProbComp.eval (((ProbOracleComp.query (spec := fun _ : Q => R) q) >>=
        fun r => pure (f r)).runLog O) =
      (ProbComp.eval (O q)).bind fun r => PMF.pure (f r, [(q, r)]) := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.query, ProbOracleComp.runState, StateT.run,
    interp_norm]
  change ProbComp.eval (((fun r => (r, [(q, r)])) <$> O q) >>= fun p => pure (f p.1, p.2)) = _
  simp only [pmf_norm]

private theorem isQueryBounded_query_pure {Q R α : Type} (q : Q) (f : R → α) :
    ProbOracleComp.IsQueryBounded
      ((ProbOracleComp.query (spec := fun _ : Q => R) q) >>= fun r => pure (f r)) 1 := by
  simpa using (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Q => R) q).bind
    fun r => OracleComp.IsCostBounded.pure (f r) 0

private theorem succProb_eq_one_of_mass {G : Game} (h : G true = 1) :
    Game.succProbability G = 1 := by
  rw [Game.succProbability, h]
  simp

private theorem smul_g1_zmod11 (z : ZMod 11) :
    z • primePairing.G₁.generator d11 = z := by
  change z * (1 : ZMod 11) = z
  exact mul_one z

/-! ### Algebraic simulation and extraction witnesses over `ZMod 11` -/

/-- Concrete `ZMod 11` (`d = 2`, `α = 3`, `S = {1, 5}`, `μ = 2`) check of unilateral Type-1 and
Type-2 simulation identities, exact `IsSDHSolution` extraction at `S.card = d = 2`, and
`fullScheme_correct`. -/
theorem concrete_sim_and_extraction_zmod11 :
    let inp := SDHInput.setup primePairing d11 2 (3 : ZMod 11)
    let S : Finset (ZMod 11) := {1, 5}
    let μ : ZMod 11 := 2
    let x : ZMod 11 := 2
    let y : ZMod 11 := 4
    let g₀' := simG₀ inp S μ
    let g₁ := primePairing.G₁.generator d11
    (fullScheme primePairing d11).Correct ∧
    fullVerify (primePairing.pair d11) g₀' g₁ (x • g₁) inp.g1Tau 1
      ⟨((x + 1) * (1 : ZMod 11)⁻¹)⁻¹ • simSig inp S μ 1, (x + 1) * (1 : ZMod 11)⁻¹⟩ ∧
    fullVerify (primePairing.pair d11) g₀' g₁ inp.g1Tau (y • g₁) 2
      ⟨simSig inp S μ 1, (1 - 2) * y⁻¹⟩ ∧
    IsSDHSolution primePairing d11 3 (fullType1Extract inp 1 3 4 2) ∧
    IsSDHSolution primePairing d11 3
      (fullType2Extract inp S μ y 0 (fullSignVal g₀' 3 y 0 1)) := by
  have hS : ({1, 5} : Finset (ZMod 11)).card ≤ 2 := by decide
  have hnoRoot : ∀ m ∈ ({1, 5} : Finset (ZMod 11)), (3 : ZMod 11) + m ≠ 0 := by decide
  have h1 : (1 : ZMod 11) ∈ ({1, 5} : Finset (ZMod 11)) := by decide
  refine ⟨fullScheme_correct primePairing d11, ?_, ?_, ?_, ?_⟩
  · have hsig := fullType1SimSig_setup (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (2 : ZMod 11) hS (2 : ZMod 11) (w := 1) (m := 1) h1 (by decide) (by decide)
    dsimp only at hsig ⊢
    rw [hsig]
    exact fullVerify_fullSignVal _ _ _ (by simp only [inv_one, mul_one]; decide)
  · have hsig := fullType2SimSig_setup (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (y := 4) (by decide) hS (2 : ZMod 11) (w := 1) (m := 2) h1 (by decide)
    dsimp only at hsig ⊢
    rw [hsig]
    exact fullVerify_fullSignVal _ _ _ (by
      rw [mul_left_comm, mul_inv_cancel₀ (by decide : (4 : ZMod 11) ≠ 0), mul_one]
      decide)
  · exact (isSDHSolution_fullType1Extract (P := primePairing) (desc := d11) (d := 2) (3 : ZMod 11)
      (mᵢ := 1) (rᵢ := 3) (mStar := 4) (rStar := 2) (by decide) (by decide)).2
  · refine isSDHSolution_fullType2Extract (P := primePairing) (desc := d11) (d := 2)
      (3 : ZMod 11) (4 : ZMod 11) hS hnoRoot (by decide) (by decide) ?_
    exact fullVerify_fullSignVal _ _ _ (by decide)

/-! ### Concrete winning adaptive forgers and negative boundary on `primePairing` (`ZMod 11`) -/

/-- Zero-query forger on `primePairing` / `d11`: reads `(x, y) = (pk.u, pk.v)` directly from `pk`
(since `g₁ = 1` in `ZMod 11`) and outputs a valid signature on `m* = 1 - x` with salt `0`. -/
noncomputable def winZeroQueryForger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk =>
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    pure (1 - x, fullSignVal pk.g₀' x y (1 - x) 0)

/-- One-query adaptive Type-1 forger on `primePairing` / `d11`: queries `m₁ = 1 - x`, receives
`s₁`, and outputs the fresh colliding pair `(m₁ + y, ⟨s₁.sig, s₁.salt - 1⟩)`. -/
noncomputable def winType1Forger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk => do
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    let s₁ ← ProbOracleComp.query (1 - x)
    pure (1 - x + y, ⟨s₁.sig, s₁.salt - 1⟩)

/-- One-query adaptive Type-2 forger on `primePairing` / `d11`: queries `m₁ = 1 - x`, picks a
nonzero shift `δ ∈ {1, 2}` avoiding `1 + δ + y * s₁.salt = 0`, and forges on `m₁ + δ`. -/
noncomputable def winType2Forger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun pk => do
    let x : ZMod 11 := pk.u
    let y : ZMod 11 := pk.v
    let s₁ ← ProbOracleComp.query (1 - x)
    let δ : ZMod 11 := if 1 + (1 + y * s₁.salt) = 0 then 2 else 1
    pure (1 - x + δ, fullSignVal pk.g₀' x y (1 - x + δ) s₁.salt)

/-- Negative boundary witness: replays the single queried pair `(0, s₁)`. -/
noncomputable def replayForger11 :
    Signature.Forger (FullPublicKey primePairing d11) (ZMod 11) (FullSig (ZMod 11) 11) :=
  fun _ => do
    let s₁ ← ProbOracleComp.query (0 : ZMod 11)
    pure (0, s₁)

private theorem winZeroQuery_valid (γ : (ZMod 11)ˣ) (x : ZMod 11) (y : (ZMod 11)ˣ) :
    let g₀' := (γ : ZMod 11) • primePairing.G₀.generator d11
    let g₁ := primePairing.G₁.generator d11
    fullVerify (primePairing.pair d11) g₀' g₁ x (y : ZMod 11)
      (1 - x) (fullSignVal g₀' x (y : ZMod 11) (1 - x) 0) := by
  simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
    ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
    (x := x) (y := (y : ZMod 11)) (m := 1 - x) (r := 0) (by simp)

/-- `winZeroQueryForger11` wins `fullType2Game` and `fullEufCmaGame` with exact probability `1`,
inducing an exact `1 ≤ succProb(sdhGame ... (fullType2ToSDH ...))` witness at `qₛ = 0, d = 0`. -/
theorem winZeroQueryForger11_sdh_lower_bound :
    Game.succProbability (fullEufCmaGame primePairing d11 winZeroQueryForger11) = 1 ∧
    (1 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 0
        (fullType2ToSDH primePairing d11 0 0 winZeroQueryForger11 ·)) := by
  have ht2 : Game.succProbability (fullType2Game primePairing d11 winZeroQueryForger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType2Game winZeroQueryForger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_pure, PMF.pure_bind]
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    exact ite_eq_left_iff.mpr fun h =>
      (h (Or.inr ⟨winZeroQuery_valid γ x y, by simp⟩)).elim
  have heuf : Game.succProbability (fullEufCmaGame primePairing d11 winZeroQueryForger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullEufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only [winZeroQueryForger11]
    unfold Signer.ofSign
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), ProbOracleComp.runLogWith_some,
      eval_runLog_pure, PMF.pure_bind]
    simp only [Function.comp_apply, freshMessage, PMF.pure_apply, eq_comm (a := true),
      Bool.and_eq_true, decide_eq_true_eq, List.map_nil, List.not_mem_nil, not_false_eq_true,
      and_true]
    exact ite_eq_left_iff.mpr fun h => (h (winZeroQuery_valid γ x y)).elim
  have hsdh := succProbability_fullType2Game_le_sdh primePairing d11 (d := 0) (qₛ := 0) (by omega)
    (A := winZeroQueryForger11) fun _ => OracleComp.IsCostBounded.pure _ 0
  rw [ht2] at hsdh
  exact ⟨heuf, by simpa using hsdh⟩

/-- `winType1Forger11` wins `fullType1Game` with exact probability `1`, giving a strictly positive
concrete lower bound `9 / 10 ≤ succProb(sdhGame ... (fullType1ToSDH ...))` at `qₛ = 1, d = 1`. -/
theorem winType1Forger11_sdh_lower_bound :
    Game.succProbability (fullType1Game primePairing d11 winType1Forger11) = 1 ∧
    (9 / 10 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 1 (fullType1ToSDH primePairing d11 1 1 winType1Forger11 ·)) := by
  have ht1 : Game.succProbability (fullType1Game primePairing d11 winType1Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType1Game winType1Forger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ hs₁ => ?_
    obtain ⟨hsalt, hsig⟩ := (mem_support_fullSignProb_iff _ y.ne_zero s₁).mp hs₁
    simp only [PMF.pure_bind, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    have hden : x + (1 - x + (y : ZMod 11)) + (y : ZMod 11) * (s₁.salt - 1) =
        x + (1 - x) + (y : ZMod 11) * s₁.salt := by ring
    have hsEq : (⟨s₁.sig, s₁.salt - 1⟩ : FullSig (primePairing.G₀.Carrier d11) 11) =
        fullSignVal ((γ : ZMod 11) • primePairing.G₀.generator d11) x (y : ZMod 11)
          (1 - x + (y : ZMod 11)) (s₁.salt - 1) := by
      unfold fullSignVal
      congr 1
      rw [show s₁.sig = (fullSignVal ((γ : ZMod 11) • primePairing.G₀.generator d11) x
          (y : ZMod 11) (1 - x) s₁.salt).sig from congrArg FullSig.sig hsig]
      simp only [fullSignVal, hden]
    have hv : fullVerify (primePairing.pair d11)
        ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
        x (y : ZMod 11) (1 - x + (y : ZMod 11)) ⟨s₁.sig, s₁.salt - 1⟩ := by
      rw [hsEq]
      simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
        ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
        (x := x) (y := (y : ZMod 11)) (m := 1 - x + (y : ZMod 11)) (r := s₁.salt - 1)
        (by rwa [hden])
    have hcond : (∀ p ∈ [(1 - x, s₁)], x + p.1 ≠ 0) ∧
        fullVerify (primePairing.pair d11)
          ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11)
          x (y : ZMod 11) (1 - x + (y : ZMod 11)) ⟨s₁.sig, s₁.salt - 1⟩ ∧
        (1 - x + (y : ZMod 11), ⟨s₁.sig, s₁.salt - 1⟩) ∉ [(1 - x, s₁)] ∧
        ∃ p ∈ [(1 - x, s₁)],
          1 - x + (y : ZMod 11) + (y : ZMod 11) * (s₁.salt - 1) =
            p.1 + (y : ZMod 11) * p.2.salt :=
      ⟨by simp, hv,
        fun hm => y.ne_zero (by simpa using congrArg Prod.fst (List.mem_singleton.mp hm)),
        ⟨(1 - x, s₁), List.mem_singleton_self _, by ring⟩⟩
    exact ite_eq_left_iff.mpr fun h => (h hcond).elim
  have hsdh := succProbability_fullType1Game_le_sdh primePairing d11 (d := 1) (qₛ := 1) (by omega)
    (A := winType1Forger11) fun _ => isQueryBounded_query_pure _ _
  rw [ht1] at hsdh
  refine ⟨ht1, ?_⟩
  have h10 : ((primePairing.G₀.order d11 - 1 : ℕ) : ℝ≥0) = 10 := by norm_num
  rw [h10, Nat.cast_one] at hsdh
  exact le_of_add_le_add_right (a := (1 : ℝ≥0) / 10)
    ((by norm_num : (9 / 10 : ℝ≥0) + 1 / 10 = 1).trans_le hsdh)

private theorem winType2_step (γ : (ZMod 11)ˣ) (x : ZMod 11) (y : (ZMod 11)ˣ)
    (s₁ : FullSig (primePairing.G₀.Carrier d11) 11) :
    let δ : ZMod 11 := if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1
    let g₀' := (γ : ZMod 11) • primePairing.G₀.generator d11
    let g₁ := primePairing.G₁.generator d11
    δ ≠ 0 ∧ fullVerify (primePairing.pair d11) g₀' g₁ x (y : ZMod 11)
      (1 - x + δ) (fullSignVal g₀' x (y : ZMod 11) (1 - x + δ) s₁.salt) := by
  dsimp only
  have hne : (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then (2 : ZMod 11) else 1) ≠ 0 ∧
      x + (1 - x + if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) +
        (y : ZMod 11) * s₁.salt ≠ 0 := by
    split_ifs with h0
    · refine ⟨by decide, ?_⟩
      have h1 : x + (1 - x + 2) + (y : ZMod 11) * s₁.salt =
          1 + (1 + (1 + (y : ZMod 11) * s₁.salt)) := by ring
      rw [h1, h0, add_zero]
      decide
    · refine ⟨by decide, ?_⟩
      have h1 : x + (1 - x + 1) + (y : ZMod 11) * s₁.salt =
          1 + (1 + (y : ZMod 11) * s₁.salt) := by ring
      rwa [h1]
  refine ⟨hne.1, ?_⟩
  simpa [smul_g1_zmod11] using fullVerify_fullSignVal (primePairing.pair d11)
    ((γ : ZMod 11) • primePairing.G₀.generator d11) (primePairing.G₁.generator d11) hne.2

/-- `winType2Forger11` wins `fullType2Game` and `fullEufCmaGame` with exact probability `1`, giving
concrete lower bounds `9 / 11 ≤ succProb(sdhGame ... (fullType2ToSDH ...))` and
`79 / 110 ≤ succProb(T1) + succProb(T2)` at `qₛ = 1, d = 1`. -/
theorem winType2Forger11_sdh_lower_bound :
    Game.succProbability (fullType2Game primePairing d11 winType2Forger11) = 1 ∧
    Game.succProbability (fullEufCmaGame primePairing d11 winType2Forger11) = 1 ∧
    (9 / 11 : ℝ≥0) ≤ Game.succProbability
      (sdhGame primePairing d11 1 (fullType2ToSDH primePairing d11 1 1 winType2Forger11 ·)) ∧
    (79 / 110 : ℝ≥0) ≤
      Game.succProbability
        (sdhGame primePairing d11 1 (fullType1ToSDH primePairing d11 1 1 winType2Forger11 ·)) +
      Game.succProbability
        (sdhGame primePairing d11 1 (fullType2ToSDH primePairing d11 1 1 winType2Forger11 ·)) := by
  have ht2 : Game.succProbability (fullType2Game primePairing d11 winType2Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    unfold fullType2Game winType2Forger11
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ _ => ?_
    obtain ⟨hδ0, hv⟩ := winType2_step γ x y s₁
    simp only [PMF.pure_bind, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
    have hfresh : ∀ p ∈ [(1 - x, s₁)],
        1 - x + (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) +
          (y : ZMod 11) * s₁.salt ≠ p.1 + (y : ZMod 11) * p.2.salt := by
      intro p hp heq
      obtain rfl := List.mem_singleton.mp hp
      exact hδ0 (by linear_combination heq)
    exact ite_eq_left_iff.mpr fun h => (h (Or.inr ⟨hv, hfresh⟩)).elim
  have heuf : Game.succProbability (fullEufCmaGame primePairing d11 winType2Forger11) = 1 := by
    refine succProb_eq_one_of_mass ?_
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullEufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_one_of_support _ _ fun γ _ => bind_eq_one_of_support _ _ fun x _ =>
      bind_eq_one_of_support _ _ fun y _ => ?_
    dsimp only [winType2Forger11]
    unfold Signer.ofSign
    rw [smul_g1_zmod11 x, smul_g1_zmod11 (y : ZMod 11), ProbOracleComp.runLogWith_some,
      eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_one_of_support _ _ fun s₁ _ => ?_
    obtain ⟨hδ0, hv⟩ := winType2_step γ x y s₁
    simp only [PMF.pure_bind, Function.comp_apply, freshMessage, PMF.pure_apply,
      eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq]
    have hfresh : 1 - x +
        (if 1 + (1 + (y : ZMod 11) * s₁.salt) = 0 then 2 else 1) ∉ [(1 - x, s₁)].map Prod.fst :=
      by simpa using hδ0
    exact ite_eq_left_iff.mpr fun h => (h ⟨hv, hfresh⟩).elim
  have hsdh2 := succProbability_fullType2Game_le_sdh primePairing d11 (d := 1) (qₛ := 1) (by omega)
    (A := winType2Forger11) fun _ => isQueryBounded_query_pure _ _
  have hsdhAll := succProbability_fullEufCmaGame_le_sdh primePairing d11 (d := 1) (qₛ := 1)
    (by omega) (A := winType2Forger11) fun _ => isQueryBounded_query_pure _ _
  rw [ht2] at hsdh2
  rw [heuf] at hsdhAll
  have h11 : (primePairing.G₀.order d11 : ℝ≥0) = 11 := by norm_num
  have h10 : ((primePairing.G₀.order d11 - 1 : ℕ) : ℝ≥0) = 10 := by norm_num
  rw [h11] at hsdh2 hsdhAll
  rw [h10] at hsdhAll
  refine ⟨ht2, heuf, ?_, ?_⟩
  · exact le_of_add_le_add_right (a := (2 : ℝ≥0) / 11)
      ((by norm_num : (9 / 11 : ℝ≥0) + 2 / 11 = 1).trans_le (by simpa using hsdh2))
  · exact le_of_add_le_add_right (a := (1 : ℝ≥0) / 10 + 2 / 11)
      ((by norm_num : (79 / 110 : ℝ≥0) + (1 / 10 + 2 / 11) = 1).trans_le
        (by simpa [add_assoc] using hsdhAll))

/-- Negative boundary: `replayForger11` is rejected with probability `1` by both `fullSufCmaGame`
and `fullEufCmaGame`. -/
theorem replayForger11_succProb_zero :
    Game.succProbability (fullSufCmaGame primePairing d11 replayForger11) = 0 ∧
    Game.succProbability (fullEufCmaGame primePairing d11 replayForger11) = 0 := by
  have hsuf : Game.succProbability (fullSufCmaGame primePairing d11 replayForger11) = 0 := by
    rw [Game.succProbability]
    suffices h : fullSufCmaGame primePairing d11 replayForger11 true = 0 by simp [h]
    let _ : Inhabited (FullSig (ZMod 11) 11) := ⟨⟨0, 0⟩⟩
    unfold fullSufCmaGame
    dsimp only
    rw [eval_forgeExperiment_eq]
    simp only [fullScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map]
    refine bind_eq_zero_of_support _ _ fun γ _ => bind_eq_zero_of_support _ _ fun x _ =>
      bind_eq_zero_of_support _ _ fun y _ => ?_
    dsimp only [replayForger11]
    unfold Signer.ofSign
    rw [ProbOracleComp.runLogWith_some, eval_runLog_query_pure, PMF.bind_bind]
    refine bind_eq_zero_of_support _ _ fun s₁ _ => ?_
    simp [freshPair, PMF.pure_apply]
  have heuf : ∀ (P : PairingGroupFamily) (desc : P.G₀.Desc)
      (A : Signature.Forger (FullPublicKey P desc) (ZMod (P.G₀.order desc))
        (FullSig (P.G₀.Carrier desc) (P.G₀.order desc))),
      Game.succProbability (fullEufCmaGame P desc A) ≤
        Game.succProbability (fullSufCmaGame P desc A) := fun P desc A => by
    let _ : Inhabited (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := ⟨⟨0, 0⟩⟩
    exact (fullScheme P desc).succProbability_eufCmaExperiment_le A
  exact ⟨hsuf, le_antisymm ((heuf primePairing d11 replayForger11).trans hsuf.le) zero_le⟩

/-! ### Word-level boundary and `FullForger.IsPPT` witnesses (external `module` check) -/

/-- Non-canonical salts (`s.salt ≥ q`) are rejected by `fullVerifyWord`, blocking modular salt
malleability in `FullSUFCMA`. -/
example (P : DecodablePairingGroupFamily)
    (pk : FullPublicKeyWord P.toPairingGroupFamily) (m : ℕ) (s : FullSigWord) :
    fullVerifyWord P pk m ⟨s.sigWord, s.salt + P.G₀.order pk.desc⟩ = false := by
  simp [fullVerifyWord]

/-- Non-canonical `G₀` words (`P.isElem₀ = false`) are rejected by `fullVerifyWord`. -/
example (P : DecodablePairingGroupFamily)
    (pk : FullPublicKeyWord P.toPairingGroupFamily) (m : ℕ) (s : FullSigWord)
    (hbad : P.isElem₀ (pk.desc, s.sigWord) = false) :
    fullVerifyWord P pk m s = false := by
  simp [fullVerifyWord, hbad]

/-- Non-trivial input-reading adaptive `FullForger`: reads `(n, pk)`, queries the signing oracle
on `encNat (P.G₀.order pk.desc % (n + 1))`, and forms its candidate forgery from `(n, pk, reply)`.
-/
private def inputReadingFullForger (P : PairingGroupFamily) : FullForger P :=
  fun n pk => do
    let reply ← List.take (pk.g₀Word.length + 1) <$>
      ProbOracleComp.query ((), Turing.MultiTapeTM.encNat (P.G₀.order pk.desc % (n + 1)))
    return (n + pk.uWord.length, ⟨reply, pk.vWord.length⟩)

/-- Non-vacuity witness for `FullForger.IsPPT` on `inputReadingFullForger`. -/
private theorem inputReadingFullForger_isPPT (P : PairingGroupFamily) :
    (inputReadingFullForger P).IsPPT := by
  rw [FullForger.IsPPT]
  realize_ppt [inputReadingFullForger]

/-- External-`module` instantiation of `isPPT_fullType1QSDHAdversary` on the non-trivial adaptive
forger `inputReadingFullForger`. -/
private theorem fullType1QSDHAdversary_inputReadingFullForger_isPPT (P : PairingGroupFamily) :
    QSDHAdversary.IsPPT
      (fullType1QSDHAdversary P (fun n => n + 2) (inputReadingFullForger P)) :=
  isPPT_fullType1QSDHAdversary P (by realize_ppt) (inputReadingFullForger_isPPT P)

/-- External-`module` instantiation of `isPPT_fullType2QSDHAdversary` on the non-trivial adaptive
forger `inputReadingFullForger`. -/
private theorem fullType2QSDHAdversary_inputReadingFullForger_isPPT
    (P : DecodablePairingGroupFamily) :
    QSDHAdversary.IsPPT
      (fullType2QSDHAdversary P (fun n => n + 2)
        (inputReadingFullForger P.toPairingGroupFamily)) :=
  isPPT_fullType2QSDHAdversary P (by realize_ppt)
    (inputReadingFullForger_isPPT P.toPairingGroupFamily)

/-- External-`module` instantiation of `QSDHHard.fullSufCma` and `QSDHHard.fullEufCma` on
`inputReadingFullForger`. -/
private theorem inputReadingFullForger_fullSufCma_and_fullEufCma_negligible
    (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    Negligible (fun n =>
        Game.succProbability (fullSufCmaWordGame P setup
          (inputReadingFullForger P.toPairingGroupFamily) n)) ∧
      Negligible (fun n =>
        Game.succProbability (fullEufCmaWordGame P setup
          (inputReadingFullForger P.toPairingGroupFamily) n)) :=
  ⟨QSDHHard.fullSufCma P setup hqsdh hsetup _ (inputReadingFullForger_isPPT P.toPairingGroupFamily),
    QSDHHard.fullEufCma P setup hqsdh hsetup _
      (inputReadingFullForger_isPPT P.toPairingGroupFamily)⟩

end CslibFrontierTests.Crypto.BonehBoyenFullAdaptive

end BonehBoyenFullAdaptiveSection

/-! ## BatchVerify -/

section BatchVerifySection

namespace CslibFrontierTests.Crypto.BatchVerify

open Cslib.Crypto.Protocols.BatchVerify
open Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Computable unit constructor for `(ZMod 23)ˣ` with explicit inverse `b`. -/
def mkUnit23 (a b : ZMod 23) (hab : a * b = 1 := by decide)
    (hba : b * a = 1 := by decide) : (ZMod 23)ˣ :=
  Units.mk a b hab hba

/-- Valid `m = 2` batch over `ZMod 7`. -/
def z7Valid : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 5

/-- Single-invalid `m = 2` LHS over `ZMod 7` (differs at index `0`). -/
def z7BadLhs : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 5

/-- Two-invalid cancelling `m = 2` LHS over `ZMod 7` (discrepancies `2` and `-2`). -/
def z7CancelLhs : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 4

/-- Two-invalid cancelling `m = 2` RHS over `ZMod 7`. -/
def z7CancelRhs : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 6

/-- All-ones scalar pair over `ZMod 7`. -/
def z7Ones : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 1

/-- Linearly independent discrepancies in `ZMod 7 × ZMod 7` (`m = 2`). -/
def z7ProdLhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- Zero RHS in `ZMod 7 × ZMod 7` (`m = 2`). -/
def z7ProdRhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (0, 0)
  | 1 => (0, 0)

/-- Discrepancies on one line of `ZMod 7 × ZMod 7` (`m = 2`), against `z7ProdRhs`. -/
def z7LineLhs : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | 1 => (2, 0)

/-- Honest 2-signature Schnorr batch over `ZMod 7` (`g = 3`, secrets `2, 4`, nonces `1, 3`). -/
def schnorrOk7 : Fin 2 → SchnorrEntry 7 (ZMod 7)
  | 0 => ⟨6, 3, 5, 4⟩
  | 1 => ⟨5, 2, 2, 4⟩

/-- Forged 2-signature Schnorr batch over `ZMod 7` (second response tampered from `4` to `5`). -/
def schnorrBad7 : Fin 2 → SchnorrEntry 7 (ZMod 7)
  | 0 => ⟨6, 3, 5, 4⟩
  | 1 => ⟨5, 2, 2, 5⟩

/-- Multiplication bilinear pairing `ZMod 7 →ₗ ZMod 7 →ₗ ZMod 7`. -/
def mulPair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 :=
  LinearMap.mul (ZMod 7) (ZMod 7)

/-- Shared-key BLS-style signatures over `ZMod 7` (`g₂ = 2`, `sk = 5`, `pk = 3`). -/
def blsSigsOk7 : Fin 2 → ZMod 7
  | 0 => 6
  | 1 => 2

/-- Forged shared-key signatures over `ZMod 7` (second signature tampered from `2` to `3`). -/
def blsSigsBad7 : Fin 2 → ZMod 7
  | 0 => 6
  | 1 => 3

/-- Message hashes over `ZMod 7` matching `blsSigsOk7`. -/
def blsHashes7 : Fin 2 → ZMod 7
  | 0 => 4
  | 1 => 6

/-- Schnorr batch over `ZMod 7 × ZMod 7` with `g = (1, 0)`: two invalid entries whose
discrepancies `(1, 0)` and `(0, -1)` are linearly independent. -/
def schnorrPairBad7 : Fin 2 → SchnorrEntry 7 (ZMod 7 × ZMod 7)
  | 0 => ⟨(2, 0), (1, 0), 3, 1⟩
  | 1 => ⟨(2, 0), (0, 1), 0, 0⟩

/-- Honest multi-key pairing batch over `ZMod 7` (`g₂ = 2`, secret keys `5` and `4`, public keys
`3` and `1`). -/
def pairOk7 : Fin 2 → PairingEntry (ZMod 7) (ZMod 7)
  | 0 => ⟨6, 4, 3⟩
  | 1 => ⟨3, 6, 1⟩

/-- Forged multi-key pairing batch over `ZMod 7` (second signature tampered from `3` to `4`). -/
def pairBad7 : Fin 2 → PairingEntry (ZMod 7) (ZMod 7)
  | 0 => ⟨6, 4, 3⟩
  | 1 => ⟨4, 6, 1⟩

/-- Single-invalid `m = 2` LHS in `(ZMod 23)ˣ` (`[2, 3]`, where `orderOf 2 = 11`). -/
def u23SingleLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 3 8

/-- Single-invalid `m = 2` RHS in `(ZMod 23)ˣ` (`[1, 3]`). -/
def u23SingleRhs : Fin 2 → (ZMod 23)ˣ
  | 0 => 1
  | 1 => mkUnit23 3 8

/-- Two-invalid non-tight LHS `[2, 4]` in `(ZMod 23)ˣ`. -/
def u23TwoLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 4 6

/-- Tight inverse-discrepancy LHS `[2, 12]` in `(ZMod 23)ˣ` (`2 * 12 = 1`). -/
def u23TightLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12
  | 1 => mkUnit23 12 2

/-- Order-`2` discrepancy LHS `[-1, 1]` (`[22, 1]`) in `(ZMod 23)ˣ`. -/
def u23NegOneLhs : Fin 2 → (ZMod 23)ˣ
  | 0 => mkUnit23 22 22
  | 1 => 1

/-- Identity `m = 2` RHS `[1, 1]` in `(ZMod 23)ˣ`. -/
def u23OneRhs : Fin 2 → (ZMod 23)ˣ
  | 0 => 1
  | 1 => 1

/-- Singleton `[2]` in `(ZMod 23)ˣ` for `m = 1` positive-exponent check. -/
def u23OneElemLhs : Fin 1 → (ZMod 23)ˣ
  | 0 => mkUnit23 2 12

/-- Singleton `[1]` in `(ZMod 23)ˣ`. -/
def u23OneElemRhs : Fin 1 → (ZMod 23)ˣ
  | 0 => 1

/-- Composite `ZMod 6` zero-divisor singleton `[3]`. -/
def z6BadLhs : Fin 1 → ZMod 6
  | 0 => 3

/-- Composite `ZMod 6` zero singleton `[0]`. -/
def z6ZeroRhs : Fin 1 → ZMod 6
  | 0 => 0

/-- Additive `ZMod 7` exact counts (`49` valid, `7` invalid), 2D strict inequality (`1 < 7`) and
collinear `7` count, and exact `PMF` probability `(7 : ℝ≥0∞)⁻¹`. -/
theorem batchAdd_zmod7_and_2d_contrast :
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7Valid z7Valid).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7BadLhs z7Valid).card = 7 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7ProdLhs z7ProdRhs).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 => batchCheckAdd s z7LineLhs z7ProdRhs).card = 7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchCheckAdd s z7BadLhs z7Valid)) true = (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact eval_batchCheckAdd_eq_inv_q (ZMod.card 7) ⟨0, by decide⟩

/-- Concrete batch Schnorr (full-scalar, 2D independent `ZMod 7 × ZMod 7`, and small-exponent
`L = 4`) and shared-key bilinear-pairing counts over `ZMod 7` (`49`/`16` honest, `7`/`4`/`1`
forged, exact `PMF` equality `(7 : ℝ≥0∞)⁻¹`). -/
theorem batch_schnorr_and_pairing_zmod7 :
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr (3 : ZMod 7) s schnorrOk7).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr (3 : ZMod 7) s schnorrBad7).card = 7 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifySchnorr ((1, 0) : ZMod 7 × ZMod 7) s schnorrPairBad7).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchVerifySchnorrSmall (3 : ZMod 7) s schnorrOk7).card = 16 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchVerifySchnorrSmall (3 : ZMod 7) s schnorrBad7).card = 4 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairingShared mulPair7 (2 : ZMod 7) (3 : ZMod 7) s blsSigsOk7 blsHashes7).card =
        49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairingShared mulPair7 (2 : ZMod 7) (3 : ZMod 7) s blsSigsBad7 blsHashes7).card =
        7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchVerifyPairingShared mulPair7 2 3 s blsSigsBad7 blsHashes7)) true =
        (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact eval_batchVerifyPairingShared_eq_inv_q (ZMod.card 7) mulPair7 2 3 ⟨1, by decide⟩

/-- Multi-key pairing batch over `ZMod 7`: both honest entries are valid and pass all `49` scalar
pairs; the forged batch passes exactly `7`, with `PMF` value `(7 : ℝ≥0∞)⁻¹`. -/
theorem batch_pairing_multiKey_zmod7 :
    (∀ i, (pairOk7 i).valid mulPair7 2) ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairing mulPair7 (2 : ZMod 7) s pairOk7).card = 49 ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchVerifyPairing mulPair7 (2 : ZMod 7) s pairBad7).card = 7 ∧
    ((PMF.uniformOfFintype (Fin 2 → ZMod 7)).map fun s =>
      decide (batchVerifyPairing mulPair7 2 s pairBad7)) true = (7 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact eval_batchVerifyPairing_eq_inv_q (ZMod.card 7) mulPair7 2 ⟨1, by decide⟩

/-- The element `2` has order `11` in `(ZMod 23)ˣ`. -/
theorem orderOf_two_zmod23 : orderOf (mkUnit23 2 12) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- `NoSmallOrder` from its criteria: `2` in `(ZMod 23)ˣ` satisfies `NoSmallOrder 11` (by its
order, and by the prime divisors of its order) and not `NoSmallOrder 12`; in the prime-order group
`Multiplicative (ZMod 7)` the element `3` satisfies `NoSmallOrder 7`. -/
theorem noSmallOrder_criteria :
    NoSmallOrder 11 (mkUnit23 2 12) ∧ ¬ NoSmallOrder 12 (mkUnit23 2 12) ∧
    NoSmallOrder 7 (Multiplicative.ofAdd (3 : ZMod 7)) := by
  refine ⟨noSmallOrder_of_minFac (by decide) fun _ p hp hdvd => ?_, fun h => ?_,
    noSmallOrder_of_prime_card (by rw [Fintype.card_multiplicative, ZMod.card]) le_rfl
      (by decide)⟩
  · rw [orderOf_two_zmod23] at hdvd
    exact ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd).ge
  · have h' := noSmallOrder_iff.mp h
    rw [orderOf_two_zmod23] at h'
    omega

/-- Infinite-order positive witness and identity negative witness for `NoSmallOrder`:
`noSmallOrder_of_minFac` applies non-vacuously to `Multiplicative.ofAdd (1 : ℤ)` at `L = 3`,
while `1 : Multiplicative ℤ` fails `NoSmallOrder 2`. -/
private example :
    NoSmallOrder 3 (Multiplicative.ofAdd (1 : ℤ)) ∧
      ¬ NoSmallOrder 2 (1 : Multiplicative ℤ) := by
  have hord0 : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 := by
    by_contra h0
    have hpow := pow_orderOf_eq_one (Multiplicative.ofAdd (1 : ℤ))
    have hzero : (orderOf (Multiplicative.ofAdd (1 : ℤ)) : ℤ) = 0 := by
      simpa using congrArg Multiplicative.toAdd hpow
    exact h0 (Int.natCast_eq_zero.mp hzero)
  refine ⟨noSmallOrder_of_minFac (by decide) fun h0 => absurd hord0 h0, fun h => ?_⟩
  exact h 1 (by decide) (by decide) (pow_one _)

/-- Multiplicative small-exponent tests in `(ZMod 23)ˣ` (`L = 4 = 2 ^ 2`, `m = 2`, `16` pairs):
order-`11` discrepancy passes `4`, `1`, and tight `4` pairs; positive exponents pass `0 / 4` at
`m = 1` and `4 / 16` at `m = 2`; `eval_batchCheckMul_le_inv` at `L = 2 ^ 2` bounds `u23SingleLhs`
by `4⁻¹`. -/
theorem batchMul_zmod23_small_exponent :
    NoSmallOrder 5 (mkUnit23 2 12) ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23SingleLhs u23SingleRhs).card = 4 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23TwoLhs u23OneRhs).card = 1 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23TightLhs u23OneRhs).card = 4 ∧
    (Finset.univ.filter fun s : Fin 1 → Fin 4 =>
      batchCheckMulPos s u23OneElemLhs u23OneElemRhs).card = 0 ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMulPos s u23TightLhs u23OneRhs).card = 4 ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin (2 ^ 2))).map fun s =>
      decide (batchCheckMul s u23SingleLhs u23SingleRhs)) true ≤ ((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hord5 : NoSmallOrder 5 (mkUnit23 2 12) := by
    intro d hdPos hdLt
    interval_cases d <;> decide
  have hord4 : NoSmallOrder (2 ^ 2) (u23SingleLhs 0 * (u23SingleRhs 0)⁻¹) := by
    intro d hdPos hdLt
    interval_cases d <;> decide
  exact ⟨hord5, by decide, by decide, by decide, by decide, by decide,
    eval_batchCheckMul_le_inv (L := 2 ^ 2) ⟨0, hord4⟩⟩

/-- Negative boundary witnesses:
* Order-`2` discrepancy `22 = -1` in `(ZMod 23)ˣ` breaks `NoSmallOrder 4` and passes
  `8 / 16 > 1 / 4`.
* Composite `ZMod 6` zero divisor `3` passes `3 / 6 > 1 / 6` at `m = 1`.
* Unrandomized cancellation: `z7Ones = ![1, 1]` accepts two individually invalid claims `(3, 4)` vs
  `(1, 6)` over `ZMod 7` (`batchCheckAdd` still passes only `7 / 49` scalar pairs overall). -/
theorem batch_negative_boundaries :
    ¬ NoSmallOrder 4 (mkUnit23 22 22) ∧
    (Finset.univ.filter fun s : Fin 2 → Fin 4 =>
      batchCheckMul s u23NegOneLhs u23OneRhs).card = 8 ∧
    (Finset.univ.filter fun s : Fin 1 → ZMod 6 =>
      batchCheckAdd s z6BadLhs z6ZeroRhs).card = 3 ∧
    z7CancelLhs 0 ≠ z7CancelRhs 0 ∧
    z7CancelLhs 1 ≠ z7CancelRhs 1 ∧
    batchCheckAdd z7Ones z7CancelLhs z7CancelRhs ∧
    (Finset.univ.filter fun s : Fin 2 → ZMod 7 =>
      batchCheckAdd s z7CancelLhs z7CancelRhs).card = 7 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  exact h 2 (by omega) (by omega) (by decide)

/-! ### Word-level Schnorr (`d23`) and shared-PK BLS (`d7`) batch verification & nonvacuity -/

section WordBatchVerify

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private def schnorrEntry23 (pk msg : List Bool) (r s : ℕ) : WordSchnorrBatchEntry :=
  ⟨pk, msg, encProd encBits encBits (r.bits, s.bits)⟩

-- Valid 2-entry `d23` Schnorr batch, forged response, and non-canonical `pk`/`R` rejections.
private example :
    let pk := (8 : ℕ).bits
    let e₀ := schnorrEntry23 pk [false] 4 5
    let e₁ := schnorrEntry23 pk [true] 16 10
    let eBadZ := schnorrEntry23 pk [true] 16 9
    let ePadR : WordSchnorrBatchEntry :=
      ⟨pk, [false], encProd encBits encBits ((4 : ℕ).bits ++ [false], (5 : ℕ).bits)⟩
    schnorrDecodableGroups.batchSchnorrCheck d23 [e₀, e₁]
      [(1 : ℕ).bits, (2 : ℕ).bits] [1, 3] = true ∧
    schnorrDecodableGroups.batchSchnorrCheck d23 [e₀, eBadZ]
      [(1 : ℕ).bits, (2 : ℕ).bits] [1, 3] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23
      [schnorrEntry23 [] [false] 4 5] [(1 : ℕ).bits] [1] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23
      [schnorrEntry23 (5 : ℕ).bits [false] 4 5] [(1 : ℕ).bits] [1] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23
      [schnorrEntry23 (24 : ℕ).bits [false] 4 5] [(1 : ℕ).bits] [1] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23
      [schnorrEntry23 ((8 : ℕ).bits ++ [false]) [false] 4 5] [(1 : ℕ).bits] [1] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23
      [schnorrEntry23 pk [false] 5 5] [(1 : ℕ).bits] [1] = false ∧
    schnorrDecodableGroups.batchSchnorrCheck d23 [ePadR] [(1 : ℕ).bits] [1] = false := by
  simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, schnorrDecodableGroups_isElem]
  decide

private instance instFintypePrimeCarrier (p : PrimeDesc) :
    Fintype (primeDecodablePairing.G₀.Carrier p) :=
  @ZMod.fintype p.val ⟨p.property.ne_zero⟩

-- Valid shared-PK BLS batch on `d7` (`sk = pk = 5`, hashes `[4, 6]`, sigs `[6, 2]`).
private example :
    let pk := (5 : ℕ).bits
    let e₀ : WordBLSBatchEntry := ⟨[false], (6 : ℕ).bits⟩
    let e₁ : WordBLSBatchEntry := ⟨[true], (2 : ℕ).bits⟩
    primeDecodablePairing.batchBLSCheckShared d7 pk [e₀, e₁]
      [(4 : ℕ).bits, (6 : ℕ).bits] [1, 3] = true := by
  let e₀ : WordBLSBatchEntry := ⟨[false], (6 : ℕ).bits⟩
  let e₁ : WordBLSBatchEntry := ⟨[true], (2 : ℕ).bits⟩
  have hval : ∀ k : ℕ, k < 7 → ((k : ZMod 7).val).bits = k.bits := fun k hk => by
    rw [ZMod.val_natCast_of_lt hk]
  have h := primeDecodablePairing.batchBLSCheckShared_of_forall_verify d7 (5 : ZMod 7) [e₀, e₁]
    (fun i => match i with | 0 => (4 : ZMod 7) | 1 => (6 : ZMod 7)) [1, 3] rfl (fun i => by
      fin_cases i
      · refine ⟨by decide, ?_⟩
        simp only [primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
          primeDecodableFields, primeFields, PrimeOrderGroupFamily.self,
          Fin.getElem_fin, List.getElem_cons_zero, e₀, e₁]
        have : ZMod.val (4 : ZMod 7) = 4 := by decide
        have : ZMod.val (5 : ZMod 7) = 5 := by decide
        have : ZMod.val (1 : ZMod 7) = 1 := by decide
        simp only [*]
        decide
      · refine ⟨by decide, ?_⟩
        simp only [primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable,
          primeDecodableFields, primeFields, PrimeOrderGroupFamily.self,
          Fin.getElem_fin, List.length_singleton, List.getElem_cons_succ, List.getElem_cons_zero,
          e₀, e₁]
        have : ZMod.val (6 : ZMod 7) = 6 := by decide
        have : ZMod.val (5 : ZMod 7) = 5 := by decide
        have : ZMod.val (1 : ZMod 7) = 1 := by decide
        simp only [*]
        decide)
  have hpk : primeDecodablePairing.G₁.encode d7 (5 : ZMod 7) = (5 : ℕ).bits := hval 5 (by norm_num)
  have hhs : (List.ofFn fun i : Fin [e₀, e₁].length =>
      primeDecodablePairing.G₀.encode d7
        (match i with | 0 => (4 : ZMod 7) | 1 => (6 : ZMod 7))) =
      [(4 : ℕ).bits, (6 : ℕ).bits] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    match i with
    | 0 =>
      simpa [primeDecodablePairing, primeDecodableFields, primeFields] using hval 4 (by norm_num)
    | 1 =>
      simpa [primeDecodablePairing, primeDecodableFields, primeFields] using hval 6 (by norm_num)
    | n + 2 => simp at hi
  rw [hpk, hhs] at h
  exact h

-- Negative shared-PK BLS checks on `d7`: forged sig and non-canonical sigs/hashes.
private example :
    let pk := (5 : ℕ).bits
    let e₀ : WordBLSBatchEntry := ⟨[false], (6 : ℕ).bits⟩
    let eBadSig : WordBLSBatchEntry := ⟨[true], (3 : ℕ).bits⟩
    primeDecodablePairing.batchBLSCheckShared d7 pk [e₀, eBadSig]
      [(4 : ℕ).bits, (6 : ℕ).bits] [1, 3] = false ∧
    primeDecodablePairing.batchBLSCheckShared d7 pk [⟨[true], (7 : ℕ).bits⟩]
      [(6 : ℕ).bits] [1] = false ∧
    primeDecodablePairing.batchBLSCheckShared d7 pk [⟨[true], (6 : ℕ).bits ++ [false]⟩]
      [(6 : ℕ).bits] [1] = false ∧
    primeDecodablePairing.batchBLSCheckShared d7 pk [e₀] [(7 : ℕ).bits] [1] = false ∧
    primeDecodablePairing.batchBLSCheckShared d7 pk [e₀]
      [(4 : ℕ).bits ++ [false]] [1] = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    let e₀ : WordBLSBatchEntry := ⟨[false], (6 : ℕ).bits⟩
    let eBadSig : WordBLSBatchEntry := ⟨[true], (3 : ℕ).bits⟩
    have hval : ∀ k : ℕ, k < 7 → primeDecodablePairing.G₀.encode d7 (k : ZMod 7) = k.bits :=
      fun k hk => by
        change ((k : ZMod 7).val).bits = k.bits
        rw [ZMod.val_natCast_of_lt hk]
    have hiff := primeDecodablePairing.batchBLSCheckShared_iff_batchVerifyPairingShared d7
      (5 : ZMod 7) [e₀, eBadSig] [(4 : ℕ).bits, (6 : ℕ).bits] [1, 3] rfl rfl
      (fun i => match i with | 0 => (6 : ZMod 7) | 1 => (3 : ZMod 7))
      (fun i => match i with | 0 => (4 : ZMod 7) | 1 => (6 : ZMod 7))
      (fun i => by fin_cases i <;> exact hval _ (by norm_num))
      (fun i => by fin_cases i <;> exact hval _ (by norm_num))
    have hpair := hiff.mp h
    simp only [batchVerifyPairingShared, Fin.getElem_fin, Fin.val_cast,
      primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable] at hpair
    revert hpair
    decide
  · have hbad : primeDecodablePairing.isElem₀ (d7, (7 : ℕ).bits) = false := by decide
    simp [DecodablePairingGroupFamily.batchBLSCheckShared, hbad]
  · have hbad : primeDecodablePairing.isElem₀ (d7, (6 : ℕ).bits ++ [false]) = false := by decide
    simp [DecodablePairingGroupFamily.batchBLSCheckShared, hbad]
  · have hbad : primeDecodablePairing.isElem₀ (d7, (7 : ℕ).bits) = false := by decide
    simp [DecodablePairingGroupFamily.batchBLSCheckShared, hbad]
  · have hbad : primeDecodablePairing.isElem₀ (d7, (4 : ℕ).bits ++ [false]) = false := by decide
    simp [DecodablePairingGroupFamily.batchBLSCheckShared, hbad]

private theorem nine_div_112_le_of_uniform_zero {α : Type} [Fintype α] [Nonempty α] {n : ℕ}
    (hcard : Fintype.card α = 7) {sample : ProbComp ℕ} {f : ℕ → α} (k : α → Game)
    (hadv : Game.advantage ((ProbComp.eval sample).bind fun s => k (f s))
      ((PMF.uniformOfFintype α).bind k) ≤ 1 / 2 ^ n)
    (hn : 4 ≤ n) (a0 : α) (hk0 : k a0 = PMF.pure true) :
    (9 / 112 : ℝ≥0) ≤ Game.succProbability ((ProbComp.eval sample).bind fun s => k (f s)) := by
  have hunif : (1 / 7 : ℝ≥0) ≤ Game.succProbability ((PMF.uniformOfFintype α).bind k) := by
    have hle : (7 : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype α).bind k) true := by
      rw [PMF.bind_apply]
      have hterm : (7 : ℝ≥0∞)⁻¹ ≤ (PMF.uniformOfFintype α a0) * (k a0) true := by
        simp [PMF.uniformOfFintype_apply, hcard, hk0]
      exact hterm.trans (le_tsum (fun a => (PMF.uniformOfFintype α a) * (k a) true) a0)
    have htop : ((PMF.uniformOfFintype α).bind k) true ≠ ⊤ := PMF.apply_ne_top _ _
    have hnn := ENNReal.toNNReal_mono htop hle
    simpa [Game.succProbability, one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using hnn
  have hpow : (1 / 2 ^ n : ℝ) ≤ 1 / 16 := by
    have h16 : (16 : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn : 2 ^ 4 ≤ 2 ^ n)
    simpa [one_div] using inv_anti₀ (by norm_num) h16
  have hadvR : |((Game.succProbability ((ProbComp.eval sample).bind fun s => k (f s))) : ℝ) -
      Game.succProbability ((PMF.uniformOfFintype α).bind k)| ≤ 1 / 16 := by
    rw [← Game.coe_advantage]
    exact (NNReal.coe_mono hadv).trans (by simpa using hpow)
  have hunifR : (1 / 7 : ℝ) ≤ Game.succProbability ((PMF.uniformOfFintype α).bind k) := by
    exact_mod_cast hunif
  have h9 : ((9 / 112 : ℝ≥0) : ℝ) = 9 / 112 := by norm_num
  rw [← NNReal.coe_le_coe, h9]
  linarith [(abs_le.mp hadvR).1]

/-- Unconditional nonvacuity witness on fixed small group `d7`: an explicit uniform oracle-PPT
batch forger breaks `batchSchnorrSmallGame` with probability at least `9 / 112` for `n ≥ 4`. -/
theorem exists_ppt_breaking_batchSchnorrSmall_d7 :
    ∃ A : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry),
      IsOraclePPT (encList encWordSchnorrBatchEntry) A ∧
      ¬ Negligible fun n => Game.succProbability
        (primeDecodableFields.batchSchnorrSmallGame n d7 1 1 (A n)) := by
  refine ⟨batchSchnorrZeroSigForger [] [true], isOraclePPT_batchSchnorrZeroSigForger [] [true],
    not_negligible_of_eventually_ge (c := 9 / 112) (by norm_num)
      (Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)⟩
  let k : ZMod (primeDecodableFields.order d7) → Game := fun α =>
    let pk := primeDecodableFields.encode d7 (α • primeDecodableFields.generator d7)
    let entries : List WordSchnorrBatchEntry := [⟨pk, [true], encProd encBits encBits ([], [])⟩]
    (ProbOracleComp.runWith
      (fun q st => PMF.map (Prod.map List.ofFn id)
        ((Protocols.ROMSignature.oracle (BitString 1) q.2).run st))
      (primeDecodableFields.batchVerifySchnorrWordSmall d7 1 1 entries) []).bind fun res =>
        PMF.pure ((res.1 && entries.all fun e => e.pk == pk) &&
          entries.any fun e => !([] : List (List Bool)).contains e.msg)
  have heq : primeDecodableFields.batchSchnorrSmallGame n d7 1 1
        (batchSchnorrZeroSigForger [] [true] n) =
      (ProbComp.eval (primeDecodableFields.sampleExp n d7)).bind fun s => k (s : ZMod _) := by
    simp only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame, batchSchnorrZeroSigForger,
      runLoggedForger, Protocols.ROMSignature.routeWordProgram,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_map, runWith_norm, pmf_norm]
    rfl
  rw [heq]
  have hk0 : k 0 = PMF.pure true := by
    have hchk : ∀ c w : List Bool,
        primeDecodableFields.batchSchnorrCheck d7
          [⟨[], [true], encProd encBits encBits ([], [])⟩] [c] [ofBits w] = true := fun c w => by
      have h0elem : primeDecodableFields.isElem (d7, []) = true := by decide
      have h0 : (ZMod.val (0 : ZMod 7)).bits = [] := by simp [ZMod.val_zero]
      have hsmul0 : ∀ a, primeSMul (d7, a, []) = [] := fun a => by
        simpa only [primeDecodableFields, primeFields, smul_zero, h0] using
          primeDecodableFields.smul_encode d7 a (0 : ZMod 7)
      have hadd0 : primeAdd (d7, [], []) = [] := by
        simpa only [primeDecodableFields, primeFields, add_zero, h0] using
          primeDecodableFields.add_encode d7 (0 : ZMod 7) (0 : ZMod 7)
      have hsmulG : primeSMul (d7, 0, (ZMod.val (1 : ZMod 7)).bits) = [] := by
        simpa only [primeDecodableFields, primeFields, Nat.cast_zero, zero_smul, h0] using
          primeDecodableFields.smul_encode d7 0 (1 : ZMod 7)
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, h0elem, List.zip_cons_cons,
        List.zip_nil_right, List.length_singleton, decide_true, List.all_cons, List.all_nil,
        Bool.and_self, Bool.true_and, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      change (primeSMul (d7, 0, (ZMod.val (1 : ZMod 7)).bits) ==
        primeAdd (d7, [], primeAdd (d7, primeSMul (d7, ofBits w, []),
          primeSMul (d7, ofBits w * ofBits c % 7, [])))) = true
      simp only [hsmulG, hsmul0, hadd0, beq_self_eq_true]
    have hbz : (0 : ℕ).bits = [] := rfl
    dsimp only [k]
    simp only [DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall, zero_smul, ZMod.val_zero,
      hbz, List.length_singleton, OracleComp.replicate, List.replicate_succ, List.replicate_zero,
      List.mapM_cons, List.mapM_nil, runWith_norm, pmf_norm, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.contains_nil, Bool.not_false,
      Bool.and_true, Bool.or_false, beq_self_eq_true, hchk, PMF.bind_const]
  exact nine_div_112_le_of_uniform_zero (ZMod.card 7) k
    (primeDecodableFields.advantage_bind_sampleExp_le n d7 k) hn 0 hk0

/-- Unconditional nonvacuity witness on fixed small group `d7`: an explicit uniform oracle-PPT
batch forger breaks `batchBLSGame` with probability at least `9 / 112` for `n ≥ 4`. -/
theorem exists_ppt_breaking_batchBLS_d7 :
    ∃ A : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry),
      IsOraclePPT (encList encWordBLSBatchEntry) A ∧
      ¬ Negligible fun n => Game.succProbability
        (primeDecodablePairing.batchBLSGame n d7 3 (A n)) := by
  refine ⟨batchBLSZeroSigForger [] [true], isOraclePPT_batchBLSZeroSigForger [] [true],
    not_negligible_of_eventually_ge (c := 9 / 112) (by norm_num)
      (Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)⟩
  let k : ZMod (primeDecodablePairing.G₁.toFamily.order d7) → Game := fun α =>
    let pk := primeDecodablePairing.G₁.toFamily.encode d7
      (α • primeDecodablePairing.G₁.toFamily.generator d7)
    let entries : List WordBLSBatchEntry := [⟨[true], []⟩]
    (ProbOracleComp.runWith
      (fun q st => PMF.map (Prod.map (primeDecodablePairing.G₀.encode d7) id)
        ((Protocols.ROMSignature.oracle (primeDecodablePairing.G₀.Carrier d7) q.2).run st))
      (primeDecodablePairing.batchVerifyBLSWordShared n d7 3 pk entries) []).bind fun res =>
        PMF.pure (res.1 && entries.any fun e => !([] : List (List Bool)).contains e.msg)
  have heq : primeDecodablePairing.batchBLSGame n d7 3 (batchBLSZeroSigForger [] [true] n) =
      (ProbComp.eval (primeDecodablePairing.G₁.toFamily.sampleExp n d7)).bind
        fun s => k (s : ZMod _) := by
    simp only [DecodablePairingGroupFamily.batchBLSGame, batchBLSZeroSigForger, runLoggedForger,
      Protocols.ROMSignature.routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, runWith_norm, pmf_norm]
    rfl
  rw [heq]
  have hk0 : k 0 = PMF.pure true := by
    have hchk : ∀ (h : primeDecodablePairing.G₀.Carrier d7) (w : ℕ),
        primeDecodablePairing.batchBLSCheckShared d7 []
          [⟨[true], []⟩] [List.take 3 (primeDecodablePairing.G₀.encode d7 h)] [w] = true := by
      intro h w
      let h' : ZMod d7.val := h
      have hlen : (primeDecodablePairing.G₀.encode d7 h).length ≤ 3 := by
        have hsz : h'.val.size ≤ 3 :=
          Nat.size_le.mpr (lt_of_lt_of_le (ZMod.val_lt h') (by norm_num))
        simpa [h', Nat.size_eq_bits_len] using hsz
      rw [List.take_of_length_le hlen]
      have his : primeDecodablePairing.isElem₀ (d7, primeDecodablePairing.G₀.encode d7 h) = true :=
        congrArg Option.isSome (primeDecodablePairing.toDecodableG₀.decode_encode d7 h)
      have h0elem : primeDecodablePairing.isElem₀ (d7, []) = true := by decide
      have h0 : (ZMod.val (0 : ZMod 7)).bits = [] := by simp [ZMod.val_zero]
      have hsmul0 : primeSMul (d7, w, []) = [] := by
        simpa only [primeDecodableFields, primeFields, smul_zero, h0] using
          primeDecodableFields.smul_encode d7 w (0 : ZMod 7)
      have hadd0 : primeAdd (d7, [], []) = [] := by
        simpa only [primeDecodableFields, primeFields, add_zero, h0] using
          primeDecodableFields.add_encode d7 (0 : ZMod 7) (0 : ZMod 7)
      simp [DecodablePairingGroupFamily.batchBLSCheckShared, his, h0elem,
        show ofBits [] = 0 from rfl, show (0 : ℕ).bits = [] from rfl, primePairEncoded,
        ofBits_bits, hsmul0, hadd0]
    have hbz : (0 : ℕ).bits = [] := rfl
    dsimp only [k]
    simp only [DecodablePairingGroupFamily.batchVerifyBLSWordShared, zero_smul, ZMod.val_zero, hbz,
      List.length_singleton, OracleComp.replicate, List.replicate_succ, List.replicate_zero,
      List.mapM_cons, List.mapM_nil, runWith_norm, pmf_norm, List.any_cons, List.any_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false, hchk, PMF.bind_const]
  exact nine_div_112_le_of_uniform_zero (ZMod.card 7) k
    (primeDecodablePairing.G₁.toFamily.advantage_bind_sampleExp_le n d7 k) hn 0 hk0

private abbrev d37 : PrimeDesc := ⟨37, by decide⟩

-- Concrete `< 1` regime check for the uniform Schnorr batch -> DiscreteLog reduction on `d37`
-- (`width = 5`, `weightBits = 3`, `n = 6`, `q = 0`, `bound = 1`): additive concrete error is
-- `39 / 74 < 1`, and for any `ε_DL ≤ 1 / 128` the full concrete bound is `≤ 115 / 148 < 1`.
example (εDL : ℝ≥0) (hε : εDL ≤ 1 / 128) :
    (2 : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError 1 6 5 εDL +
      ((37 : ℝ≥0)⁻¹ + (8 : ℝ≥0)⁻¹) < 1 := by
  have hsqrt : NNReal.sqrt (((1 : ℕ) + 1 : ℝ≥0) * εDL) ≤ (1 / 8 : ℝ≥0) := by
    have hsq : ((1 : ℕ) + 1 : ℝ≥0) * εDL ≤ (1 / 8 : ℝ≥0) * (1 / 8 : ℝ≥0) := by
      have h1 : (2 : ℝ≥0) * εDL ≤ 2 * (1 / 128 : ℝ≥0) :=
        mul_le_mul_of_nonneg_left hε (by positivity)
      have h2 : (2 : ℝ≥0) * (1 / 128 : ℝ≥0) = (1 / 8 : ℝ≥0) * (1 / 8 : ℝ≥0) := by
        ext; norm_num
      simpa [one_add_one_eq_two] using h1.trans_eq h2
    simpa [NNReal.sqrt_mul_self] using NNReal.sqrt_le_sqrt.mpr hsq
  have hlt : (2 : ℝ≥0) * ((1 / 8 : ℝ≥0) +
      ((3 * 1 + 1 : ℕ) : ℝ≥0) / (2 ^ 6 : ℝ≥0) +
      ((2 * 1 ^ 2 + 1 + 1 : ℕ) : ℝ≥0) / (2 ^ 5 : ℝ≥0)) +
      ((37 : ℝ≥0)⁻¹ + (8 : ℝ≥0)⁻¹) < 1 := by
    rw [← NNReal.coe_lt_coe]; norm_num
  refine lt_of_le_of_lt ?_ hlt
  unfold PrimeOrderGroupFamily.schnorrConcreteError
  gcongr

example :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : _root_.Turing.MultiTapePTM k' Bool Control' Bool)
        (tapes states C_d D_d c₁ d₁ : ℕ) (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + 7) ^ d₁
      let dlAdv : ℕ → primeDecodableFields.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          primeDecodableFields.schnorrConcreteForkingAdversary machine' (fun _ => 5) (clock' n) 1 6
            n input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn primeDecodableFields.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (primeDecodableFields.encDesc d').length + pk'.length +
            clock0 + queryBound0 + pkLen0 + 1) ^ D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          primeDecodableFields.schnorrConcreteForkingAdversary machine' (fun _ => 5) clock0
            queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn primeDecodableFields.encDiscreteLogInput encBits (fun x => dlAdv x.1 x.2) ∧
      (∀ n : ℕ, primeDecodableFields.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (primeDecodableFields.batchSchnorrSmallGame n d37 5 3
            (batchSchnorrZeroSigForger [] [true] n)) ≤
          (2 : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError 1 n 5 (Game.succProbability
            (primeDecodableFields.discreteLogGame (fun _ => PMF.pure d37) dlAdv n)) +
            ((37 : ℝ≥0)⁻¹ + (8 : ℝ≥0)⁻¹) := by
  obtain ⟨t, ht, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (isOraclePPT_batchSchnorrZeroSigForger [] [true])
  obtain ⟨c, deg, hle⟩ := ht.exists_le
  have hle' : ∀ n m, m ≤ 6 → t n m ≤ c * (n + 7) ^ deg := fun n m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp; omega) deg))
  have hpk : ∀ u : primeDecodableFields.Carrier d37,
      (primeDecodableFields.encode d37 u).length ≤ 6 := fun u => by
    let u' : ZMod d37.val := u
    have hsz : u'.val.size ≤ 6 :=
      Nat.size_le.mpr (lt_of_lt_of_le (ZMod.val_lt u') (by norm_num [d37]))
    simpa [primeDecodableFields, primeFields, u', Nat.size_eq_bits_len] using hsz
  obtain ⟨k', C', hfin, m', tapes, states, C_d, D_d, c₁, d₁, B,
      hBpoly, htime, hpptDL, hBwithin, hred⟩ :=
    primeDecodableFields.exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction
      (description := fun _ => d37) (width := fun _ => 5)
      (cap := fun n => c * (n + 7) ^ deg) (q := fun _ => 0) (bound := fun _ => 1)
      (pkLen := fun _ => 6) (weightBits := fun _ => 3)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ => by norm_num [d37, primeDecodableFields, primeFields])
      (fun _ => hpk) hcomp hle'
      (fun n pk _ => isQueryBounded_batchSchnorrZeroSigForger [] [true] n pk)
      (fun n pk _ _ _ _ _ entries hmem => by
        simp only [batchSchnorrZeroSigForger, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        simp [hmem.1])
  have hadd : ∀ n : ℕ, n + 6 + 1 = n + 7 := fun n => by omega
  have hord : primeDecodableFields.order d37 = 37 := rfl
  have hpow : (2 ^ 3 : ℝ≥0) = 8 := by norm_num
  refine ⟨k', C', hfin, m', tapes, states, C_d, D_d, c₁, d₁, B, hBpoly, htime, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_add, hadd] using hpptDL
  · intro n
    simpa only [Nat.zero_add, hadd] using hBwithin n
  · intro n
    simpa only [Nat.mul_one, Nat.zero_add, Nat.add_zero, Nat.cast_ofNat, hadd, hord, hpow] using
      hred n

example :
    (1 / 4 : ℝ≥0) ≤ Game.succProbability (primeDecodableFields.batchSchnorrSmallGame 4 d7 2 2
      (batchSchnorrZeroSigForger [] [true] 4)) ∧
    ¬ Game.SuccWithin
        (fun (A : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) k =>
          primeDecodableFields.batchSchnorrSmallGame k d7 2 2 (A k))
        (fun (_ b : ℕ) A => ∀ n pk, (A n pk).IsQueryBounded b)
        (fun (_ _ : ℕ) => (1 / 5 : ℝ≥0)) := by
  have h0 : primeDecodableFields.encode d7 0 = [] := by simp
  refine ⟨?_, ?_⟩
  · have h := primeDecodableFields.inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig
      4 d7 2 2 [true]
    rw [h0] at h
    refine le_trans (le_of_eq ?_) h
    norm_num
  · refine primeDecodableFields.not_batchSchnorrSmall_succWithin_of_lt
      (fun _ => d7) (fun _ => 2) (fun _ => 2) 4 (0 : ℕ) [true] ?_
      (by rw [← NNReal.coe_lt_coe]; norm_num)
    intro n pk
    rw [h0]
    exact isQueryBounded_batchSchnorrZeroSigForger [] [true] n pk

example :
    (9 / 112 : ℝ≥0) ≤ Game.succProbability (primeDecodableFields.batchSchnorrGame 4 d7 2
      (batchSchnorrZeroSigForger [] [true] 4)) ∧
    ¬ Game.SuccWithin
        (fun (A : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) k =>
          primeDecodableFields.batchSchnorrGame k d7 2 (A k))
        (fun (_ b : ℕ) A => ∀ n pk, (A n pk).IsQueryBounded b)
        (fun (_ _ : ℕ) => (1 / 16 : ℝ≥0)) := by
  have h0 : primeDecodableFields.encode d7 0 = [] := by simp
  have hord : primeDecodableFields.order d7 = 7 := rfl
  refine ⟨?_, ?_⟩
  · have h := primeDecodableFields.inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig
      4 d7 2 [true]
    rw [h0, hord] at h
    refine le_trans (le_of_eq ?_) h
    ext
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · refine primeDecodableFields.not_batchSchnorr_succWithin_of_lt
      (fun _ => d7) (fun _ => 2) 4 (0 : ℕ) [true] ?_ ?_
    · intro n pk
      rw [h0]
      exact isQueryBounded_batchSchnorrZeroSigForger [] [true] n pk
    · rw [hord, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num

example :
    (9 / 112 : ℝ≥0) ≤ Game.succProbability (primeDecodablePairing.batchBLSGame 4 d7 3
      (batchBLSZeroSigForger [] [true] 4)) ∧
    ¬ Game.SuccWithin
        (fun (A : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) k =>
          primeDecodablePairing.batchBLSGame k d7 3 (A k))
        (fun (_ b : ℕ) A => ∀ n pk, (A n pk).IsQueryBounded b)
        (fun (_ _ : ℕ) => (1 / 16 : ℝ≥0)) := by
  have h0 : primeDecodablePairing.G₀.encode d7 0 = [] := by simp
  have hord : primeDecodablePairing.G₀.order d7 = 7 := rfl
  have hlim : ∀ h : primeDecodablePairing.G₀.Carrier d7,
      (primeDecodablePairing.G₀.encode d7 h).length ≤ 3 := fun h => by
    let h' : ZMod d7.val := h
    have hsz : h'.val.size ≤ 3 :=
      Nat.size_le.mpr (lt_of_lt_of_le (ZMod.val_lt h') (by norm_num [d7]))
    simpa [primeDecodablePairing, primeDecodableFields, primeFields, h',
      Nat.size_eq_bits_len] using hsz
  refine ⟨?_, ?_⟩
  · have h := primeDecodablePairing.inv_order_sub_le_succProbability_batchBLSGame_zeroSig
      4 d7 3 hlim [true]
    rw [h0, hord] at h
    refine le_trans (le_of_eq ?_) h
    ext
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · refine primeDecodablePairing.not_batchBLS_succWithin_of_lt
      (fun _ => d7) (fun _ => 3) (fun _ => hlim) 4 (0 : ℕ) [true] ?_ ?_
    · intro n pk
      rw [h0]
      exact isQueryBounded_batchBLSZeroSigForger [] [true] n pk
    · rw [hord, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num

end WordBatchVerify

end CslibFrontierTests.Crypto.BatchVerify

end BatchVerifySection

/-! ## ConcreteAdvancedSigs -/

section ConcreteAdvancedSigsSection

namespace CslibFrontierTests.Crypto.ConcreteAdvancedSigs

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.DesignatedVerifierSig
open Cslib.Crypto.Protocols.UndeniableSig
open Cslib.Crypto.CamenischLysyanskayaSig
open scoped ENNReal NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Designated-verifier signatures over `ZMod 7` -/

/-- Test challenge hash over `ZMod 7` returning `3` on `true` and `1` on `false`. -/
private def dvsH (_ _ _ _ : ZMod 7) (m : Bool) : ZMod 7 :=
  if m then 3 else 1

/-- Perturbed DVS signing oracle shifting `(c₁, s₁) ↦ (c₁ + 1, s₁ + skS)` on every query. -/
private noncomputable def dvsInvalidOracleGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : Bool => DVSSig 7) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun m =>
      (PMF.uniformOfFintype (Rand 7)).map fun rand =>
        let sig :=
          Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) m rand
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩)
    (A n)

/-- Explicit one-query DVS verification distinguisher on `m₀ = true`. -/
private noncomputable def dvsVerifyDistinguisher
    (_ : ℕ) : ProbOracleComp (fun _ : Bool => DVSSig 7) Bool := do
  let sig ← ProbOracleComp.query true
  pure (decide (verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true sig))

private theorem not_verify_shift_c1 (rand : Rand 7) :
    ¬ verify (1 : ZMod 7) dvsH (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) true
      ⟨(Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₁ + 1,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₁ + 2,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).c₂,
        (Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2
          (5 • (1 : ZMod 7)) true rand).s₂⟩ := by
  intro hv
  let sig :=
    Protocols.DesignatedVerifierSig.sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomplete := verify_sign (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true rand
  have hcomm :
      commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7))
        ⟨sig.c₁ + 1, sig.s₁ + 2, sig.c₂, sig.s₂⟩ =
        commitOfSig (1 : ZMod 7) (2 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) sig := by
    ext
    · dsimp only [commitOfSig]
      simp only [smul_eq_mul]
      ring
    · rfl
  rw [verify, hcomm] at hv
  rw [verify] at hcomplete
  have hadd : (sig.c₁ + 1) + sig.c₂ = (sig.c₁ + sig.c₂) + 1 := by ring
  rw [hadd, hcomplete] at hv
  have h1 : (1 : ZMod 7) ≠ 0 := by decide
  exact h1 (add_left_cancel (hv.trans (add_zero _).symm))

private theorem succProbability_dvsOracleReal_eq_one (n : ℕ) :
    Game.succProbability
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n) = 1 := by
  have hpure :
      dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5) dvsVerifyDistinguisher n = PMF.pure true := by
    simp only [dvsOracleRealGame, dvsVerifyDistinguisher, ProbOracleComp.query, interp_norm]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => by
      have hv := verify_of_mem_support_signDist (1 : ZMod 7) dvsH 2 (5 • (1 : ZMod 7)) true hsig
      simp only [smul_eq_mul, mul_one] at hv
      simp [hv]
  simp [Game.succProbability, hpure]

private theorem succProbability_dvsInvalidOracle_eq_zero (n : ℕ) :
    Game.succProbability (dvsInvalidOracleGame dvsVerifyDistinguisher n) = 0 := by
  have hmap : dvsInvalidOracleGame dvsVerifyDistinguisher n = PMF.pure false := by
    simp only [dvsInvalidOracleGame, dvsVerifyDistinguisher, ProbOracleComp.query, interp_norm]
    change ((PMF.uniformOfFintype (Rand 7)).map _).bind (fun a => PMF.pure _) = _
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun rand _ =>
      congrArg PMF.pure (decide_eq_false_iff_not.mpr (not_verify_shift_c1 rand))
  simp [Game.succProbability, hmap]

/-- Sanity refutation: `dvsVerifyDistinguisher` separates `dvsOracleRealGame` from the broken
`(c₁ + 1, s₁ + skS)` oracle `dvsInvalidOracleGame` with exact advantage `1`. -/
private theorem dvs_zmod7_invalid_refutation :
    ¬ Game.IndistinguishableWithin
      (dvsOracleRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => dvsH)
        (fun _ => 2) (fun _ => 5))
      dvsInvalidOracleGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () dvsVerifyDistinguisher trivial ?_
  rw [Game.advantage, succProbability_dvsOracleReal_eq_one 0,
    succProbability_dvsInvalidOracle_eq_zero 0]
  simp
  norm_num

/-! ### 2. Undeniable signatures over `ZMod 7` -/

/-- Exact `3`-round forgery probability `343⁻¹` achieved by honest `sign` over `ZMod 7`. -/
private theorem undeniable_zmod7_parallel_3_honest_exact :
    Game.succProbability (undeniableParallelCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
      (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3)
      (fun _ cs i => sign (2 : ZMod 7) (cs i)) 0) = ((7 : ℝ≥0)⁻¹) ^ 3 :=
  undeniableParallelCheat_succProbability_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ => 4) (fun _ => 3) (by decide)

/-- Non-vacuity boundary refutation: honest signature `sign 2 3 = 6` passes with probability `1`. -/
private theorem undeniable_zmod7_honest_refutation :
    ¬ Game.SuccWithin
      (undeniableCheatGame (q := fun _ => 7) (fun _ => (1 : ZMod 7))
        (fun _ => 3) (fun _ => 2) (fun _ => sign (2 : ZMod 7) ((3 : ZMod 7) • (1 : ZMod 7))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_undeniableCheat_succWithin_honest (q := fun _ => 7) (fun _ => (1 : ZMod 7))
    (fun _ => 3) (fun _ => 2) (fun _ (_ : Unit) _ => True) () 0 trivial
    (ε := fun _ _ => (1 / 2 : ℝ≥0)) (by norm_num)

/-- Broken unblinded challenge oracle omitting blinding randomness (`b = 0`) over `ZMod 7`. -/
private noncomputable def undeniableUnblindedGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : ZMod 7 => ZMod 7) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun a => PMF.pure (challenge (1 : ZMod 7) ((3 : ZMod 7) • (1 : ZMod 7)) a 0))
    (A n)

/-- Explicit one-query distinguisher querying `a = 1` and checking `c = 3`. -/
private noncomputable def undeniableChallengeDistinguisher (_ : ℕ) :
    ProbOracleComp (fun _ : ZMod 7 => ZMod 7) Bool := do
  let c ← ProbOracleComp.query (1 : ZMod 7)
  pure (decide (c = (3 : ZMod 7)))

private theorem succProbability_undeniableChallengeReal :
    Game.succProbability
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3)
        undeniableChallengeDistinguisher 0) = (7 : ℝ≥0)⁻¹ := by
  have htrue :
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3)
        undeniableChallengeDistinguisher 0) true = (7 : ℝ≥0∞)⁻¹ := by
    simp only [undeniableChallengeRealGame, undeniableChallengeDistinguisher,
      ProbOracleComp.query, interp_norm]
    change ((PMF.uniformOfFintype (ZMod 7)).map fun b => challenge (1 : ZMod 7) 3 1 b).bind
      (fun c => PMF.pure (decide (c = (3 : ZMod 7)))) true = _
    rw [PMF.bind_map]
    simp only [Function.comp_def, challenge, smul_eq_mul, mul_one, one_mul, add_eq_left]
    simp [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have h7 : (7 : ℝ≥0∞).toNNReal = 7 := by
    simpa using (ENNReal.toNNReal_coe (r := (7 : ℝ≥0)))
  simp [Game.succProbability, htrue, h7]

private theorem succProbability_undeniableUnblinded :
    Game.succProbability (undeniableUnblindedGame undeniableChallengeDistinguisher 0) = 1 := by
  have hpure : undeniableUnblindedGame undeniableChallengeDistinguisher 0 = PMF.pure true := by
    simp [undeniableUnblindedGame, undeniableChallengeDistinguisher, ProbOracleComp.query,
      interp_norm, challenge]
  simp [Game.succProbability, hpure]

/-- Sanity refutation: omitting blinding randomness `b` lets `undeniableChallengeDistinguisher`
separate `undeniableChallengeRealGame` from `undeniableUnblindedGame` with advantage `6 / 7`. -/
private theorem undeniable_zmod7_challenge_unblinded_refutation :
    ¬ Game.IndistinguishableWithin
      (undeniableChallengeRealGame (q := fun _ => 7) (fun _ => (1 : ZMod 7)) (fun _ => 3))
      undeniableUnblindedGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () undeniableChallengeDistinguisher trivial ?_
  rw [← NNReal.coe_lt_coe, Game.coe_advantage, succProbability_undeniableChallengeReal,
    succProbability_undeniableUnblinded]
  norm_num

/-! ### 3. Camenisch–Lysyanskaya Scheme A over `ZMod 7` -/

/-- Toy pairing parameters over `ZMod 7` for Camenisch–Lysyanskaya Scheme A tests. -/
private def clParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 1
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Nondegeneracy of `clParams7.pair` at `g₂ = 1`. -/
private theorem clParams7_nondeg (u : ZMod 7) (hu : clParams7.pair u clParams7.g₂ = 0) :
    u = 0 := by
  simpa [clParams7] using hu

/-- Toy secret key `(2, 5)` over `ZMod 7`. -/
private def clSk7 : SecretKey 7 := ⟨2, 5⟩

/-- Explicit valid signature pair on message `3 : ZMod 7` for `clRerandOracleGame` queries. -/
private def clValidPair7 : ValidSigPair clParams7 clSk7 where
  m := 3
  σ₁ := sign clSk7 3 (2 : ZMod 7)
  σ₂ := sign clSk7 3 (5 : ZMod 7)
  hσ₁ := clParams7.verify_sign clSk7 3 (by decide)
  hσ₂ := clParams7.verify_sign clSk7 3 (by decide)

/-- One-query distinguisher querying `clValidPair7` and verifying on message `3 : ZMod 7`. -/
private noncomputable def clQueryDistinguisher (_ : ℕ) :
    ProbOracleComp (fun _ : ValidSigPair clParams7 clSk7 => Sig (ZMod 7)) Bool := do
  let σ ← ProbOracleComp.query clValidPair7
  pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3 σ))

/-- Broken oracle ignoring the queried pair and re-randomizing a signature on message `4 ≠ 3`. -/
private noncomputable def clWrongMsgOracleGame
    (A : ∀ _ : ℕ, ProbOracleComp (fun _ : ValidSigPair clParams7 clSk7 => Sig (ZMod 7)) Bool)
    (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun _ => rerandDist 7 (sign clSk7 4 (5 : ZMod 7)))
    (A n)

private theorem rerand_verify3_eq_pure (res : Bool) (σ : Sig (ZMod 7))
    (h : clParams7.Verify (clParams7.publicKey clSk7) 3 σ ↔ res = true) :
    (rerandDist 7 σ).bind
        (fun σ' => PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3 σ'))) =
      PMF.pure res := by
  rw [rerandDist, PMF.bind_map]
  simp only [Function.comp_def]
  have hbind : (fun t : (ZMod 7)ˣ =>
      PMF.pure (decide (clParams7.Verify (clParams7.publicKey clSk7) 3
        (rerand (t : ZMod 7) σ)))) = fun _ => PMF.pure res :=
    funext fun t => by simp [clParams7.verify_rerand_iff t.ne_zero, h]
  rw [hbind, PMF.bind_const]

/-- Distinct-message sanity refutation: querying `clValidPair7` separates `clRerandOracleGame b`
(for either `b : Bool`) from the wrong-message oracle `clWrongMsgOracleGame` with advantage `1`. -/
private theorem cl_zmod7_distinct_msg_refutation (b : Bool) :
    ¬ Game.IndistinguishableWithin
      (clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) b)
      clWrongMsgOracleGame
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () clQueryDistinguisher trivial ?_
  have h1 :
      clRerandOracleGame (q := fun _ => 7) (fun _ => clParams7) (fun _ => clSk7) b
        clQueryDistinguisher 0 = PMF.pure true := by
    simp only [clRerandOracleGame, clQueryDistinguisher, ProbOracleComp.query, interp_norm]
    refine rerand_verify3_eq_pure true _ ⟨fun _ => rfl, fun _ => ?_⟩
    cases b <;> [exact clValidPair7.hσ₁; exact clValidPair7.hσ₂]
  have h2 : clWrongMsgOracleGame clQueryDistinguisher 0 = PMF.pure false := by
    simp only [clWrongMsgOracleGame, clQueryDistinguisher, ProbOracleComp.query, interp_norm]
    refine rerand_verify3_eq_pure false _ ⟨fun hv => False.elim ?_, fun h => absurd h (by decide)⟩
    exact (by decide : (3 : ZMod 7) ≠ 4)
      (clParams7.eq_of_verify_sign clParams7_nondeg (by decide) (by decide) hv)
  rw [Game.advantage]
  simp [Game.succProbability, h1, h2]
  norm_num

end CslibFrontierTests.Crypto.ConcreteAdvancedSigs

end ConcreteAdvancedSigsSection

/-! ## ConcreteDkgBlindSig -/

section ConcreteDkgBlindSigSection

namespace CslibFrontierTests.Crypto.ConcreteDkgBlindSig

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped ENNReal NNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def mkParams1 (F Party : Type*) [Field F] [Fintype Party]
    (hcard : 1 < Fintype.card Party) (point : Party → F) (hnz : ∀ i, point i ≠ 0)
    (hinj : Function.Injective point) : Params F Party where
  threshold := 1
  threshold_lt_card := hcard
  point := point
  point_nonzero := hnz
  point_injective := hinj

private def params4Mod5 :=
  mkParams1 (ZMod 5) (Fin 4) (by decide) (fun i => ((i.val + 1 : ℕ) : ZMod 5))
    (by decide) (by decide)

private theorem sdkg_zmod5_disqual_indistinguishableWithin
    (corruptMsgs : ℕ → {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    (WithinDist : ℕ → ℕ →
      (ℕ → DKG.Distinguisher (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4))) → Prop) :
    Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
        (1 : ZMod 5) (2 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) corruptMsgs)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4)))
        (fun n => DKG.sdkgNonRushingDisqualSimulator params4Mod5
          (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4) (corruptMsgs n)))
      WithinDist (fun _ _ => 0) :=
  DKG.sdkgNonRushingDisqual_indistinguishableWithin (fun _ => params4Mod5)
    (fun _ => (1 : ZMod 5)) (fun _ => by decide) (fun _ => (2 : ZMod 5))
    (fun _ => ({0} : Finset (Fin 4))) (fun _ => by rw [authorized]; decide)
    (fun _ => (1 : Fin 4)) (fun _ => by decide) corruptMsgs WithinDist

private theorem sdkg_zmod5_post_reduction
    (corruptMsgs : {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    {TargetAdversary TargetResource : Type*}
    (post : TargetAdversary → ℕ →
      DKG.JointOutcome (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4)) → PMF Bool)
    (TargetWithin : ℕ → TargetResource → TargetAdversary → Prop) :
    Game.IndistinguishableWithin
      (fun A n => (DKG.sdkgNonRushingDisqualRealExec params4Mod5 (1 : ZMod 5) (2 : ZMod 5)
        ({0} : Finset (Fin 4)) corruptMsgs).bind (post A n))
      (fun A n => (DKG.idealExecution (DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        ({0} : Finset (Fin 4))
        (DKG.sdkgNonRushingDisqualSimulator params4Mod5 (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4)
          corruptMsgs)).bind (post A n))
      TargetWithin (fun _ _ => 0) := by
  have hsim := sdkg_zmod5_disqual_indistinguishableWithin (fun _ => corruptMsgs)
    (fun _ (_ : ℕ) _ => True)
  simpa using Game.IndistinguishableWithin.of_reduction hsim post (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ _ => trivial) (fun n _ A _ => le_of_eq (by
      simp [DKG.dkgRealGameFam, DKG.dkgIdealGameFam, DKG.realGame, DKG.idealGame]))

section DkgDirectRefutations

open DKG

private noncomputable def pkZeroDistinguisher
    {Party G F : Type*} {View : Finset Party → Type*} [Zero G]
    (C : Finset Party) (iStar : {i : Party // i ∉ C}) :
    Distinguisher Party G (Party → G) F (View C) C :=
  fun outcome =>
    open scoped Classical in
    PMF.pure (decide ((outcome.honest iStar).pk = 0))

private theorem emptyQStatic_ideal_pkZero_true
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (iStar : ∀ n, {i : Party n // i ∉ C n})
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGView (params n) (G n) ∅ (C n)) (C n))
    (n₀ : ℕ) (hg : g n₀ ≠ 0) :
    (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀) true =
      (Fintype.card (F n₀) : ℝ≥0∞)⁻¹ := by
  classical
  have hdist : ∀ (v : SDKGView (params n₀) (G n₀) ∅ (C n₀))
      (ko : KeyGenOutput (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀)),
      pkZeroDistinguisher (View := SDKGView (params n₀) (G n₀) ∅)
          (C n₀) (iStar n₀) ⟨v, ko.honestOutputs (C n₀)⟩ =
        PMF.pure (decide (ko.pk = 0)) := by
    intro v ko
    by_cases h : ko.pk = 0 <;> simp [pkZeroDistinguisher, KeyGenOutput.honestOutputs, h]
  have h1 : dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
      (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀ =
      (PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).bind fun p =>
        PMF.pure (decide (p.fst • g n₀ = 0)) := by
    simp only [dkgIdealGameFam, idealGame, idealExecution, dlKeyGen, dlKeyGenOf]
    rw [PMF.bind_bind, PMF.bind_map]
    congr 1
    funext a
    dsimp only [Function.comp_def]
    rw [PMF.bind_map]
    let ko : KeyGenOutput (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀) :=
      { pk := a.fst • g n₀
        vk := fun i => share (params n₀) a.snd a.fst i • g n₀
        sk := share (params n₀) a.snd a.fst }
    have hinner :
        (pkZeroDistinguisher (View := SDKGView (params n₀) (G n₀) ∅) (C n₀) (iStar n₀) ∘
          fun v =>
          ({ view := v, honest := ko.honestOutputs (C n₀) } :
            JointOutcome (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀)
              (SDKGView (params n₀) (G n₀) ∅ (C n₀)) (C n₀))) =
          fun _ => PMF.pure (decide (a.fst • g n₀ = 0)) :=
      funext fun v => hdist v ko
    rw [hinner, PMF.bind_const]
  have hmap : (PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).bind
      (fun p => PMF.pure (decide (p.fst • g n₀ = 0))) =
      ((PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).map Prod.fst).map
        (fun s : F n₀ => decide (s = 0)) := by
    rw [PMF.map_comp, ← _root_.PMF.bind_pure_comp]
    simp only [Function.comp_def, smul_eq_zero, hg, or_false]
  rw [h1, hmap, Cslib.Probability.PMF.uniformOfFintype_prod_map_fst, PMF.map_apply]
  simp [PMF.uniformOfFintype_apply, eq_comm (a := true)]

private theorem advantage_sdkgStatic_emptyQ
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, DecidableEq (Party n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (iStar : ∀ n, {i : Party n // i ∉ C n})
    (corruptCoins : ∀ n, {j : Party n // j ∈ (∅ : Finset (Party n)) ∩ C n} →
      DealerCoins (params n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGView (params n) (G n) ∅ (C n)) (C n))
    (n₀ : ℕ) (hg : g n₀ ≠ 0) :
    Game.advantage
      (dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) ∅) C corruptCoins
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀) =
      1 - (Fintype.card (F n₀) : ℝ≥0)⁻¹ := by
  classical
  have hreal :
      dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) ∅) C corruptCoins
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀ = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun outcome hout => ?_
    have hpk := sdkgStaticRealExec_empty_honest_pk (params n₀) (g n₀) (h n₀) (C n₀)
      (corruptCoins n₀) hout (iStar n₀)
    simp [pkZeroDistinguisher, hpk]
  have hideal_true := emptyQStatic_ideal_pkZero_true params g C iStar sim n₀ hg
  refine NNReal.coe_injective ?_
  rw [hreal, Game.coe_advantage_pure_true_left, hideal_true,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, NNReal.coe_sub, NNReal.coe_one, NNReal.coe_inv,
    NNReal.coe_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

private noncomputable def collinearSkewDistinguisher
    {F Party G : Type*} {View : Finset Party → Type*} [Field F] [Fintype Party] [DecidableEq F]
    (params : Params F Party) (C : Finset Party) (p₁ p₂ p₃ : {p : Party // p ∉ C}) :
    Distinguisher Party G (Party → G) F (View C) C :=
  fun outcome =>
    let x₁ := params.point p₁.val
    let x₂ := params.point p₂.val
    let x₃ := params.point p₃.val
    PMF.pure (decide ((x₂ - x₃) * (outcome.honest p₁).sk + (x₃ - x₁) * (outcome.honest p₂).sk +
      (x₁ - x₂) * (outcome.honest p₃).sk ≠ 0))

private def zeroGenSkewMsg {F Party G : Type*} [Field F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] (params : Params F Party) (p₃ : Party) : DealerMessages params G where
  broadcast := ⟨0, 0⟩
  secretShare i := if i = p₃ then 1 else 0
  blindShare _ := 0

private theorem zeroGenSkewMsg_accepted {F Party G : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] [AddCommGroup G] [Module F G]
    (params : Params F Party) (h : G) (p₃ i : Party) :
    (zeroGenSkewMsg params p₃).Accepted params 0 h i := by
  simp only [DealerMessages.Accepted, zeroGenSkewMsg, Pedersen.verifyShare,
    Feldman.verifyShare, Feldman.evalCommit, Pi.zero_apply, smul_zero, zero_smul, add_zero,
    Finset.sum_const_zero, and_self]

private theorem share_collinear_zero {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (ht : params.threshold = 1)
    (r : Randomness params) (s : F) (p₁ p₂ p₃ : Party) :
    (params.point p₂ - params.point p₃) * share params r s p₁ +
      (params.point p₃ - params.point p₁) * share params r s p₂ +
      (params.point p₁ - params.point p₂) * share params r s p₃ = 0 := by
  let f : Polynomial F := ((Polynomial.degreeLTEquiv F params.threshold).symm r).val
  have hdeg : f.degree ≤ 0 := by
    have hm : f.degree < ↑params.threshold :=
      Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F params.threshold).symm r).property
    rw [ht] at hm
    cases hd : f.degree with
    | bot => exact bot_le
    | coe d =>
      have hlt : d < 1 := WithBot.coe_lt_coe.mp (by simpa [hd] using hm)
      simp [Nat.lt_one_iff.mp hlt]
  have hval : ∀ p : Party, share params r s p = s + f.coeff 0 * params.point p := by
    intro p
    simp only [share, Polynomial.sharingPolynomial, Polynomial.tailPolynomial,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    change s + params.point p * f.eval (params.point p) = s + f.coeff 0 * params.point p
    conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    rw [Polynomial.eval_C, mul_comm]
  rw [hval p₁, hval p₂, hval p₃]
  ring

private theorem sdkgNonRushingDisqual_ideal_collinear_false
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (p₁ p₂ p₃ : ∀ n, {p : Party n // p ∉ C n})
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n))
    (n₀ : ℕ) (ht : (params n₀).threshold = 1) :
    dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀ =
      PMF.pure false := by
  simp only [dkgIdealGameFam, idealGame, idealExecution, dlKeyGen, dlKeyGenOf,
    KeyGenOutput.honestOutputs, collinearSkewDistinguisher, pmf_norm]
  have hzero : ∀ pair : F n₀ × Randomness (params n₀),
      ((params n₀).point (p₂ n₀).val - (params n₀).point (p₃ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₁ n₀).val +
        ((params n₀).point (p₃ n₀).val - (params n₀).point (p₁ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₂ n₀).val +
        ((params n₀).point (p₁ n₀).val - (params n₀).point (p₂ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₃ n₀).val = 0 := fun pair =>
    share_collinear_zero (params n₀) ht pair.snd pair.fst _ _ _
  simp_rw [hzero, ne_self_iff_false, decide_false, PMF.bind_const]

private theorem sdkgNonRushingDisqual_g_zero_skew_ne_zero
    {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]
    [DecidableEq Party]
    (params : Params F Party) (h : G) (j₀ : Party) (C : Finset Party) (hC : C = {j₀})
    (ht : params.threshold = 1) (p₁ p₂ p₃ : {p : Party // p ∉ C})
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (hmsg : corruptMsgs ⟨j₀, by simp [hC]⟩ = zeroGenSkewMsg params p₃.val)
    (honestCoins : {j : Party // j ∉ C} → DealerCoins params) :
    let msgs : Party → DealerMessages params G := fun j =>
      if hj : j ∈ C then corruptMsgs ⟨j, hj⟩ else (honestCoins ⟨j, hj⟩).messages params 0 h
    (params.point p₂.val - params.point p₃.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₁.val) +
      (params.point p₃.val - params.point p₁.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₂.val) +
      (params.point p₁.val - params.point p₂.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₃.val) ≠ 0 := by
  intro msgs
  let Q := qualified params 0 h C msgs
  have hj₀Q : j₀ ∈ Q := by
    simp only [Q, qualified, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _
    have hj0C : j₀ ∈ C := by simp [hC]
    simp [msgs, hj0C, hmsg, zeroGenSkewMsg_accepted]
  have hterm : ∀ j ∈ Q,
      (params.point p₂.val - params.point p₃.val) * (msgs j).secretShare p₁.val +
        (params.point p₃.val - params.point p₁.val) * (msgs j).secretShare p₂.val +
        (params.point p₁.val - params.point p₂.val) * (msgs j).secretShare p₃.val =
        if j = j₀ then params.point p₁.val - params.point p₂.val else 0 := by
    intro j _
    by_cases hj : j = j₀
    · subst hj
      have hjC : j ∈ C := by simp [hC]
      have h13 : p₁.val ≠ p₃.val := fun h' => hp₁₃ (Subtype.ext h')
      have h23 : p₂.val ≠ p₃.val := fun h' => hp₂₃ (Subtype.ext h')
      simp [msgs, hjC, hmsg, zeroGenSkewMsg, h13, h23]
    · have hjC : j ∉ C := by simp [hC, hj]
      simp only [msgs, hjC, ↓reduceDIte, DealerCoins.messages, hj, ↓reduceIte]
      exact share_collinear_zero params ht _ _ _ _ _
  have hsum :
      (params.point p₂.val - params.point p₃.val) * (∑ j ∈ Q, (msgs j).secretShare p₁.val) +
        (params.point p₃.val - params.point p₁.val) * (∑ j ∈ Q, (msgs j).secretShare p₂.val) +
        (params.point p₁.val - params.point p₂.val) * (∑ j ∈ Q, (msgs j).secretShare p₃.val) =
        params.point p₁.val - params.point p₂.val := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Q j₀]
    simp [hj₀Q]
  rw [hsum]
  intro hzero
  exact hp₁₂ (Subtype.ext (params.point_injective (sub_eq_zero.mp hzero)))

private theorem advantage_sdkgNonRushingDisqual_g_zero_eq_one
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (p₁ p₂ p₃ : ∀ n, {p : Party n // p ∉ C n})
    (corruptMsgs : ∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n))
    (n₀ : ℕ) (ht : (params n₀).threshold = 1) (hg : g n₀ = 0)
    (j₀ : Party n₀) (hC : C n₀ = {j₀})
    (hmsg : corruptMsgs n₀ ⟨j₀, by simp [hC]⟩ = zeroGenSkewMsg (params n₀) (p₃ n₀).val)
    (hp₁₂ : p₁ n₀ ≠ p₂ n₀) (hp₁₃ : p₁ n₀ ≠ p₃ n₀) (hp₂₃ : p₂ n₀ ≠ p₃ n₀) :
    Game.advantage
      (dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀) = 1 := by
  classical
  have hideal := sdkgNonRushingDisqual_ideal_collinear_false params g C p₁ p₂ p₃ sim n₀ ht
  have hreal :
      dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀ =
        PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun outcome hout => ?_
    obtain ⟨honestCoins, hsk⟩ := mem_support_sdkgNonRushingDisqualRealExec
      (params n₀) (g n₀) (h n₀) (C n₀) (corruptMsgs n₀) hout
    have hne := sdkgNonRushingDisqual_g_zero_skew_ne_zero (params n₀) (h n₀) j₀
      (C n₀) hC ht (p₁ n₀) (p₂ n₀) (p₃ n₀) hp₁₂ hp₁₃ hp₂₃ (corruptMsgs n₀) hmsg honestCoins
    rw [hg] at hsk
    simp [collinearSkewDistinguisher, hsk, hne]
  rw [hreal, hideal, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply]
  simp

private theorem sdkgStatic_emptyQ_zmod5_not_indistinguishableWithin
    (corruptCoins : ℕ → {j : Fin 4 // j ∈ (∅ : Finset (Fin 4)) ∩ {0}} →
      DKG.DealerCoins params4Mod5)
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGView params4Mod5 (ZMod 5) ∅ ({0} : Finset (Fin 4))) ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgStaticRealExec params4Mod5 (1 : ZMod 5) (2 : ZMod 5) ∅)
        (fun _ => ({0} : Finset (Fin 4))) corruptCoins)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (3 : ℝ≥0) / 5) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => pkZeroDistinguisher ({0} : Finset (Fin 4)) ⟨1, by decide⟩) trivial ?_
  rw [advantage_sdkgStatic_emptyQ (fun _ => params4Mod5) (fun _ => (1 : ZMod 5))
    (fun _ => (2 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) corruptCoins sim 0 (by decide), ZMod.card 5]
  refine NNReal.coe_lt_coe.mp ?_
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  push_cast
  norm_num

private theorem sdkgNonRushingDisqual_g0_zmod5_not_indistinguishableWithin
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
      ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
        (0 : ZMod 5) (2 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)))
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (0 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => collinearSkewDistinguisher params4Mod5 ({0} : Finset (Fin 4))
      ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) trivial ?_
  rw [advantage_sdkgNonRushingDisqual_g_zero_eq_one (fun _ => params4Mod5)
    (fun _ => (0 : ZMod 5)) (fun _ => (2 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩) (fun _ => ⟨3, by decide⟩)
    (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)) sim 0 rfl rfl (0 : Fin 4) rfl rfl
    (by decide) (by decide) (by decide)]
  norm_num

end DkgDirectRefutations

end CslibFrontierTests.Crypto.ConcreteDkgBlindSig

end ConcreteDkgBlindSigSection

/-! ## GPVSignature -/

section GPVSignatureSection

namespace CslibFrontierTests.Crypto.GPVSignature

open Cslib Cslib.Crypto Cslib.Crypto.GPVSignature
open Cslib.Crypto.DualRegev Cslib.Crypto.Protocols Cslib.Probability

private def concreteIntOf (v : Fin 6 → Fin 4) : Fin 6 → ℤ :=
  fun i => (v i : ℤ)

private theorem concreteIntOf_bounded (v : Fin 6 → Fin 4) (i : Fin 6) :
    (concreteIntOf v i).natAbs ≤ 3 := by
  simp only [concreteIntOf]
  omega

private def fixedGoodA : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) :=
  Matrix.of ![![1], ![2], ![0], ![0], ![0], ![0]]

private theorem fixedGoodA_surjective (u : Fin 1 → ZMod (2 ^ 3)) :
    Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u} := by
  have hpair : ∀ c : ZMod (2 ^ 3),
      ∃ p : Fin 4 × Fin 4, (p.1.val : ZMod (2 ^ 3)) * 1 + (p.2.val : ZMod (2 ^ 3)) * 2 = c := by
    decide
  obtain ⟨⟨a, b⟩, hab⟩ := hpair (u 0)
  refine ⟨⟨![a, b, 0, 0, 0, 0], ?_⟩⟩
  rw [funext_iff, Fin.forall_fin_one]
  simpa [gpvSyndromeOf, DualRegev.castVector, fixedGoodA, concreteIntOf, Matrix.vecMul,
    dotProduct, Fin.sum_univ_six] using hab

open Classical in
private noncomputable def concreteSignTrapdoor : DualRegev.GPVTrapdoor 1 6 3 Unit where
  trapGen := pure (fixedGoodA, ())
  samplePre := fun _ u =>
    have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u} :=
      fixedGoodA_surjective u
    (fun v : {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u} =>
        concreteIntOf v.val) <$>
      ProbComp.uniform {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u}

private theorem concreteSignTrapdoor_short : concreteSignTrapdoor.SamplesShortPreimages 3 := by
  intro keys hkeys u e he
  simp only [concreteSignTrapdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  rw [hkeys]
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u} :=
    fixedGoodA_surjective u
  simp only [concreteSignTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff] at he
  obtain ⟨v, _, rfl⟩ := he
  exact ⟨v.property, fun i => concreteIntOf_bounded v.val i⟩

private theorem fixedGoodA_samplePre_mem (v0 : Fin 6 → Fin 4) {u : Fin 1 → ZMod (2 ^ 3)}
    (hv0 : gpvSyndromeOf fixedGoodA (concreteIntOf v0) = u) :
    concreteIntOf v0 ∈ (ProbComp.eval (concreteSignTrapdoor.samplePre () u)).support := by
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf fixedGoodA (concreteIntOf v) = u} :=
    fixedGoodA_surjective u
  simp only [concreteSignTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff]
  exact ⟨⟨v0, hv0⟩, PMF.mem_support_uniformOfFintype _, rfl⟩

open Classical in
private noncomputable def concreteSignTable (u0 : Fin 1 → ZMod (2 ^ 3)) (e0 : Fin 6 → ℤ) :
    (Fin 1 → ZMod (2 ^ 3)) → GPVBoundedVec 6 3 := fun u =>
  if u = u0 then gpvClampVec 3 e0
  else gpvClampVec 3 (concreteIntOf (Classical.choice (fixedGoodA_surjective u)).val)

private theorem concreteSignTable_mem (u0 : Fin 1 → ZMod (2 ^ 3)) (v0 : Fin 6 → Fin 4)
    (e0 : Fin 6 → ℤ) (he0 : concreteIntOf v0 = e0)
    (hv0 : gpvSyndromeOf fixedGoodA (concreteIntOf v0) = u0) :
    concreteSignTable u0 e0 ∈
      (PMF.pi fun u =>
        (ProbComp.eval (concreteSignTrapdoor.samplePre () u)).map (gpvClampVec 3)).support := by
  refine (PMF.mem_support_pi_iff _ (concreteSignTable u0 e0)).mpr fun u => ?_
  dsimp only [concreteSignTable]
  split_ifs with hu
  · subst hu
    rw [← he0]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, fixedGoodA_samplePre_mem v0 hv0, rfl⟩
  · refine (PMF.mem_support_map_iff _ _ _).mpr ?_
    let w := Classical.choice (fixedGoodA_surjective u)
    exact ⟨concreteIntOf w.val, fixedGoodA_samplePre_mem w.val w.property, rfl⟩

/-- Concrete signing, verification, and zero-error completeness witness for `gpvSigSchemeIdeal`
in the non-trivial regime `2 * bound < 2 ^ w` (`n = 1`, `m = 6`, `w = 3`, `bound = 3`). -/
private theorem witness_gpvSigSchemeIdeal_sign_verify :
    let r0 : GPVSalt 4 := fun _ => false
    let e0 : Fin 6 → ℤ := ![1, 2, 0, 0, 0, 0]
    let u0 : Fin 1 → ZMod (2 ^ 3) := fun _ => (5 : ZMod (2 ^ 3))
    let cache0 : List ((Fin 2 × GPVSalt 4) × (Fin 1 → ZMod (2 ^ 3))) := [((0, r0), u0)]
    2 * 3 < 2 ^ 3 ∧
      (gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).Correct ∧
      (∃ coins ∈ ((gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).signCoins () 0).support,
        ((r0, e0), cache0) ∈
          ((OracleComp.interpret (ROMSignature.oracle (Fin 1 → ZMod (2 ^ 3)))
            ((gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).sign () 0 coins)).run
            []).support ∧
        (OracleComp.interpret (ROMSignature.oracle (Fin 1 → ZMod (2 ^ 3)))
          ((gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).verify fixedGoodA 0
            (r0, e0))).run cache0 = PMF.pure (true, cache0) ∧
        (OracleComp.interpret (ROMSignature.oracle (Fin 1 → ZMod (2 ^ 3)))
          ((gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).verify fixedGoodA 0
            (r0, 0))).run cache0 = PMF.pure (false, cache0)) := by
  intro r0 e0 u0 cache0
  let v0 : Fin 6 → Fin 4 := ![1, 2, 0, 0, 0, 0]
  have he0 : concreteIntOf v0 = e0 := by decide
  have hv0 : gpvSyndromeOf fixedGoodA (concreteIntOf v0) = u0 := by
    rw [funext_iff, Fin.forall_fin_one]
    decide
  let table0 := concreteSignTable u0 e0
  have hcoins : (r0, table0) ∈
      ((gpvSigSchemeIdeal concreteSignTrapdoor (Fin 2) 4 3).signCoins () 0).support := by
    change (r0, table0) ∈
      ((PMF.uniformOfFintype (GPVSalt 4)).bind fun r =>
        (PMF.pi fun u => (ProbComp.eval (concreteSignTrapdoor.samplePre () u)).map
          (gpvClampVec 3)).map (r, ·)).support
    rw [PMF.mem_support_bind_iff]
    exact ⟨r0, PMF.mem_support_uniformOfFintype r0, (PMF.mem_support_map_iff _ _ _).mpr
      ⟨table0, concreteSignTable_mem u0 v0 e0 he0 hv0, rfl⟩⟩
  have hlu : cache0.lookup (0, r0) = some u0 := by simp [cache0]
  have hsome : ROMSignature.oracle (Fin 1 → ZMod (2 ^ 3)) (0, r0) cache0 =
      PMF.pure (u0, cache0) := ROMSignature.run_oracle_of_lookup_eq_some hlu
  refine ⟨by decide, gpvSigSchemeIdeal_correct concreteSignTrapdoor concreteSignTrapdoor_short,
    ⟨(r0, table0), hcoins, ?_, ?_, ?_⟩⟩
  · simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.mem_support_bind_iff]
    refine ⟨(u0, cache0), ?_, ?_⟩
    · have hmem : (u0, cache0) ∈
          ((ROMSignature.oracle (Fin 1 → ZMod (2 ^ 3)) (0, r0)).run []).support := by
        rw [ROMSignature.run_oracle_of_lookup_eq_none (q := (0, r0)) (cache := []) rfl,
          PMF.mem_support_bind_iff]
        exact ⟨u0, PMF.mem_support_uniformOfFintype u0, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
      exact hmem
    · have hclamp : (table0 u0).val = e0 := by
        simp only [table0, concreteSignTable, ite_true]
        exact gpvClampVec_val_eq_self fun i => he0 ▸ concreteIntOf_bounded v0 i
      rw [PMF.mem_support_pure_iff]
      simp [hclamp]
  · simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [hsome, PMF.pure_bind]
    have hbnd : ∀ i, (e0 i).natAbs ≤ 3 := fun i => he0 ▸ concreteIntOf_bounded v0 i
    simp [he0 ▸ hv0, hbnd]
  · simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [hsome, PMF.pure_bind]
    have hne : gpvSyndromeOf fixedGoodA (0 : Fin 6 → ℤ) ≠ u0 := fun h => by
      have h0 := congr_fun h 0
      revert h0
      decide
    simp [hne]

open scoped ENNReal NNReal

/-- Ordinary-import unfolding check for exposed `gpvSisProb`, `gpvSisSolver`, `gpvSisHandler`,
and `gpvSisExtract` on `zeroForger`. -/
private theorem witness_gpvSisProb_unfold (A_sis : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1))) :
    let zeroForger : ROMSignature.Forger (Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1))) Unit
        (GPVSig 1 1) (Unit × GPVSalt 1) (Fin 1 → ZMod (2 ^ 1)) :=
      { Coins := Unit, coins := PMF.pure (),
        forge := fun _ _ => pure ((), (fun _ => false, 0)) }
    gpvSisProb 1 (PMF.pure 0) zeroForger = 0 ∧
      gpvSisSolver (PMF.pure 0) zeroForger A_sis = PMF.pure 0 := by
  intro zeroForger
  have hsol : ∀ B : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1)),
      gpvSisSolver (PMF.pure 0) zeroForger B = PMF.pure 0 := fun B => by
    unfold gpvSisSolver gpvSisHandler gpvSisExtract
    simp [zeroForger, List.lookup]
  refine ⟨?_, hsol A_sis⟩
  unfold gpvSisProb
  simp [hsol, Game.succProbability, SIS.IsSolution]


private theorem concreteIntOf_injective : Function.Injective concreteIntOf := by
  intro v₁ v₂ h
  funext i
  have hi := congr_fun h i
  simp only [concreteIntOf] at hi
  exact Fin.ext (by omega)

private noncomputable def concreteD : PMF (Fin 6 → ℤ) :=
  (PMF.uniformOfFintype (Fin 6 → Fin 4)).map concreteIntOf

private theorem concreteD_bounded : ∀ e ∈ concreteD.support, ∀ i, (e i).natAbs ≤ 3 := by
  intro e he i
  obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact concreteIntOf_bounded v i

private def concreteGood (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) : Prop :=
  (∃ i : Fin 6, (A i 0).val % 2 = 1) ∧ (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)

private instance : DecidablePred concreteGood := fun A =>
  inferInstanceAs (Decidable ((∃ i : Fin 6, (A i 0).val % 2 = 1) ∧
    (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)))


private theorem fixedGoodA_good : concreteGood fixedGoodA := by
  decide

private def pickGoodA (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :
    Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) :=
  if concreteGood A then A else fixedGoodA

private theorem pickGoodA_good (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :
    concreteGood (pickGoodA A) := by
  unfold pickGoodA
  split_ifs with h
  · exact h
  · exact fixedGoodA_good

private theorem card_pair_syndrome_param (a₀ : ZMod (2 ^ 3)) (ha₀ : a₀.val % 2 = 1)
    (a₁ : ZMod (2 ^ 3)) (ha₁_ne : a₁ ≠ 0) (ha₁_even : a₁.val % 2 = 0) (c : ZMod (2 ^ 3)) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      (p.1.val : ZMod (2 ^ 3)) * a₀ + (p.2.val : ZMod (2 ^ 3)) * a₁ = c).card = 2 := by
  have h : ∀ a₀ a₁ c : ZMod (2 ^ 3),
      a₀.val % 2 = 1 → a₁ ≠ 0 → a₁.val % 2 = 0 →
      (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        (p.1.val : ZMod (2 ^ 3)) * a₀ + (p.2.val : ZMod (2 ^ 3)) * a₁ = c).card = 2 := by
    decide +kernel
  exact h a₀ a₁ c ha₀ ha₁_ne ha₁_even

private def concreteSumEquiv {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) :
    Fin 2 ⊕ {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁} ≃ Fin 6 where
  toFun
    | .inl 0 => i₀
    | .inl 1 => i₁
    | .inr j => j.val
  invFun i :=
    if h0 : i = i₀ then .inl 0 else if h1 : i = i₁ then .inl 1 else .inr ⟨i, h0, h1⟩
  left_inv := by
    rintro (k | j)
    · fin_cases k <;> simp [hi₀₁.symm]
    · simp [j.property.1, j.property.2]
  right_inv i := by
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;> simp [h0, h1, hi₀₁.symm]

private def concreteVecEquiv {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) :
    (Fin 6 → Fin 4) ≃ (Fin 4 × Fin 4) × ({i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁} → Fin 4) where
  toFun v := ((v i₀, v i₁), fun j => v j.val)
  invFun
    | ⟨⟨a, b⟩, r⟩, i =>
      if h0 : i = i₀ then a else if h1 : i = i₁ then b else r ⟨i, h0, h1⟩
  left_inv v := funext fun i => by
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;> simp [h0, h1, hi₀₁.symm]
  right_inv
    | ⟨⟨_, _⟩, _⟩ =>
      Prod.ext (Prod.ext (by simp) (by simp [hi₀₁.symm]))
        (funext fun j => by simp [j.property.1, j.property.2])

private theorem concreteSyndrome_sum_split {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) (v : Fin 6 → Fin 4) :
    (gpvSyndromeOf A (concreteIntOf v)) 0 =
      ((v i₀).val : ZMod (2 ^ 3)) * A i₀ 0 + ((v i₁).val : ZMod (2 ^ 3)) * A i₁ 0 +
        ∑ j : {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁},
          ((v j.val).val : ZMod (2 ^ 3)) * A j.val 0 := by
  let eSum := concreteSumEquiv hi₀₁
  simp only [gpvSyndromeOf, castVector, concreteIntOf, Matrix.vecMul, dotProduct,
    Int.cast_natCast]
  rw [← Fintype.sum_equiv eSum
    (fun s => (((v (eSum s)).val : ℕ) : ZMod (2 ^ 3)) * A (eSum s) 0)
    (fun i => (((v i).val : ℕ) : ZMod (2 ^ 3)) * A i 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [eSum, concreteSumEquiv, add_assoc]

private theorem concreteSyndrome_fiber_card {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    (Finset.univ.filter fun v : Fin 6 → Fin 4 =>
      gpvSyndromeOf A (concreteIntOf v) = u).card = 512 := by
  classical
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁_ne, hi₁_even⟩⟩ := hA
  have hi₀₁ : i₀ ≠ i₁ := by
    rintro rfl
    omega
  let rest := {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁}
  have hcard_rest : Fintype.card rest = 4 := by
    have hc := Fintype.card_congr (concreteSumEquiv hi₀₁)
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    change 2 + Fintype.card rest = 6 at hc
    omega
  let eVec := concreteVecEquiv hi₀₁
  let tgt : (rest → Fin 4) → ZMod (2 ^ 3) := fun r =>
    u 0 - ∑ j : rest, ((r j).val : ZMod (2 ^ 3)) * A j.val 0
  let qFib : (Fin 4 × Fin 4) × (rest → Fin 4) → Prop
    | ((a, b), r) => (a.val : ZMod (2 ^ 3)) * A i₀ 0 + (b.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt r
  have hiff (v : Fin 6 → Fin 4) :
      gpvSyndromeOf A (concreteIntOf v) = u ↔ qFib (eVec v) := by
    rw [funext_iff, Fin.forall_fin_one, concreteSyndrome_sum_split hi₀₁ v]
    simp only [qFib, eVec, concreteVecEquiv, tgt, Equiv.coe_fn_mk, eq_sub_iff_add_eq]
    rfl
  let eFib1 :
      {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} ≃
        {x : (Fin 4 × Fin 4) × (rest → Fin 4) // qFib x} :=
    eVec.subtypeEquiv hiff
  let eFib2 :
      {x : (Fin 4 × Fin 4) × (rest → Fin 4) // qFib x} ≃
        Σ r : rest → Fin 4, {p : Fin 4 × Fin 4 //
          (p.1.val : ZMod (2 ^ 3)) * A i₀ 0 + (p.2.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt r} :=
    { toFun := fun ⟨((a, b), r), hp⟩ => ⟨r, ⟨(a, b), hp⟩⟩
      invFun := fun ⟨r, ⟨(a, b), hp⟩⟩ => ⟨((a, b), r), hp⟩
      left_inv := fun ⟨((_, _), _), _⟩ => rfl
      right_inv := fun ⟨_, ⟨(_, _), _⟩⟩ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr (eFib1.trans eFib2), Fintype.card_sigma]
  have hpair (r : rest → Fin 4) :
      Fintype.card {p : Fin 4 × Fin 4 //
        (p.1.val : ZMod (2 ^ 3)) * A i₀ 0 + (p.2.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt r} = 2 := by
    rw [Fintype.card_subtype]
    exact card_pair_syndrome_param (A i₀ 0) hi₀ (A i₁ 0) hi₁_ne hi₁_even (tgt r)
  simp only [hpair, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, hcard_rest]
  norm_num

private theorem concreteGood_surjective {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} := by
  have hcard := concreteSyndrome_fiber_card hA u
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun v : Fin 6 → Fin 4 =>
      gpvSyndromeOf A (concreteIntOf v) = u).card)
  exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩

private theorem concreteSyndrome_eq_uniform {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) :
    gpvSyndromeDist concreteD A = PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 3)) := by
  have hmap : gpvSyndromeDist concreteD A =
      (PMF.uniformOfFintype (Fin 6 → Fin 4)).map fun v => gpvSyndromeOf A (concreteIntOf v) := by
    simp only [gpvSyndromeDist, gpvJointDist, concreteD, PMF.map_comp]
    rfl
  rw [hmap]
  ext u
  rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    concreteSyndrome_fiber_card hA u]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num
  rw [div_eq_mul_inv, show (4096 : ℝ≥0∞) = 512 * 8 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

open Classical in
private noncomputable def concreteTrapdoor :
    DualRegev.GPVTrapdoor 1 6 3 {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A} where
  trapGen := do
    let A ← ProbComp.uniform (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    let A' := pickGoodA A
    return (A', ⟨A', pickGoodA_good A⟩)
  samplePre := fun ⟨A, hA⟩ u =>
    have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} :=
      concreteGood_surjective hA u
    (fun v : {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} =>
        concreteIntOf v.val) <$>
      ProbComp.uniform {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u}

private theorem concreteTrapdoor_trapGen_good
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support) :
    keys.2.val = keys.1 ∧ concreteGood keys.1 := by
  simp only [concreteTrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨A, _, rfl⟩ := hkeys
  exact ⟨rfl, pickGoodA_good A⟩

private theorem concreteTrapdoor_short : concreteTrapdoor.SamplesShortPreimages 3 := by
  intro keys hkeys u e he
  obtain ⟨hEq, hgood⟩ := concreteTrapdoor_trapGen_good hkeys
  rcases keys with ⟨A, ⟨A', hA'⟩⟩
  simp only at hEq
  subst hEq
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A' (concreteIntOf v) = u} :=
    concreteGood_surjective hA' u
  simp only [concreteTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff] at he
  obtain ⟨v, _, rfl⟩ := he
  exact ⟨v.property, fun i => concreteIntOf_bounded v.val i⟩

open Classical in
private theorem concreteCondPre_eq_map {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (u : Fin 1 → ZMod (2 ^ 3))
    [hne : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u}] :
    gpvCondPre concreteD A u =
      ((PMF.uniformOfFintype {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u}).map
        Subtype.val).map concreteIntOf := by
  let Q : PMF ((Fin 1 → ZMod (2 ^ 3)) × (Fin 6 → Fin 4)) :=
    (PMF.uniformOfFintype (Fin 6 → Fin 4)).map fun v => (gpvSyndromeOf A (concreteIntOf v), v)
  have hP : gpvJointDist concreteD A = Q.map (Prod.map id concreteIntOf) := by
    simp [gpvJointDist, concreteD, Q, PMF.map_comp, Function.comp_def, Prod.map]
  have hsuppQ : u ∈ (Q.map Prod.fst).support := by
    obtain ⟨v₀, hv₀⟩ := hne
    simp only [Q, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨v₀, PMF.mem_support_uniformOfFintype v₀, hv₀⟩
  have hPQ_fst : (gpvJointDist concreteD A).map Prod.fst = Q.map Prod.fst := by
    simp [hP, PMF.map_comp, Function.comp_def]
  have hcond : gpvCondPre concreteD A u = (PMF.conditionalSnd Q u).map concreteIntOf := by
    ext e
    rw [gpvCondPre, PMF.conditionalSnd_apply _ u (hPQ_fst ▸ hsuppQ), hPQ_fst]
    by_cases he : ∃ v, concreteIntOf v = e
    · obtain ⟨v, rfl⟩ := he
      have hinj :
          Function.Injective (Prod.map (id : (Fin 1 → ZMod (2 ^ 3)) → _) concreteIntOf) :=
        Function.Injective.prodMap Function.injective_id concreteIntOf_injective
      have hq : (PMF.map (Prod.map id concreteIntOf) Q) (u, concreteIntOf v) = Q (u, v) :=
        PMF.map_apply_of_injective Q hinj (u, v)
      rw [hP, hq, ← PMF.conditionalSnd_apply Q u hsuppQ v,
        PMF.map_apply_of_injective _ concreteIntOf_injective]
    · have h0 : (gpvJointDist concreteD A) (u, e) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h => by
          obtain ⟨p, _, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp (hP ▸ h)
          exact he ⟨p.2, congrArg Prod.snd hp⟩
      have h1 : ((PMF.conditionalSnd Q u).map concreteIntOf) e = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h => by
          obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp h
          exact he ⟨v, hv⟩
      rw [h0, ENNReal.zero_div, h1]
  rw [hcond, PMF.conditionalSnd_uniform_map (fun v => gpvSyndromeOf A (concreteIntOf v)) u]
  convert rfl

open Classical in
private theorem concrete_hpre
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 3)) :
    CloseTo (ProbComp.eval (concreteTrapdoor.samplePre keys.2 u))
      (gpvCondPre concreteD keys.1 u) 0 := by
  obtain ⟨hEq, _⟩ := concreteTrapdoor_trapGen_good hkeys
  rcases keys with ⟨A, ⟨A', hA'⟩⟩
  simp only at hEq
  subst hEq
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A' (concreteIntOf v) = u} :=
    concreteGood_surjective hA' u
  have heval : ProbComp.eval (concreteTrapdoor.samplePre ⟨A', hA'⟩ u) =
      ((PMF.uniformOfFintype {v : Fin 6 → Fin 4 // gpvSyndromeOf A' (concreteIntOf v) = u}).map
        Subtype.val).map concreteIntOf := by
    simp only [concreteTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    rfl
  rw [heval, concreteCondPre_eq_map u]
  exact CloseTo.refl _

open Classical in
private theorem concreteD_hpmax
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 3)) (e : Fin 6 → ℤ) :
    gpvCondPre concreteD keys.1 u e ≤ (((512 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨_, hgood⟩ := concreteTrapdoor_trapGen_good hkeys
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf keys.1 (concreteIntOf v) = u} :=
    concreteGood_surjective hgood u
  have hcard : Fintype.card {v : Fin 6 → Fin 4 // gpvSyndromeOf keys.1 (concreteIntOf v) = u} =
      512 := by
    rw [Fintype.card_subtype]
    exact concreteSyndrome_fiber_card hgood u
  rw [concreteCondPre_eq_map u, PMF.map_comp]
  refine RandomOracle.map_comp_apply_le_of_injective (g := id)
    (concreteIntOf_injective.comp Subtype.val_injective) (fun v => ?_) e
  simp [PMF.uniformOfFintype_apply, hcard, ENNReal.coe_inv]

private def concreteBadSet : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
  Finset.univ.filter fun A => ¬ concreteGood A

private theorem concreteBadSet_card_le : concreteBadSet.card ≤ 19721 := by
  let badNoOdd : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
    Finset.univ.filter fun A => ∀ i, (A i 0).val % 2 ≠ 1
  let badNoEven : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
    Finset.univ.filter fun A => ∀ i, ¬ (A i 0 ≠ 0 ∧ (A i 0).val % 2 = 0)
  have hsub : concreteBadSet ⊆ badNoOdd ∪ badNoEven := by
    intro A hA
    have hnot : ¬ ((∃ i : Fin 6, (A i 0).val % 2 = 1) ∧
        (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)) :=
      (Finset.mem_filter.mp hA).2
    rw [not_and_or, not_exists, not_exists] at hnot
    rcases hnot with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
  have colCard (P : ZMod (2 ^ 3) → Prop) [DecidablePred P] :
      (Finset.univ.filter fun A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) =>
        ∀ i, P (A i 0)).card ≤ (Fintype.card {z : ZMod (2 ^ 3) // P z}) ^ 6 := by
    let S := Finset.univ.filter fun A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) =>
      ∀ i, P (A i 0)
    let f : ↥S → Fin 6 → {z : ZMod (2 ^ 3) // P z} :=
      fun A i => ⟨A.val i 0, (Finset.mem_filter.mp A.property).2 i⟩
    have hinj : Function.Injective f := fun A B hAB => Subtype.ext <| by
      ext i j
      fin_cases j
      exact congrArg Subtype.val (congr_fun hAB i)
    calc S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin 6 → {z : ZMod (2 ^ 3) // P z}) :=
          Fintype.card_le_of_injective f hinj
      _ = (Fintype.card {z : ZMod (2 ^ 3) // P z}) ^ 6 := by
          rw [Fintype.card_fun, Fintype.card_fin]
  have hnoOdd : badNoOdd.card ≤ 4096 := by
    have h4 : Fintype.card {z : ZMod (2 ^ 3) // z.val % 2 ≠ 1} = 4 := by decide
    exact (colCard _).trans_eq (by rw [h4])
  have hnoEven : badNoEven.card ≤ 15625 := by
    have h5 : Fintype.card {z : ZMod (2 ^ 3) // ¬ (z ≠ 0 ∧ z.val % 2 = 0)} = 5 := by decide
    exact (colCard _).trans_eq (by rw [h5])
  calc concreteBadSet.card ≤ (badNoOdd ∪ badNoEven).card := Finset.card_le_card hsub
    _ ≤ badNoOdd.card + badNoEven.card := Finset.card_union_le _ _
    _ ≤ 19721 := by omega

private theorem concreteTrapdoor_hkey :
    CloseTo ((ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))))
      ((19721 / 262144 : ℝ≥0) : ℝ≥0∞) := by
  have hfst : (ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst =
      (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))).map pickGoodA := by
    simp only [concreteTrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
    rfl
  rw [hfst]
  refine (CloseTo.of_le_off_event (concreteBadSet : Set _) fun A hA => ?_).symm.mono ?_
  · have hgood : concreteGood A :=
      by_contra fun hneg => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hneg⟩)
    simpa [pickGoodA, hgood] using
      PMF.le_map_apply (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))) pickGoodA A
  · rw [PMF.toOuterMeasure_apply_finset]
    have hcard : (Fintype.card (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) : ℝ≥0∞) = 262144 := by
      rw [Fintype.card_congr
        (Matrix.of (α := ZMod (2 ^ 3)) (m := Fin 6) (n := Fin 1)).symm,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
      norm_num
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, hcard]
    have hbad : (concreteBadSet.card : ℝ≥0∞) ≤ 19721 := by exact_mod_cast concreteBadSet_card_le
    refine (mul_le_mul_of_nonneg_right hbad bot_le).trans_eq ?_
    rw [ENNReal.coe_div (by norm_num), div_eq_mul_inv]
    norm_num

open Classical in
private noncomputable def concreteSolve (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    (u : Fin 1 → ZMod (2 ^ 3)) : Fin 6 → ℤ :=
  if hA : concreteGood A then
    concreteIntOf (Classical.choice (concreteGood_surjective hA u)).val
  else 0

private theorem concreteSolve_syndrome {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    gpvSyndromeOf A (concreteSolve A u) = u := by
  simp only [concreteSolve, hA, ↓reduceDIte]
  exact (Classical.choice (concreteGood_surjective hA u)).property

private theorem concreteSolve_bounded (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    (u : Fin 1 → ZMod (2 ^ 3)) (i : Fin 6) :
    (concreteSolve A u i).natAbs ≤ 3 := by
  by_cases hA : concreteGood A
  · simp only [concreteSolve, hA, ↓reduceDIte]
    exact concreteIntOf_bounded _ i
  · simp [concreteSolve, hA]

private noncomputable def sampleConcreteForger :
    ROMSignature.Forger (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) (Fin 2) (GPVSig 6 4)
      (Fin 2 × GPVSalt 4) (Fin 1 → ZMod (2 ^ 3)) where
  Coins := Unit
  coins := PMF.pure ()
  forge A _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
        (Fin 1 → ZMod (2 ^ 3)))
      (.inl (0 : Fin 2))
    let u ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
        (Fin 1 → ZMod (2 ^ 3)))
      (.inr ((1 : Fin 2), fun _ => false))
    return (1, (fun _ => false, concreteSolve A u))

private theorem sampleConcreteForger_callBounded : sampleConcreteForger.CallBounded 1 1 := by
  intro A _
  have mkCost (cost : Fin 2 ⊕ Fin 2 × GPVSalt 4 → ℕ)
      (hsum : cost (.inl 0) + cost (.inr ((1 : Fin 2), fun _ => false)) ≤ 1) :
      OracleComp.IsCostBounded cost (sampleConcreteForger.forge A ()) 1 :=
    ((OracleComp.IsCostBounded.query (cost := cost) (.inl 0)).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := cost)
          (.inr ((1 : Fin 2), fun _ => false)))).mono hsum
  exact ⟨mkCost ROMSignature.signingCost (by simp [ROMSignature.signingCost]),
    mkCost ROMSignature.hashCost (by simp [ROMSignature.hashCost])⟩

private theorem mem_support_eufCmaGame_sampleConcreteForger {b : Bool}
    (hb : b ∈ (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
      sampleConcreteForger).support) : b = true := by
  unfold ROMSignature.eufCmaGame at hb
  simp only [gpvSigSchemeIdeal, sampleConcreteForger, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind] at hb
  supp_cases hb with ⟨keys, hkeys, forged, hforged, verified, hverified, rfl⟩
  have hgood : concreteGood keys.1 := (concreteTrapdoor_trapGen_good hkeys).2
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hforged
  supp_cases hforged with ⟨⟨_sig0, st1⟩, hq1, ⟨u, st2⟩, hq2, rfl⟩
  supp_cases hq1 [ROMSignature.handler] with ⟨coins0, _, signed0, _, heq1⟩
  obtain ⟨_, rfl⟩ := heq1
  supp_cases hq2 [ROMSignature.handler] with ⟨ans, hans, heq2⟩
  obtain ⟨rfl, rfl⟩ := heq2
  have hlookup : ans.2.lookup ((1 : Fin 2), fun _ : Fin 4 => false) = some ans.1 := by
    cases hloc : signed0.2.lookup ((1 : Fin 2), fun _ : Fin 4 => false) <;>
      supp_cases hans [ROMSignature.oracle, memoize, hloc]
    · simp
    · exact hloc
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, ROMSignature.oracle, memoize, hlookup,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.mem_support_pure_iff] at hverified
  subst hverified
  simp [concreteSolve_syndrome hgood, concreteSolve_bounded]

private theorem sampleConcreteForger_succProbability_eq_one :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
      sampleConcreteForger) = 1 := by
  let g := ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
    sampleConcreteForger
  have hfalse : g false = 0 :=
    (PMF.apply_eq_zero_iff g false).mpr fun h =>
      Bool.false_ne_true (mem_support_eufCmaGame_sampleConcreteForger h)
  have hsum := PMF.apply_true_add_apply_false g
  rw [hfalse, add_zero] at hsum
  simp [Game.succProbability, g, hsum]

/-- Non-vacuity witness for `gpvSigSchemeIdeal_correct` and `gpv_ideal_euf_cma_to_sis` at
`(n = 1, m = 6, w = 3, bound = 3, lam = 4)`: rules out trivial `2 ^ 3` solutions and forces
`2 / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger` with total additive error `≤ 1 / 3 < 1`. -/
private theorem witness_concrete_euf_cma_to_sis :
    2 * 3 < 2 ^ 3 ∧
      (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3).Correct ∧
      (∀ A : Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)),
        ¬ SIS.IsSolution A (2 * 3) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ))) ∧
      (1 : ℝ≥0) / 3 <
        Game.succProbability
          (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
            sampleConcreteForger) ∧
      (1 : ℝ≥0) / 3 < (1 : ℝ≥0) ∧
      (2 : ℝ≥0) / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger ∧
      Game.succProbability
        (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
          sampleConcreteForger) ≤
        gpvSisProb 3 concreteD sampleConcreteForger + (1 : ℝ≥0) / 3 := by
  have htriv : ∀ A : Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)),
      ¬ SIS.IsSolution A (2 * 3) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ)) := fun A h => by
    obtain ⟨_, hnorm, _⟩ := h
    have h0 := hnorm 0
    simp at h0
  have hsyn : ∀ keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 3)))
        (gpvSyndromeDist concreteD keys.1) 0 := fun _ hkeys => by
    rw [concreteSyndrome_eq_uniform (concreteTrapdoor_trapGen_good hkeys).2]
    exact CloseTo.refl _
  have hred := gpv_ideal_euf_cma_to_sis (n := 1) (m := 6) (w := 3) (lam := 4) (bound := 3)
    (q_s := 1) (q_h := 1) (p_max := (512 : ℝ≥0)⁻¹) concreteTrapdoor
    concreteD concreteD_bounded sampleConcreteForger sampleConcreteForger_callBounded
    concreteTrapdoor_hkey (fun _ hkeys u _ => concrete_hpre hkeys u) hsyn
    (fun _ hkeys u _ e => concreteD_hpmax hkeys u e)
  have hmax : ((512 : ℝ≥0)⁻¹ : ℝ≥0) ≤ ((2 : ℝ≥0) ^ (3 * 1))⁻¹ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have herr : (19721 / 262144 : ℝ≥0) + ((1 : ℕ) : ℝ≥0) * 0 + ((1 + 1 : ℕ) : ℝ≥0) * 0 +
      ((1 * (1 + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 4 +
      max ((512 : ℝ≥0)⁻¹) ((2 : ℝ≥0) ^ (3 * 1))⁻¹ ≤ (1 : ℝ≥0) / 3 := by
    rw [max_eq_right hmax, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hbound :
      Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
        sampleConcreteForger) ≤
      gpvSisProb 3 concreteD sampleConcreteForger + (1 : ℝ≥0) / 3 :=
    le_trans (by simpa only [add_assoc] using hred) (add_le_add le_rfl herr)
  have hsucc := sampleConcreteForger_succProbability_eq_one
  have hsis : (2 : ℝ≥0) / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger := by
    have hb' := hbound
    rw [hsucc, ← NNReal.coe_le_coe] at hb'
    rw [← NNReal.coe_le_coe]
    push_cast at hb' ⊢
    linarith
  refine ⟨by decide, gpvSigSchemeIdeal_correct concreteTrapdoor concreteTrapdoor_short, htriv, ?_,
    by norm_num, hsis, hbound⟩
  rw [hsucc]
  norm_num

/-- Sharp `0`-hash-query upper bound (`(2 ^ (3 * 1))⁻¹ = 1 / 8`), matching `(0, 0)`-query guessing
witness, strict-below-`1 / 8` refutation, and `w = 0` degenerate-modulus refutation over a
`κ`-indexed trapdoor family. -/
private theorem witness_gpv_concrete_boundaries :
    Game.SuccWithin (gpvEufCmaGameFamily (fun _ => 3) (fun _ => concreteTrapdoor))
      (fun κ (q_s : ℕ) f =>
        WithinGPVCalls (fun _ => 1) (fun _ => 6) (fun _ => 3) (fun _ => 4) (fun _ => Fin 2)
          κ (q_s, 0) f)
      (fun _ _ => (1 : ℝ≥0) / 8) ∧
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
      (gpvConstZeroForger 1 6 3 4 (0 : Fin 2))) = (1 : ℝ≥0) / 8 ∧
    ¬ Game.SuccWithin (gpvEufCmaGameFamily (fun _ => 3) (fun _ => concreteTrapdoor))
      (WithinGPVCalls (fun _ => 1) (fun _ => 6) (fun _ => 3) (fun _ => 4) (fun _ => Fin 2))
      (fun _ _ => (1 : ℝ≥0) / 16) ∧
    ¬ Game.SuccWithin (gpvEufCmaGameFamily (fun _ => 3)
        (fun κ => ({ trapGen := pure (0, (0 : Fin (κ + 1))), samplePre := fun _ _ => pure 0 } :
          DualRegev.GPVTrapdoor 1 6 0 (Fin (κ + 1)))))
      (WithinGPVCalls (fun _ => 1) (fun _ => 6) (fun _ => 0) (fun _ => 4) (fun _ => Fin 2))
      (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := succWithin_gpvEufCmaGame_zeroHash (n := fun _ => 1) (m := fun _ => 6)
      (w := fun _ => 3) (lam := fun _ => 4) (M := fun _ => Fin 2)
      (fun _ => 3) (fun _ => concreteTrapdoor)
    exact fun κ q_s f hcall => (h κ q_s f hcall).trans (by norm_num)
  · exact (succProbability_gpvEufCmaGame_constZeroForger (M := Fin 2) (lam := 4) (bound := 3)
      concreteTrapdoor 0).trans (by norm_num)
  · exact not_succWithin_gpvEufCmaGame_zeroHash_of_lt (fun _ => 3) (fun _ => concreteTrapdoor)
      (fun _ => (0 : Fin 2)) 0 (0, 0) (gpvConstZeroForger_callBounded 1 6 3 4 0) (by norm_num)
  · exact not_succWithin_gpvEufCmaGame_zeroHash_of_lt (fun _ => 3)
      (fun κ => ({ trapGen := pure (0, (0 : Fin (κ + 1))), samplePre := fun _ _ => pure 0 } :
        DualRegev.GPVTrapdoor 1 6 0 (Fin (κ + 1))))
      (fun _ => (0 : Fin 2)) 0 (0, 0) (gpvConstZeroForger_callBounded 1 6 0 4 0) (by norm_num)

end CslibFrontierTests.Crypto.GPVSignature

end GPVSignatureSection
