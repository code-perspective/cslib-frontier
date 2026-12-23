/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainChallenge
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Yao's protocol in the plain model: asymptotic security for a uniform circuit family

This module is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] (#6045, criterion 2), not the full two-party theorem. It fixes how machines get
the function descriptions of the plain-model family `Yao.kdfDDHProbFamily Gs F H c`, proves the
asymptotic statistical bound and `ProtocolFamily.SemiHonestSecure` for the empty coalition `∅` and
a corrupted garbler `{0}` (using `Yao.isPPT_kdfDDHProbSim_garbler`), and lifts the
corrupted-evaluator bound of `DrawnTransfer.lean` to asymptotic negligibility under `F.SecureKDF`,
`F.DDH`, and `Gs.PrvSimSecure` (and stand-alone `ProtocolFamily.SemiHonestSecure` at `{1}` under
the novel `Gs.PrvSimSecureUniversal`, using `Yao.isPPT_kdfDDHProbSim_evaluator`).

## How machines get the circuit

The family takes the function descriptions as a parameter `c : ℕ → Yao.Params Gs`. Its public
parameters are the group descriptions of `F` only, and `Yao.kdfDDHProbEncoding` writes no function
description. Efficiency statements about the family use one convention: **the family of function
descriptions is uniform**, that is

`ComputableInPolyTime c encUnary (Yao.encParams encFn)`,

together with `ComputableInPolyTime Gs.inLen encFn encUnary`, the hypothesis of the hybrid-model
theorems of `CslibFrontier/Crypto/Protocols/MPC/Yao/Security.lean`. Every simulator, environment
and reduction reads `1ⁿ` and computes `c n` from it. The public parameters of the family are not
changed, so the definitions of the earlier steps stand as they are.

This differs from `Yao.family`, whose public parameters are the function description, drawn by a
setup law and given to the environment. A uniform family is the case of a deterministic sampler
there (`fun n => pure (c n)`); a randomized choice of the function is not covered here. How either
form compares with the statement of [LindellPinkas2009] was not checked against the source in this
step.

`Yao.encParams_evaluatorLen_polyTime` (`CslibFrontier/Crypto/Protocols/MPC/Yao/Family.lean`) is
the first consequence: the number of transfers `(c n).evaluatorLen` is computed in polynomial time,
so it is polynomially bounded (`ComputableInPolyTime.polynomiallyBounded`), and so is the number
`Nat.log 2 k + 1` of fair coins that draw a transfer below a power of two above `k` transfers, with
`2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 2`.

## What is proved

* `Yao.negligible_advantage_kdfDDHProbFamily_garbler` (corrupted garbler): when the number of
  transfers is polynomially bounded, the advantage of **every** environment, efficient or not,
  between the real game and the ideal game with the composed simulator family `Yao.kdfDDHProbSim`
  is negligible. It is the asymptotic form of the statistical bound
  `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le`.
* `Yao.kdfDDHProbFamily_semiHonestSecure_empty` (empty coalition `∅`): `Yao.kdfDDHProbFamily` is
  semi-honest secure against `∅` for every encoding with exact `0` advantage for all `n ≥ 1`, with
  no hardness assumption and no polynomial bound on `(c n).evaluatorLen`.
* `Yao.kdfDDHProbFamily_semiHonestSecure_garbler` (Case 1, corrupted garbler `{0}`): under the
  uniform circuit-family convention and polynomial-time coin counts of `Gs`, `Yao.kdfDDHProbFamily`
  satisfies `ProtocolFamily.SemiHonestSecure` at `{0}` for `Yao.kdfDDHProbEncoding Gs F H c`,
  witnessed by the composed simulator certified uniform strict PPT in
  `Yao.isPPT_kdfDDHProbSim_garbler`. Security is unconditional (statistical) and requires no
  hardness assumption; the key length `msgLen n` may grow with `n`.

* `Garbling.Scheme.PrvSimSecure.exists_sim_kdfDDHProbFamily_evaluator` (Case 2, corrupted
  evaluator `{1}`, standard assumptions): under `Gs.PrvSimSecure`, `F.SecureKDF`, and `F.DDH`, for
  every uniform strict-PPT environment `Z` at `{1}`, there exists a uniform strict-PPT simulator
  family with negligible distinguishing advantage (`∀ Z ∃ S` quantifier order; `msgLen n` may grow
  with `n` on the support of `setup n`).
* `Garbling.Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator` (Case 2,
  corrupted evaluator `{1}`, universal garbling simulator): under the novel
  `Gs.PrvSimSecureUniversal` (`manual/programs-crypto-and-probability/assumptions.md`),
  `F.SecureKDF`, and `F.DDH`, `Yao.kdfDDHProbFamily` satisfies stand-alone
  `ProtocolFamily.SemiHonestSecure` at `{1}` for `Yao.kdfDDHProbEncoding Gs F H c`.

## What is not proved

* **Full two-party [LindellPinkas2009], Theorem 7 remains open under #6045.** The results here
  cover stand-alone `ProtocolFamily.SemiHonestSecure` for a uniform deterministic circuit family
  `c` (not UC security, not randomized circuit setup), and the `{1}` `SemiHonestSecure` (`∃ S ∀ Z`)
  theorem uses the novel universal-simulator notion `Gs.PrvSimSecureUniversal` (while standard
  `Gs.PrvSimSecure` gives `∀ Z ∃ S` via `exists_sim_kdfDDHProbFamily_evaluator`).

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.negligible_advantage_kdfDDHProbFamily_garbler`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_empty`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_garbler`
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecure.exists_sim_kdfDDHProbFamily_evaluator`
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Garbling Turing.MultiTapeTM
open scoped NNReal

variable {Fn : Type} {Gs : Scheme Fn}

/-- Step towards [LindellPinkas2009], Theorem 7 for a corrupted garbler, not the full two-party
theorem (#6045): this lemma proves the statistical bound over arbitrary environments;
`Yao.kdfDDHProbFamily_semiHonestSecure_garbler` pairs it with `Yao.isPPT_kdfDDHProbSim_garbler` to
establish `ProtocolFamily.SemiHonestSecure` at `{0}` (see
`Scheme.PrvSimSecure.exists_sim_kdfDDHProbFamily_evaluator` and
`Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator` for `{1}`).

Let the group description be drawn from any setup law, and let `Z` be **any** environment, efficient
or not, against the plain-model family `Yao.kdfDDHProbFamily Gs F H c` with a corrupted garbler.
Suppose that

* the garbling scheme `Gs` is correct with a projective encoding and tokens of length `msgLen n`
  (`Gs.HasTokenLength`),
* every derived key `H (d, F.encode d r)` has length `msgLen n` for every group description `d`
  that the setup law can draw at `n`,
* the simulators at the coalition `{0}` are `Yao.garblerSim Gs n (c n)` for Yao's protocol,
  `maskedOTSenderSimWith` with raw fair-coin pad-exponent bit strings `F.kdfPadBitsProb n d` for
  the masked transfer and `F.ddhOTSenderSimProb n d` for the DDH transfer, and
* the number of transfers `(c n).evaluatorLen` is polynomially bounded.

Then the advantage of `Z` between `ProtocolFamily.realGame` and `ProtocolFamily.idealGame` with the
composed simulator family `Yao.kdfDDHProbSim` is negligible: it is at most
`(c n).evaluatorLen * (2 / 2 ^ n)` from `n = 1` on
(`Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le`). No hardness assumption is
involved. The key length `msgLen n` may grow with `n`. -/
theorem negligible_advantage_kdfDDHProbFamily_garbler
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {0})
    (hT₁ : ∀ n, T₁ n {0} = garblerSim Gs n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSimWith (F.kdfPadBitsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (hk : PolynomiallyBounded fun n => (c n).evaluatorLen) :
    Negligible fun n => Game.advantage
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0} Z n)
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbSim F H c T₁ Sm S₂ {0}) Z n) := by
  have hle : ∀ᶠ n in Filter.atTop, Game.advantage
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0} Z n)
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbSim F H c T₁ Sm S₂ {0}) Z n) ≤
      ((c n).evaluatorLen : ℝ≥0) * (2 / (2 : ℝ≥0) ^ n) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Game.advantage_comm]
    simpa only [Nat.cast_ofNat] using
      advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen c
        T₁ Sm S₂ Z hn (hT₁ n) (hSm n) (hS₂ n) (hH n) (hlabel n)
  negligible eventually hle

/-- Any `PMF` over a `Unique` type equals `PMF.pure default`. -/
private theorem pmf_eq_pure_of_unique {α : Type} [Unique α] (p : PMF α) :
    p = PMF.pure default := by
  ext x
  rcases Subsingleton.elim x default with rfl
  simp only [PMF.pure_apply, ↓reduceIte]
  simpa [tsum_eq_single default fun y hy => False.elim (hy (Subsingleton.elim y default))] using
    p.tsum_coe

/-- Projecting a `{0}` (or any `J`) `idealJoint = realJoint` equality to `∅` gives exact equality
at `∅` for every empty-coalition simulator `S₀`. -/
private theorem idealJoint_empty_of_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} {f : Functionality m In Out}
    {P : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {J : Finset (Fin m)} {SJ : CoalitionSimulator sc In Coins Out J}
    (S₀ : CoalitionSimulator sc In Coins Out ∅) {x : (i : Fin m) → In i}
    (hJ : (idealJoint f J SJ x).eval = P.realJoint W J x) :
    (idealJoint f ∅ S₀ x).eval = P.realJoint W ∅ x := by
  have hmap := congrArg (PMF.map (Prod.map (fun _ => (default : (i : (∅ : Finset (Fin m))) →
      PartyView In Coins sc i.val)) id)) hJ
  have hlhs : (idealJoint f J SJ x).eval.map (Prod.map (fun _ =>
      (default : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)) id) =
      (idealJoint f ∅ S₀ x).eval := by
    simp only [idealJoint, pmf_norm]
    refine congrArg ((f x).eval.bind ·) (funext fun a => ?_)
    dsimp only [Prod.map, id_eq]
    rw [PMF.bind_const, pmf_eq_pure_of_unique (S₀ ((∅ : Finset (Fin m)).restrict x)
      ((∅ : Finset (Fin m)).restrict a)).eval, PMF.pure_bind]
  have hrhs : (P.realJoint W J x).map (Prod.map (fun _ =>
      (default : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)) id) =
      P.realJoint W ∅ x := by
    simp only [Protocol.realJoint, pmf_norm]
    exact congrArg (PMF.map · (P.evalWith W x))
      (funext fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
  exact hlhs.symm.trans (hmap.trans hrhs)

/-- Each inner `ddhOTProbProtocol` hop in `composeRoundEnv` over `∅` has zero advantage. -/
private theorem advantage_ddhOTProb_roundGame_empty_nonpos
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (hS₂ : S₂ ∅ = SimulatorFamily.empty F.ddhOTProbFamily n d)
    (q₀ : (i : Fin 2) → OTIn (List Bool) i)
    (guess₀ : ((i : (∅ : Finset (Fin 2))) → PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) i.val) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) :
    Game.advantage
      ((composeRoundEnv (F.kdfMaskedOTProb H n d)
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂) ∅ q₀ guess₀ 0).bind
        (Composition.roundGame fun op J q =>
          (idealJoint (otWorld (F.Carrier d) op) J (S₂ J) q).eval))
      ((composeRoundEnv (F.kdfMaskedOTProb H n d)
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂) ∅ q₀ guess₀ 0).bind
        (Composition.roundGame fun _ J q =>
          (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) ≤
      0 := by
  refine Game.advantage_bind_le_of_support _ _ _ fun x' hx' => ?_
  rcases x' with b | c₂
  · exact Game.advantage_self _ |>.le
  · have hJ0 : c₂.coalition = ∅ :=
      Composition.ForallChallenge.of_mem_support_composeRoundEnv (Q := fun _ J _ => J = ∅)
        _ _ _ _ _ _ _ _ _ (fun _ _ => by
          refine ⟨Finset.ext fun _ => Composition.mem_subCoalition, fun _ => trivial⟩) hx'
    rcases c₂ with ⟨⟨⟩, J, q, _⟩
    dsimp only at hJ0
    have hddh : (idealJoint (otWorld (F.Carrier d) ()) J (S₂ J) q).eval =
        (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q := by
      rw [hJ0, hS₂]; exact F.idealJoint_ddhOTProb_empty n d q
    simp only [Composition.roundGame, Sum.elim_inr, hddh, Game.advantage_self, le_rfl]

/-- Any masked-DDH-OT transfer on an input whose chosen string has length `msgLen` has zero
advantage at `∅`. -/
private theorem advantage_maskedOT_empty_nonpos
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen n : ℕ)
    (d : F.Desc) (hHd : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool))
      (OTIn (List Bool)) MaskedOTBitCoins (OTOut (List Bool)) J)
    (q : (i : Fin 2) → OTIn (List Bool) i) (hq : (otOutputs q 1).length = msgLen)
    (guess : _ → ProbComp Bool) :
    Game.advantage ((idealJoint (otFunctionality (List Bool)) ∅ (Sm ∅) q).eval.bind
        fun r => (guess r).eval)
      (((F.kdfMaskedOTProb H n d).realJoint (otWorld (F.Carrier d)) ∅ q).bind
        fun r => (guess r).eval) ≤ 0 := by
  have hm := idealJoint_empty_of_eq (Sm ∅)
    (idealJoint_maskedOTWith_sender (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) q fun r => F.kdfMask_kdfMask H d r (by rw [hHd r]; exact hq))
  rw [hm, PrimeOrderGroupFamily.kdfMaskedOTProb, Game.advantage_self]

/-- Exact `0` empty-coalition distinguishing advantage at each `n ≥ 1` for `Yao.kdfDDHProbFamily`
with any simulator family `S₀` and any environment `Z`. -/
theorem advantage_realGame_idealGame_kdfDDHProbFamily_empty_eq_zero
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (S₀ : SimulatorFamily (kdfDDHProbFamily Gs F H c) ∅)
    {n : ℕ} (hn : 0 < n)
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : Gs.HasTokenLength n (c n).fn (msgLen n))
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup ∅) :
    Game.advantage
        ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup ∅ Z n)
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup ∅
          S₀ Z n) =
      0 := by
  refine le_antisymm ?_ (by positivity)
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame]
  refine Game.advantage_bind_le_of_support _ _ _ fun d d_mem => ?_
  simp only [d_mem, ↓reduceDIte]
  refine Game.advantage_bind_le_nnreal _ _ _ fun ch => ?_
  rw [Game.advantage_comm]
  let S₂ : (J : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ J := fun J =>
    if h : J = ∅ then h ▸ SimulatorFamily.empty F.ddhOTProbFamily n d
    else Simulators.Internal.garblerS₂ F n d J
  rw [(ProtocolFamily.idealJoint_empty_eq_map_outputs (Yao.functionality Gs (c n)) (S₀ n d)
      ch.inputs).trans (ProtocolFamily.idealJoint_empty_eq_map_outputs (Yao.functionality Gs (c n))
      (composeSim (protocol Gs n (c n)) (Simulators.Internal.garblerT₁ c n ∅) fun _ J =>
        composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
          (seqBatchOTSim (c n).evaluatorLen (List Bool) J) fun _ J =>
          composeSim (F.kdfMaskedOTProb H n d)
            (Simulators.Internal.garblerSm F n d J) fun _ => S₂) ch.inputs).symm]
  have hmix := advantage_bind_compose_seqBatchOT_maskedOTWith_le_sum_roundGame
    (m := fun _ : Unit => 2) (spec₂ := fun _ : Unit => noOracleSpec)
    (sc₂ := fun _ : Unit => ddhOTSchedule (F.Carrier d))
    (Coins₂ := fun _ : Unit => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
    (G := fun _ : Unit => F.Carrier d) (C := fun _ : Unit => List Bool × List Bool)
    (M := List Bool) (p := PMF.pure (Sum.inr ()))
    (k := (c n).evaluatorLen) (sc₁ := fun _ => schedule (c n)) (In := fun _ => Input (c n))
    (Coins₁ := fun _ => Coins) (Out := fun _ _ => List Bool) (fun () => protocol Gs n (c n))
    (fun () => F.kdfMask H d) (fun () => F.kdfMask H d) (fun () => F.kdfPadsOfBits d)
    (fun () => F.kdfPadBitsProb n d)
    (fun () => noOracleWorld) (fun () => F.ddhOTProbProtocol n d)
    (fun () => Simulators.Internal.garblerSm F n d) (fun () => S₂)
    (fun () => Yao.functionality Gs (c n)) (fun () => Simulators.Internal.garblerT₁ c n)
    (fun () => ∅) (fun () => ch.inputs) (fun () r => Z.guess n d ch.state r) 1 fun () => le_rfl
  simp only [pmf_norm, Sum.elim_inr] at hmix
  refine hmix.trans ?_
  rw [idealJoint_empty_of_eq _ (Yao.idealJoint_garblerSim hproj hcorrect hn (c n) ch.inputs),
    Game.advantage_self, zero_add]
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have hE c_op c_coal c_q c_guess (hc' : Sum.inr ⟨c_op, c_coal, c_q, c_guess⟩ ∈
      (composeSeqBatchOTRoundEnv (c n).evaluatorLen (List Bool) (protocol Gs n (c n))
        noOracleWorld ((F.kdfMaskedOTProb H n d).compose fun _ => F.ddhOTProbProtocol n d)
        (fun J => composeSim (F.kdfMaskedOTProb H n d)
          (Simulators.Internal.garblerSm F n d J) fun _ => S₂) ∅ ch.inputs
        (fun r => Z.guess n d ch.state r) i j).support) :=
    coalition_length_of_mem_support_composeSeqBatchOTRoundEnv _ _ _ _ _ _ _ _ _ _ ∅ (msgLen n)
      (fun r hr => (forallChallenge_protocol_iff n (c n) ∅ _ ch.inputs r).mpr
        ⟨Finset.ext fun _ => Composition.mem_subCoalition,
          length_transferQueries_garbler hlabel ch.inputs r hr⟩) hc'
  refine add_nonpos ?_ ?_
  · refine Game.advantage_bind_le_of_support _ _ _ fun c' hc' => ?_
    rcases c' with b | ⟨c_op, c_coal, c_q, c_guess⟩
    · exact (Game.advantage_self _).le
    · obtain ⟨rfl, hq⟩ := hE c_op c_coal c_q c_guess hc'
      exact advantage_maskedOT_empty_nonpos F H (msgLen n) n d (hH d d_mem)
        (Simulators.Internal.garblerSm F n d) c_q hq _
  · refine Game.advantage_bind_le_of_support _ _ _ fun c' hc' => ?_
    rcases c' with b | ⟨c_op, c_coal, c_q, c_guess⟩
    · exact (Game.advantage_self _).le
    · obtain ⟨rfl, _⟩ := hE c_op c_coal c_q c_guess hc'
      exact advantage_ddhOTProb_roundGame_empty_nonpos F H n d S₂ (dite_eq_left rfl)
        c_q c_guess

/-- Step towards [LindellPinkas2009], Theorem 7 for the empty coalition `∅`, not the full
two-party theorem (#6045).

Under any setup law, projective and correct garbling with tokens of length `msgLen n`, and derived
keys of length `msgLen n` on the support of `setup n`, the plain-model family
`Yao.kdfDDHProbFamily Gs F H c` is semi-honest secure against `∅` for every encoding `E` with exact
`0` advantage at all `n ≥ 1`. No hardness assumption and no polynomial bound on `(c n).evaluatorLen`
are required, and `msgLen n` may grow with `n`. -/
theorem kdfDDHProbFamily_semiHonestSecure_empty
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (E : (kdfDDHProbFamily Gs F H c).Encoding) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup ∅ E := by
  refine ProtocolFamily.SemiHonestSecure.empty_of_forall_negligible
    (I := ∅) (S := SimulatorFamily.empty (kdfDDHProbFamily Gs F H c)) (fun Z => ?_) E
  have hzero : ∀ᶠ n in Filter.atTop,
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup ∅ Z n).advantage
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup ∅
          (SimulatorFamily.empty (kdfDDHProbFamily Gs F H c)) Z n) ≤ (0 : ℝ≥0) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact (advantage_realGame_idealGame_kdfDDHProbFamily_empty_eq_zero hproj hcorrect F setup H
      msgLen c _ hn (hH n) (hlabel n) Z).le
  negligible eventually hzero

/-- Step towards [LindellPinkas2009], Theorem 7, Case 1 (corrupted garbler `{0}`), not the full
two-party theorem (#6045; see `Scheme.PrvSimSecure.exists_sim_kdfDDHProbFamily_evaluator` and
`Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator` for `{1}`).

Under any setup law, a uniform polynomial-time circuit family `c`, a projective and correct
garbling scheme `Gs` with polynomial-time `inLen` and `coins` and tokens of length `msgLen n`, and
derived keys `H (d, F.encode d r)` of length `msgLen n` on the support of `setup n`, the
plain-model family `Yao.kdfDDHProbFamily Gs F H c` satisfies `ProtocolFamily.SemiHonestSecure`
against a corrupted garbler `{0}` for `Yao.kdfDDHProbEncoding Gs F H c`. Security is unconditional
(statistical) and requires no hardness assumption; the composed simulator is certified uniform
strict PPT by `Yao.isPPT_kdfDDHProbSim_garbler`, and `msgLen n` may grow with `n`. -/
theorem kdfDDHProbFamily_semiHonestSecure_garbler
    {encFn : Fn ↪ List Bool}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup {0} (kdfDDHProbEncoding Gs F H c) :=
  ⟨kdfDDHProbSim F H c (Simulators.Internal.garblerT₁ c) (Simulators.Internal.garblerSm F)
      (Simulators.Internal.garblerS₂ F) {0},
    isPPT_kdfDDHProbSim_garbler F H c (Simulators.Internal.garblerT₁ c)
      (Simulators.Internal.garblerSm F) (Simulators.Internal.garblerS₂ F)
      hc hinLen hcoins
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl),
    fun Z _ => negligible_advantage_kdfDDHProbFamily_garbler hproj hcorrect F setup H msgLen c
      (Simulators.Internal.garblerT₁ c) (Simulators.Internal.garblerSm F)
      (Simulators.Internal.garblerS₂ F) Z
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl)
      hH hlabel (encParams_evaluatorLen_polyTime hc hinLen).polynomiallyBounded⟩

/-- Canonical logarithmic width `Nat.log 2 (c n).evaluatorLen + 1` for drawing the transfer index:
computable in polynomial time, dominates `(c n).evaluatorLen`, and has polynomially bounded `2 ^ L`.
-/
theorem evaluatorLen_log_poly_bounds {encFn : Fn ↪ List Bool} {c : ℕ → Params Gs}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary) :
    let L : ℕ → ℕ := fun n => Nat.log 2 (c n).evaluatorLen + 1
    ComputableInPolyTime L encUnary encUnary ∧
      (∀ n, (c n).evaluatorLen ≤ 2 ^ L n) ∧
      PolynomiallyBounded fun n => 2 ^ L n := by
  let L : ℕ → ℕ := fun n => Nat.log 2 (c n).evaluatorLen + 1
  have hk_pt : ComputableInPolyTime (fun n => (c n).evaluatorLen) encUnary encUnary :=
    encParams_evaluatorLen_polyTime hc hinLen
  have hL_pt : ComputableInPolyTime L encUnary encUnary := by polytime [L]
  have hL_le (n : ℕ) : (c n).evaluatorLen ≤ 2 ^ L n :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c n).evaluatorLen).le
  have hL_pb : PolynomiallyBounded fun n => 2 ^ L n := by
    obtain ⟨d, hd⟩ : PolynomiallyBounded fun n => 2 * (c n).evaluatorLen + 2 :=
      ((PolynomiallyBounded.const 2).mul hk_pt.polynomiallyBounded).add
        (PolynomiallyBounded.const 2)
    refine ⟨d, hd.mono fun n hn => le_trans ?_ hn⟩
    rcases Nat.eq_zero_or_pos (c n).evaluatorLen with h0 | hpos
    · simp [L, h0]
    · have hpow : 2 ^ Nat.log 2 (c n).evaluatorLen ≤ (c n).evaluatorLen :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
      calc 2 ^ L n = 2 ^ Nat.log 2 (c n).evaluatorLen * 2 := Nat.pow_succ _ _
        _ ≤ (c n).evaluatorLen * 2 := Nat.mul_le_mul_right 2 hpow
        _ ≤ 2 * (c n).evaluatorLen + 2 := by omega
  exact ⟨hL_pt, hL_le, hL_pb⟩

/-! ### Corrupted evaluator (`{1}`): closed default simulators and asymptotic security -/

/-- Combine `advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul` with
`isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`, `F.SecureKDF`, and `F.DDH` given
negligibility of the `prv.sim` reduction advantage. -/
private theorem negligible_advantage_kdfDDHProbFamily_evaluator_of_prvSim
    {Λ : Type} {encFn : Fn ↪ List Bool}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hKDF : F.SecureKDF (fun n => ProbComp.eval (setup n)) H msgLen)
    (hDDH : F.DDH (fun n => ProbComp.eval (setup n)))
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (Z : Environment (kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1})
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))
    (hPrvAdv : Negligible fun n =>
      Experiment.advantage
        (prvSimExperiment Gs Φ n (S n)
          (kdfDDHProbEnvToPrvSim F setup H c (Simulators.Internal.evaluatorSm F H msgLen)
            (Simulators.Internal.evaluatorS₂ F) Z n) false)
        (prvSimExperiment Gs Φ n (S n)
          (kdfDDHProbEnvToPrvSim F setup H c (Simulators.Internal.evaluatorSm F H msgLen)
            (Simulators.Internal.evaluatorS₂ F) Z n) true)) :
    Negligible fun n =>
      Game.advantage
        ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld)
          (fun n => ProbComp.eval (setup n)) {1} Z n)
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n))
          (fun n => ProbComp.eval (setup n)) {1}
          (kdfDDHProbSim F H c (Simulators.Internal.evaluatorT₁ c Φ S)
            (Simulators.Internal.evaluatorSm F H msgLen)
            (Simulators.Internal.evaluatorS₂ F) {1})
          Z n) := by
  let L : ℕ → ℕ := fun n => Nat.log 2 (c n).evaluatorLen + 1
  obtain ⟨hL_pt, hL_le, hL_pb⟩ := evaluatorLen_log_poly_bounds hc hinLen
  let E := F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c
    (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) Z L)
  let Dkdf := F.roundEnvToKDFDistinguisher H
    (F.padHidingEnv H F.kdfPadsProb (Simulators.Internal.evaluatorS₂ F) E)
  let Dddh := F.roundEnvToDDHDistinguisher
    (F.padTransferEnv H F.kdfPadsProb (Simulators.Internal.evaluatorS₂ F) E)
  have hKDF_neg : Negligible fun n =>
      Game.advantage
        (F.kdfRealGame (fun n => ProbComp.eval (setup n)) H Dkdf n)
        (F.kdfIdealGame (fun n => ProbComp.eval (setup n)) msgLen Dkdf n) :=
    hKDF Dkdf (isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv
      (Sm := Simulators.Internal.evaluatorSm F H msgLen) (S₂ := Simulators.Internal.evaluatorS₂ F)
      hc hinLen hcoins hgb hevalGarbled hdecode hH_pt hmsgLen hL_pt (fun _ _ => dite_eq_left rfl)
      (fun _ _ => dite_eq_left rfl) hZ)
  have hDDH_neg : Negligible fun n =>
      Game.advantage
        (F.ddhRealGame (fun n => ProbComp.eval (setup n)) Dddh n)
        (F.ddhRandomGame (fun n => ProbComp.eval (setup n)) Dddh n) :=
    hDDH Dddh (isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv
      (Sm := Simulators.Internal.evaluatorSm F H msgLen) (S₂ := Simulators.Internal.evaluatorS₂ F)
      hc hinLen hcoins hgb hevalGarbled hdecode hH_pt hmsgLen hL_pt (fun _ _ => dite_eq_left rfl)
      (fun _ _ => dite_eq_left rfl) hZ)
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage
          ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld)
            (fun n => ProbComp.eval (setup n)) {1} Z n)
          ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n))
            (fun n => ProbComp.eval (setup n)) {1}
            (kdfDDHProbSim F H c (Simulators.Internal.evaluatorT₁ c Φ S)
              (Simulators.Internal.evaluatorSm F H msgLen)
              (Simulators.Internal.evaluatorS₂ F) {1}) Z n) ≤
        Experiment.advantage
            (prvSimExperiment Gs Φ n (S n)
              (kdfDDHProbEnvToPrvSim F setup H c (Simulators.Internal.evaluatorSm F H msgLen)
                (Simulators.Internal.evaluatorS₂ F) Z n) false)
            (prvSimExperiment Gs Φ n (S n)
              (kdfDDHProbEnvToPrvSim F setup H c (Simulators.Internal.evaluatorSm F H msgLen)
                (Simulators.Internal.evaluatorS₂ F) Z n) true) +
          ((2 ^ L n : ℕ) : ℝ≥0) *
            (Game.advantage
                (F.kdfRealGame (fun n => ProbComp.eval (setup n)) H Dkdf n)
                (F.kdfIdealGame (fun n => ProbComp.eval (setup n)) msgLen Dkdf n) +
              (Game.advantage
                  (F.ddhRealGame (fun n => ProbComp.eval (setup n)) Dddh n)
                  (F.ddhRandomGame (fun n => ProbComp.eval (setup n)) Dddh n) +
                (18 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Game.advantage_comm, Game.advantage_comm (F.kdfRealGame _ _ _ n)]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul hproj hcorrect F setup H
        msgLen c Φ S (Simulators.Internal.evaluatorT₁ c Φ S)
        (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) Z L hn
        (dite_eq_left rfl) (fun _ => dite_eq_left rfl) (fun _ => dite_eq_left rfl)
        (hH_len n) (hlabel n) (hL_le n)
  negligible eventually hle

end Cslib.Crypto.Protocols.MPC.Yao

namespace Cslib.Crypto.Garbling

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.MPC.Yao Turing.MultiTapeTM

variable {Fn Λ : Type} {Gs : Scheme Fn}

/-- Step towards [LindellPinkas2009], Theorem 7 and [BellareHoangRogaway2012], Theorem 14 for a
corrupted evaluator in the plain model (#6045, criterion 2), under the **standard** assumptions
`Gs.PrvSimSecure`, `F.SecureKDF`, and `F.DDH` (quantifier order `∀ Z ∃ S`, not
`ProtocolFamily.SemiHonestSecure` which requires `∃ S ∀ Z`): for every uniform strict-PPT
environment `Z` against `Yao.kdfDDHProbFamily Gs F H c` with a corrupted evaluator (`{1}`), there
exists a uniform strict-PPT simulator family `S_fam` whose ideal-game advantage against `Z` is
negligible. The key length `msgLen n` may grow with `n` on the support of `setup n`. -/
theorem Scheme.PrvSimSecure.exists_sim_kdfDDHProbFamily_evaluator
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
    (hPrv : Gs.PrvSimSecure Φ encFn encΛ)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (hKDF : F.SecureKDF (fun n => ProbComp.eval (setup n)) H msgLen)
    (hDDH : F.DDH (fun n => ProbComp.eval (setup n)))
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (Z : Environment (kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1})
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    ∃ S_fam : SimulatorFamily (kdfDDHProbFamily Gs F H c) {1},
      S_fam.IsPPT (kdfDDHProbEncoding Gs F H c) ∧
      Negligible fun n =>
        Game.advantage
          ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld)
            (fun n => ProbComp.eval (setup n)) {1} Z n)
          ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n))
            (fun n => ProbComp.eval (setup n)) {1} S_fam Z n) := by
  have hAdvPPT := isPPT_kdfDDHProbEnvToPrvSim hc hinLen hev hH_pt hmsgLen hsetup
    (Sm := Simulators.Internal.evaluatorSm F H msgLen) (S₂ := Simulators.Internal.evaluatorS₂ F)
    (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) hZ
  obtain ⟨S, hS_ppt, hPrvAdv⟩ :=
    hPrv (ComposedReductionState F.Desc) (encComposedReductionState F.encDesc)
    (kdfDDHProbEnvToPrvSim F setup H c (Simulators.Internal.evaluatorSm F H msgLen)
      (Simulators.Internal.evaluatorS₂ F) Z) hAdvPPT
  refine ⟨kdfDDHProbSim F H c (Simulators.Internal.evaluatorT₁ c Φ S)
      (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) {1},
    isPPT_kdfDDHProbSim_evaluator F H msgLen c Φ S (Simulators.Internal.evaluatorT₁ c Φ S)
      (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) hc hinLen
      hΦ hS_ppt hH_pt hmsgLen
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl),
    negligible_advantage_kdfDDHProbFamily_evaluator_of_prvSim hproj hcorrect F setup H msgLen c Φ S
      hc hinLen hcoins hgb hevalGarbled hdecode hH_pt hmsgLen hKDF hDDH hH_len hlabel Z hZ
      hPrvAdv⟩

/-- Step towards [LindellPinkas2009], Theorem 7 and [BellareHoangRogaway2012], Theorem 14 for a
corrupted evaluator (`{1}`) in the plain model (#6045, criterion 2), under the **novel** universal
garbling-simulator assumption `Gs.PrvSimSecureUniversal`
(`manual/programs-crypto-and-probability/assumptions.md`) together with standard `F.SecureKDF` and
`F.DDH`: establishes stand-alone `ProtocolFamily.SemiHonestSecure` (`∃ S ∀ Z`) for
`Yao.kdfDDHProbFamily Gs F H c` at `{1}` with encoding `Yao.kdfDDHProbEncoding Gs F H c`. The key
length `msgLen n` may grow with `n` on the support of `setup n`. -/
theorem Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
    (hPrv : Gs.PrvSimSecureUniversal Φ encFn encΛ)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encProd encUnary (encProd encFn encBits)) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (hKDF : F.SecureKDF (fun n => ProbComp.eval (setup n)) H msgLen)
    (hDDH : F.DDH (fun n => ProbComp.eval (setup n)))
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) (fun n => ProbComp.eval (setup n)) {1}
      (kdfDDHProbEncoding Gs F H c) := by
  obtain ⟨S, hS_ppt, hS_sec⟩ := hPrv
  refine ⟨kdfDDHProbSim F H c (Simulators.Internal.evaluatorT₁ c Φ S)
      (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) {1},
    isPPT_kdfDDHProbSim_evaluator F H msgLen c Φ S (Simulators.Internal.evaluatorT₁ c Φ S)
      (Simulators.Internal.evaluatorSm F H msgLen) (Simulators.Internal.evaluatorS₂ F) hc hinLen
      hΦ hS_ppt hH_pt hmsgLen
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl),
    fun Z hZ => negligible_advantage_kdfDDHProbFamily_evaluator_of_prvSim hproj hcorrect F setup H
      msgLen c Φ S hc hinLen hcoins hgb hevalGarbled hdecode hH_pt hmsgLen hKDF hDDH hH_len hlabel
      Z hZ (hS_sec (ComposedReductionState F.Desc) (encComposedReductionState F.encDesc) _
        (isPPT_kdfDDHProbEnvToPrvSim (Sm := Simulators.Internal.evaluatorSm F H msgLen)
          (S₂ := Simulators.Internal.evaluatorS₂ F)
          hc hinLen hev hH_pt hmsgLen hsetup
          (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) hZ))⟩

end Cslib.Crypto.Garbling
