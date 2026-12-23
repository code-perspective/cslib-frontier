/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.PolyBudget
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.KDFControl
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.TwoStageControl
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Factor
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control security, recovery, and weak-KDF separation for plain-model Yao

Adds concrete finite-control bounds (`ProtocolFamily.SemiHonestWithin`), explicit
environment-independent overhead records (`Yao.PlainYaoPrvOverhead`, `Yao.RoundDistOverhead`),
concrete-to-asymptotic evaluator recovery
(`Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal`), and a concrete weak-KDF
separation (`Yao.zeroKDF`) for plain-model two-party Yao garbled circuits
(`Yao.kdfDDHProbFamily`).

## Scope and limitations

* **Original concrete steps (#6045, #11047):** These theorems are concrete finite-control bounds
  paired with `kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal`, not Theorem 7 of
  [LindellPinkas2009] or Theorem 14 of [BellareHoangRogaway2012]; both #6045 and #11047 remain
  open.
* **Stand-alone, uniform deterministic circuit family, static semi-honest coalitions:** Results
  target stand-alone execution with a deterministic uniform circuit family `c : ℕ → Params Gs` and
  cover static coalitions `∅`, `{0}`, and `{1}` (`Finset.univ` is not covered).
* **Universal `prv.sim` simulator (novel assumption):** The `{1}` security theorems fix a single
  universal `prv.sim` simulator `S : ℕ → PrvSimulator Λ` (the concrete analogue of the **novel**
  `Garbling.Scheme.PrvSimSecureUniversal`, `manual/programs-crypto-and-probability/assumptions.md`)
  over arbitrary side information `Φ`, rather than `[BellareHoangRogaway2012]`'s per-adversary
  `∀ A ∃ S` `PrvSimSecure` quantifier order; `hPrv` is instantiated directly at the reduction state
  `ComposedReductionState F.Desc`.
* **Weak-KDF separation scope:** Section 5 proves a separation only against a degenerate all-zero
  key-derivation function `zeroKDF n F` (which satisfies `hH_len` for `msgLen m = m + 2` only at
  `m = n`); no weak-DDH or weak-garbling separation is proved here.
* **Helper facts excluded from `Main results`:** Zero-state impossibilities for
  `WithinPlainYaoEnvControl` (`not_withinPlainYaoEnvControl_choose_zero_states`,
  `not_withinPlainYaoEnvControl_guess_zero_states`) are supporting lemmas rather than main
  security theorems.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.PlainYaoEnvControlProfile`,
  `Cslib.Crypto.Protocols.MPC.Yao.plainYaoChooseProg`,
  `Cslib.Crypto.Protocols.MPC.Yao.WithinPlainYaoEnvControl`: finite-control resource profile,
  stage-1 program view, and admissibility predicate for two-stage plain-model Yao environments.
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbGarblerSim`: concrete composed simulator for `{0}`.
* `Cslib.Crypto.Protocols.MPC.Yao.PlainYaoPrvOverhead`,
  `Cslib.Crypto.Protocols.MPC.Yao.PlainYaoPrvOverhead.controlBudget`,
  `Cslib.Crypto.Protocols.MPC.Yao.RoundDistOverhead`,
  `Cslib.Crypto.Protocols.MPC.Yao.RoundDistOverhead.controlProfile`: explicit environment- and
  `n`-independent overhead records and budget/profile maps for the `{1}` reductions, closed-form
  in `ov`, `B.choose`, `B.guess.tapes`, and `B.guess.states` up to the
  `(B.guess.coeff, B.guess.degree)`-indexed `Classical.choose` terms
  `ControlTime.clockPrepareTapes`, `ControlTime.clockPrepareStates`,
  `ControlTime.clockPrepareCoeff`, and `ControlTime.clockPrepareDegree`.
* `Cslib.Crypto.Protocols.MPC.Yao.andGateCircuit`,
  `Cslib.Crypto.Protocols.MPC.Yao.andGateParams`, `Cslib.Crypto.Protocols.MPC.Yao.zeroKDF`,
  `Cslib.Crypto.Protocols.MPC.Yao.zeroKDFEnv`: concrete two-input AND witness, all-zero
  key-derivation function, and uniform-strict-PPT evaluator-corrupting distinguishing environment.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.exists_withinPlainYaoEnvControl_of_isPPT`: finite-control
  extraction from `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbGarblerSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.indistinguishableWithin_kdfDDHProbFamily_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_empty`: unconditional
  statistical finite-resource security for corrupted garbler (`{0}`) and exact `0`-error security
  for the empty coalition (`∅`).
* `Cslib.Crypto.Protocols.MPC.Yao.exists_kdfDDHProbEnvToPrvSim_twoStageControl`,
  `Cslib.Crypto.Protocols.MPC.Yao.exists_roundEnvToKDF_withinKDFControl`,
  `Cslib.Crypto.Protocols.MPC.Yao.exists_roundEnvToDDH_withinDDHControl`: explicit overhead-record
  control-profile lifts into `TwoStageControlWithin`, `WithinKDFControl`, and `WithinDDHControl`.
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal`:
  concrete finite-control `{1}` security under the novel universal `prv.sim` assumption with
  explicit overhead records `(ovPrv, ovKDF, ovDDH)` hoisted outside the simulator, side-information
  map, and primitive error bounds `(εPrv, εKDF, εDDH)`, and asymptotic recovery.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_zeroKDFEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.realGame_zeroKDFEnv_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.Yao.idealGame_zeroKDFEnv_eq_uniformBool`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control`:
  concrete separation showing that replacing the KDF with `zeroKDF n F` breaks
  `ProtocolFamily.SemiHonestWithin` against `{1}` (including under the `{1}` guarded predicate)
  for every simulator with advantage `2⁻¹`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM ControlTime
open scoped NNReal

/-! ### Finite-control environment resource model -/

section ResourceModel

/-- Finite-control resource profile for a two-stage plain-model Yao environment `Z`: stage 1
(`Z.choose`) runs within `ControlProfile`, and stage 2 (`Z.guess`) runs within a length-indexed
polynomial `PolyControlBudget`. -/
structure PlainYaoEnvControlProfile where
  /-- Stage-1 (`choose`) finite-control profile. -/
  choose : ControlProfile
  /-- Stage-2 (`guess`) polynomial finite-control budget. -/
  guess : PolyControlBudget

/-- Word representation of the stage-1 output of a plain-model Yao environment `Z` on supported
`(n, d)` pairs. -/
@[expose] noncomputable def plainYaoChooseProg {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {setup : ℕ → PMF F.Desc} {I : Finset (Fin 2)}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup I) :
    SupportedDesc (kdfDDHProbFamily Gs F H c) setup →
      ProbComp (((i : Fin 2) → (kdfDDHProbEncoding Gs F H c).input.Rep i) × List Bool)
  | ⟨(n, d), hd⟩ =>
    (fun ch => ((fun i => (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i)), ch.state))
      <$> Z.choose n d hd

/-- Finite-control admissibility for a plain-model Yao environment `Z` at security parameter `n`
under `B : PlainYaoEnvControlProfile`. Unlike `Environment.IsPPT.choose`, stage 1 requires a total
extension `ext : ℕ × F.Desc → ProbComp ...` over all `ℕ × F.Desc` (including off-support
descriptors) that agrees with `plainYaoChooseProg` on `(setup n).support` and satisfies
`WithinControlProfile` under `B.choose` globally. -/
@[expose] def WithinPlainYaoEnvControl {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {setup : ℕ → PMF F.Desc} {I : Finset (Fin 2)} (n : ℕ) (B : PlainYaoEnvControlProfile)
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup I) : Prop :=
  let E := kdfDDHProbEncoding Gs F H c
  (∃ ext : ℕ × F.Desc → ProbComp (((i : Fin 2) → E.input.Rep i) × List Bool),
      (∀ p : SupportedDesc (kdfDDHProbFamily Gs F H c) setup,
        ProbComp.eval (ext p.val) = ProbComp.eval (plainYaoChooseProg F H c Z p)) ∧
      WithinControlProfile (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits) n
        B.choose ext) ∧
    WithinControlProfile (encGuessInput (I := I) E) encBool n (polyControlBudgetToProfile B.guess)
      (fun x => Z.guess x.secParam x.desc x.state (x.views, x.outputs))

/-- Zero stage-1 control states cannot satisfy `WithinPlainYaoEnvControl`. -/
theorem not_withinPlainYaoEnvControl_choose_zero_states {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {setup : ℕ → PMF F.Desc} {I : Finset (Fin 2)} (n tapes : ℕ) (profile : ℕ → ℕ)
    (guess : PolyControlBudget) (Z : Environment (kdfDDHProbFamily Gs F H c) setup I) :
    ¬ WithinPlainYaoEnvControl F H c n ⟨⟨tapes, 0, profile⟩, guess⟩ Z := by
  rintro ⟨⟨_, _, hc⟩, _⟩
  exact not_computesInControlTimeOn_zero_states hc

/-- Zero stage-2 control states cannot satisfy `WithinPlainYaoEnvControl`. -/
theorem not_withinPlainYaoEnvControl_guess_zero_states {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {setup : ℕ → PMF F.Desc} {I : Finset (Fin 2)} (n : ℕ) (choose : ControlProfile)
    (tapes coeff degree : ℕ) (Z : Environment (kdfDDHProbFamily Gs F H c) setup I) :
    ¬ WithinPlainYaoEnvControl F H c n ⟨choose, ⟨tapes, 0, coeff, degree⟩⟩ Z := by
  rintro ⟨_, hg⟩
  exact not_computesInControlTimeOn_zero_states hg

/-- Every uniform strict-PPT plain-model Yao environment admits a fixed
`PlainYaoEnvControlProfile` with polynomially bounded stage-1 step profile covering all security
parameters `n`. -/
theorem exists_withinPlainYaoEnvControl_of_isPPT {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {setup : ℕ → PMF F.Desc} {I : Finset (Fin 2)}
    {Z : Environment (kdfDDHProbFamily Gs F H c) setup I}
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    ∃ B : PlainYaoEnvControlProfile, PolynomiallyBounded B.choose.profile ∧
      ∀ n, WithinPlainYaoEnvControl F H c n B Z := by
  let E := kdfDDHProbEncoding Gs F H c
  have hdec := (Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits)
  obtain ⟨ext, hext, hext_eq⟩ := hZ.choose.exists_factor (words := encProd encUnary E.desc)
    (toWords := Subtype.val) (fun _ => rfl) hdec.computableInPolyTime fun p => by
      have henc : encProd (encDPi E.input.enc) encBits p =
          encProd (encPi encBits) encBits (fun i : Fin 2 => (p.1 i : List Bool), p.2) := by
        simp only [encProd_apply, encDPi_apply, encBits_apply]
        rfl
      rw [henc, hdec.decode_enc]
      rfl
  obtain ⟨b₁, hb₁, hw₁⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hext
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hc₂⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hZ.guess
  exact ⟨⟨b₁, ⟨t₂, s₂, c₂, d₂⟩⟩, hb₁, fun n =>
    ⟨⟨ext, fun p => (congrArg ProbComp.eval (hext_eq p)).symm, hw₁ n⟩, hc₂⟩⟩

end ResourceModel

/-! ### Unconditional concrete security against `{0}` and `∅` -/

section GarblerAndEmpty

/-- Concrete composed garbler simulator (`{0}`) for `Yao.kdfDDHProbFamily`, built from the
closed default simulators in `Simulators.Internal`. -/
noncomputable def kdfDDHProbGarblerSim {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) :
    SimulatorFamily (kdfDDHProbFamily Gs F H c) {0} :=
  kdfDDHProbSim F H c
    (Simulators.Internal.garblerT₁ c)
    (Simulators.Internal.garblerSm F)
    (Simulators.Internal.garblerS₂ F)
    {0}

/-- `kdfDDHProbGarblerSim` is uniform strict PPT under polynomial-time `c`, `Gs.inLen`, and
`Gs.coins`. -/
theorem isPPT_kdfDDHProbGarblerSim {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary) :
    (kdfDDHProbGarblerSim Gs F H c).IsPPT (kdfDDHProbEncoding Gs F H c) :=
  isPPT_kdfDDHProbSim_garbler F H c _ _ _ hc hinLen hcoins
    (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl)

/-- Original finite-control step toward #6045 / #11047 (not Theorem 7 of [LindellPinkas2009]):
unconditional statistical concrete security of `Yao.kdfDDHProbFamily` against static semi-honest
garbler corruption (`{0}`) over arbitrary `(Resource, Within)` whenever `0 < n`. -/
theorem indistinguishableWithin_kdfDDHProbFamily_garbler {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    {Resource : Type*}
    {Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) setup {0} → Prop}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hH : ∀ n, 0 < n → ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → Gs.HasTokenLength n (c n).fn (msgLen n)) :
    Game.IndistinguishableWithin
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0})
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbGarblerSim Gs F H c))
      (fun n r Z => 0 < n ∧ Within n r Z)
      (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) := by
  rintro n r Z ⟨hn, _⟩
  rw [Game.advantage_comm]
  exact advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen c
    _ _ _ Z hn (dite_eq_left rfl) (fun _ => dite_eq_left rfl) (fun _ => dite_eq_left rfl)
    (hH n hn) (hlabel n hn)

/-- Original finite-control step toward #6045 / #11047 (not Theorem 7 of [LindellPinkas2009]):
concrete `ProtocolFamily.SemiHonestWithin` against `{0}` for `Yao.kdfDDHProbFamily`. -/
theorem kdfDDHProbFamily_semiHonestWithin_garbler {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) setup {0} → Prop)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hH : ∀ n, 0 < n → ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup {0} (kdfDDHProbEncoding Gs F H c)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) :=
  ⟨kdfDDHProbGarblerSim Gs F H c,
    isPPT_kdfDDHProbGarblerSim F H c hc hinLen hcoins,
    indistinguishableWithin_kdfDDHProbFamily_garbler F setup H msgLen c hproj hcorrect hH hlabel⟩

/-- Original finite-control step toward #6045 / #11047: exact `0` concrete
`ProtocolFamily.SemiHonestWithin` against `∅` for `Yao.kdfDDHProbFamily` across arbitrary `E`,
`(Resource, Within)`, whenever `0 < n` (via
`Yao.advantage_realGame_idealGame_kdfDDHProbFamily_empty_eq_zero`). -/
theorem kdfDDHProbFamily_semiHonestWithin_empty {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (E : (kdfDDHProbFamily Gs F H c).Encoding)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) setup ∅ → Prop)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hH : ∀ n, 0 < n → ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup ∅ E
      (fun n r Z => 0 < n ∧ Within n r Z) (fun _ _ => 0) :=
  ⟨SimulatorFamily.empty _, SimulatorFamily.isPPT_empty _, fun _ _ Z ⟨hn, _⟩ =>
    (advantage_realGame_idealGame_kdfDDHProbFamily_empty_eq_zero hproj hcorrect F setup H msgLen c
      _ hn (hH _ hn) (hlabel _ hn) Z).le⟩

end GarblerAndEmpty

/-! ### Evaluator (`{1}`) environment-independent finite-control reductions -/

section EvaluatorReductions

/-- Explicit finite-control overhead parameters for lifting a `PlainYaoEnvControlProfile` to
`TwoStageControlBudget` on `Yao.kdfDDHProbEnvToPrvSim`. Stage 1 chains `wrapControlProfile`
(`*ChooseWrap`) with `samplePrepareControlProfile` (`*ChooseSamp`); stage 2 chains word-level
clocking (`factorBoolClockBudget` and `wrapPolyControlBudget` via `*FactorWrap`) with
`samplePreparePolyControlBudget` (`*GuessSamp`). Every field depends only on the reduction
components (`setup`, `c`, `Gs`, `H`, `msgLen`), not on `B`, `Z`, or `n`. -/
structure PlainYaoPrvOverhead where
  /-- Extra tapes for stage-1 `wrapControlProfile`. -/
  kChooseWrap : ℕ
  /-- Extra control states for stage-1 `wrapControlProfile`. -/
  sChooseWrap : ℕ
  /-- Coefficient for stage-1 `wrapControlProfile`. -/
  cChooseWrap : ℕ
  /-- Degree for stage-1 `wrapControlProfile`. -/
  dChooseWrap : ℕ
  /-- Extra tapes for stage-1 `samplePrepareControlProfile`. -/
  kChooseSamp : ℕ
  /-- Extra control states for stage-1 `samplePrepareControlProfile`. -/
  sChooseSamp : ℕ
  /-- Coefficient for stage-1 `samplePrepareControlProfile`. -/
  cChooseSamp : ℕ
  /-- Degree for stage-1 `samplePrepareControlProfile`. -/
  dChooseSamp : ℕ
  /-- Extra tapes for stage-2 word-factoring `wrapPolyControlBudget`. -/
  kFactorWrap : ℕ
  /-- Extra control states for stage-2 word-factoring `wrapPolyControlBudget`. -/
  sFactorWrap : ℕ
  /-- Coefficient for stage-2 word-factoring `wrapPolyControlBudget`. -/
  cFactorWrap : ℕ
  /-- Degree for stage-2 word-factoring `wrapPolyControlBudget`. -/
  dFactorWrap : ℕ
  /-- Extra tapes for stage-2 `samplePreparePolyControlBudget`. -/
  kGuessSamp : ℕ
  /-- Extra control states for stage-2 `samplePreparePolyControlBudget`. -/
  sGuessSamp : ℕ
  /-- Coefficient for stage-2 `samplePreparePolyControlBudget`. -/
  cGuessSamp : ℕ
  /-- Degree for stage-2 `samplePreparePolyControlBudget`. -/
  dGuessSamp : ℕ

/-- Positive-exponent/coefficient validity predicate for `PlainYaoPrvOverhead`. -/
@[expose] def PlainYaoPrvOverhead.Valid (ov : PlainYaoPrvOverhead) : Prop :=
  1 ≤ ov.cChooseWrap ∧ 1 ≤ ov.dChooseWrap ∧ 1 ≤ ov.cChooseSamp ∧ 1 ≤ ov.dChooseSamp ∧
    1 ≤ ov.cFactorWrap ∧ 1 ≤ ov.dFactorWrap ∧ 1 ≤ ov.cGuessSamp ∧ 1 ≤ ov.dGuessSamp

/-- Stage-1 `ControlProfile` produced by `PlainYaoPrvOverhead` from `B.choose`. -/
@[expose] def PlainYaoPrvOverhead.chooseProfile (ov : PlainYaoPrvOverhead)
    (B : PlainYaoEnvControlProfile) : ControlProfile :=
  ControlTime.samplePrepareControlProfile ov.kChooseSamp ov.sChooseSamp ov.cChooseSamp
    ov.dChooseSamp (ControlTime.wrapControlProfile ov.kChooseWrap ov.sChooseWrap
      ov.cChooseWrap ov.dChooseWrap B.choose)

/-- `TwoStageControlBudget` produced by `PlainYaoPrvOverhead` at security parameter `n` from
`B : PlainYaoEnvControlProfile`, closed-form in `ov`, `B.choose`, `B.guess.tapes`, and
`B.guess.states` up to the `(B.guess.coeff, B.guess.degree)`-indexed `Classical.choose` terms
`ControlTime.clockPrepareTapes`, `ControlTime.clockPrepareStates`, `ControlTime.clockPrepareCoeff`,
and `ControlTime.clockPrepareDegree`. -/
@[expose] noncomputable def PlainYaoPrvOverhead.controlBudget (ov : PlainYaoPrvOverhead)
    (n : ℕ) (B : PlainYaoEnvControlProfile) : TwoStageControlBudget where
  choose := ⟨(ov.chooseProfile B).tapes, (ov.chooseProfile B).states,
    (ov.chooseProfile B).profile (encProd encUnary encUnit (n, ())).length⟩
  guess := samplePreparePolyControlBudget ov.kGuessSamp ov.sGuessSamp ov.cGuessSamp ov.dGuessSamp
    (wrapPolyControlBudget ov.kFactorWrap ov.sFactorWrap ov.cFactorWrap ov.dFactorWrap
      (factorBoolClockBudget B.guess))

/-- Any polynomially bounded `B.choose.profile` yields a `TwoStageControlBudget.IsPolynomial`
schedule along `ov.controlBudget · B`. -/
theorem PlainYaoPrvOverhead.isPolynomial (ov : PlainYaoPrvOverhead)
    (B : PlainYaoEnvControlProfile) (hB : PolynomiallyBounded B.choose.profile) :
    TwoStageControlBudget.IsPolynomial fun n => ov.controlBudget n B := by
  have hstep := ControlTime.polynomiallyBounded_samplePrepareSteps (c := ov.cChooseSamp)
    (d := ov.dChooseSamp) (ControlTime.polynomiallyBounded_wrapSteps (c := ov.cChooseWrap)
      (d := ov.dChooseWrap) hB)
  have hlen : ComputableInPolyTime (fun n => (encProd encUnary encUnit (n, ())).length)
      encUnary encUnary := by realize_ppt
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, fun _ => rfl⟩
  simpa [PlainYaoPrvOverhead.controlBudget, PlainYaoPrvOverhead.chooseProfile,
    ControlTime.samplePrepareControlProfile, ControlTime.wrapControlProfile] using
    hstep.comp hlen.polynomiallyBounded

/-- Extract component `i` from the encoded `Fin 2` input tuple in
`encProd encX (encProd (encDPi E.input.enc) encBits)`. -/
private theorem dpiPair_apply_polyTime {Fn : Type} {Gs : Scheme Fn} (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) {X : Type} (encX : X ↪ List Bool)
    (i : Fin 2) :
    let E := kdfDDHProbEncoding Gs F H c
    ComputableInPolyTime
      (fun p : X × (((j : Fin 2) → E.input.Rep j) × List Bool) => (p.2.1 i : List Bool))
      (encProd encX (encProd (encDPi E.input.enc) encBits)) encBits :=
  let E := kdfDDHProbEncoding Gs F H c
  ((ComputableInPolyTime.dpi_apply E.input.enc i).of_enc_eq fun _ => rfl).comp
    ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp
      (ComputableInPolyTime.snd encX (encProd (encDPi E.input.enc) encBits)))

/-- `WithinControlProfile` factoring onto `guessTuple` for `kdfDDHProbEncoding`. -/
private noncomputable def guessInputTuple {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (x : GuessInput (kdfDDHProbFamily Gs F H c) {1}) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  let E := kdfDDHProbEncoding Gs F H c
  (x.secParam, x.desc, x.state, E.view.encCoalition x.secParam x.desc {1} x.views,
    E.output.encAll x.secParam x.desc x.outputs)

/-- Postprocessing helper for `kdfDDHProbEnvToPrvSim.choose`. -/
private noncomputable def choosePrvPost {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (p : (ℕ × F.Desc) ×
      (((i : Fin 2) → (kdfDDHProbEncoding Gs F H c).input.Rep i) × List Bool)) :
    Garbling.Query Fn × ComposedReductionState F.Desc :=
  let n := p.1.1
  let d := p.1.2
  let rep0 : List Bool := p.2.1 0
  let rep1 : List Bool := p.2.1 1
  let st := p.2.2
  let xWord : List Bool := rep0 ++ rep1
  (⟨(c n).fn, xWord⟩, ⟨d, st, rep1, Gs.ev (c n).fn xWord⟩)

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`TwoStageControlWithin` for `Yao.kdfDDHProbEnvToPrvSim` with explicit overhead record
`PlainYaoPrvOverhead`. -/
theorem exists_kdfDDHProbEnvToPrvSim_twoStageControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ ov : PlainYaoPrvOverhead, ov.Valid ∧
      ∀ n B (Z : Environment (kdfDDHProbFamily Gs F H c) (fun m => (setup m).eval) {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
          (encComposedReductionState F.encDesc) n (ov.controlBudget n B)
          (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z) := by
  have hpost₁ : ComputableInPolyTime (choosePrvPost F H c)
      (encProd (encProd encUnary F.encDesc)
        (encProd (encDPi (kdfDDHProbEncoding Gs F H c).input.enc) encBits))
      (encProd (encQuery Fn encFn) (encComposedReductionState F.encDesc)) := by
    have hr0 := dpiPair_apply_polyTime F H c (encProd encUnary F.encDesc) 0
    have hr1 := dpiPair_apply_polyTime F H c (encProd encUnary F.encDesc) 1
    have hfn := encParams_fn_polyTime hc
    realize_ppt [choosePrvPost]
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hwrap₁⟩ := ControlTime.exists_withinControlProfile_wrap
    .id' hpost₁
  obtain ⟨k₁s, s₁s, c₁s, d₁s, hc₁s, hd₁s, hsp₁⟩ :=
    ControlTime.exists_withinControlProfile_samplePrepare
    (hsamp.preprocess (.fst encUnary encUnit))
    (((ComputableInPolyTime.fst encUnary encUnit).comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨kF, sF, cF, dF, hcF, hdF, hfactorW⟩ := exists_withinControlProfile_factor_bool
    (input := encGuessInput (kdfDDHProbEncoding Gs F H c))
    (words := encGuessInputFields (kdfDDHProbEncoding Gs F H c))
    (guessInputTuple F H c) fun _ => rfl
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hsp₂⟩ := ControlTime.exists_withinControlProfile_samplePrepare
    (Simulators.Internal.isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep hc hinLen hH hmsgLen) (.snd _ _)
  let ov : PlainYaoPrvOverhead :=
    ⟨k₁, s₁, c₁, d₁, k₁s, s₁s, c₁s, d₁s, kF, sF, cF, dF, k₂, s₂, c₂, d₂⟩
  refine ⟨ov, ⟨hc₁, hd₁, hc₁s, hd₁s, hcF, hdF, hc₂, hd₂⟩,
    fun n B Z ⟨⟨ext, hext_eq, hZc⟩, hZg⟩ => ?_⟩
  refine ⟨⟨fun p => (ov.chooseProfile B).profile (encProd encUnary encUnit p).length,
      fun _ _ => le_rfl, ?_⟩,
    ⟨fun p => (polyControlBudgetToProfile (ov.controlBudget n B).guess).profile
        (encProd encUnary
          (encProd (encComposedReductionState F.encDesc) (encSilentOption encPrvView))
          p).length,
      fun p => le_rfl, ?_⟩⟩
  · exact (hsp₁ n (ControlTime.wrapControlProfile k₁ s₁ c₁ d₁ B.choose) _
      (hwrap₁ n B.choose ext hZc)).congr fun p => by
      dsimp only [kdfDDHProbEnvToPrvSim, choosePrvPost]
      simp only [ProbComp.eval_bind, Function.comp_def]
      refine PMF.bind_congr_on_support (ProbComp.eval (setup p.1)) _ _ fun d hd => ?_
      simp only [hd, ↓reduceDIte, ProbComp.eval_map]
      rw [hext_eq ⟨(p.1, d), hd⟩]
      simp only [plainYaoChooseProg, kdfDDHProbEncoding, inputEncoding, ProbComp.eval_map,
        ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
      rfl
  · obtain ⟨W, hWZ, hWctrl⟩ := hfactorW n B.guess
      (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) hZg
    refine ((hsp₂ n _ W hWctrl).mono le_rfl le_rfl fun p =>
      samplePrepareControlProfile_le_polyControlBudget k₂ s₂ c₂ d₂ _ _).congr
        fun ⟨n', st, optV⟩ => ?_
    simpa using (Simulators.Internal.eval_kdfDDHProbEnvToPrvSim_guess_factor F setup H msgLen c
      Sm S₂ Z W hWZ hSm hS₂ n' st optV).symm

/-- Explicit finite-control overhead parameters for lifting a `PlainYaoEnvControlProfile` across
word-level stage-2 factoring (`factorBoolClockBudget` and `wrapPolyControlBudget`) and the
two-stage KDF/DDH distinguisher wrapper (`Encryption.twoStageWrapperControlProfile`). -/
structure RoundDistOverhead where
  /-- Extra tapes for stage-2 word-factoring `wrapPolyControlBudget`. -/
  kFactor : ℕ
  /-- Extra control states for stage-2 word-factoring `wrapPolyControlBudget`. -/
  sFactor : ℕ
  /-- Coefficient for stage-2 word-factoring `wrapPolyControlBudget`. -/
  cFactor : ℕ
  /-- Degree for stage-2 word-factoring `wrapPolyControlBudget`. -/
  dFactor : ℕ
  /-- Extra tapes for `Encryption.twoStageWrapperControlProfile`. -/
  kWrap : ℕ
  /-- Extra control states for `Encryption.twoStageWrapperControlProfile`. -/
  sWrap : ℕ
  /-- Coefficient for `Encryption.twoStageWrapperControlProfile`. -/
  cWrap : ℕ
  /-- Degree for `Encryption.twoStageWrapperControlProfile`. -/
  dWrap : ℕ

/-- Positive-exponent/coefficient validity predicate for `RoundDistOverhead`. -/
@[expose] def RoundDistOverhead.Valid (ov : RoundDistOverhead) : Prop :=
  1 ≤ ov.cFactor ∧ 1 ≤ ov.dFactor ∧ 1 ≤ ov.cWrap ∧ 1 ≤ ov.dWrap

/-- `ControlProfile` produced by `RoundDistOverhead` from `B`, closed-form in `ov`, `B.choose`,
`B.guess.tapes`, and `B.guess.states` up to the `(B.guess.coeff, B.guess.degree)`-indexed
`Classical.choose` terms `ControlTime.clockPrepareTapes`, `ControlTime.clockPrepareStates`,
`ControlTime.clockPrepareCoeff`, and `ControlTime.clockPrepareDegree`. -/
@[expose] noncomputable def RoundDistOverhead.controlProfile (ov : RoundDistOverhead)
    (B : PlainYaoEnvControlProfile) : ControlProfile :=
  Encryption.twoStageWrapperControlProfile ov.kWrap ov.sWrap ov.cWrap ov.dWrap
    ⟨B.choose, polyControlBudgetToProfile (wrapPolyControlBudget ov.kFactor ov.sFactor ov.cFactor
      ov.dFactor (factorBoolClockBudget B.guess))⟩

/-- Any polynomially bounded `B.choose.profile` yields a polynomially bounded
`ov.controlProfile B`. -/
theorem RoundDistOverhead.polynomiallyBounded_profile (ov : RoundDistOverhead)
    {B : PlainYaoEnvControlProfile} (hB : PolynomiallyBounded B.choose.profile) :
    PolynomiallyBounded (ov.controlProfile B).profile :=
  Encryption.polynomiallyBounded_twoStageWrapperSteps hB (polynomiallyBounded_gluePoly _ _)

/-- Convert `(encProd encX (encProd (encDPi E.input.enc) encBits))` to `encPi encBits` input
expected by `kdfDDHDrawnTransfer{KDF,DDH}Glue`. -/
private theorem computableInPolyTime_gluePair {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {X : Type} (encX : X ↪ List Bool) :
    let E := kdfDDHProbEncoding Gs F H c
    ComputableInPolyTime
      (fun p : X × (((i : Fin 2) → E.input.Rep i) × List Bool) =>
        (p.1, (fun i => (p.2.1 i : List Bool), p.2.2)))
      (encProd encX (encProd (encDPi E.input.enc) encBits))
      (encProd encX (encProd (encPi encBits) encBits)) := by
  let E := kdfDDHProbEncoding Gs F H c
  have hfun : ComputableInPolyTime
      (fun p : X × (((i : Fin 2) → E.input.Rep i) × List Bool) =>
        (fun i : Fin 2 => (p.2.1 i : List Bool)))
      (encProd encX (encProd (encDPi E.input.enc) encBits)) (encPi encBits) := by
    have h0 := dpiPair_apply_polyTime F H c encX 0
    have h1 := dpiPair_apply_polyTime F H c encX 1
    realize_ppt
  exact (ComputableInPolyTime.fst _ _).prod (hfun.prod
    ((ComputableInPolyTime.snd (encDPi E.input.enc) encBits).comp
      (ComputableInPolyTime.snd encX (encProd (encDPi E.input.enc) encBits))))

/-- Shared two-stage finite-control lift from `WithinPlainYaoEnvControl` into
`ControlTime.WithinControlProfile` for KDF and DDH distinguishers, exposing an explicit
`RoundDistOverhead`. -/
private theorem exists_roundEnvToDist_withinControl {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {X : Type} (encX : X ↪ List Bool) (toPair : X → ℕ × F.Desc)
    (Glue : X × ((Fin 2 → List Bool) × List Bool) →
      ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool))
    (mkDist : {setup : ℕ → PMF F.Desc} → Environment (kdfDDHProbFamily Gs F H c) setup {1} →
      X → ProbComp Bool)
    (hprep₁ : ComputableInPolyTime toPair encX (encProd encUnary F.encDesc))
    (hglue : IsPPTOn (encProd encX (encProd (encPi encBits) encBits))
      (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) Glue)
    (hfac : ∀ {setup : ℕ → PMF F.Desc} (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1})
      (C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool))
      (_ : ∀ n d (hd : d ∈ (setup n).support), ProbComp.eval (C (n, d)) =
        ProbComp.eval ((fun ch => ((fun i : Fin 2 =>
          (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
          ch.state)) <$> Z.choose n d hd))
      (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool),
      (∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
        Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs)) →
      ∀ x : X, (toPair x).2 ∈ (setup (toPair x).1).support →
        ProbComp.eval (mkDist Z x) = ProbComp.eval (do
          let c₁ ← C (toPair x)
          Glue (x, c₁) >>= W)) :
    ∃ ov : RoundDistOverhead, ov.Valid ∧
      ∀ n B {setup : ℕ → PMF F.Desc} (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        ∃ D : X → ProbComp Bool,
          ControlTime.WithinControlProfile encX encBool n (ov.controlProfile B) D ∧
          ∀ x : X, (toPair x).2 ∈ (setup (toPair x).1).support →
            ProbComp.eval (D x) = ProbComp.eval (mkDist Z x) := by
  let E := kdfDDHProbEncoding Gs F H c
  obtain ⟨kF, sF, cF, dF, hcF, hdF, hfactorW⟩ := exists_withinControlProfile_factor_bool
    (input := encGuessInput E) (words := encGuessInputFields E)
    (guessInputTuple F H c) fun _ => rfl
  have hprep₂ : ComputableInPolyTime
      (fun q : (X × (((i : Fin 2) → E.input.Rep i) × List Bool)) ×
          (ℕ × F.Desc × List Bool × List Bool × List Bool) => q.2)
      (encProd (encProd encX (encProd (encDPi E.input.enc) encBits))
        (encGuessInputFields E))
      (encGuessInputFields E) :=
    ComputableInPolyTime.snd _ _
  have hpost : ComputableInPolyTime
      (fun q : ((X × (((i : Fin 2) → E.input.Rep i) × List Bool)) ×
          (ℕ × F.Desc × List Bool × List Bool × List Bool)) × Bool => q.2)
      (encProd (encProd (encProd encX (encProd (encDPi E.input.enc) encBits))
        (encGuessInputFields E)) encBool)
      encBool :=
    ComputableInPolyTime.snd _ _
  obtain ⟨kWrap, sWrap, cWrap, dWrap, hcW, hdW, htwo⟩ := Encryption.exists_twoStage_controlTime
    hprep₁ (hglue.preprocess (computableInPolyTime_gluePair F H c encX)) hprep₂ hpost
  let ov : RoundDistOverhead := ⟨kF, sF, cF, dF, kWrap, sWrap, cWrap, dWrap⟩
  refine ⟨ov, ⟨hcF, hdF, hcW, hdW⟩, fun n B {setup} Z ⟨⟨ext, hext_eq, hZc⟩, hZg⟩ => ?_⟩
  obtain ⟨W, hWZ, hWctrl⟩ := hfactorW n B.guess
    (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) hZg
  change WithinControlProfile (encProd encUnary F.encDesc) (encProd (encDPi E.input.enc) encBits)
    n B.choose ext at hZc
  refine ⟨fun x => do
      let c₁ ← ext (toPair x)
      Glue (x, (fun i => (c₁.1 i : List Bool), c₁.2)) >>= W,
    (htwo n _ ext W hZc hWctrl).congr fun x => by
      dsimp only
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure]
      rfl,
    fun x hx => ?_⟩
  have hCeq : ∀ n' d' (hd' : d' ∈ (setup n').support),
      ProbComp.eval (ext (n', d')) =
        ProbComp.eval ((fun ch => ((fun i : Fin 2 =>
          (kdfDDHProbEncoding Gs F H c).input.rep n' d' i (ch.inputs i) : Fin 2 → List Bool),
          ch.state)) <$> Z.choose n' d' hd') := fun n' d' hd' => hext_eq ⟨(n', d'), hd'⟩
  exact (hfac Z ext hCeq W hWZ x hx).symm

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`WithinKDFControl` for `roundEnvToKDFDistinguisher` with explicit `RoundDistOverhead`, yielding a
distinguisher agreeing distributionally on every supported group description. -/
theorem exists_roundEnvToKDF_withinKDFControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ ovKDF : RoundDistOverhead, ovKDF.Valid ∧
      ∀ n B {setup : ℕ → PMF F.Desc} (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        ∃ D : F.KDFDistinguisher,
          F.WithinKDFControl n (ovKDF.controlProfile B) D ∧
          ∀ n' d, d ∈ (setup n').support → ∀ u v key,
            ProbComp.eval (D n' d u v key) =
              ProbComp.eval (F.roundEnvToKDFDistinguisher H
                (F.padHidingEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
                n' d u v key) := by
  obtain ⟨ovKDF, hovKDF, hctrl⟩ := exists_roundEnvToDist_withinControl F H c F.encKDFInput
    (fun k : F.KDFInput => (k.secParam, k.groupParameters))
    (kdfDDHDrawnTransferKDFGlue F H msgLen c L)
    (fun Z k => F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
      k.secParam k.groupParameters k.leftPublic k.rightPublic k.key)
    ((F.encKDFInput_secParam_polyTime .id').prod (F.encKDFInput_groupParameters_polyTime .id'))
    (isPPTOn_kdfDDHDrawnTransferKDFGlue hc hinLen hcoins hgb heval hdec hH hmsgLen hL)
    fun Z C hCeq W hWZ k hk => eval_roundEnvToKDFDistinguisher_padHidingEnv_factor F H msgLen c
      Sm S₂ Z L C hCeq W hWZ hSm hS₂ k hk
  refine ⟨ovKDF, hovKDF, fun n B {setup} Z hZ => ?_⟩
  obtain ⟨D, hDctrl, hDeq⟩ := hctrl n B Z hZ
  exact ⟨fun n' d u v key => D ⟨⟨n', d, u, v⟩, key⟩, hDctrl,
    fun n' d hd u v key => hDeq ⟨⟨n', d, u, v⟩, key⟩ hd⟩

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`WithinDDHControl` for `roundEnvToDDHDistinguisher` with explicit `RoundDistOverhead`, yielding a
distinguisher agreeing distributionally on every supported group description. -/
theorem exists_roundEnvToDDH_withinDDHControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ ovDDH : RoundDistOverhead, ovDDH.Valid ∧
      ∀ n B {setup : ℕ → PMF F.Desc} (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        ∃ D : F.DDHDistinguisher,
          F.WithinDDHControl n (ovDDH.controlProfile B) D ∧
          ∀ n' d, d ∈ (setup n').support → ∀ u v w,
            ProbComp.eval (D n' d u v w) =
              ProbComp.eval (F.roundEnvToDDHDistinguisher
                (F.padTransferEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
                n' d u v w) := by
  obtain ⟨ovDDH, hovDDH, hctrl⟩ := exists_roundEnvToDist_withinControl F H c F.encDDHInput
    (fun x : F.DDHInput => (x.secParam, x.groupParameters))
    (kdfDDHDrawnTransferDDHGlue F H msgLen c L)
    (fun Z x => F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
      x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared)
    ((F.encDDHInput_secParam_polyTime .id').prod (F.encDDHInput_groupParameters_polyTime .id'))
    (isPPTOn_kdfDDHDrawnTransferDDHGlue hc hinLen hcoins hgb heval hdec hH hmsgLen hL)
    fun Z C hCeq W hWZ x hx => eval_roundEnvToDDHDistinguisher_padTransferEnv_factor F H msgLen c
      Sm S₂ Z L C hCeq W hWZ hSm hS₂ x hx
  refine ⟨ovDDH, hovDDH, fun n B {setup} Z hZ => ?_⟩
  obtain ⟨D, hDctrl, hDeq⟩ := hctrl n B Z hZ
  exact ⟨fun n' d u v w => D ⟨⟨n', d, u, v⟩, w⟩, hDctrl,
    fun n' d hd u v w => hDeq ⟨⟨n', d, u, v⟩, w⟩ hd⟩

end EvaluatorReductions

/-! ### Concrete evaluator (`{1}`) security, operating regime, and asymptotic recovery -/

section EvaluatorSecurity

/-- Private composed evaluator simulator (`{1}`) for `Yao.kdfDDHProbFamily`, built from the
closed default simulators in `Simulators.Internal`. -/
private noncomputable def kdfDDHProbEvaluatorSim {Fn Λ : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    SimulatorFamily (kdfDDHProbFamily Gs F H c) {1} :=
  kdfDDHProbSim F H c
    (Simulators.Internal.evaluatorT₁ c Φ S)
    (Simulators.Internal.evaluatorSm F H msgLen)
    (Simulators.Internal.evaluatorS₂ F)
    {1}

/-- Original finite-control step toward #6045 / #11047 (not Theorem 7 of [LindellPinkas2009] or
Theorem 14 of [BellareHoangRogaway2012]): concrete `{1}` advantage bound and
`ProtocolFamily.SemiHonestWithin` theorem for `Yao.kdfDDHProbFamily` under the **novel** universal
`prv.sim` assumption, hoisting environment- and `n`-independent overhead records
`(ovPrv, ovKDF, ovDDH)` (with budget/profile maps `ovPrv.controlBudget`, `ovKDF.controlProfile`,
and `ovDDH.controlProfile` closed-form in `(ovPrv, ovKDF, ovDDH)`, `B.choose`, `B.guess.tapes`, and
`B.guess.states` up to the `(B.guess.coeff, B.guess.degree)`-indexed `Classical.choose` clock
terms) outside `{Λ, Φ, S}` and primitive error bounds `(εPrv, εKDF, εDDH)`.

Note: fixes a single universal `prv.sim` simulator `S : ℕ → PrvSimulator Λ` (the concrete analogue
of the **novel** `Garbling.Scheme.PrvSimSecureUniversal`,
`manual/programs-crypto-and-probability/assumptions.md`) instantiated at
`ComposedReductionState F.Desc` over arbitrary side information `Φ`, rather than quantifying
`∀ A ∃ S`. -/
theorem kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal
    {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hH_len : ∀ n, 0 < n → ∀ d ∈ (setup n).eval.support,
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → Gs.HasTokenLength n (c n).fn (msgLen n)) :
    ∃ (ovPrv : PlainYaoPrvOverhead) (ovKDF ovDDH : RoundDistOverhead),
      ovPrv.Valid ∧ ovKDF.Valid ∧ ovDDH.Valid ∧
      ∀ {Λ : Type} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
        {εPrv : ℕ → TwoStageControlBudget → ℝ≥0}
        {εKDF : ℕ → ControlProfile → ℝ≥0}
        {εDDH : ℕ → ControlProfile → ℝ≥0},
        ComputableInPolyTime Φ.phi encFn encΛ →
        IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
          (fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2) →
        Game.IndistinguishableWithin (prvSimGame Gs Φ S false) (prvSimGame Gs Φ S true)
          (TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
            (encComposedReductionState F.encDesc))
          εPrv →
        Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
          (F.kdfIdealGame (fun n => (setup n).eval) msgLen) F.WithinKDFControl εKDF →
        Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
          (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH →
        (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
          (fun n _ => functionality Gs (c n)) (fun n => (setup n).eval) {1}
          (kdfDDHProbEncoding Gs F H c)
          (fun n B Z => 0 < n ∧ (c n).evaluatorLen ≤ 2 ^ L n ∧
            WithinPlainYaoEnvControl F H c n B Z)
          (fun n B => εPrv n (ovPrv.controlBudget n B) +
            2 ^ L n * (εKDF n (ovKDF.controlProfile B) +
              (εDDH n (ovDDH.controlProfile B) + 18 / 2 ^ n))) := by
  let Sm := Simulators.Internal.evaluatorSm F H msgLen
  let S₂ := Simulators.Internal.evaluatorS₂ F
  have hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)) :=
    fun _ _ => dite_eq_left rfl
  have hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d :=
    fun _ _ => dite_eq_left rfl
  obtain ⟨ovPrv, hovPrv, hPrv_ctrl⟩ := exists_kdfDDHProbEnvToPrvSim_twoStageControl F setup H
    msgLen c Sm S₂ hsamp hc hinLen hev hH hmsgLen hSm hS₂
  obtain ⟨ovKDF, hovKDF, hKDF_ctrl⟩ := exists_roundEnvToKDF_withinKDFControl F H msgLen c L
    Sm S₂ hc hinLen hcoins hgb heval hdec hH hmsgLen hL hSm hS₂
  obtain ⟨ovDDH, hovDDH, hDDH_ctrl⟩ := exists_roundEnvToDDH_withinDDHControl F H msgLen c L
    Sm S₂ hc hinLen hcoins hgb heval hdec hH hmsgLen hL hSm hS₂
  refine ⟨ovPrv, ovKDF, ovDDH, hovPrv, hovKDF, hovDDH,
    fun {Λ encΛ Φ S εPrv εKDF εDDH} hside hS hPrv hKDF hDDH =>
      ⟨kdfDDHProbEvaluatorSim Gs F H msgLen c Φ S, ?_, ?_⟩⟩
  · exact isPPT_kdfDDHProbSim_evaluator F H msgLen c Φ S
      (Simulators.Internal.evaluatorT₁ c Φ S) Sm S₂ hc hinLen hside hS hH hmsgLen
      (fun _ => dite_eq_left rfl) hSm hS₂
  · rintro n B Z ⟨hn, hL_le, hZ⟩
    rw [Game.advantage_comm]
    have hmul := advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul hproj hcorrect F
      setup H msgLen c Φ S (Simulators.Internal.evaluatorT₁ c Φ S) Sm S₂ Z L hn
      (dite_eq_left rfl) (fun _ => hSm n _) (fun _ => hS₂ n _) (hH_len n hn) (hlabel n hn) hL_le
    have h1 :
        Experiment.advantage
            (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) false)
            (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) true) ≤
          εPrv n (ovPrv.controlBudget n B) :=
      hPrv n (ovPrv.controlBudget n B) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z)
        (hPrv_ctrl n B Z hZ)
    obtain ⟨Dkdf, hDkdf_ctrl, hDkdf_eq⟩ := hKDF_ctrl n B Z hZ
    have h2 := hKDF n (ovKDF.controlProfile B) Dkdf hDkdf_ctrl
    have h2_eq :
        Game.advantage
            (F.kdfIdealGame (fun n => (setup n).eval) msgLen
              (F.roundEnvToKDFDistinguisher H
                (F.padHidingEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n)
            (F.kdfRealGame (fun n => (setup n).eval) H
              (F.roundEnvToKDFDistinguisher H
                (F.padHidingEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n) =
          Game.advantage
            (F.kdfRealGame (fun n => (setup n).eval) H Dkdf n)
            (F.kdfIdealGame (fun n => (setup n).eval) msgLen Dkdf n) := by
      rw [Game.advantage_comm]
      refine congrArg₂ Game.advantage ?_ ?_
      · refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
        refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
          congrArg (PMF.bind _) (funext fun r => (hDkdf_eq n d hd _ _ _).symm)))
      · refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
        refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
          congrArg (PMF.bind _) (funext fun key => (hDkdf_eq n d hd _ _ _).symm)))
    rw [← h2_eq] at h2
    obtain ⟨Dddh, hDddh_ctrl, hDddh_eq⟩ := hDDH_ctrl n B Z hZ
    have h3 := hDDH n (ovDDH.controlProfile B) Dddh hDddh_ctrl
    have h3_eq :
        Game.advantage
            (F.ddhRealGame (fun n => (setup n).eval)
              (F.roundEnvToDDHDistinguisher
                (F.padTransferEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n)
            (F.ddhRandomGame (fun n => (setup n).eval)
              (F.roundEnvToDDHDistinguisher
                (F.padTransferEnv H F.kdfPadsProb S₂
                  (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n) =
          Game.advantage
            (F.ddhRealGame (fun n => (setup n).eval) Dddh n)
            (F.ddhRandomGame (fun n => (setup n).eval) Dddh n) := by
      refine congrArg₂ Game.advantage ?_ ?_
      · rw [F.ddhRealGame_eq, F.ddhRealGame_eq]
        refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
        simp only [ddhRealExperiment, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
          (hDddh_eq n d hd _ _ _).symm))
      · rw [F.ddhRandomGame_eq, F.ddhRandomGame_eq]
        refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
        simp only [ddhRandomExperiment, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
          congrArg (PMF.bind _) (funext fun r => (hDddh_eq n d hd _ _ _).symm)))
    rw [← h3_eq] at h3
    calc _ ≤ _ := hmul
      _ ≤ εPrv n (ovPrv.controlBudget n B) +
            2 ^ L n * (εKDF n (ovKDF.controlProfile B) +
              (εDDH n (ovDDH.controlProfile B) + 18 / 2 ^ n)) := by
          gcongr

/-- Original concrete-to-asymptotic recovery step toward #6045 / #11047 (not Theorem 7 of
[LindellPinkas2009] or Theorem 14 of [BellareHoangRogaway2012]) under the **novel** universal
`prv.sim` assumption: lifts `kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal` via
`ProtocolFamily.SemiHonestWithin.semiHonestSecure_of_schedule`, deriving the logarithmic transfer
width `L n := Nat.log 2 (c n).evaluatorLen + 1` via `evaluatorLen_log_poly_bounds`.

Note: inherits the **novel** universal `prv.sim` simulator `S : ℕ → PrvSimulator Λ` (instantiated
at `ComposedReductionState F.Desc` over arbitrary side information `Φ`), stand-alone
uniform-deterministic-`c`, and static `{1}` scope of
`kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal`. -/
theorem kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal
    {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (εPrv : ℕ → TwoStageControlBudget → ℝ≥0)
    (εKDF : ℕ → ControlProfile → ℝ≥0)
    (εDDH : ℕ → ControlProfile → ℝ≥0)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2)
    (hside : ComputableInPolyTime Φ.phi encFn encΛ)
    (hH_len : ∀ n, 0 < n → ∀ d ∈ (setup n).eval.support,
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, 0 < n → Gs.HasTokenLength n (c n).fn (msgLen n))
    (hPrv : Game.IndistinguishableWithin (prvSimGame Gs Φ S false) (prvSimGame Gs Φ S true)
      (TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
        (encComposedReductionState F.encDesc))
      εPrv)
    (hPrv_neg : ∀ b, TwoStageControlBudget.IsPolynomial b → Negligible fun n => εPrv n (b n))
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
      (F.kdfIdealGame (fun n => (setup n).eval) msgLen) F.WithinKDFControl εKDF)
    (hKDF_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
      (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) (fun n => (setup n).eval) {1}
      (kdfDDHProbEncoding Gs F H c) := by
  let L : ℕ → ℕ := fun n => Nat.log 2 (c n).evaluatorLen + 1
  obtain ⟨hL_pt, hL_le, hL_pb⟩ := evaluatorLen_log_poly_bounds hc hinLen
  obtain ⟨ovPrv, ovKDF, ovDDH, -, -, -, hwithin⟩ :=
    kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal F setup H msgLen c L
      hproj hcorrect hsamp hc hinLen hcoins hgb hev heval hdec hH hmsgLen hL_pt hH_len hlabel
  refine (hwithin hside hS hPrv hKDF hDDH).semiHonestSecure_of_schedule
    (fun B => (∀ n, B n = B 0) ∧ PolynomiallyBounded (B 0).choose.profile)
    (fun Z hZ => by
      obtain ⟨B, hpoly, hB⟩ := exists_withinPlainYaoEnvControl_of_isPPT hZ
      exact ⟨fun _ => B, ⟨fun _ => rfl, hpoly⟩, Filter.eventually_atTop.mpr
        ⟨1, fun n hn => ⟨hn, hL_le n, hB n⟩⟩⟩)
    (fun B ⟨hconst, hpoly⟩ => by
      have h1 : Negligible fun n => εPrv n (ovPrv.controlBudget n (B n)) :=
        (hPrv_neg (fun n => ovPrv.controlBudget n (B 0))
          (ovPrv.isPolynomial (B 0) hpoly)).congr fun n => by rw [hconst n]
      have h2 : Negligible fun n => εKDF n (ovKDF.controlProfile (B n)) :=
        (hKDF_neg (ovKDF.controlProfile (B 0))
          (ovKDF.polynomiallyBounded_profile hpoly)).congr fun n => by rw [hconst n]
      have h3 : Negligible fun n => εDDH n (ovDDH.controlProfile (B n)) :=
        (hDDH_neg (ovDDH.controlProfile (B 0))
          (ovDDH.polynomiallyBounded_profile hpoly)).congr fun n => by rw [hconst n]
      have h18 : Negligible fun n => (18 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ n :=
        (negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)).const_mul 18
      have hLp : PolynomiallyBoundedNNReal fun n => (2 : ℝ≥0) ^ L n := by
        simpa using PolynomiallyBoundedNNReal.natCast hL_pb
      negligible)

end EvaluatorSecurity

/-! ### Concrete weak-KDF separation -/

section WeakKDFSeparation

/-- Two-input, one-output, one-gate Boolean AND valid circuit used to witness KDF necessity. -/
@[expose] def andGateCircuit : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

/-- Public Yao parameters assigning wire `0` to the garbler and wire `1` to the evaluator for
`andGateCircuit` over `PointPermute.scheme family`. -/
@[expose] def andGateParams (family : List Bool → List Bool → List Bool) :
    Params (PointPermute.scheme family) where
  fn := andGateCircuit
  garblerLen := 1
  garblerLen_le := by simp [PointPermute.scheme, andGateCircuit]

/-- Degenerate constant all-zero key-derivation function emitting `n + 2` `false` bits. Note
that `zeroKDF n F` satisfies `(H (d, F.encode d r)).length = m + 2` only at `m = n`. -/
@[expose] def zeroKDF (n : ℕ) (F : PrimeOrderGroupFamily) : F.Desc × List Bool → List Bool :=
  fun _ => List.replicate (n + 2) false

private lemma kdfMask_zeroKDF (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ)
    (r : F.Carrier d) (m : List Bool) (hm : m.length = n + 2) :
    F.kdfMask (zeroKDF n F) d r m = m := by
  have hlen : (zeroKDF n F (d, F.encode d r)).length = n + 2 := List.length_replicate
  have hzero : BitString.ofList (zeroKDF n F (d, F.encode d r)).length
      (zeroKDF n F (d, F.encode d r)) = 0 := by
    funext i
    change ((zeroKDF n F (d, F.encode d r))[i.val]?).getD false = false
    rw [List.getElem?_eq_getElem i.isLt]
    simp only [zeroKDF, List.getElem_replicate, Option.getD_some]
  rw [PrimeOrderGroupFamily.kdfMask, BitString.listXor_pair, hzero, zero_add,
    BitString.ofFn_ofList (hm.trans hlen.symm)]

private def plainViewWordsDecoder : Decoder encPlainViewWords :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))).map
    (fun (i, c, r) => ⟨i, c, r⟩) (fun v => (v.input, v.coins, v.received))
    (fun _ => rfl) (fun _ => rfl)

private def zeroKDFOut (family : List Bool → List Bool → List Bool)
    (words : List (List Bool)) : List Bool :=
  let msg := messageDecoder.decode (words.headD [])
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode ((words.drop 3).headD [])
  evaluatorOutput (PointPermute.scheme family) msg (fun (_ : Fin 1) => pair.2)

private lemma mem_support_realJoint_maskedOT {G C M : Type} (mask unmask : G → M → M)
    (toPads : C → G × G) (sampleCoins : ProbComp C)
    {sc₂ : Schedule 2 noOracleSpec} {Coins₂ : Fin 2 → Type}
    (Sub : Protocol 2 noOracleSpec sc₂ ((otSpec G).Query ()) Coins₂ ((otSpec G).Answer ()))
    (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J) (x : (i : Fin 2) → OTIn M i) {r}
    (hr : r ∈ (((maskedOTWith mask unmask toPads sampleCoins).compose fun _ => Sub).realJoint
        noOracleWorld J x).support) :
    ∃ (c_mot : C)
      (r_ddh : (s : subCoalition (Function.Embedding.refl (Fin 2)) J) → sc₂.Received s.val),
      (r.1 ⟨1, h1⟩).received =
        Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J sc₂ r_ddh ⟨1, h1⟩)
          ((fun _ => maskedOTMsg mask (x 0) (toPads c_mot)), ()) := by
  rw [Protocol.realJoint_compose_eq_kernelRun] at hr
  supp_cases hr [maskedOTWith, kernelRun.eq_3, kernelRun.eq_2, kernelRun.eq_1, PMF.pure_map] with
    ⟨c, -, _, ⟨r_ddh, -, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  exact ⟨c 0, fun s => (r_ddh.1 s).received, rfl⟩

private lemma receivedWords_kdfDDH_andGate_one (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (x : Input (andGateParams family) 1) (coins₁ : Coins 1)
    (rMsg : (Round.message (spec := batchOTSpec 1 (List Bool)) 0 1 Message).Received 1)
    (subCoins : (s : subCoalition (Function.Embedding.refl (Fin 2)) ({1} : Finset (Fin 2))) →
      Schedule.ComposedCoins
        (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))
        (fun _ => Unit) (seqBatchOTSchedule 1 (List Bool)) s.val)
    (r_ddh : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (ddhOTSchedule (F.Carrier d)).Received s.val)
    (pair : List Bool × List Bool)
    (r_mot : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).Received s.val)
    (hmot : r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ =
      Schedule.Received.append
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (ddhOTSchedule (F.Carrier d)) r_ddh
          ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ((fun _ => pair), ()))
    (r_seq : (s : subCoalition (Function.Embedding.refl (Fin 2)) {1}) →
      Schedule.Received
        (Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))) (seqBatchOTSchedule 1 (List Bool)))
        s.val)
    (hr_seq : r_seq ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ =
      Schedule.Received.append (sc₂ := ([] : Schedule 2 noOracleSpec))
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ())
    (rOut : (Round.message (spec := batchOTSpec 1 (List Bool)) 1 0 (List Bool)).Received 1) :
    zeroKDFOut family (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) n d 1
      ⟨x,
        (coins₁,
          (pushTupleRestrict (Function.Embedding.refl (Fin 2)) {1} subCoins
              ⟨1, Finset.mem_singleton_self 1⟩, ())),
        (rMsg,
          Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _ r_seq
              ⟨1, Finset.mem_singleton_self 1⟩)
            (rOut, ()))⟩).received =
      evaluatorOutput (PointPermute.scheme family) (rMsg rfl) (fun _ : Fin 1 => pair.2) := by
  let Gs := PointPermute.scheme family
  let c : ℕ → Params Gs := fun _ => andGateParams family
  have houter := congrArg PlainViewWords.received (encPlainViewWords.injective
    (encView_kdfDDHProbEncoding_singleton F (zeroKDF n F) c n d 1 x coins₁ rMsg subCoins
      r_seq rOut))
  change (kdfDDHProbViewWords Gs F (zeroKDF n F) c n d 1 _).received = _ at houter
  dsimp only [inputEncoding] at houter
  have hseq := (congrArg (Schedule.receivedWords (i := (1 : Fin 2)) _
      (seqBatchOTMessageEncodings (otMsgEnc F d) 1)) hr_seq).trans
    (show _ = Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
        (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) ++
      [encProd encBits encBits pair] from by
      refine (Schedule.receivedWords_append
        (sc₁ := (Schedule.compose _ _).map (Round.embed (Function.Embedding.refl (Fin 2))))
        (Schedule.MessageEncodings.embed _ _ _) _ _ _).trans ?_
      rw [Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})
        ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ 1 rfl, hmot]
      refine (congrArg (· ++ _) (Schedule.receivedWords_append
        (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed (Function.Embedding.refl (Fin 2))))
        (Schedule.MessageEncodings.embed _ _ _) _ _ _)).trans ?_
      rw [Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})
        ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ 1 rfl]
      simp only [↓reduceDIte, List.replicate_zero, Schedule.compose,
        Schedule.MessageEncodings.compose, Schedule.receivedWords, List.append_nil])
  have hlen2 : (Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
      (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)).length = 2 := by
    dsimp only [ddhOTMessageEncodings, Schedule.receivedWords]
    rfl
  have hdrop : (encMessage (rMsg rfl) :: (Schedule.receivedWords (ddhOTSchedule (F.Carrier d))
      (ddhOTMessageEncodings F d) (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) ++
      [encProd encBits encBits pair])).drop 3 = [encProd encBits encBits pair] := by
    rw [← List.cons_append]
    exact List.drop_left' (by rw [List.length_cons, hlen2])
  exact (congrArg (zeroKDFOut family) (houter.trans (congrArg (fun mid =>
    (if h : (1 : Fin 2) = 1 then [encMessage (rMsg h)] else []) ++ mid ++
      (if h : (1 : Fin 2) = 0 then [rOut h] else [])) hseq))).trans (by
    simp only [↓reduceDIte, dite_eq_right (by decide : (1 : Fin 2) ≠ 0), List.nil_append,
      List.append_nil, List.cons_append, zeroKDFOut, hdrop, List.headD_cons,
      messageDecoder.decode_enc, Decoder.decode_enc])

private lemma mem_support_kernelRun_seqOTSteps_one {spec₂ : MultiOracleSpec}
    {sc₂ : (op : (otSpec (List Bool)).Op) → Schedule 2 spec₂}
    {Coins₂ : (op : (otSpec (List Bool)).Op) → Fin 2 → Type}
    (μ : (op : (otSpec (List Bool)).Op) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → (otSpec (List Bool)).Query op s) →
      PMF (((s : J) → PartyView ((otSpec (List Bool)).Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin 2) → (otSpec (List Bool)).Answer op s)))
    (I : Finset (Fin 2)) {State Out : Fin 2 → Type}
    (query : Fin 1 → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin 1 → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i) {a}
    (ha : a ∈ (kernelRun μ I (seqOTSteps 1 query output) st).support) :
    ∃ r_mot ∈ (μ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
        fun s => query 0 s (st s)).support,
      a = (fun i =>
        ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
            (fun s => (r_mot.1 s).coins) i, ()),
          Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
              (sc₂ ()) (fun s => (r_mot.1 s).received) i)
            ()),
        fun i => output i (st i) (Fin.cons (r_mot.2 i) Fin.elim0)) := by
  rw [seqOTSteps, kernelRun.eq_def] at ha
  dsimp only at ha
  rw [PMF.mem_support_bind_iff] at ha
  rcases ha with ⟨r_mot, hr_mot, htail⟩
  rw [seqOTSteps.eq_def, kernelRun.eq_def, PMF.pure_map, PMF.mem_support_pure_iff] at htail
  dsimp only at htail
  exact ⟨r_mot, hr_mot, htail⟩

private lemma ev_andGateCircuit (family : List Bool → List Bool → List Bool) (b₁ b₂ : Bool) :
    (PointPermute.scheme family).ev (andGateParams family).fn
      (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
        (fun _ => b₁) (fun _ _ => b₂))) = [b₁ && b₂] := by
  have hci : circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => b₁) (fun _ _ => b₂)) = [b₁, b₂] :=
    rfl
  rw [hci]
  dsimp only [PointPermute.scheme, andGateParams, andGateCircuit]
  cases b₁ <;> cases b₂ <;> decide

private lemma realGame_support_zeroKDFEnv (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hn : 0 < n) (b : Bool) (d : F.Desc)
    {r}
    (hr : r ∈ (((kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).protocol n d).realJoint noOracleWorld {1}
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false))).support) :
    zeroKDFOut family (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) n d 1 (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).received =
      [b] := by
  dsimp only [kdfDDHProbFamily] at hr
  rw [Protocol.realJoint_compose_eq_kernelRun] at hr
  simp only [protocol, kernelRun] at hr
  supp_cases hr with ⟨r_coins, hr_coins, _, ⟨_, ⟨v_ot, hv_ot, _, rfl, rfl⟩, rfl⟩, rfl⟩
  rw [Protocol.realJoint_compose_eq_kernelRun, seqBatchOT, ProbComp.eval_pi_pure,
    PMF.pure_bind] at hv_ot
  supp_cases hv_ot
  rcases mem_support_kernelRun_seqOTSteps_one _ _ _ _ _ ‹_ ∈ (kernelRun _ _ _ _).support› with
    ⟨r_mot, hr_mot, rfl⟩
  rcases mem_support_realJoint_maskedOT (F.kdfMask (zeroKDF n F) d) (F.kdfMask (zeroKDF n F) d)
    (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d) (F.ddhOTProbProtocol n d)
    (subCoalition (Function.Embedding.refl (Fin 2)) {1})
    (mem_subCoalition.2 (Finset.mem_singleton_self 1)) _ hr_mot with ⟨c_mot, r_ddh, hmot⟩
  refine (receivedWords_kdfDDH_andGate_one F family n d _ _ _ _ r_ddh _
    (fun s => (r_mot.1 s).received) hmot _ rfl _).trans ?_
  simp only [Round.deliverMessage_apply, Fin.cases_zero, batchOTQueryAt, transferQuery,
    maskedOTMsg]
  have htok : (PointPermute.scheme family).HasTokenLength n (andGateParams family).fn (n + 2) :=
    fun g hg => by
      obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme family).mem_support_eval_garble_iff.mp hg
      exact PointPermute.length_encInfoWord n andGateCircuit.val coins
  have hlen : (transferQueries n (andGateParams family)
      (Fin.cases (motive := fun i => Input (andGateParams family) i)
        (fun _ => b) (fun _ _ => false)) r_coins 0 ⟨0, Nat.zero_lt_one⟩ true).length =
      n + 2 :=
    length_transferQueries_garbler htok _ r_coins hr_coins ⟨0, Nat.zero_lt_one⟩ true
  have hcoins_len : (r_coins 0 : List Bool).length =
      (PointPermute.scheme family).coins n andGateCircuit :=
    BitString.mem_support_uniformList_iff.mp
      (BitString.eval_sampleList _ ▸ (ProbComp.mem_support_pi_iff _ r_coins).mp hr_coins 0)
  have hdec : (fun _ : Fin 1 => F.kdfMask (zeroKDF n F) d (F.kdfPadsOfBits d c_mot).2
      (garblerOffer (PointPermute.scheme family) n (andGateParams family) (r_coins 0)
        ⟨0, Nat.zero_lt_one⟩ true)) =
      fun j : Fin 1 => garblerOffer (PointPermute.scheme family) n (andGateParams family)
        (r_coins 0) j true :=
    funext fun j => (Fin.eq_zero j).symm ▸ kdfMask_zeroKDF F d n (F.kdfPadsOfBits d c_mot).2 _ hlen
  have hrun := runOutput_eq (G := PointPermute.scheme family) rfl
    (PointPermute.scheme_isValid family).correct hn (andGateParams family)
    (Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => b) (fun _ _ => true)) hcoins_len
  dsimp only [runOutput] at hrun
  rw [ev_andGateCircuit, Bool.and_true] at hrun
  change evaluatorOutput _ _
      (fun _ : Fin 1 => F.kdfMask (zeroKDF n F) d (F.kdfPadsOfBits d c_mot).2
        (garblerOffer (PointPermute.scheme family) n (andGateParams family) (r_coins 0)
          ⟨0, Nat.zero_lt_one⟩ true)) = [b]
  rw [hdec]
  exact hrun

private lemma computableInPolyTime_zeroKDFOut
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (zeroKDFOut family) (encList encBits) encBits := by
  have heff := PointPermute.scheme_isEfficient hf
  have hhead : ComputableInPolyTime (fun w : List (List Bool) => w.headD [])
      (encList encBits) encBits := by realize_ppt
  have hdrop3 : ComputableInPolyTime (fun w : List (List Bool) => (w.drop 3).headD [])
      (encList encBits) encBits := by realize_ppt
  have hmsg := messageDecoder.computableInPolyTime.comp hhead
  have hpair := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hdrop3
  have hfn := encMessage_fn_polyTime hmsg
  have hlab := encMessage_labels_polyTime hmsg
  have hdecInfo := encMessage_decInfo_polyTime hmsg
  have hflat : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => (p.1 ++ [p.2]).flatten)
      (encProd (encList encBits) encBits) encBits := by realize_ppt
  have heval := heff.evalGarbled.comp (hfn.prod (hflat.comp (hlab.prod hpair.snd')))
  have hdec := heff.decode.comp (hdecInfo.prod heval)
  have hopt : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
      (encSilentOption encBits) encBits := by realize_ppt
  have heq : (fun w : List (List Bool) =>
      ((PointPermute.scheme family).decode (messageDecoder.decode (w.headD [])).decInfo
        ((PointPermute.scheme family).evalGarbled (messageDecoder.decode (w.headD [])).fn
          ((messageDecoder.decode (w.headD [])).labels ++
            [((Decoder.pair Decoder.bits Decoder.bits).decode ((w.drop 3).headD [])).2]).flatten
          )).getD []) =
      zeroKDFOut family := by
    funext w
    dsimp only [zeroKDFOut, evaluatorOutput]
    congr 3
  exact heq ▸ hopt.comp hdec

private noncomputable def zeroKDFGuessWord (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (w : ℕ × F.Desc × List Bool × List Bool × List Bool) : Bool :=
  let raw := (Decoder.pi (Index := ({1} : Finset (Fin 2)))
    Decoder.bits).decode w.2.2.2.1 ⟨1, Finset.mem_singleton_self 1⟩
  let view := plainViewWordsDecoder.decode raw
  (zeroKDFOut family view.received).headD false == w.2.2.1.headD false

private lemma computableInPolyTime_zeroKDFGuessWord (F : PrimeOrderGroupFamily)
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (zeroKDFGuessWord family F)
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
      encBool := by
  let encW : (ℕ × F.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
    encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
  have hdecPi : ComputableInPolyTime
      (fun w : ℕ × F.Desc × List Bool × List Bool × List Bool =>
        plainViewWordsDecoder.decode
          ((Decoder.pi (Index := ({1} : Finset (Fin 2)))
            Decoder.bits).decode w.2.2.2.1 ⟨1, Finset.mem_singleton_self 1⟩))
      encW encPlainViewWords :=
    plainViewWordsDecoder.computableInPolyTime.comp
      ((ComputableInPolyTime.pi_apply (Index := ({1} : Finset (Fin 2))) encBits
        ⟨1, Finset.mem_singleton_self 1⟩).comp
        ((Decoder.pi (Index := ({1} : Finset (Fin 2))) Decoder.bits).computableInPolyTime.comp
          ((ComputableInPolyTime.fst encBits encBits).comp
            ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
              ((ComputableInPolyTime.snd F.encDesc _).comp
                (ComputableInPolyTime.snd encUnary _))))))
  have hrecv : ComputableInPolyTime (fun v : PlainViewWords => v.received)
      encPlainViewWords (encList encBits) :=
    encPlainViewWords_received_polyTime .id'
  have hhead : ComputableInPolyTime (fun xs : List Bool => xs.headD false)
      encBits encBool := by
    realize_ppt
  have hout := hhead.comp ((computableInPolyTime_zeroKDFOut hf).comp (hrecv.comp hdecPi))
  have hst := hhead.comp ((ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
    ((ComputableInPolyTime.snd F.encDesc _).comp (ComputableInPolyTime.snd encUnary _)))
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  exact hbeq.comp (hout.prod hst)

private lemma plainYao_andChooseWord_isPPT (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) (encProd (encDPi fun _ : Fin 2 => encBits) encBits)
      (fun _ : ℕ × F.Desc =>
        (fun b : Bool =>
          (Fin.cases (motive := fun _ : Fin 2 => List Bool) [b] (fun _ => [false]), [b])) <$>
          ProbComp.uniform Bool) := by
  have hunif : IsPPTOn (encProd encUnary F.encDesc) encBool (fun _ => ProbComp.uniform Bool) :=
    isPPTOn_uniform_bool _
  have hdet : ComputableInPolyTime
      (fun b : Bool =>
        (Fin.cases (motive := fun _ : Fin 2 => List Bool) [b] (fun _ => [false]), [b]))
      encBool (encProd (encDPi fun _ : Fin 2 => encBits) encBits) :=
    ComputableInPolyTime.of_finite _
  exact hunif.map hdet

/-- Distinguishing environment against `kdfDDHProbFamily` with degenerate `zeroKDF n F` on
`andGateCircuit`: samples a hidden uniform bit `b` for the garbler (fixing evaluator input
`false`), extracts the unmasked evaluator key-token pair from transfer `0` of the evaluator's
received transcript, evaluates the garbled AND gate on `(b, true)` to recover `b`, and tests
equality with the saved bit. -/
noncomputable def zeroKDFEnv (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (n : ℕ) {setup : ℕ → PMF F.Desc} :
    Environment (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) setup {1} where
  choose _ _ _ :=
    (fun b : Bool => ⟨Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => b) (fun _ _ => false), [b]⟩) <$> ProbComp.uniform Bool
  guess k d st r :=
    let words := (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) k d 1 (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).received
    pure ((zeroKDFOut family words).headD false == st.headD false)

private lemma eval_plainYaoAndChooseWord_eq_zeroKDFEnv (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (n : ℕ) {setup : ℕ → PMF F.Desc}
    (p : SupportedDesc (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) setup) :
    ProbComp.eval ((fun b : Bool =>
        (Fin.cases (motive := fun _ : Fin 2 => List Bool) [b] (fun _ => [false]), [b])) <$>
        ProbComp.uniform Bool) =
      ProbComp.eval (plainYaoChooseProg F (zeroKDF n F) (fun _ => andGateParams family)
        (zeroKDFEnv F family n (setup := setup)) p) := by
  rcases p with ⟨⟨k, d⟩, hd⟩
  simp only [plainYaoChooseProg, zeroKDFEnv, kdfDDHProbEncoding, inputEncoding,
    ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  refine congrArg (PMF.map · (Probability.PMF.uniformOfFintype Bool)) (funext fun b => ?_)
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  · change [b] = List.ofFn (fun _ : Fin (andGateParams family).garblerLen => b)
    simp [andGateParams, List.ofFn_succ, List.ofFn_zero]
  · change [false] = List.ofFn (fun _ : Fin (andGateParams family).evaluatorLen => false)
    simp [andGateParams, andGateCircuit, PointPermute.scheme, Params.evaluatorLen,
      List.ofFn_succ, List.ofFn_zero]

private lemma guess_zeroKDFEnv_eq_word (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (n : ℕ) {setup : ℕ → PMF F.Desc}
    (x : GuessInput (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) {1}) :
    (zeroKDFEnv F family n (setup := setup)).guess x.secParam x.desc x.state (x.views, x.outputs) =
      pure (zeroKDFGuessWord family F
        (guessInputTuple F (zeroKDF n F) (fun _ => andGateParams family) x)) := by
  have hview :
      (guessInputTuple F (zeroKDF n F) (fun _ => andGateParams family) x).2.2.2.1 =
        encPi (Index := ({1} : Finset (Fin 2))) encBits (fun i =>
          encPlainViewWords (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
            (fun _ => andGateParams family) x.secParam x.desc i.val (x.views i))) := rfl
  dsimp only [zeroKDFEnv, zeroKDFGuessWord]
  rw [hview, Decoder.decode_enc, Decoder.decode_enc]
  rfl

/-- `zeroKDFEnv F family n` is uniform strict PPT for `kdfDDHProbEncoding` whenever `family` is
computable in polynomial time. -/
theorem isPPT_zeroKDFEnv (F : PrimeOrderGroupFamily)
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (n : ℕ) {setup : ℕ → PMF F.Desc} :
    (zeroKDFEnv F family n (setup := setup)).IsPPT
      (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)) := by
  have hchoose : IsPPTOn
      (encSupportedDesc (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)) setup)
      (encProd (encDPi (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).input.enc) encBits)
      (plainYaoChooseProg F (zeroKDF n F) (fun _ => andGateParams family)
        (zeroKDFEnv F family n (setup := setup))) := by
    exact (isPPTOn_encSupportedDesc_of_total (plainYao_andChooseWord_isPPT F)).congr fun p =>
      eval_plainYaoAndChooseWord_eq_zeroKDFEnv F family n p
  refine ⟨hchoose, ?_⟩
  have hword := (computableInPolyTime_zeroKDFGuessWord F hf).isPPTOn.preprocess
    (ComputableInPolyTime.id'.of_enc_eq fun x => by
      change encGuessInput (I := {1})
        (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
          (fun _ => andGateParams family)) x = _
      rfl)
  exact hword.congr fun x =>
    congrArg ProbComp.eval (guess_zeroKDFEnv_eq_word F family n (setup := setup) x).symm

/-- In the real game of `kdfDDHProbFamily` with `zeroKDF n F` at positive security parameter `n`,
`zeroKDFEnv F family n` always recovers the garbler's hidden bit (`PMF.pure true`). -/
theorem realGame_zeroKDFEnv_eq_pure_true (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    {n : ℕ} (hn : 0 < n) :
    (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).realGame
      (fun _ _ => noOracleWorld) setup {1} (zeroKDFEnv F family n) n = PMF.pure true := by
  simp only [ProtocolFamily.realGame, zeroKDFEnv, ProbComp.eval_pure, ProbComp.eval_uniform,
    pmf_norm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  simp only [hd, ↓reduceDIte]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
  have hs := realGame_support_zeroKDFEnv F family hn b d hr
  refine congrArg PMF.pure ?_
  rw [hs]
  cases b <;> rfl

/-- In the ideal game with any simulator `S`, because `AND(b, false) = false` hides `b` from the
corrupted evaluator, `zeroKDFEnv F family n` succeeds with fair-coin distribution
`PMF.uniformOfFintype Bool`. -/
theorem idealGame_zeroKDFEnv_eq_uniformBool (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc) (n : ℕ)
    (S : SimulatorFamily (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) {1}) :
    (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).idealGame
      (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
      setup {1} S (zeroKDFEnv F family n) n =
      Probability.PMF.uniformOfFintype Bool := by
  let q0 : (i : Fin 2) → Input (andGateParams family) i :=
    Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => false) (fun _ _ => false)
  let a0 : (i : Fin 2) → List Bool := fun _ => [false]
  have hsim : ∀ (d : F.Desc) (b : Bool),
      S n d (({1} : Finset (Fin 2)).restrict
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)))
        (({1} : Finset (Fin 2)).restrict
          (fun _ => (PointPermute.scheme family).ev (andGateParams family).fn
            (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
              (fun _ => b) (fun _ _ => false))))) =
      S n d (({1} : Finset (Fin 2)).restrict q0) (({1} : Finset (Fin 2)).restrict a0) := by
    intro d b
    have hq : ({1} : Finset (Fin 2)).restrict
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)) = ({1} : Finset (Fin 2)).restrict q0 := by
      funext ⟨iv, hiv⟩
      obtain rfl := Finset.mem_singleton.mp hiv
      rfl
    have ha : (fun _ : Fin 2 => (PointPermute.scheme family).ev (andGateParams family).fn
        (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)))) = a0 := by
      funext _
      rw [ev_andGateCircuit, Bool.and_false]
    rw [hq, ha]
  simp only [ProtocolFamily.idealGame, eval_idealJoint, functionality,
    Functionality.ofDeterministic, zeroKDFEnv, ProbComp.eval_pure, ProbComp.eval_uniform,
    pmf_norm, List.headD_cons]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  simp only [hd, ↓reduceDIte]
  simp_rw [hsim d]
  have hswap := Game.uniform_bool_bind_map_beq_const
    ((ProbComp.eval (S n d (({1} : Finset (Fin 2)).restrict q0)
      (({1} : Finset (Fin 2)).restrict a0))).map fun views =>
      (zeroKDFOut family (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family) n d 1 (views ⟨1, Finset.mem_singleton_self 1⟩)).received
        ).headD false)
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hswap

/-- **Concrete KDF-necessity separation for `kdfDDHProbFamily` (arbitrary resource class):**
when the key-derivation function is replaced by `zeroKDF n F` (which satisfies `hH_len` for
`msgLen m = m + 2` only at `m = n`, with `n > 0`), no simulator achieves concrete security bound
`ε n r < 2⁻¹` for any admissibility predicate `Within` covering `zeroKDFEnv F family n`. -/
theorem not_semiHonestWithin_kdfDDHProbFamily_zeroKDF (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    {n : ℕ} (hn : 0 < n) {Resource : Type*}
    {Within : ℕ → Resource → Environment (kdfDDHProbFamily (PointPermute.scheme family) F
      (zeroKDF n F) (fun _ => andGateParams family)) setup {1} → Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hw : Within n r (zeroKDFEnv F family n)) (hlt : ε n r < 2⁻¹) :
    ¬ (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).SemiHonestWithin
      (fun _ _ => noOracleWorld)
      (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
      setup {1}
      (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family))
      Within ε := by
  rintro ⟨S, _, hind⟩
  have hadv := hind n r (zeroKDFEnv F family n) hw
  rw [realGame_zeroKDFEnv_eq_pure_true F family setup hn,
    idealGame_zeroKDFEnv_eq_uniformBool F family setup n S,
    Game.advantage_pure_true_uniformBool] at hadv
  exact not_lt_of_ge hadv hlt

/-- **Finite-control KDF-necessity separation for `kdfDDHProbFamily`:** whenever `family` is
polynomial-time computable, there exists a single fixed `B : PlainYaoEnvControlProfile` (with
polynomially bounded stage-1 step profile) such that for every `n > 0` and every bound
`ε n B < 2⁻¹`, replacing the KDF by `zeroKDF n F` (which satisfies `hH_len` for `msgLen m = m + 2`
only at `m = n`) violates `SemiHonestWithin` under the `{1}` guarded admissibility predicate
`0 < m ∧ (c m).evaluatorLen ≤ 2 ^ L m ∧ WithinPlainYaoEnvControl`. -/
theorem not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control (F : PrimeOrderGroupFamily)
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (setup : ℕ → PMF F.Desc) (L : ℕ → ℕ) :
    ∃ B : PlainYaoEnvControlProfile, PolynomiallyBounded B.choose.profile ∧
      ∀ {n : ℕ}, 0 < n → ∀ {ε : ℕ → PlainYaoEnvControlProfile → ℝ≥0}, ε n B < 2⁻¹ →
        ¬ (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
            (fun _ => andGateParams family)).SemiHonestWithin
          (fun _ _ => noOracleWorld)
          (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
          setup {1}
          (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
            (fun _ => andGateParams family))
          (fun m B Z => 0 < m ∧ (andGateParams family).evaluatorLen ≤ 2 ^ L m ∧
            WithinPlainYaoEnvControl F (zeroKDF n F) (fun _ => andGateParams family) m B Z)
          ε := by
  obtain ⟨b₁, hb₁, hw₁⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (plainYao_andChooseWord_isPPT F)
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hw₂⟩ := ControlTime.exists_computesInControlTimeOn_of_isPPTOn
    (computableInPolyTime_zeroKDFGuessWord F hf).isPPTOn
  let B : PlainYaoEnvControlProfile := ⟨b₁, ⟨t₂, s₂, c₂, d₂⟩⟩
  refine ⟨B, hb₁, fun {n} hn {ε} hlt => ?_⟩
  have hwithin : WithinPlainYaoEnvControl F (zeroKDF n F) (fun _ => andGateParams family)
      n B (zeroKDFEnv F family n (setup := setup)) := by
    refine ⟨⟨_, fun p => eval_plainYaoAndChooseWord_eq_zeroKDFEnv F family n p, hw₁ n⟩, ?_⟩
    rcases hw₂ with ⟨k, State, hfin, machine, hk, hs, hrun⟩
    refine ⟨k, State, hfin, machine, hk, hs, fun x => ?_⟩
    dsimp only
    rw [guess_zeroKDFEnv_eq_word]
    exact hrun (guessInputTuple F (zeroKDF n F) (fun _ => andGateParams family) x)
  have hlen : (andGateParams family).evaluatorLen ≤ 2 ^ L n := by
    change 1 ≤ 2 ^ L n
    exact Nat.one_le_two_pow
  exact not_semiHonestWithin_kdfDDHProbFamily_zeroKDF F family setup hn
    ⟨hn, hlen, hwithin⟩ hlt

end WeakKDFSeparation

end Cslib.Crypto.Protocols.MPC.Yao
