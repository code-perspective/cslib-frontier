/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Tests for the asymptotic and concrete security of Yao's protocol in the plain model

A client of `CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Asymptotic`,
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Concrete`, and
`CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators` under module encapsulation.

* The convention "the family of function descriptions is uniform" is satisfiable: a constant family
  is computed in polynomial time.
* From the convention, the number of transfers is polynomially bounded, and the transfer index of
  `Yao.kdfDDHDrawnTransferEnv` is drawn by a uniform strict PPT program.
* The width `Nat.log 2 k + 1` covers `k` transfers and costs a factor of at most `2 * k + 2`,
  checked on small `k`, including the boundary `k = 0` and powers of two.
* Over `PointPermute.scheme` on the two-input AND gate (with one evaluator transfer and growing
  token length `n + 2`), all hypotheses of `Yao.kdfDDHProbFamily_semiHonestSecure_empty` (`∅`),
  `Yao.kdfDDHProbFamily_semiHonestSecure_garbler` (Case 1, corrupted garbler `{0}`),
  `Yao.isPPT_kdfDDHProbSim_evaluator`, `Yao.isPPT_kdfDDHProbEnvToPrvSim`,
  `Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
  `Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`,
  `Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator` (Case 2, `{1}`),
  the concrete `SemiHonestWithin` bounds in `Yao.PlainDDHOT.Concrete`, and the concrete
  `Yao.zeroKDF` weak-KDF separation hold.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.YaoPlainAsymptotic

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC
  Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

/-- The convention is satisfiable: a constant family of function descriptions is uniform. -/
example (encFn : Fn ↪ List Bool) (c₀ : Yao.Params Gs) :
    ComputableInPolyTime (fun _ : ℕ => c₀) encUnary (Yao.encParams encFn) :=
  .const _

/-- From the convention to the polynomial bound on the number of transfers. -/
example {encFn : Fn ↪ List Bool} {c : ℕ → Yao.Params Gs}
    (hc : ComputableInPolyTime c encUnary (Yao.encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary) :
    PolynomiallyBounded fun n => (c n).evaluatorLen :=
  (Yao.encParams_evaluatorLen_polyTime hc hinLen).polynomiallyBounded

/-- From the convention, the transfer index is drawn by a uniform strict PPT program. -/
example {encFn : Fn ↪ List Bool} {c : ℕ → Yao.Params Gs}
    (hc : ComputableInPolyTime c encUnary (Yao.encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary) :
    IsPPTOn encUnary encNat
      fun n => ProbComp.sampleBinaryNat (Nat.log 2 (c n).evaluatorLen + 1) :=
  isPPTOn_sampleBinaryNat.preprocess (ComputableInPolyTime.unary_succ.comp
    ((ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary).comp
      (Yao.encParams_evaluatorLen_polyTime hc hinLen)))

/-- The width `Nat.log 2 k + 1` covers `k` transfers at a factor of at most `2 * k + 2`. -/
example : ∀ k < 20, k ≤ 2 ^ (Nat.log 2 k + 1) ∧ 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 2 := by
  decide

/-! ### Non-vacuity checks over `PointPermute.scheme` -/

/-- Point-and-permute garbling has tokens of `k + 2` bits at every parameter `k` and circuit. -/
private theorem hasTokenLength_pointPermute (family : List Bool → List Bool → List Bool) (k : ℕ)
    (f : ValidCircuit) : (PointPermute.scheme family).HasTokenLength k f (k + 2) := by
  intro g hg
  obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme family).mem_support_eval_garble_iff.mp hg
  exact PointPermute.length_encInfoWord k f.val coins

/-- **Non-vacuity of `Yao.kdfDDHProbFamily_semiHonestSecure_empty`** (`∅`) over
`PointPermute.scheme` with growing key and token length `n + 2` and a non-trivial transfer
(`Yao.andGateParams`, `evaluatorLen = 1`), without dummy caller simulator parameters. -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H (fun _ => Yao.andGateParams family))
      |>.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family))
        (fun n => PMF.pure (d n)) ∅
        (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H
          (fun _ => Yao.andGateParams family)) := by
  refine Yao.kdfDDHProbFamily_semiHonestSecure_empty rfl
    (PointPermute.scheme_isValid family).correct F (fun n => PMF.pure (d n))
    (fun (d', _) => List.replicate (Function.invFun d d' + 2) false) (fun n => n + 2)
    (fun _ => Yao.andGateParams family) ?_
    (fun n => hasTokenLength_pointPermute family n Yao.andGateCircuit) _
  intro n d' hd' _
  obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
  simp only [List.length_replicate, Function.leftInverse_invFun hd n]

/-- **Non-vacuity of `Yao.kdfDDHProbFamily_semiHonestSecure_garbler`** over `PointPermute.scheme`
with growing key and token length `n + 2` and a non-trivial transfer (`Yao.andGateParams`,
`evaluatorLen = 1`): every hypothesis is discharged for any `PrimeOrderGroupFamily` and any
injective sequence of group descriptions `d : ℕ → F.Desc`, with `setup n = PMF.pure (d n)` and
`H (d', _) = List.replicate (Function.invFun d d' + 2) false`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H (fun _ => Yao.andGateParams family))
      |>.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family))
        (fun n => PMF.pure (d n)) {0}
        (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H
          (fun _ => Yao.andGateParams family)) := by
  have heff := PointPermute.scheme_isEfficient hf
  refine Yao.kdfDDHProbFamily_semiHonestSecure_garbler (encFn := encValidCircuit) rfl
    (PointPermute.scheme_isValid family).correct F (fun n => PMF.pure (d n))
    (fun (d', _) => List.replicate (Function.invFun d d' + 2) false) (fun n => n + 2)
    (fun _ => Yao.andGateParams family) (.const _) heff.inLen heff.coins ?_
    (fun n => hasTokenLength_pointPermute family n Yao.andGateCircuit)
  intro n d' hd' _
  obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
  simp only [List.length_replicate, Function.leftInverse_invFun hd n]

/-- **Non-vacuity of `Yao.isPPT_kdfDDHProbSim_evaluator`** over `PointPermute.scheme` with
`PointPermute.simWord`, `phiTopo`, `Yao.andGateParams`, `msgLen n = n + 2`, and the polynomial-time
key derivation `H p = F.encDesc p.1`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (Yao.schedule (Yao.andGateParams family))
        (Yao.Input (Yao.andGateParams family)) Yao.Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J) :
    let H : F.Desc × List Bool → List Bool := fun p => F.encDesc p.1
    let c := fun _ : ℕ => Yao.andGateParams family
    let T₁' := fun n => Function.update (T₁ n) {1}
      (Yao.evaluatorSim (PointPermute.scheme family) phiTopo (PointPermute.simWord family) n (c n))
    let Sm' := fun n d => Function.update (Sm n d) {1}
      (maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)
        (BitString.sampleList (n + 2)))
    let S₂' := fun n d => Function.update (S₂ n d) {1} (F.ddhOTReceiverSimProb n d)
    (Yao.kdfDDHProbSim F H c T₁' Sm' S₂' {1}).IsPPT
      (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H c) :=
  Yao.isPPT_kdfDDHProbSim_evaluator (encFn := encValidCircuit) (encΛ := encValidTopo) F
    (fun p => F.encDesc p.1) (fun n => n + 2) (fun _ => Yao.andGateParams family)
    phiTopo (PointPermute.simWord family) _ _ _ (.const _)
    (PointPermute.scheme_isEfficient hf).inLen phiTopo_polyTime (PointPermute.isPPTOn_simWord hf)
    (ComputableInPolyTime.fst F.encDesc encBits).encoding_comp
    (ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2)))
    (fun _ => Function.update_self ..) (fun _ _ => Function.update_self ..)
    (fun _ _ => Function.update_self ..)

/-- **Non-vacuity of `Scheme.PrvSimSecureUniversal.kdfDDHProbFamily_semiHonestSecure_evaluator`**
and the reduction PPT certificates (`Yao.isPPT_kdfDDHProbEnvToPrvSim`,
`Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
`Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`) over `PointPermute.scheme` on
`Yao.andGateParams` with growing token length `n + 2` and a concrete input-reading PPT evaluator
environment. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (H : F.Desc × List Bool → List Bool)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hPrv : (PointPermute.scheme family).PrvSimSecureUniversal phiTopo
      encValidCircuit encValidTopo)
    (hKDF : F.SecureKDF (fun n => ProbComp.eval (setup n)) H (fun n => n + 2))
    (hDDH : F.DDH (fun n => ProbComp.eval (setup n)))
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = n + 2)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => Yao.andGateParams family
    let Sm' := fun n d => Function.update (Sm n d) {1}
      (maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)
        (BitString.sampleList (n + 2)))
    let S₂' := fun n d => Function.update (S₂ n d) {1} (F.ddhOTReceiverSimProb n d)
    let Z : Environment (Yao.kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1} :=
      { choose := fun _ _ _ =>
          pure ⟨Fin.cases (motive := fun i => Yao.Input (Yao.andGateParams family) i)
            (fun _ => true) (fun _ _ => false), [true]⟩
        guess := fun n d st r =>
          pure (st == r.2 1 &&
            !((Yao.kdfDDHProbEncoding Gs F H c).view.encCoalition n d {1} r.1 == [])) }
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
      encBool (Yao.encComposedReductionState F.encDesc)
        (Yao.kdfDDHProbEnvToPrvSim F setup H c Sm' S₂' Z) ∧
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂'
      (F.castMaskedOTDDHProbRoundEnv
        (Yao.kdfDDHDrawnTransferEnv F H c Sm' S₂' Z fun _ => 1)))).IsPPT ∧
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂'
      (F.castMaskedOTDDHProbRoundEnv
        (Yao.kdfDDHDrawnTransferEnv F H c Sm' S₂' Z fun _ => 1)))).IsPPT ∧
    (Yao.kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => Yao.functionality Gs (c n)) (fun n => ProbComp.eval (setup n)) {1}
      (Yao.kdfDDHProbEncoding Gs F H c) := by
  intro Gs c Sm' S₂' Z
  have heff := PointPermute.scheme_isEfficient hf
  have hmsg : ComputableInPolyTime (fun n => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2))
  have hZ : Z.IsPPT (Yao.kdfDDHProbEncoding Gs F H c) := by
    refine ⟨(ComputableInPolyTime.const
      ((fun i : Fin 2 => Fin.cases [true] (fun _ => [false]) i), [true])).isPPTOn.congr
      fun ⟨⟨_, _⟩, _⟩ => by
        simp only [Z, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
        fin_cases i <;> rfl, ?_⟩
    have hout := (encGuessInput_outputs_polyTime (Yao.kdfDDHProbEncoding Gs F H c) .id').of_enc_eq
      (encD := encDPi (Yao.kdfDDHProbEncoding Gs F H c).output.enc)
      (g := fun y : GuessInput (Yao.kdfDDHProbFamily Gs F H c) {1} => y.outputs) fun _ => rfl
    have hout1 := (ComputableInPolyTime.dpi_apply (Yao.kdfDDHProbEncoding Gs F H c).output.enc
      1).comp hout
    have hview := encGuessInput_views_polyTime (I := {1}) (Yao.kdfDDHProbEncoding Gs F H c) .id'
    have hnonempty : ComputableInPolyTime (fun bs : List Bool => !(bs == [])) encBits encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq .id' (.const []))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq
        (encGuessInput_state_polyTime (Yao.kdfDDHProbEncoding Gs F H c) .id') hout1)
      (hnonempty.comp hview)).isPPTOn
  exact ⟨Yao.isPPT_kdfDDHProbEnvToPrvSim (.const _) heff.inLen heff.ev hH_pt hmsg hsetup
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv (.const _) heff.inLen
      heff.coins heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 1)
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv (.const _) heff.inLen
      heff.coins heff.gb heff.evalGarbled heff.decode hH_pt hmsg (.const 1)
      (fun _ _ => Function.update_self ..) (fun _ _ => Function.update_self ..) hZ,
    hPrv.kdfDDHProbFamily_semiHonestSecure_evaluator rfl
      (PointPermute.scheme_isValid family).correct
      F setup H (fun n => n + 2) c (.const _) heff.inLen heff.coins heff.gb heff.evalGarbled
      heff.decode heff.ev phiTopo_polyTime hH_pt hmsg hsetup hKDF hDDH hH_len
      (fun n => hasTokenLength_pointPermute family n Yao.andGateCircuit)⟩

/-- Goldreich Vol. 2 functionality & transparency check on `Yao.kdfDDHProbFamily` over
`Yao.andGateCircuit`: under ordinary `module` imports, the functionality computes `x₀ && x₁`, so
party `0`'s secret bit `x₀` changes the output when `x₁ = true` (`false` vs `true`) and is
completely hidden from the output when `x₁ = false` (`false` in both cases). -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) :
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)
    let f := Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family)
    let inp (b₀ b₁ : Bool) : (i : Fin 2) → P.In n d i :=
      Fin.cases (motive := fun i => Yao.Input (Yao.andGateParams family) i)
        (fun _ => b₀) (fun _ _ => b₁)
    f (inp false false) = pure (fun _ => [false]) ∧
    f (inp true false) = pure (fun _ => [false]) ∧
    f (inp false true) = pure (fun _ => [false]) ∧
    f (inp true true) = pure (fun _ => [true]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg pure (funext fun _ => rfl)

/-! ### Concrete bounds, operating regimes, and KDF-necessity separation -/

/-- Non-vacuity of concrete `{0}` and `∅` bounds (`Yao.kdfDDHProbFamily_semiHonestWithin_garbler`,
`Yao.kdfDDHProbFamily_semiHonestWithin_empty`) and a nontrivial `< 1` `{0}` operating regime at
`n = 2`. -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (hd : Function.Injective d) :
    let H : F.Desc × List Bool → List Bool := fun (d', _) =>
      List.replicate (Function.invFun d d' + 2) false
    let c := fun _ : ℕ => Yao.andGateParams family
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F H c
    let f := fun (_ : ℕ) (_ : F.Desc) => Yao.functionality (PointPermute.scheme family)
      (Yao.andGateParams family)
    let E := Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H c
    (((c 2).evaluatorLen : NNReal) * (2 / (2 : NNReal) ^ 2) < 1) ∧
    P.SemiHonestWithin (fun _ _ => noOracleWorld) f (fun n => PMF.pure (d n)) {0} E
      (fun n r Z => 0 < n ∧ Yao.WithinPlainYaoEnvControl F H c n r Z)
      (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) ∧
    P.SemiHonestWithin (fun _ _ => noOracleWorld) f (fun n => PMF.pure (d n)) ∅ E
      (fun n (_ : Unit) _ => 0 < n ∧ True)
      (fun _ _ => 0) := by
  have heff := PointPermute.scheme_isEfficient hf
  let H : F.Desc × List Bool → List Bool := fun (d', _) =>
    List.replicate (Function.invFun d d' + 2) false
  let c := fun _ : ℕ => Yao.andGateParams family
  have hH : ∀ n, ∀ d' ∈ (PMF.pure (d n)).support, ∀ r : F.Carrier d',
      (H (d', F.encode d' r)).length = n + 2 := by
    intro n d' hd' _
    obtain rfl : d' = d n := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hd'
    simp only [H, List.length_replicate, Function.leftInverse_invFun hd n]
  exact ⟨by
      simp only [Yao.andGateParams, Yao.andGateCircuit, PointPermute.scheme,
        Yao.Params.evaluatorLen]
      norm_num,
    Yao.kdfDDHProbFamily_semiHonestWithin_garbler (encFn := encValidCircuit) F
      (fun n => PMF.pure (d n)) H (fun n => n + 2) c (Yao.WithinPlainYaoEnvControl F H c)
      rfl (PointPermute.scheme_isValid family).correct (.const _) heff.inLen heff.coins
      (fun n _ d' hd' r => hH n d' hd' r)
      (fun n _ => hasTokenLength_pointPermute family n Yao.andGateCircuit),
    Yao.kdfDDHProbFamily_semiHonestWithin_empty F (fun n => PMF.pure (d n)) H
      (fun n => n + 2) c (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H c)
      (fun _ (_ : Unit) _ => True) rfl (PointPermute.scheme_isValid family).correct
      (fun n _ d' hd' r => hH n d' hd' r)
      (fun n _ => hasTokenLength_pointPermute family n Yao.andGateCircuit)⟩

/-- Non-vacuity of the concrete `{1}` operating regime, concrete bound
(`Yao.kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal` with explicit overhead
records), and asymptotic recovery
(`Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal`). -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (H : F.Desc × List Bool → List Bool)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hH_len : ∀ n, ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = n + 2)
    (S : ℕ → PrvSimulator ValidTopo)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
      fun p : ℕ × List Bool × ValidTopo => S p.1 p.2.1 p.2.2)
    (εPrv : ℕ → TwoStageControlBudget → NNReal)
    (εKDF : ℕ → ControlTime.ControlProfile → NNReal)
    (εDDH : ℕ → ControlTime.ControlProfile → NNReal)
    (hPrv : Game.IndistinguishableWithin (prvSimGame (PointPermute.scheme family) phiTopo S false)
      (prvSimGame (PointPermute.scheme family) phiTopo S true)
      (TwoStageControlWithin encUnit (encQuery ValidCircuit encValidCircuit)
        (encSilentOption encPrvView) encBool (Yao.encComposedReductionState F.encDesc))
      εPrv)
    (hPrv_neg : ∀ b, TwoStageControlBudget.IsPolynomial b → Negligible fun n => εPrv n (b n))
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
      (F.kdfIdealGame (fun n => (setup n).eval) (fun n => n + 2)) F.WithinKDFControl εKDF)
    (hKDF_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
      (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => Yao.andGateParams family
    let E := Yao.kdfDDHProbEncoding Gs F H c
    ((1 / 4 : NNReal) + (2 : NNReal) ^ 1 *
      ((1 / 16 : NNReal) + ((1 / 16 : NNReal) + 18 / (2 : NNReal) ^ 8)) < 1) ∧
    (∃ (ovPrv : Yao.PlainYaoPrvOverhead) (ovKDF ovDDH : Yao.RoundDistOverhead),
      ovPrv.Valid ∧ ovKDF.Valid ∧ ovDDH.Valid ∧
      ∀ {Λ : Type} {encΛ : Λ ↪ List Bool} {Φ : SideInfo ValidCircuit Λ}
        {S : ℕ → PrvSimulator Λ} {εPrv : ℕ → TwoStageControlBudget → NNReal}
        {εKDF : ℕ → ControlTime.ControlProfile → NNReal}
        {εDDH : ℕ → ControlTime.ControlProfile → NNReal},
        ComputableInPolyTime Φ.phi encValidCircuit encΛ →
        IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
          (fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2) →
        Game.IndistinguishableWithin (prvSimGame Gs Φ S false) (prvSimGame Gs Φ S true)
          (TwoStageControlWithin encUnit (encQuery ValidCircuit encValidCircuit)
            (encSilentOption encPrvView) encBool (Yao.encComposedReductionState F.encDesc))
          εPrv →
        Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
          (F.kdfIdealGame (fun n => (setup n).eval) (fun n => n + 2)) F.WithinKDFControl εKDF →
        Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
          (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH →
        (Yao.kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
          (fun n _ => Yao.functionality Gs (c n)) (fun n => (setup n).eval) {1} E
          (fun n B Z => 0 < n ∧ (c n).evaluatorLen ≤ 2 ^ 0 ∧
            Yao.WithinPlainYaoEnvControl F H c n B Z)
          (fun n B => εPrv n (ovPrv.controlBudget n B) +
            2 ^ 0 * (εKDF n (ovKDF.controlProfile B) +
              (εDDH n (ovDDH.controlProfile B) + 18 / 2 ^ n)))) ∧
    (Yao.kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => Yao.functionality Gs (c n)) (fun n => (setup n).eval) {1} E := by
  have heff := PointPermute.scheme_isEfficient hf
  have hmsg : ComputableInPolyTime (fun n => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod (.const 2))
  refine ⟨by norm_num,
    Yao.kdfDDHProbFamily_semiHonestWithin_evaluator_of_prvSimUniversal F setup H (fun n => n + 2)
      (fun _ => Yao.andGateParams family) (fun _ => 0) rfl
      (PointPermute.scheme_isValid family).correct hsetup (.const _) heff.inLen heff.coins
      heff.gb heff.ev heff.evalGarbled heff.decode hH_pt hmsg (.const 0)
      (fun n _ d' hd' r => hH_len n d' hd' r)
      (fun n _ => hasTokenLength_pointPermute family n Yao.andGateCircuit),
    Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_prvSimUniversal F setup H
      (fun n => n + 2) (fun _ => Yao.andGateParams family) phiTopo S εPrv εKDF εDDH rfl
      (PointPermute.scheme_isValid family).correct hsetup (.const _) heff.inLen heff.coins
      heff.gb heff.ev heff.evalGarbled heff.decode hH_pt hmsg hS phiTopo_polyTime
      (fun n _ d' hd' r => hH_len n d' hd' r)
      (fun n _ => hasTokenLength_pointPermute family n Yao.andGateCircuit) hPrv hPrv_neg hKDF
      hKDF_neg hDDH hDDH_neg⟩

/-- Concrete witness exercising every Section 5 weak-KDF separation export (`Yao.andGateCircuit`,
`Yao.andGateParams`, `Yao.zeroKDF`, `Yao.zeroKDFEnv`, `Yao.isPPT_zeroKDFEnv`,
`Yao.realGame_zeroKDFEnv_eq_pure_true`, `Yao.idealGame_zeroKDFEnv_eq_uniformBool`,
`Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF`,
`Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control`) at a concrete constant `family` and
non-vacuous bound `1 / 4 < 2⁻¹`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (d : F.Desc) {n : ℕ} (hn : 0 < n)
    (S : SimulatorFamily (Yao.kdfDDHProbFamily (PointPermute.scheme (fun _ _ => [])) F
      (Yao.zeroKDF n F) (fun _ => Yao.andGateParams (fun _ _ => []))) {1}) :
    let family : List Bool → List Bool → List Bool := fun _ _ => []
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F (Yao.zeroKDF n F)
      (fun _ => Yao.andGateParams family)
    let f := fun (_ : ℕ) (_ : F.Desc) =>
      Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family)
    let E := Yao.kdfDDHProbEncoding (PointPermute.scheme family) F (Yao.zeroKDF n F)
      (fun _ => Yao.andGateParams family)
    ((Yao.andGateParams family).fn = Yao.andGateCircuit ∧
      (Yao.andGateParams family).evaluatorLen = 1 ∧
      (Yao.zeroKDF n F (d, [])).length = n + 2) ∧
    ((Yao.zeroKDFEnv (setup := setup) F family n).IsPPT E ∧
      P.realGame (fun _ _ => noOracleWorld) setup {1} (Yao.zeroKDFEnv F family n) n =
        PMF.pure true ∧
      P.idealGame f setup {1} S (Yao.zeroKDFEnv F family n) n =
        Probability.PMF.uniformOfFintype Bool) ∧
    (¬ P.SemiHonestWithin (fun _ _ => noOracleWorld) f setup {1} E
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : NNReal))) ∧
    (∃ B : Yao.PlainYaoEnvControlProfile, PolynomiallyBounded B.choose.profile ∧
      ¬ P.SemiHonestWithin (fun _ _ => noOracleWorld) f setup {1} E
          (fun m B' Z => 0 < m ∧ (Yao.andGateParams family).evaluatorLen ≤ 2 ^ 0 ∧
            Yao.WithinPlainYaoEnvControl F (Yao.zeroKDF n F) (fun _ => Yao.andGateParams family)
              m B' Z)
          (fun _ _ => (1 / 4 : NNReal))) := by
  have hf : ComputableInPolyTime
      (fun p : List Bool × List Bool => (fun _ _ : List Bool => ([] : List Bool)) p.1 p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.const []
  obtain ⟨B, hBpoly, hB⟩ :=
    Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control F (family := fun _ _ => []) hf
      setup (fun _ => 0)
  exact ⟨⟨rfl, rfl, List.length_replicate⟩,
    ⟨Yao.isPPT_zeroKDFEnv F hf n,
      Yao.realGame_zeroKDFEnv_eq_pure_true F (fun _ _ => []) setup hn,
      Yao.idealGame_zeroKDFEnv_eq_uniformBool F (fun _ _ => []) setup n S⟩,
    Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF F (fun _ _ => []) setup hn
      (Within := fun _ (_ : Unit) _ => True) (r := ()) (ε := fun _ _ => (1 / 4 : NNReal))
      trivial (by norm_num),
    ⟨B, hBpoly, hB hn (by norm_num : (1 / 4 : NNReal) < 2⁻¹)⟩⟩

/-- Boundary and closure checks for the finite-control resource model and explicit
overhead records (`Yao.not_withinPlainYaoEnvControl_choose_zero_states`,
`Yao.not_withinPlainYaoEnvControl_guess_zero_states`,
`Yao.exists_withinPlainYaoEnvControl_of_isPPT`, `Yao.PlainYaoPrvOverhead.isPolynomial`,
`Yao.RoundDistOverhead.polynomiallyBounded_profile`). -/
example (family : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n tapes coeff degree : ℕ)
    (choose : ControlTime.ControlProfile) (guess : PolyControlBudget) :
    let H := Yao.zeroKDF n F
    let c := fun _ : ℕ => Yao.andGateParams family
    let Z₀ : Environment (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H c) setup {0} :=
      { choose := fun _ _ _ =>
          pure ⟨Fin.cases (motive := fun i => Yao.Input (Yao.andGateParams family) i)
            (fun _ => false) (fun _ _ => false), []⟩
        guess := fun _ _ _ _ => pure false }
    let Z₁ := Yao.zeroKDFEnv F family n (setup := setup)
    let ovPrv : Yao.PlainYaoPrvOverhead := ⟨0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1⟩
    let ovDist : Yao.RoundDistOverhead := ⟨0, 0, 1, 1, 0, 0, 1, 1⟩
    let B : Yao.PlainYaoEnvControlProfile :=
      ⟨⟨1, 1, ControlTime.gluePoly 1 2⟩, ⟨1, 1, 1, 1⟩⟩
    (¬ Yao.WithinPlainYaoEnvControl F H c n
        ⟨⟨tapes, 0, ControlTime.gluePoly 1 2⟩, guess⟩ Z₀) ∧
    (¬ Yao.WithinPlainYaoEnvControl F H c n ⟨choose, ⟨tapes, 0, coeff, degree⟩⟩ Z₁) ∧
    (∃ B' : Yao.PlainYaoEnvControlProfile, PolynomiallyBounded B'.choose.profile ∧
      ∀ k, Yao.WithinPlainYaoEnvControl F H c k B' Z₁) ∧
    (ovPrv.Valid ∧ ovDist.Valid) ∧
    TwoStageControlBudget.IsPolynomial (fun k => ovPrv.controlBudget k B) ∧
    PolynomiallyBounded (ovDist.controlProfile B).profile := by
  let ovPrv : Yao.PlainYaoPrvOverhead := ⟨0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1⟩
  let ovDist : Yao.RoundDistOverhead := ⟨0, 0, 1, 1, 0, 0, 1, 1⟩
  let B : Yao.PlainYaoEnvControlProfile :=
    ⟨⟨1, 1, ControlTime.gluePoly 1 2⟩, ⟨1, 1, 1, 1⟩⟩
  have hB : PolynomiallyBounded B.choose.profile := ControlTime.polynomiallyBounded_gluePoly 1 2
  exact ⟨Yao.not_withinPlainYaoEnvControl_choose_zero_states n tapes _ guess _,
    Yao.not_withinPlainYaoEnvControl_guess_zero_states n choose tapes coeff degree _,
    Yao.exists_withinPlainYaoEnvControl_of_isPPT (Yao.isPPT_zeroKDFEnv F hf n),
    by
      dsimp only [Yao.PlainYaoPrvOverhead.Valid, Yao.RoundDistOverhead.Valid]
      decide,
    ovPrv.isPolynomial B hB,
    ovDist.polynomiallyBounded_profile hB⟩

/-! ### Raw fair-coin pad-exponent tape witnesses (`PartyView.coins` fidelity) -/

private noncomputable def padBitsFirst (coinsWord : List Bool) : List Bool :=
  let decList := Decoder.pair Decoder.bits (Decoder.list Decoder.bits)
  let d1 := decList.decode coinsWord
  let d2 := decList.decode (d1.2.headD [])
  let d3 := decList.decode (d2.2.headD [])
  ((Decoder.pair Decoder.bits Decoder.bits).decode d3.1).1

private theorem padBitsFirst_kdfDDHProbCoinsEnc (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (coins : (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)).Coins n d 0) :
    padBitsFirst (Yao.kdfDDHProbCoinsEnc (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family) n d 0 coins) =
      ((coins.2.1 0 rfl).2.1 0 rfl).1.1 := by
  have hf0 : ∀ {β : Type} (f : Fin 2 → Option β),
      (List.finRange 2).filterMap f =
        match f 0, f 1 with
        | some a, some b => [a, b]
        | some a, none => [a]
        | none, some b => [b]
        | none, none => [] := fun f => by
    change List.filterMap f [0, 1] = _
    cases h0 : f 0 <;> cases h1 : f 1 <;> simp [List.filterMap, h0, h1]
  have hsub : ∀ {Coins₂ : Unit → Fin 2 → Type}
      (enc : (op : Unit) → (s : Fin 2) → Coins₂ op s ↪ List Bool)
      (csub : Schedule.SubCoins Coins₂
        (seqBatchOTSchedule (Yao.andGateParams family).evaluatorLen (List Bool)) 0),
      (Schedule.subCoinsWords enc
        (seqBatchOTSchedule (Yao.andGateParams family).evaluatorLen (List Bool)) csub).headD [] =
        enc () 0 (csub.1 0 rfl) := fun enc csub => by
    change (Schedule.subCoinsWords enc
      [Round.oracle (spec := otSpec (List Bool)) () (Function.Embedding.refl (Fin 2))] csub).headD
        [] = _
    simp only [Schedule.subCoinsWords, hf0, Function.Embedding.refl_apply,
      show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceDIte, List.append_nil, List.headD_cons]
  simp only [padBitsFirst, Yao.kdfDDHProbCoinsEnc, Schedule.encComposedCoins,
    Schedule.subCoinsWords, Yao.schedule, hf0, Function.Embedding.coeFn_mk,
    Function.Embedding.refl_apply, Fin.cases_zero, show ¬ ((1 : Fin 2) = 0) by decide,
    ↓reduceDIte, List.append_nil, Decoder.decode_enc, List.headD_cons, hsub]
  exact congrArg Prod.fst (Decoder.decode_enc (Decoder.pair Decoder.bits Decoder.bits)
    ((coins.2.1 0 rfl).2.1 0 rfl).1)

private theorem mem_support_realJoint_seqBatchOT_one_padBits_len
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    {I : Finset (Fin 2)} (hI : (0 : Fin 2) ∈ I)
    (q : (s : Fin 2) → (batchOTSpec 1 (List Bool)).Query () s) {v}
    (hv : v ∈ (((seqBatchOT 1 (List Bool)).compose fun _ =>
      (F.kdfMaskedOTProb H n d).compose fun _ => F.ddhOTProbProtocol n d).realJoint
        noOracleWorld I q).support) :
    let padBits := ((v.1 ⟨0, hI⟩).coins.2.1 0 rfl).1
    padBits.1.length = n + (encNat (F.order d)).length ∧
      padBits.2.length = n + (encNat (F.order d)).length := by
  rw [Protocol.realJoint_compose_eq_kernelRun, seqBatchOT, ProbComp.eval_pi_pure,
    PMF.pure_bind] at hv
  supp_cases hv
  have ha := ‹_ ∈ (Composition.kernelRun _ _ _ _).support›
  rw [seqOTSteps.eq_def, Composition.kernelRun.eq_def] at ha
  dsimp only at ha
  rw [PMF.mem_support_bind_iff] at ha
  rcases ha with ⟨r_mot, hr_mot, htail⟩
  rw [seqOTSteps.eq_def, Composition.kernelRun.eq_def, PMF.pure_map,
    PMF.mem_support_pure_iff] at htail
  dsimp only at htail
  subst htail
  rw [Protocol.realJoint_compose_eq_kernelRun] at hr_mot
  supp_cases hr_mot [PrimeOrderGroupFamily.kdfMaskedOTProb, maskedOTWith,
      Composition.kernelRun.eq_3, Composition.kernelRun.eq_2, Composition.kernelRun.eq_1,
      PMF.pure_map] with ⟨c, hc, _, ⟨_, -, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  have h0 : (c 0 : List Bool × List Bool) ∈ (F.kdfPadBitsProb n d).eval.support :=
    (ProbComp.mem_support_pi_iff _ c).mp hc 0
  supp_cases h0 [PrimeOrderGroupFamily.kdfPadBitsProb, PrimeOrderGroupFamily.sampleExpBits,
    BitString.eval_sampleList] with ⟨b₀, hb₀, b₁, hb₁, hEq⟩
  change (c 0 : List Bool × List Bool).1.length = _ ∧ (c 0 : List Bool × List Bool).2.length = _
  rw [hEq]
  exact ⟨BitString.mem_support_uniformList_iff.mp hb₀,
    BitString.mem_support_uniformList_iff.mp hb₁⟩

private theorem mem_support_realJoint_kdfDDHProbFamily_padBits_len
    (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → Yao.Input (Yao.andGateParams family) i) {r}
    (hr : r ∈ (((Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)).protocol n d).realJoint noOracleWorld {0} x).support) :
    let padBits := (((r.1 ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 0 rfl).2.1 0 rfl).1
    padBits.1.length = n + (encNat (F.order d)).length ∧
      padBits.2.length = n + (encNat (F.order d)).length := by
  dsimp only [Yao.kdfDDHProbFamily] at hr
  rw [Protocol.realJoint_compose_eq_kernelRun] at hr
  simp only [Yao.protocol, Composition.kernelRun] at hr
  supp_cases hr with ⟨_, _, _, ⟨_, ⟨v_ot, hv_ot, _, rfl, rfl⟩, rfl⟩, rfl⟩
  dsimp only [Composition.pushTupleRestrict, Function.Embedding.refl_apply]
  exact mem_support_realJoint_seqBatchOT_one_padBits_len F H n d
    (by simp [Composition.subCoalition]) _ hv_ot

private noncomputable def padBitsEnv (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (setup : ℕ → PMF F.Desc) :
    Environment (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)) setup {0} where
  choose _ _ _ :=
    pure ⟨Fin.cases (motive := fun i => Yao.Input (Yao.andGateParams family) i)
      (fun _ => false) (fun _ _ => false), []⟩
  guess n d _ r :=
    pure !(padBitsFirst (Yao.kdfDDHProbViewWords (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family) n d 0
      (r.1 ⟨0, Finset.mem_singleton_self 0⟩)).coins == [])

private theorem isPPT_padBitsEnv (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (setup : ℕ → PMF F.Desc) :
    (padBitsEnv family F H setup).IsPPT
      (Yao.kdfDDHProbEncoding (PointPermute.scheme family) F H
        (fun _ => Yao.andGateParams family)) := by
  let Gs := PointPermute.scheme family
  let c := fun _ : ℕ => Yao.andGateParams family
  let E := Yao.kdfDDHProbEncoding Gs F H c
  refine ⟨(ComputableInPolyTime.const
    ((fun i : Fin 2 => Fin.cases [false] (fun _ => [false]) i), [])).isPPTOn.congr
    fun ⟨⟨_, _⟩, _⟩ => by
      simp only [padBitsEnv, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
      fin_cases i <;> rfl, ?_⟩
  have hv : ComputableInPolyTime (fun y : GuessInput (Yao.kdfDDHProbFamily Gs F H c) {0} =>
      (E.view.rep y.secParam y.desc 0 (y.views ⟨0, Finset.mem_singleton_self 0⟩)).coins)
      (encGuessInput E) encBits :=
    encPlainViewWords_coins_polyTime
      (E.view.encCoalition_apply_polyTime (encGuessInput_views_polyTime (I := {0}) E .id')
        ⟨0, Finset.mem_singleton_self 0⟩)
  have hfirst : ComputableInPolyTime padBitsFirst encBits encBits := by
    have _ := (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)).computableInPolyTime
    have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    realize_ppt [padBitsFirst]
  exact (ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.beq (hfirst.comp hv) (.const []))).isPPTOn

private noncomputable def zeroPadGarblerSim (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) :
    SimulatorFamily (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)) {0} :=
  let Gs := PointPermute.scheme family
  let c := fun _ : ℕ => Yao.andGateParams family
  Yao.kdfDDHProbSim F H c
    (fun m I => if h : I = {0} then h.symm ▸ Yao.garblerSim Gs m (c m)
      else fun x _ => pure (Classical.choose ((Yao.protocol Gs m (c m)).realJoint
        (batchOTWorld (c m).evaluatorLen (List Bool)) I (fun i =>
          if hi : i ∈ I then x ⟨i, hi⟩
          else Fin.cases (motive := fun s => Yao.Input (c m) s)
            (fun _ => false) (fun _ _ => false) i)).support_nonempty).1)
    (fun m d J => if h : J = {0} then h.symm ▸ maskedOTSenderSimWith (pure ([], []))
      else fun x _ => pure (Classical.choose ((F.kdfMaskedOTProb H m d).realJoint
        (otWorld (F.Carrier d)) J (fun i =>
          if hi : i ∈ J then x ⟨i, hi⟩
          else Fin.cases (motive := fun s => OTIn (List Bool) s)
            ([], []) (fun _ => false) i)).support_nonempty).1)
    (fun m d J => if h : J = {0} then h.symm ▸ F.ddhOTSenderSimProb m d
      else fun x _ => pure (Classical.choose ((F.ddhOTProbProtocol m d).realJoint
        noOracleWorld J (fun i =>
          if hi : i ∈ J then x ⟨i, hi⟩
          else Fin.cases (motive := fun s => OTIn (F.Carrier d) s)
            (F.generator d, F.generator d) (fun _ => false) i)).support_nonempty).1)
    {0}

private theorem mem_support_composeSim_oracle_head {spec₁ spec₂ : MultiOracleSpec}
    {op : spec₁.Op} {rest : Schedule 2 spec₁}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin 2 → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {parties : Fin (spec₁.arity op) ↪ Fin 2}
    (P : Protocol 2 spec₁ (.oracle op parties :: rest) In Coins₁ Out)
    (S₁ : CoalitionSimulator (.oracle op parties :: rest) In Coins₁ Out {0})
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {x y v} (hv : v ∈ (ProbComp.eval (composeSim P S₁ S₂ x y)).support) :
    ∃ (q : (s : Composition.subCoalition parties {0}) → spec₁.Query op s.val)
      (a : (s : Composition.subCoalition parties {0}) → spec₁.Answer op s.val)
      (v₂ : (s : Composition.subCoalition parties {0}) →
        PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s.val),
      v₂ ∈ (ProbComp.eval (S₂ op _ q a)).support ∧
        ∀ s (hs : parties s = 0),
          (v ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 s hs =
            (v₂ ⟨s, Composition.mem_subCoalition.2
              (hs.symm ▸ Finset.mem_singleton_self 0)⟩).coins := by
  cases hsteps : P.steps with
  | oracle qf next =>
    simp only [composeSim, hsteps, Composition.expandSimSteps, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    rcases hv with ⟨_, _, _, ⟨v₂, hv₂, _, _, rfl⟩, rfl⟩
    exact ⟨_, _, v₂, hv₂, fun _ _ => rfl⟩

private theorem mem_support_composeSim_msg_oracle {spec₁ spec₂ : MultiOracleSpec}
    {sender receiver : Fin 2} {Msg : Type} {op : spec₁.Op} {rest : Schedule 2 spec₁}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin 2 → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {parties : Fin (spec₁.arity op) ↪ Fin 2}
    (P : Protocol 2 spec₁ (.message sender receiver Msg :: .oracle op parties :: rest)
      In Coins₁ Out)
    (S₁ : CoalitionSimulator (.message sender receiver Msg :: .oracle op parties :: rest)
      In Coins₁ Out {0})
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {x y v} (hv : v ∈ (ProbComp.eval (composeSim P S₁ S₂ x y)).support) :
    ∃ (q : (s : Composition.subCoalition parties {0}) → spec₁.Query op s.val)
      (a : (s : Composition.subCoalition parties {0}) → spec₁.Answer op s.val)
      (v₂ : (s : Composition.subCoalition parties {0}) →
        PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s.val),
      v₂ ∈ (ProbComp.eval (S₂ op _ q a)).support ∧
        ∀ s (hs : parties s = 0),
          (v ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 s hs =
            (v₂ ⟨s, Composition.mem_subCoalition.2
              (hs.symm ▸ Finset.mem_singleton_self 0)⟩).coins := by
  cases hsteps : P.steps with
  | message send next =>
    cases hnext : next with
    | oracle qf next' =>
      simp only [composeSim, hsteps, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
      rcases hv with ⟨_, _, sub, hsub, rfl⟩
      rw [Composition.expandSimSteps.eq_def] at hsub
      dsimp only at hsub
      simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsub
      rcases hsub with ⟨restSub, hrestSub, rfl⟩
      rw [hnext, Composition.expandSimSteps.eq_def] at hrestSub
      dsimp only at hrestSub
      simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrestSub
      rcases hrestSub with ⟨v₂, hv₂, _, _, rfl⟩
      exact ⟨_, _, v₂, hv₂, fun _ _ => rfl⟩

private theorem mem_support_composeSim_fst {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) {I : Finset (Fin m)}
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    {x y v} (hv : v ∈ (ProbComp.eval (composeSim P S₁ S₂ x y)).support) :
    ∃ v₁ ∈ (ProbComp.eval (S₁ x y)).support, ∀ i, (v i).coins.1 = (v₁ i).coins := by
  simp only [composeSim, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  rcases hv with ⟨v₁, hv₁, _, _, rfl⟩
  exact ⟨v₁, hv₁, fun _ => rfl⟩

private theorem mem_support_zeroPadGarblerSim (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (x y) {v}
    (hv : v ∈ (ProbComp.eval (zeroPadGarblerSim family F H n d x y)).support) :
    (((v ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 0 rfl).2.1 0 rfl).1 = ([], []) := by
  rcases mem_support_composeSim_msg_oracle
      (Yao.protocol (PointPermute.scheme family) n (Yao.andGateParams family)) _ _ hv with
    ⟨_, _, v1, hv1, hEq1⟩
  have hv1' : v1 ∈ (ProbComp.eval (composeSim (seqBatchOT 1 (List Bool))
      (seqBatchOTSim 1 (List Bool) {0}) _ _ _)).support := hv1
  rcases mem_support_composeSim_oracle_head (seqBatchOT 1 (List Bool)) _ _ hv1' with
    ⟨_, _, v2, hv2, hEq2⟩
  rcases mem_support_composeSim_fst (F.kdfMaskedOTProb H n d) _ _ hv2 with ⟨v3, hv3, hEq3⟩
  have hcoins : (v2 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins.1 =
      (v3 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins := hEq3 _
  have hv3' : (v3 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins =
      ([], []) := by
    have hsub : ∀ {J : Finset (Fin 2)} (hJ : J = {0}) (q a) {w},
        w ∈ (ProbComp.eval ((if h : J = {0} then h.symm ▸ maskedOTSenderSimWith (pure ([], []))
          else fun x _ => pure (Classical.choose ((F.kdfMaskedOTProb H n d).realJoint
            (otWorld (F.Carrier d)) J (fun i =>
              if hi : i ∈ J then x ⟨i, hi⟩
              else Fin.cases (motive := fun s => OTIn (List Bool) s)
                ([], []) (fun _ => false) i)).support_nonempty).1) q a)).support →
        (w ⟨0, hJ.symm ▸ Finset.mem_singleton_self 0⟩).coins = ([], []) := by
      rintro J rfl q a w hw
      simp only [↓reduceDIte, maskedOTSenderSimWith, pure_bind, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hw
      rw [hw]
      rfl
    exact hsub (Composition.subCoalition_refl {0}) _ _ hv3
  have h1 : (((v ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 0 rfl).2.1 0 rfl).1 =
      ((v1 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins.2.1 0 rfl).1 :=
    congrArg (fun c => (c.2.1 0 rfl).1) (hEq1 0 rfl)
  have h2 : ((v1 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins.2.1
      0 rfl).1 =
      (v2 ⟨0, Composition.mem_subCoalition.2 (Finset.mem_singleton_self 0)⟩).coins.1 :=
    congrArg Prod.fst (hEq2 0 rfl)
  exact h1.trans (h2.trans (hcoins.trans hv3'))

/-- Positive witness for raw pad-exponent tape retention in `Yao.kdfDDHProbFamily`:
(1) `[]` and `[false]` reduce to the identical group pad pair under `F.kdfPadsOfBits d`, yet remain
distinguished by `Yao.kdfDDHProbCoinsEnc` on party `0`'s view coins;
(2) every real-world corrupted-garbler view on `Yao.andGateParams` (`evaluatorLen = 1`) retains
both raw pad-exponent bit strings of length `n + (encNat (F.order d)).length`. -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → Yao.Input (Yao.andGateParams family) i) :
    let P := Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)
    let mkCoins (padBits : List Bool × List Bool) : P.Coins n d 0 :=
      ([], (fun s hs => by
        subst hs
        exact ((), (fun s' hs' => by
          subst hs'
          exact (padBits, (fun s'' hs'' => by
            subst hs''
            exact (⟨[], [], [], [], []⟩ : DDHOTSenderBitCoins), ())), ())), ()))
    (F.kdfPadsOfBits d ([], []) = F.kdfPadsOfBits d ([false], [])) ∧
    (Yao.kdfDDHProbCoinsEnc (PointPermute.scheme family) F H
        (fun _ => Yao.andGateParams family) n d 0 (mkCoins ([], [])) ≠
      Yao.kdfDDHProbCoinsEnc (PointPermute.scheme family) F H
        (fun _ => Yao.andGateParams family) n d 0 (mkCoins ([false], []))) ∧
    (∀ r ∈ ((P.protocol n d).realJoint noOracleWorld {0} x).support,
      let padBits := (((r.1 ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 0 rfl).2.1 0 rfl).1
      padBits.1.length = n + (encNat (F.order d)).length ∧
        padBits.2.length = n + (encNat (F.order d)).length) := by
  refine ⟨?_, ?_, fun r hr =>
    mem_support_realJoint_kdfDDHProbFamily_padBits_len family F H n d x hr⟩
  · simp only [PrimeOrderGroupFamily.kdfPadsOfBits, BitString.binaryValue]
    rfl
  · intro hEq
    have h1 := congrArg padBitsFirst hEq
    rw [padBitsFirst_kdfDDHProbCoinsEnc, padBitsFirst_kdfDDHProbCoinsEnc] at h1
    cases h1

private theorem padBitsEnv_realGame_eq (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    {n : ℕ} (hn : n ≥ 1) :
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)).realGame (fun _ _ => noOracleWorld) setup {0}
      (padBitsEnv family F H setup) n = PMF.pure true := by
  simp only [ProtocolFamily.realGame, padBitsEnv]
  refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  simp only [hd, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
  have hlen := (mem_support_realJoint_kdfDDHProbFamily_padBits_len family F H n d _ hr).1
  have hne : (((r.1 ⟨0, Finset.mem_singleton_self 0⟩).coins.2.1 0 rfl).2.1 0 rfl).1.1 ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; omega
  refine congrArg PMF.pure ?_
  change (!(padBitsFirst (Yao.kdfDDHProbCoinsEnc (PointPermute.scheme family) F H
    (fun _ => Yao.andGateParams family) n d 0
    (r.1 ⟨0, Finset.mem_singleton_self 0⟩).coins) == [])) = true
  rw [padBitsFirst_kdfDDHProbCoinsEnc, beq_eq_false_iff_ne.mpr hne, Bool.not_false]

private theorem padBitsEnv_idealGame_eq (family : List Bool → List Bool → List Bool)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    (n : ℕ) :
    (Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
      (fun _ => Yao.andGateParams family)).idealGame
      (fun _ _ => Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family))
      setup {0} (zeroPadGarblerSim family F H) (padBitsEnv family F H setup) n =
      PMF.pure false := by
  simp only [ProtocolFamily.idealGame, padBitsEnv]
  refine (PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_).trans (PMF.bind_const _ _)
  simp only [hd, ↓reduceDIte, idealJoint, Yao.functionality, Functionality.ofDeterministic,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  have hzero := mem_support_zeroPadGarblerSim family F H n d _ _ hv
  refine congrArg PMF.pure ?_
  change (!(padBitsFirst (Yao.kdfDDHProbCoinsEnc (PointPermute.scheme family) F H
    (fun _ => Yao.andGateParams family) n d 0
    (v ⟨0, Finset.mem_singleton_self 0⟩).coins) == [])) = false
  rw [padBitsFirst_kdfDDHProbCoinsEnc, hzero]
  rfl

/-- Negative witness for raw pad-exponent tape retention in `Yao.kdfDDHProbFamily`:
the uniform strict-PPT `{0}` environment `padBitsEnv` distinguishes the real plain-model protocol
from `zeroPadGarblerSim` (which drops the raw pad-exponent tape to `([], [])`) with exact advantage
`1` at every `n ≥ 1`. -/
example (family : List Bool → List Bool → List Bool) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (setup : ℕ → PMF F.Desc) :
    let Gs := PointPermute.scheme family
    let c := fun _ : ℕ => Yao.andGateParams family
    let P := Yao.kdfDDHProbFamily Gs F H c
    let E := Yao.kdfDDHProbEncoding Gs F H c
    let f := fun (_ : ℕ) (_ : F.Desc) => Yao.functionality Gs (Yao.andGateParams family)
    let Z := padBitsEnv family F H setup
    let S_bad := zeroPadGarblerSim family F H
    Z.IsPPT E ∧
      (∀ n ≥ 1, Game.advantage (P.realGame (fun _ _ => noOracleWorld) setup {0} Z n)
        (P.idealGame f setup {0} S_bad Z n) = 1) ∧
      ¬ Negligible fun n => Game.advantage (P.realGame (fun _ _ => noOracleWorld) setup {0} Z n)
        (P.idealGame f setup {0} S_bad Z n) := by
  have hadv : ∀ n ≥ 1, Game.advantage
      ((Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
        (fun _ => Yao.andGateParams family)).realGame (fun _ _ => noOracleWorld) setup {0}
        (padBitsEnv family F H setup) n)
      ((Yao.kdfDDHProbFamily (PointPermute.scheme family) F H
        (fun _ => Yao.andGateParams family)).idealGame
        (fun _ _ => Yao.functionality (PointPermute.scheme family) (Yao.andGateParams family))
        setup {0} (zeroPadGarblerSim family F H) (padBitsEnv family F H setup) n) = 1 := by
    intro n hn
    rw [padBitsEnv_realGame_eq family F H setup hn, padBitsEnv_idealGame_eq family F H setup n,
      Game.advantage]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    norm_num
  refine ⟨isPPT_padBitsEnv family F H setup, hadv, fun hneg =>
    not_negligible_const one_ne_zero (negligible_of_eventually_le hneg
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hadv n hn).ge⟩))⟩

end CslibFrontierTests.Crypto.YaoPlainAsymptotic
