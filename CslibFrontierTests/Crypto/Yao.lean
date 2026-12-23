/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition.Evaluator
import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding

/-! # Yao's protocol: checked instances and boundary tests

Concrete execution and boundary checks for Yao's garbled-circuit protocol, protocol families, and
plain-model schedule word encodings. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Yao

open Cslib Cslib.Probability Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling
  Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

open scoped ENNReal

/-! ### Yao's protocol for one AND gate -/

private def andC : Circuit Boolean.signature (1 + 1) 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

private def toyF (k : Bool) (_ : Slot andC.topology) : Bool × Bool := (k, k)

private def toyKey : Wire (1 + 1) andC.size × Bool → Bool :=
  fun p => p.2 || decide (p.1 = Wire.input 1)

private def toyPerm : Wire (1 + 1) andC.size → Bool := fun w => decide (w = Wire.input 0)

-- The evaluator decodes the garbler's message and its OT labels to `x₀ ∧ x₁`, by computation.
example : ∀ a b : Fin 1 → Bool,
    let G := garbleWith andC Boolean.interpretation toyF id toyKey toyPerm
    yaoDecode (n₀ := 1) (n₁ := 1) toyF id (.ofGarbled G a)
      (fun j => G.encoding (Fin.natAdd 1 j) (b j)) = ![a 0 && b 0] := by
  decide

/-! ### Protocol families and token-length width boundary -/

private def andGate : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

private def xorFamily (key t : List Bool) : List Bool :=
  List.zipWith xor (key ++ key) (t ++ t ++ t)

private def andParams : Yao.Params (PointPermute.scheme xorFamily) := ⟨andGate, 1, by decide⟩

private def inputs (a b : Bool) : (i : Fin 2) → Yao.Input andParams i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParams i) (fun _ => a) (fun _ _ => b) i

-- Correctness on the concrete AND gate for `Yao.protocol` and `Yao.oneSidedProtocol`.
example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) → PartyView (Yao.Input andParams) Yao.Coins (Yao.schedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.protocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 = fun _ => [a && b] := by
  rw [Yao.output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn andParams
    _ hr]
  cases a <;> cases b <;> decide

example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) →
        PartyView (Yao.Input andParams) Yao.Coins (Yao.oneSidedSchedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.oneSidedProtocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 0 = [] ∧ r.2 1 = [a && b] := by
  rw [Yao.oneSided_output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn
    andParams _ hr]
  cases a <;> cases b <;> decide

/-! ### Schedule received words and coin words on small schedules -/

private abbrev pingPong : Schedule 2 noOracleSpec :=
  [.message 0 1 (List Bool), .message 1 0 (List Bool)]

example : Schedule.receivedWords (i := 1) pingPong (encBits, encBits, ())
    (fun _ => [true], fun h => absurd h (by decide), ()) = [[true]] := by
  decide

example : Schedule.receivedWords (i := 0) pingPong (encBits, encBits, ())
    (fun h => absurd h (by decide), fun _ => [false, true], ()) = [[false, true]] := by
  decide

example : Schedule.subCoinsWords (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (fun _ _ => encBits) (i := 0) (seqBatchOTSchedule 2 Unit)
    (fun _ _ => [true], fun _ _ => [false], ()) = [[true], [false]] := by
  decide

example : Schedule.encComposedCoins (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (Coins₁ := fun _ => List Bool) (sc₁ := seqBatchOTSchedule 2 Unit) (i := 0) encBits
    (fun _ _ => encBits) ([true, true], fun _ _ => [true], fun _ _ => [false], ()) =
      encProd encBits (encList encBits) ([true, true], [[true], [false]]) := by
  decide

example :
    Schedule.receivedWords (i := 1) (pingPong ++ pingPong)
        (Schedule.MessageEncodings.append pingPong (encBits, encBits, ()) (encBits, encBits, ()))
        (Schedule.Received.append (sc₁ := pingPong) (sc₂ := pingPong)
          (fun _ => [true], fun h => absurd h (by decide), ())
          (fun _ => [false], fun h => absurd h (by decide), ())) = [[true], [false]] :=
  (Schedule.receivedWords_append _ _ _ _ _).trans (by decide)

/-! ### Certified batched-OT composition: external PPT, boundary & non-vacuity checks -/

private def constPRF (_ _ : List Bool) : List Bool := []

private def andParamsConst : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 1, by decide⟩

private def inputsConst (a b : Bool) : (i : Fin 2) → Yao.Input andParamsConst i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParamsConst i) (fun _ => a) (fun _ _ => b) i

private def andMsgLen (n : ℕ) : ℕ := n + 2

private theorem andMsgLen_polyTime : ComputableInPolyTime andMsgLen encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp
    (.pair .id' (ComputableInPolyTime.const (encOut := encUnary) 2))

private theorem andGate_hasTokenLength (p : Yao.Params (PointPermute.scheme constPRF))
    (hfn : p.fn = andGate) (n : ℕ) :
    (PointPermute.scheme constPRF).HasTokenLength n p.fn (andMsgLen n) := fun _ hg => by
  rw [hfn] at hg ⊢
  obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme constPRF).mem_support_eval_garble_iff.mp hg
  exact PointPermute.length_encInfoWord n andGate.val coins

private def trivialBatchOT (n : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec []
      ((batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Query ()) (fun _ => Unit)
      ((batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases (motive := fun i =>
      (batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Answer () i)
      () (fun _ _ _ => false) i

private def unitPartyEncoding : PartyEncoding Unit 2 fun _ _ _ => Unit where
  Rep _ := Unit
  enc _ := encUnit
  rep _ _ _ := Function.Embedding.refl Unit

private def andComposedOneSidedEnv :
    Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      andMsgLen trivialBatchOT) (fun _ => PMF.pure ()) {0} where
  choose _ _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

private def andComposedEnv :
    Environment (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      andMsgLen trivialBatchOT) (fun _ => PMF.pure ()) {0} where
  choose _ _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

-- External-module 0-hypothesis PPT witnesses for non-constant input-reading environments on
-- `Yao.composedOneSidedEncoding` and `Yao.composedEncoding`, exercising `@[expose]` transparency.
example :
    (Yao.oneSidedTransferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) andMsgLen
      trivialBatchOT {0} andComposedOneSidedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) andMsgLen encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    andMsgLen (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedOneSidedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (isPPTOn_encSupportedDesc_of_total
        (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
          (encOut := encProd (encDPi E_c.input.enc) encBits)
          (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn).congr
        fun ⟨⟨n, d⟩, _⟩ => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedOneSidedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_oneSidedTransferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst)
    andMsgLen_polyTime hZ

example :
    (Yao.transferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) andMsgLen
      trivialBatchOT {0} andComposedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) andMsgLen encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    andMsgLen (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (isPPTOn_encSupportedDesc_of_total
        (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
          (encOut := encProd (encDPi E_c.input.enc) encBits)
          (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn).congr
        fun ⟨⟨n, d⟩, _⟩ => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_transferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst)
    andMsgLen_polyTime hZ

-- Concrete word-level boundary check: distinct sender offer pairs encode to distinct words.
example :
    (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst) andMsgLen).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst) andMsgLen).rep 0 () 0
          (fun _ b _ => b)) ≠
      (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst) andMsgLen).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst) andMsgLen).rep 0 () 0
          (fun _ b _ => !b)) := by
  decide

-- Generic zero-transfer (`evaluatorLen = 0`) fixed-length batched-OT protocol, unconditionally
-- perfectly semi-honest secure for every static coalition `I : Finset (Fin 2)`.
private def zeroOT {Fn : Type} {G : Scheme Fn} (p : Yao.Params G) (hp : p.evaluatorLen = 0)
    (msgLen : ℕ → ℕ) (n : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec [] ((batchOTSpec p.evaluatorLen (BitString (msgLen n))).Query ())
      (fun _ => Unit) ((batchOTSpec p.evaluatorLen (BitString (msgLen n))).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases (motive := fun i => (batchOTSpec p.evaluatorLen (BitString (msgLen n))).Answer () i)
      () (fun _ j => Fin.elim0 (hp ▸ j)) i

private def zeroOTSim {Fn : Type} {G : Scheme Fn} (p : Yao.Params G) (hp : p.evaluatorLen = 0)
    (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) :
    SimulatorFamily (Yao.batchOTFamily (fun _ => p) msgLen (zeroOT p hp msgLen)) I :=
  fun _ _ xI _ => pure fun i => ⟨xI i, (), ()⟩

private theorem zeroOTSim_isPPT {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (hp : p.evaluatorLen = 0) (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) :
    (zeroOTSim p hp msgLen I).IsPPT (Yao.batchOTEncoding (OT := zeroOT p hp msgLen) (fun _ => p)
      msgLen encUnit unitPartyEncoding unitPartyEncoding) := by
  let E_ot := Yao.batchOTEncoding (OT := zeroOT p hp msgLen) (fun _ => p) msgLen encUnit
    unitPartyEncoding unitPartyEncoding
  refine (ComputableInPolyTime.const (encIn := encSimInput E_ot)
      (encOut := encDPi fun i : I => E_ot.view.enc i)
      (fun i : I => Fin.cases (motive := E_ot.view.Rep)
        (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTSenderView)
        (fun _ => (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTReceiverView)) i.val)).isPPTOn.congr
    fun _ => ?_
  simp only [zeroOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding, unitPartyEncoding,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
  fin_cases j
  · exact congrArg (fun l => Yao.BatchOTSenderView.mk l (encUnit ()) (encUnit ()))
      (List.eq_nil_iff_length_eq_zero.mpr (by simp [hp])).symm
  · change Yao.BatchOTReceiverView.mk [] (encUnit ()) (encUnit ()) =
      Yao.BatchOTReceiverView.mk (List.ofFn _) (encUnit ()) (encUnit ())
    exact congrArg (fun l => Yao.BatchOTReceiverView.mk l (encUnit ()) (encUnit ()))
      (List.eq_nil_iff_length_eq_zero.mpr (List.length_ofFn.trans hp)).symm

private theorem zeroOT_semiHonestSecure {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (hp : p.evaluatorLen = 0) (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) :
    (Yao.batchOTFamily (fun _ => p) msgLen (zeroOT p hp msgLen)).SemiHonestSecure
      (fun _ _ => noOracleWorld)
      (fun n _ => batchOTFunctionality p.evaluatorLen (BitString (msgLen n)))
      (fun _ => PMF.pure ()) I
      (Yao.batchOTEncoding (OT := zeroOT p hp msgLen) (fun _ => p) msgLen encUnit unitPartyEncoding
        unitPartyEncoding) := by
  refine ProtocolFamily.SemiHonestSecure.of_perfect (zeroOTSim_isPPT p hp msgLen I)
    fun n d x => ?_
  have hpi : ProbComp.eval (OracleComp.pi (zeroOT p hp msgLen n d).sampleCoins) =
      PMF.pure (fun _ => ()) := by
    simp [zeroOT, OracleComp.pi_succ, OracleComp.pi_zero]
  change ProbComp.eval (idealJoint (batchOTFunctionality p.evaluatorLen (BitString (msgLen n))) I
    (zeroOTSim p hp msgLen I n d) x) = (zeroOT p hp msgLen n d).realJoint noOracleWorld I x
  rw [Protocol.realJoint, Protocol.evalWith_eq, hpi]
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, zeroOTSim, pure_bind,
    ProbComp.eval_pure, zeroOT, Steps.evalWith_done, PMF.pure_bind, PMF.pure_map, Prod.map_apply,
    id_eq, Protocol.outputOfView, Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))
  fin_cases i
  · rfl
  · funext j
    exact Fin.elim0 (hp ▸ j)

-- Zero-hypothesis non-vacuity witness: all hypotheses of both asymptotic garbler composition
-- theorems are jointly satisfiable on a garbler-only circuit (`evaluatorLen = 0`).
private def garblerOnlyParams : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 2, by decide⟩

example :
    let ot := zeroOT garblerOnlyParams rfl andMsgLen
    (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      andMsgLen ot).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.oneSidedFunctionality (PointPermute.scheme constPRF) garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        andMsgLen encUnit unitPartyEncoding unitPartyEncoding) ∧
    (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      andMsgLen ot).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.functionality (PointPermute.scheme constPRF)
        garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        andMsgLen encUnit unitPartyEncoding unitPartyEncoding) :=
  let ot := zeroOT garblerOnlyParams rfl andMsgLen
  let htok : ∀ n, 0 < n → (PointPermute.scheme constPRF).HasTokenLength n garblerOnlyParams.fn
      (andMsgLen n) := fun n _ => andGate_hasTokenLength garblerOnlyParams rfl n
  ⟨Yao.composedOneSidedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) andMsgLen andMsgLen_polyTime htok ot
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      (zeroOT_semiHonestSecure garblerOnlyParams rfl andMsgLen {0}),
    Yao.composedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) andMsgLen andMsgLen_polyTime htok ot
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      (zeroOT_semiHonestSecure garblerOnlyParams rfl andMsgLen {0})⟩

/-! ### Batched-OT composition: empty, evaluator, full-coalition, and witness checks -/

-- Word-level framing check and encoding-layout check on `Yao.ComposedReductionState` and
-- `Yao.encComposedReductionState` (right-nested `encProd` layout).
example :
    let e := Yao.encComposedReductionState encBool
    let s₀ : Yao.ComposedReductionState Bool := ⟨false, [true], [], []⟩
    let s₁ : Yao.ComposedReductionState Bool := ⟨false, [], [true], []⟩
    let s₂ : Yao.ComposedReductionState Bool := ⟨false, [], [], [true]⟩
    let s₃ : Yao.ComposedReductionState Bool := ⟨true, [], [], [true]⟩
    e s₀ ≠ e s₁ ∧ e s₁ ≠ e s₂ ∧ e s₂ ≠ e s₃ := by
  decide

example {Desc : Type} (encDesc : Desc ↪ List Bool) (s : Yao.ComposedReductionState Desc) :
    Yao.encComposedReductionState encDesc s =
      encProd encDesc (encProd encBits (encProd encBits encBits))
        (s.desc, s.envState, s.evaluatorInput, s.output) := rfl

-- Toy zero-round fixed-length protocol storing party 1's simulated OT token in its coin field so
-- `guess` checks verify both the garbler token and the evaluator token delivered to `S_OT`.
private def echoEvalOT (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec [] ((batchOTSpec andParamsConst.evaluatorLen (BitString 1)).Query ())
      (fun _ => List Bool) ((batchOTSpec andParamsConst.evaluatorLen (BitString 1)).Answer ()) where
  sampleCoins _ := pure []
  steps := .done fun i _ =>
    Fin.cases (motive := fun i =>
      (batchOTSpec andParamsConst.evaluatorLen (BitString 1)).Answer () i)
      () (fun _ _ _ => false) i

private def echoEvalOTSim :
    SimulatorFamily (Yao.batchOTFamily (fun _ => andParamsConst) (fun _ => 1) echoEvalOT) {1} :=
  fun _ _ xI yI => pure fun i =>
    ⟨xI i, List.ofFn (yI ⟨1, Finset.mem_singleton_self 1⟩ ⟨0, Nat.one_pos⟩), ()⟩

-- Concrete `choose` and `guess` evaluation on `andParamsConst` (`evaluatorLen = 1`), checking
-- token splitting (`some`, both garbler label `[false]` and OT-forwarded evaluator token `[true]`),
-- the `none` fallback, and one-sided vs two-output party-0 output.
example :
    let Z₁ : Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF)
        (fun _ => andParamsConst) (fun _ => 1) echoEvalOT) (fun _ => ProbComp.eval (pure ()))
        {1} :=
      { choose := fun _ _ _ => pure ⟨inputsConst true true, [false]⟩
        guess := fun _ _ st r =>
          let v := r.fst ⟨1, Finset.mem_singleton_self 1⟩
          pure (st == [false] && List.ofFn v.input == [true] &&
            (v.received.fst rfl).fn == [true] && (v.received.fst rfl).labels == [[false]] &&
            v.coins.snd.fst 1 rfl == [true] && r.snd 0 == [] && r.snd 1 == [true]) }
    let B₁ := Yao.composedOneSidedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => andParamsConst)
      (fun _ => 1) echoEvalOTSim Z₁ 1
    let st : Yao.ComposedReductionState Unit := ⟨(), [false], [true], [true]⟩
    ProbComp.eval (B₁.choose ()) = PMF.pure (⟨andGate, [true, true]⟩, st) ∧
      ProbComp.eval (B₁.guess st (some ⟨[true], [false, true], [true, false]⟩)) = PMF.pure true ∧
      ProbComp.eval (B₁.guess st none) = PMF.pure false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, pure_bind, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte]
    refine congrArg PMF.pure (Prod.ext (by decide) ?_)
    change Yao.ComposedReductionState.mk () [false] (List.ofFn (inputsConst true true 1))
      ((PointPermute.scheme constPRF).ev andGate (Yao.circuitInput (inputsConst true true))) =
      ⟨(), [false], [true], [true]⟩
    exact congrArg₂ (Yao.ComposedReductionState.mk () [false]) (by decide) (by decide)
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, echoEvalOTSim, pure_bind,
      ProbComp.eval_pure, Option.getD_some]
    exact congrArg PMF.pure (by decide)
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, echoEvalOTSim, pure_bind,
      ProbComp.eval_pure, Option.getD_none]
    exact congrArg PMF.pure (by decide)

example :
    let Z₂ : Environment (Yao.composedFamily (PointPermute.scheme constPRF)
        (fun _ => andParamsConst) (fun _ => 1) echoEvalOT) (fun _ => ProbComp.eval (pure ()))
        {1} :=
      { choose := fun _ _ _ => pure ⟨inputsConst true false, [true]⟩
        guess := fun _ _ st r =>
          let v := r.fst ⟨1, Finset.mem_singleton_self 1⟩
          pure (st == [true] && List.ofFn v.input == [false] &&
            (v.received.fst rfl).labels == [[false]] && v.coins.snd.fst 1 rfl == [true] &&
            r.snd 0 == [true] && r.snd 1 == [true]) }
    let B₂ := Yao.composedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => andParamsConst)
      (fun _ => 1) echoEvalOTSim Z₂ 1
    let st : Yao.ComposedReductionState Unit := ⟨(), [true], [false], [true]⟩
    ProbComp.eval (B₂.choose ()) =
        PMF.pure (⟨andGate, [true, false]⟩, ⟨(), [true], [false], [false]⟩) ∧
      ProbComp.eval (B₂.guess st (some ⟨[true], [false, true], []⟩)) = PMF.pure true ∧
      ProbComp.eval (B₂.guess st none) = PMF.pure false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Yao.composedEvaluatorToPrvSim, pure_bind, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte]
    refine congrArg PMF.pure (Prod.ext (by decide) ?_)
    exact congrArg₂ (Yao.ComposedReductionState.mk () [true]) (by decide) (by decide)
  · simp only [Yao.composedEvaluatorToPrvSim, echoEvalOTSim, pure_bind, ProbComp.eval_pure,
      Option.getD_some]
    exact congrArg PMF.pure (by decide)
  · simp only [Yao.composedEvaluatorToPrvSim, echoEvalOTSim, pure_bind, ProbComp.eval_pure,
      Option.getD_none]
    exact congrArg PMF.pure (by decide)

-- One-round ideal-forwarding fixed-length batched-OT protocol in `batchOTWorld k (BitString L)`:
-- perfectly semi-honest secure for every static coalition `I` and any `k` (including `k ≥ 1`).
private abbrev idealForwardSchedule (k L : ℕ) : Schedule 2 (batchOTSpec k (BitString L)) :=
  [Round.oracle (spec := batchOTSpec k (BitString L)) () (Function.Embedding.refl (Fin 2))]

private def idealForwardBatchOT (k : ℕ) (msgLen : ℕ → ℕ) (n : ℕ) (_ : Unit) :
    Protocol 2 (batchOTSpec k (BitString (msgLen n))) (idealForwardSchedule k (msgLen n))
      ((batchOTSpec k (BitString (msgLen n))).Query ()) (fun _ => Unit)
      ((batchOTSpec k (BitString (msgLen n))).Answer ()) where
  sampleCoins _ := pure ()
  steps := .oracle (fun _ (x, _) => x) (.done fun i (_, r) => r i rfl)

private def idealForwardRecvEncoding (k : ℕ) (msgLen : ℕ → ℕ) :
    PartyEncoding Unit 2 fun n _ i => (idealForwardSchedule k (msgLen n)).Received i where
  Rep
    | 0 => Unit
    | 1 => List (List Bool)
  enc
    | 0 => encUnit
    | 1 => encList encBits
  rep _ _
    | 0 => ⟨fun _ => (), fun _ _ _ => Prod.ext (funext fun s => funext fun hs => by
        have hs' : s = 0 := hs
        subst hs'
        rfl) rfl⟩
    | 1 => ⟨fun r => List.ofFn fun j => List.ofFn (r.1 1 rfl j), fun _ _ h => Prod.ext
        (funext fun s => funext fun hs => by
          have hs' : s = 1 := hs
          subst hs'
          exact funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective h) j)) rfl⟩

private def idealForwardBatchOTSim {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) :
    SimulatorFamily (Yao.batchOTFamily (fun _ => p) msgLen
      (idealForwardBatchOT p.evaluatorLen msgLen)) I :=
  fun _ _ xI yI => pure fun i =>
    ⟨xI i, (), (fun s hs => by
      have hs' : s = i.val := hs
      subst hs'
      exact yI i, ())⟩

private theorem idealForwardBatchOT_semiHonestSecure {Fn : Type} {G : Scheme Fn}
    (p : Yao.Params G) (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) :
    (Yao.batchOTFamily (fun _ => p) msgLen
      (idealForwardBatchOT p.evaluatorLen msgLen)).SemiHonestSecure
      (fun n _ => batchOTWorld p.evaluatorLen (BitString (msgLen n)))
      (fun n _ => batchOTFunctionality p.evaluatorLen (BitString (msgLen n)))
      (fun _ => PMF.pure ()) I
      (Yao.batchOTEncoding (OT := idealForwardBatchOT p.evaluatorLen msgLen) (fun _ => p) msgLen
        encUnit unitPartyEncoding (idealForwardRecvEncoding p.evaluatorLen msgLen)) := by
  let ot := idealForwardBatchOT p.evaluatorLen msgLen
  let E_ot := Yao.batchOTEncoding (OT := ot) (fun _ => p) msgLen encUnit unitPartyEncoding
    (idealForwardRecvEncoding p.evaluatorLen msgLen)
  refine ProtocolFamily.SemiHonestSecure.of_perfect (S := idealForwardBatchOTSim p msgLen I) ?_
    fun n d x => ?_
  · have hpi : ComputableInPolyTime (fun (y : SimInput (Yao.batchOTFamily (fun _ => p) msgLen ot) I)
        (i : I) =>
          match i with
          | ⟨0, hj⟩ => (⟨E_ot.input.rep y.secParam y.desc 0 (y.inputs ⟨0, hj⟩), encUnit (),
              encUnit ()⟩ : Yao.BatchOTSenderView)
          | ⟨1, hj⟩ => (⟨E_ot.input.rep y.secParam y.desc 1 (y.inputs ⟨1, hj⟩), encUnit (),
              encList encBits (E_ot.output.rep y.secParam y.desc 1 (y.outputs ⟨1, hj⟩))⟩ :
              Yao.BatchOTReceiverView))
        (encSimInput E_ot) (encDPi fun i : I => E_ot.view.enc i.val) := by
      refine ComputableInPolyTime.dpi fun ⟨j, hj⟩ => ?_
      have hin := E_ot.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E_ot .id')
        ⟨j, hj⟩
      have hout := E_ot.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E_ot .id')
        ⟨j, hj⟩
      fin_cases j
      · exact Yao.encBatchOTSenderView_mk_polyTime hin (.const (encUnit ())) (.const (encUnit ()))
      · exact Yao.encBatchOTReceiverView_mk_polyTime hin (.const (encUnit ()))
          (hout.of_enc_eq fun _ => rfl)
    refine hpi.isPPTOn.congr fun ⟨n, d, xI, yI⟩ => ?_
    simp only [idealForwardBatchOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding,
      unitPartyEncoding, idealForwardRecvEncoding, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map]
    refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
    fin_cases j <;> rfl
  · have hpi : ProbComp.eval (OracleComp.pi (ot n d).sampleCoins) = PMF.pure (fun _ => ()) := by
      simp [ot, idealForwardBatchOT, OracleComp.pi_succ, OracleComp.pi_zero]
    have hsteps : (idealForwardBatchOT p.evaluatorLen msgLen n d).steps.evalWith
        (batchOTWorld p.evaluatorLen (BitString (msgLen n))) (fun i => (x i, ())) =
        PMF.pure fun i => (fun s (_ : (Function.Embedding.refl (Fin 2)) s = i) =>
          batchOTAnswer x s, ()) := by
      refine (Steps.evalWith_oracle _ _ _ _).trans ?_
      simp only [batchOTWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_done, PMF.pure_map]
      rfl
    change ProbComp.eval (idealJoint (batchOTFunctionality p.evaluatorLen (BitString (msgLen n))) I
      (idealForwardBatchOTSim p msgLen I n d) x) =
      (idealForwardBatchOT p.evaluatorLen msgLen n d).realJoint
        (batchOTWorld p.evaluatorLen (BitString (msgLen n))) I x
    rw [Protocol.realJoint, Protocol.evalWith_eq]
    rw [show ProbComp.eval
        (OracleComp.pi (idealForwardBatchOT p.evaluatorLen msgLen n d).sampleCoins) =
      PMF.pure (fun _ => ()) from hpi, PMF.pure_bind, hsteps, PMF.pure_map, PMF.pure_map]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic,
      idealForwardBatchOTSim, pure_bind, ProbComp.eval_pure, Prod.map_apply, id_eq,
      Protocol.outputOfView, idealForwardBatchOT, Steps.outputAt]
    refine congrArg PMF.pure (Prod.ext (funext fun ⟨j, hj⟩ => ?_) rfl)
    refine PartyView.ext rfl rfl (Prod.ext (funext fun s => funext fun hs => ?_) rfl)
    have hs' : s = j := hs
    subst hs'
    rfl

private def unitSamp : ℕ → ProbComp Unit := fun _ => pure ()

private theorem unitSamp_isPPT : IsPPTOn encUnary encUnit unitSamp :=
  (ComputableInPolyTime.const ()).isPPTOn

-- Zero-hypothesis non-degenerate (`evaluatorLen = 1`, growing `msgLen n = n + 2`) witness for
-- `∅` and `Finset.univ` in `batchOTWorld 1 (BitString (n + 2))` on `andParamsConst`.
example :
    let G := PointPermute.scheme constPRF
    let ot := idealForwardBatchOT andParamsConst.evaluatorLen andMsgLen
    let rEnc := idealForwardRecvEncoding andParamsConst.evaluatorLen andMsgLen
    let W : WorldFamily (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen ot) :=
      fun n _ => batchOTWorld andParamsConst.evaluatorLen (BitString (andMsgLen n))
    let E₁ := Yao.composedOneSidedEncoding G (fun _ => andParamsConst) andMsgLen (OT := ot) encUnit
      unitPartyEncoding rEnc
    let E₂ := Yao.composedEncoding G (fun _ => andParamsConst) andMsgLen (OT := ot) encUnit
      unitPartyEncoding rEnc
    (Yao.composedOneSidedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.oneSidedFunctionality G andParamsConst) (fun _ => PMF.pure ()) ∅ E₁ ∧
      (Yao.composedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.functionality G andParamsConst) (fun _ => PMF.pure ()) ∅ E₂ ∧
      (Yao.composedOneSidedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.oneSidedFunctionality G andParamsConst) (fun _ => PMF.pure ())
        Finset.univ E₁ ∧
      (Yao.composedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.functionality G andParamsConst) (fun _ => PMF.pure ()) Finset.univ E₂ := by
  have heff : (PointPermute.scheme constPRF).IsEfficient encValidCircuit :=
    PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])
  have hcor := (PointPermute.scheme_isValid constPRF).correct
  have htok : ∀ n, 0 < n → (PointPermute.scheme constPRF).HasTokenLength n andParamsConst.fn
      (andMsgLen n) := fun n _ => andGate_hasTokenLength andParamsConst rfl n
  exact ⟨Yao.composedOneSidedFamily_semiHonestSecure_empty rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (idealForwardBatchOT_semiHonestSecure andParamsConst andMsgLen ∅),
    Yao.composedFamily_semiHonestSecure_empty rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (idealForwardBatchOT_semiHonestSecure andParamsConst andMsgLen ∅),
    Yao.composedOneSidedFamily_semiHonestSecure_univ rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (idealForwardBatchOT_semiHonestSecure andParamsConst andMsgLen Finset.univ),
    Yao.composedFamily_semiHonestSecure_univ rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (idealForwardBatchOT_semiHonestSecure andParamsConst andMsgLen Finset.univ)⟩

-- Unconditionally `PrvSimSecureUniversal`, projective, correct, efficient constant-output scheme
-- (`inLen = 1`, `ev = [true]`) witnessing joint satisfiability of the evaluator and all-coalition
-- composition steps at non-degenerate `evaluatorLen = 1` in `batchOTWorld 1 (List Bool)`.
private def constScheme : Scheme Unit where
  inLen _ := 1
  outLen _ := 1
  size _ := 0
  ev _ _ := [true]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode := projectiveEncode
  evalGarbled _ _ := []
  decode _ _ := some [true]

private def constEvalParams : Yao.Params constScheme := ⟨(), 0, Nat.zero_le 1⟩

private def constPrvSim : ℕ → PrvSimulator Unit := fun _ _ _ => pure ⟨[], [], []⟩

private theorem constPrvSim_isPPT :
    IsPPTOn (encProd encUnary (encProd encBits encUnit)) encPrvView
      (fun (k, y, φ) => constPrvSim k y φ) :=
  (ComputableInPolyTime.const (⟨[], [], []⟩ : PrvView)).isPPTOn.congr fun (_, _, _) => rfl

private theorem constScheme_isEfficient : constScheme.IsEfficient encUnit :=
  ⟨.const 1, .const 1, (ComputableInPolyTime.const 0).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)).of_enc_eq fun (_, _, _) => rfl,
    projectiveEncode_polyTime, (ComputableInPolyTime.const []).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const (some [true])).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const [true]).of_enc_eq fun (_, _) => rfl⟩

private theorem constScheme_prvSimSecureUniversal :
    constScheme.PrvSimSecureUniversal (SideInfo.circ constScheme) encUnit encUnit := by
  refine ⟨constPrvSim, constPrvSim_isPPT, fun _ _ B _ => ?_⟩
  have hzero : ∀ k, Experiment.advantage (prvSimExperiment constScheme (SideInfo.circ constScheme) k
      (constPrvSim k) (B k) false) (prvSimExperiment constScheme (SideInfo.circ constScheme) k
      (constPrvSim k) (B k) true) = 0 := fun k => by
    have heq : ProbComp.eval (prvSimExperiment constScheme (SideInfo.circ constScheme) k
        (constPrvSim k) (B k) false) =
        ProbComp.eval (prvSimExperiment constScheme (SideInfo.circ constScheme) k
          (constPrvSim k) (B k) true) := by
      simp only [prvSimExperiment, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨q, st⟩ => ?_)
      by_cases hlen : q.input.length = constScheme.inLen q.fn
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        simp only [hlen, ↓reduceIte, Bool.false_eq_true]
        simp only [constPrvSim, Scheme.prvView, Scheme.garble, constScheme, ha, bind_assoc,
          pure_bind, ProbComp.eval_bind, PMF.bind_const]
        cases a <;> rfl
      · simp only [hlen, ↓reduceIte]
    simp only [Experiment.advantage, heq, Game.advantage_self]
  simp only [hzero]
  intro _
  simp

private theorem constScheme_hasTokenLength (n : ℕ) : constScheme.HasTokenLength n () 0 :=
  fun _ hg => by
    obtain ⟨_, -, rfl⟩ := constScheme.mem_support_eval_garble_iff.mp hg
    rfl

private def constEvalInputs : (i : Fin 2) → Yao.Input constEvalParams i :=
  fun i => Fin.cases (motive := Yao.Input constEvalParams) (fun j => Fin.elim0 j) (fun _ _ => true)
    i

private def constOneSidedEvalEnv :
    Environment (Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams) (fun _ => 0)
      (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)))
      (fun m => ProbComp.eval (unitSamp m)) {1} where
  choose _ _ _ := pure ⟨constEvalInputs, []⟩
  guess _ _ _ r := pure (r.snd 0 == [true])

private def constEvalEnv :
    Environment (Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0)
      (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)))
      (fun m => ProbComp.eval (unitSamp m)) {1} where
  choose _ _ _ := pure ⟨constEvalInputs, []⟩
  guess _ _ _ r := pure (r.snd 0 == [true])

private theorem mkConstEvalEnv_isPPT {P : ProtocolFamily 2} {setup : ℕ → PMF P.Desc}
    (Z : Environment P setup {1})
    (E : P.Encoding) (w : (i : Fin 2) → E.input.Rep i)
    (hchoose : ∀ n d hd, (Z.choose n d hd).map (fun ch => (fun i => E.input.rep n d i (ch.inputs i),
      ch.state)) = pure (w, []))
    (out0 : E.output.Rep 0 → List Bool)
    (hout0 : ComputableInPolyTime out0 (E.output.enc 0) encBits)
    (hguess : ∀ x : GuessInput P {1}, Z.guess x.secParam x.desc x.state (fun i => x.views i,
      x.outputs) = pure (out0 (E.output.rep x.secParam x.desc 0 (x.outputs 0)) == [true])) :
    Z.IsPPT E :=
  ⟨(isPPTOn_encSupportedDesc_of_total (ComputableInPolyTime.const (encIn := encProd encUnary E.desc)
      (encOut := encProd (encDPi E.input.enc) encBits) (w, [])).isPPTOn).congr fun ⟨⟨n, d⟩, hd⟩ =>
        (congrArg ProbComp.eval (hchoose n d hd)).symm,
    ((hout0.comp (E.output.encAll_apply_polyTime
      (encGuessInput_outputs_polyTime (I := {1}) E .id') 0)).beq (.const [true])).isPPTOn.congr
      fun x => (congrArg ProbComp.eval (hguess x)).symm⟩

private theorem constOneSidedEvalEnv_isPPT :
    constOneSidedEvalEnv.IsPPT (Yao.composedOneSidedEncoding constScheme (fun _ => constEvalParams)
      (fun _ => 0) (OT := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)) encUnit
      unitPartyEncoding (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0))) :=
  mkConstEvalEnv_isPPT _ _ (fun i => (Yao.inputEncoding constScheme).rep 0 constEvalParams i
    (constEvalInputs i)) (fun _ _ _ => rfl) id .id' fun _ => rfl

private theorem constEvalEnv_isPPT :
    constEvalEnv.IsPPT (Yao.composedEncoding constScheme (fun _ => constEvalParams) (fun _ => 0)
      (OT := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)) encUnit
      unitPartyEncoding (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0))) :=
  mkConstEvalEnv_isPPT _ _ (fun i => (Yao.inputEncoding constScheme).rep 0 constEvalParams i
    (constEvalInputs i)) (fun _ _ _ => rfl) id .id' fun _ => rfl

-- Concrete one-sided vs. two-output game-value separation at `n = 1` (`evaluatorLen = 1`) via exact
-- two-world `eval_prvSimExperiment_*` equalities (party 0 receives `[]` one-sided, giving `false`,
-- and `[true]` two-output, giving `true`).
example :
    let ot := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)
    let sOT := idealForwardBatchOTSim constEvalParams (fun _ => 0) {1}
    let samp : ℕ → ProbComp Unit := fun _ => pure ()
    (Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot).idealGame
        (fun _ _ => Yao.oneSidedFunctionality constScheme constEvalParams)
        (fun m => ProbComp.eval (samp m)) {1}
        (Yao.composedOneSidedEvaluatorSim (fun _ => constEvalParams) (fun _ => 0)
          (SideInfo.circ constScheme) constPrvSim sOT) constOneSidedEvalEnv 1 = PMF.pure false ∧
      (Yao.batchOTFamily (fun _ => constEvalParams) (fun _ => 0) ot).idealGame
        (fun _ _ => batchOTFunctionality constEvalParams.evaluatorLen (BitString 0))
        (fun m => ProbComp.eval (samp m)) {1} sOT
        (Yao.oneSidedTransferEnv constScheme (fun _ => constEvalParams) (fun _ => 0) ot {1}
          constOneSidedEvalEnv) 1 = PMF.pure false ∧
      (Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot).idealGame
        (fun _ _ => Yao.functionality constScheme constEvalParams)
        (fun m => ProbComp.eval (samp m)) {1}
        (Yao.composedEvaluatorSim (fun _ => constEvalParams) (fun _ => 0)
          (SideInfo.circ constScheme) constPrvSim sOT) constEvalEnv 1 = PMF.pure true ∧
      (Yao.batchOTFamily (fun _ => constEvalParams) (fun _ => 0) ot).idealGame
        (fun _ _ => batchOTFunctionality constEvalParams.evaluatorLen (BitString 0))
        (fun m => ProbComp.eval (samp m)) {1} sOT
        (Yao.transferEnv constScheme (fun _ => constEvalParams) (fun _ => 0) ot {1}
          constEvalEnv) 1 = PMF.pure true := by
  have h1 := Yao.eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim (G := constScheme) rfl
    (fun _ _ _ _ _ _ _ => rfl) Nat.one_pos (fun _ => pure ()) (fun _ => constEvalParams)
    (fun _ => 0) (constScheme_hasTokenLength 1) (SideInfo.circ constScheme) constPrvSim
    (idealForwardBatchOTSim constEvalParams (fun _ => 0) {1}) constOneSidedEvalEnv
  have h2 := Yao.eval_prvSimExperiment_composedEvaluatorToPrvSim (G := constScheme) rfl
    (fun _ _ _ _ _ _ _ => rfl) Nat.one_pos (fun _ => pure ()) (fun _ => constEvalParams)
    (fun _ => 0) (constScheme_hasTokenLength 1) (SideInfo.circ constScheme) constPrvSim
    (idealForwardBatchOTSim constEvalParams (fun _ => 0) {1}) constEvalEnv
  have h1f := h1 false
  have h1t := h1 true
  have h2f := h2 false
  have h2t := h2 true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1f h1t h2f h2t
  refine ⟨h1f.symm.trans ?_, h1t.symm.trans ?_, h2f.symm.trans ?_, h2t.symm.trans ?_⟩
  · simp only [prvSimExperiment, Yao.composedOneSidedEvaluatorToPrvSim, constOneSidedEvalEnv,
      constPrvSim, idealForwardBatchOTSim, ↓reduceIte, Bool.false_eq_true, pure_bind,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte, constScheme,
      Yao.oneSidedOutputs]
    rfl
  · simp only [prvSimExperiment, Yao.composedOneSidedEvaluatorToPrvSim, constOneSidedEvalEnv,
      Scheme.prvView, Scheme.garble, idealForwardBatchOTSim, ↓reduceIte, pure_bind,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte, constScheme,
      Yao.oneSidedOutputs]
    rfl
  · simp only [prvSimExperiment, Yao.composedEvaluatorToPrvSim, constEvalEnv, constPrvSim,
      idealForwardBatchOTSim, ↓reduceIte, Bool.false_eq_true, pure_bind, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte, constScheme]
    rfl
  · simp only [prvSimExperiment, Yao.composedEvaluatorToPrvSim, constEvalEnv, Scheme.prvView,
      Scheme.garble, idealForwardBatchOTSim, ↓reduceIte, pure_bind, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, ↓reduceDIte, constScheme]
    rfl

-- Zero-hypothesis non-degenerate (`evaluatorLen = 1`) witnesses for both universal and both
-- `exists_sim` composition steps on `constScheme` in `batchOTWorld 1 (BitString 0)`.
example (I : Finset (Fin 2)) :
    let ot := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)
    let rEnc := idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0)
    let W : WorldFamily (Yao.batchOTFamily (fun _ => constEvalParams) (fun _ => 0) ot) :=
      fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)
    let E₁ := Yao.composedOneSidedEncoding constScheme (fun _ => constEvalParams) (fun _ => 0)
      (OT := ot) encUnit unitPartyEncoding rEnc
    let E₂ := Yao.composedEncoding constScheme (fun _ => constEvalParams) (fun _ => 0)
      (OT := ot) encUnit unitPartyEncoding rEnc
    let P₁ := Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot
    let P₂ := Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot
    let setup : ℕ → PMF Unit := fun _ => ProbComp.eval (pure ())
    P₁.SemiHonestSecure W (fun _ _ => Yao.oneSidedFunctionality constScheme constEvalParams) setup I
        E₁ ∧
      P₂.SemiHonestSecure W (fun _ _ => Yao.functionality constScheme constEvalParams) setup I
        E₂ := by
  have hcor : constScheme.Correct := fun _ _ _ _ _ _ _ => rfl
  have hOTI := idealForwardBatchOT_semiHonestSecure constEvalParams (fun _ => 0) I
  exact ⟨constScheme_prvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure
      constScheme_isEfficient rfl hcor .id' (fun _ => constEvalParams) (.const constEvalParams)
      (fun _ => 0) (.const 0) (fun n _ => constScheme_hasTokenLength n)
      (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0))
      (fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)) (fun _ => pure ())
      encUnit unitSamp_isPPT unitPartyEncoding
      (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0)) I hOTI,
    constScheme_prvSimSecureUniversal.composedFamily_semiHonestSecure
      constScheme_isEfficient rfl hcor .id' (fun _ => constEvalParams) (.const constEvalParams)
      (fun _ => 0) (.const 0) (fun n _ => constScheme_hasTokenLength n)
      (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0))
      (fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)) (fun _ => pure ())
      encUnit unitSamp_isPPT unitPartyEncoding
      (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0)) I hOTI⟩

example :
    let ot := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)
    let W : WorldFamily (Yao.batchOTFamily (fun _ => constEvalParams) (fun _ => 0) ot) :=
      fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)
    let rEnc := idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0)
    ∃ S : SimulatorFamily
        (Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot) {1},
      S.IsPPT (Yao.composedOneSidedEncoding constScheme (fun _ => constEvalParams) (fun _ => 0)
        (OT := ot) encUnit unitPartyEncoding rEnc) ∧
      Negligible fun n => Game.advantage
        ((Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams)
          (fun _ => 0) ot).realGame W (fun m => ProbComp.eval (unitSamp m)) {1}
          constOneSidedEvalEnv n)
        ((Yao.composedOneSidedFamily constScheme (fun _ => constEvalParams)
          (fun _ => 0) ot).idealGame
          (fun _ _ => Yao.oneSidedFunctionality constScheme constEvalParams)
          (fun m => ProbComp.eval (unitSamp m)) {1} S constOneSidedEvalEnv n) := by
  have h := Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator
    constScheme_prvSimSecureUniversal.prvSimSecure constScheme_isEfficient rfl
    (fun _ _ _ _ _ _ _ => rfl) .id' (fun _ => constEvalParams) (.const constEvalParams)
    (fun _ => 0) (.const 0) (fun n _ => constScheme_hasTokenLength n)
    (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0))
    (fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)) unitSamp encUnit
    unitSamp_isPPT unitPartyEncoding
    (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0))
    (idealForwardBatchOT_semiHonestSecure constEvalParams (fun _ => 0) {1}) constOneSidedEvalEnv
    constOneSidedEvalEnv_isPPT
  obtain ⟨S, hS, hneg⟩ := h
  refine ⟨S, ?_, ?_⟩
  · with_reducible exact hS
  · with_reducible exact hneg

example :
    let ot := idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0)
    let W : WorldFamily (Yao.batchOTFamily (fun _ => constEvalParams) (fun _ => 0) ot) :=
      fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)
    let rEnc := idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0)
    ∃ S : SimulatorFamily
        (Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot) {1},
      S.IsPPT (Yao.composedEncoding constScheme (fun _ => constEvalParams) (fun _ => 0) (OT := ot)
        encUnit unitPartyEncoding rEnc) ∧
      Negligible fun n => Game.advantage
        ((Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot).realGame W
          (fun m => ProbComp.eval (unitSamp m)) {1} constEvalEnv n)
        ((Yao.composedFamily constScheme (fun _ => constEvalParams) (fun _ => 0) ot).idealGame
          (fun _ _ => Yao.functionality constScheme constEvalParams)
          (fun m => ProbComp.eval (unitSamp m)) {1} S constEvalEnv n) := by
  have h := Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator
    constScheme_prvSimSecureUniversal.prvSimSecure constScheme_isEfficient rfl
    (fun _ _ _ _ _ _ _ => rfl) .id' (fun _ => constEvalParams) (.const constEvalParams)
    (fun _ => 0) (.const 0) (fun n _ => constScheme_hasTokenLength n)
    (idealForwardBatchOT constEvalParams.evaluatorLen (fun _ => 0))
    (fun _ _ => batchOTWorld constEvalParams.evaluatorLen (BitString 0)) unitSamp encUnit
    unitSamp_isPPT unitPartyEncoding
    (idealForwardRecvEncoding constEvalParams.evaluatorLen (fun _ => 0))
    (idealForwardBatchOT_semiHonestSecure constEvalParams (fun _ => 0) {1}) constEvalEnv
    constEvalEnv_isPPT
  obtain ⟨S, hS, hneg⟩ := h
  refine ⟨S, ?_, ?_⟩
  · with_reducible exact hS
  · with_reducible exact hneg

-- External-module uniform strict-PPT certificates for `evaluatorDistinguisherToPrvSim`,
-- `oneSidedTransferDistinguisher`, `transferDistinguisher`, `yaoEvaluatorDistinguisher`, and
-- `yaoBothEvaluatorDistinguisher` on `PointPermute.scheme constPRF`.
example
    (S₂ : (n : ℕ) → (d : Unit) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator [] ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer ()) J)
    (setupYao : ℕ → PMF (Yao.Params (PointPermute.scheme constPRF)))
    (setupUnit : ℕ → PMF Unit)
    (Zboth : Environment (Yao.family (PointPermute.scheme constPRF)) setupYao {1})
    (hZboth : Zboth.IsPPT (Yao.encoding (PointPermute.scheme constPRF) encValidCircuit))
    (Zone : Environment (Yao.oneSidedFamily (PointPermute.scheme constPRF)) setupYao {1})
    (hZone : Zone.IsPPT (Yao.oneSidedEncoding (PointPermute.scheme constPRF) encValidCircuit))
    (ZcompOne : Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) andMsgLen trivialBatchOT) setupUnit {0})
    (hZcompOne : ZcompOne.IsPPT (Yao.composedOneSidedEncoding (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) andMsgLen (OT := trivialBatchOT) encUnit unitPartyEncoding
      unitPartyEncoding))
    (Zcomp : Environment (Yao.composedFamily (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) andMsgLen trivialBatchOT) setupUnit {0})
    (hZcomp : Zcomp.IsPPT (Yao.composedEncoding (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) andMsgLen (OT := trivialBatchOT) encUnit unitPartyEncoding
      unitPartyEncoding)) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
        encBool encUnit (fun n => Yao.evaluatorDistinguisherToPrvSim andParamsConst
          (inputsConst true false) (Zboth.guess n andParamsConst [true])) ∧
      IsPPTOn (Yao.encPointPermuteYaoViewInput constPRF) encBool
        (fun x => yaoEvaluatorDistinguisher (Yao.pointPermuteSplitCircuit (x.params constPRF))
          x.evaluatorInput x.output
          (Yao.pointPermuteOneSidedTypedDistinguisher x.secParam (x.params constPRF) x.envState
            Zone) x.view) ∧
      IsPPTOn (Yao.encPointPermuteYaoViewInput constPRF) encBool
        (fun x => yaoBothEvaluatorDistinguisher (Yao.pointPermuteSplitCircuit (x.params constPRF))
          x.evaluatorInput x.output
          (Yao.pointPermuteBothTypedDistinguisher x.secParam (x.params constPRF) x.envState Zboth)
          x.view) ∧
      IsPPTOn (Yao.encTransferDistInput (spec₂ := fun _ _ => noOracleSpec) (sc₂ := fun _ _ => [])
          (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding unitPartyEncoding {0})
        encBool
        (fun x => Yao.oneSidedTransferDistinguisher x.secParam andParamsConst
          (S₂ x.secParam x.desc) {0} x.inputs x.coins (ZcompOne.guess x.secParam x.desc x.envState)
          (Yao.liftOTOutcome andParamsConst.evaluatorLen (andMsgLen x.secParam)
            (Yao.transferQueries x.secParam andParamsConst x.inputs x.coins)
            (x.otViews, x.otOutputs))) ∧
      IsPPTOn (Yao.encTransferDistInput (spec₂ := fun _ _ => noOracleSpec) (sc₂ := fun _ _ => [])
          (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding unitPartyEncoding {0})
        encBool
        (fun x => Yao.transferDistinguisher x.secParam andParamsConst (S₂ x.secParam x.desc) {0}
          x.inputs x.coins (Zcomp.guess x.secParam x.desc x.envState)
          (Yao.liftOTOutcome andParamsConst.evaluatorLen (andMsgLen x.secParam)
            (Yao.transferQueries x.secParam andParamsConst x.inputs x.coins)
            (x.otViews, x.otOutputs))) := by
  have hpeff :=
    PointPermute.scheme_isEfficient (family := constPRF) (ComputableInPolyTime.const [])
  exact ⟨Yao.isPPT_evaluatorDistinguisherToPrvSim hpeff.inLen hpeff.ev (.const andParamsConst)
      (.const (List.ofFn (inputsConst true false 0)))
      (.const (List.ofFn (inputsConst true false 1)))
      (.const [true]) hZboth,
    Yao.isPPTOn_yaoEvaluatorDistinguisher hZone,
    Yao.isPPTOn_yaoBothEvaluatorDistinguisher hZboth,
    Yao.isPPTOn_oneSidedTransferDistinguisher trivialBatchOT S₂ hpeff (.const andParamsConst)
      andMsgLen_polyTime hZcompOne,
    Yao.isPPTOn_transferDistinguisher trivialBatchOT S₂ hpeff (.const andParamsConst)
      andMsgLen_polyTime hZcomp⟩

/-! ### Plain-model fixed-length OT witness and unbounded-length / evaluator boundary witnesses -/

-- One-round plain-model (`noOracleWorld`) fixed-length batched-OT protocol where party 0 sends
-- both `BitString (msgLen n)` offers per slot in the clear: perfectly semi-honest secure for
-- `∅`, `{0}`, and `Finset.univ` (every `I` with `1 ∈ I → 0 ∈ I`), and insecure at `{1}`.
private abbrev clearOffersSchedule (k L : ℕ) : Schedule 2 noOracleSpec :=
  [Round.message (spec := noOracleSpec) 0 1 (Fin k → Bool → BitString L)]

private def clearOffersFixedOT (k : ℕ) (msgLen : ℕ → ℕ) (n : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec (clearOffersSchedule k (msgLen n))
      ((batchOTSpec k (BitString (msgLen n))).Query ()) (fun _ => Unit)
      ((batchOTSpec k (BitString (msgLen n))).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (offers, _) => offers)
    (.done fun i ((x, _), recv) =>
      Fin.cases (motive := fun i =>
        (batchOTSpec k (BitString (msgLen n))).Query () i →
        (Round.message (spec := noOracleSpec) 0 1
          (Fin k → Bool → BitString (msgLen n))).Received i →
        (batchOTSpec k (BitString (msgLen n))).Answer () i)
        (fun _ _ => ())
        (fun m choice r j => r (congrArg Fin.succ (Fin.eq_zero m)) j (choice j)) i x recv)

private def clearOffersRecvEncoding (k : ℕ) (msgLen : ℕ → ℕ) :
    PartyEncoding Unit 2 fun n _ i => (clearOffersSchedule k (msgLen n)).Received i where
  Rep
    | 0 => Unit
    | 1 => List (List Bool × List Bool)
  enc
    | 0 => encUnit
    | 1 => encList (encProd encBits encBits)
  rep _ _
    | 0 => ⟨fun _ => (), fun _ _ _ => Prod.ext
        (funext fun h => ((by decide : (0 : Fin 2) ≠ 1) h).elim) rfl⟩
    | 1 => ⟨fun r => List.ofFn fun j => (List.ofFn (r.1 rfl j false), List.ofFn (r.1 rfl j true)),
        fun _ _ h => Prod.ext (funext fun _ => by
          funext j b
          have hj := congrFun (List.ofFn_injective h) j
          cases b
          · exact List.ofFn_injective (congrArg Prod.fst hj)
          · exact List.ofFn_injective (congrArg Prod.snd hj)) rfl⟩

private def clearOffersFixedOTSim {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (msgLen : ℕ → ℕ) (I : Finset (Fin 2)) (h01 : (1 : Fin 2) ∈ I → (0 : Fin 2) ∈ I) :
    SimulatorFamily (Yao.batchOTFamily (fun _ => p) msgLen
      (clearOffersFixedOT p.evaluatorLen msgLen)) I :=
  fun _ _ xI _ => pure fun i =>
    ⟨xI i, (), (fun hi => xI ⟨0, h01 (hi ▸ i.property)⟩, ())⟩

private theorem clearOffersFixedOT_semiHonestSecure {Fn : Type} {G : Scheme Fn}
    (p : Yao.Params G) (msgLen : ℕ → ℕ) (I : Finset (Fin 2))
    (h01 : (1 : Fin 2) ∈ I → (0 : Fin 2) ∈ I) :
    (Yao.batchOTFamily (fun _ => p) msgLen
      (clearOffersFixedOT p.evaluatorLen msgLen)).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => batchOTFunctionality p.evaluatorLen (BitString (msgLen n)))
      (fun _ => PMF.pure ()) I
      (Yao.batchOTEncoding (OT := clearOffersFixedOT p.evaluatorLen msgLen) (fun _ => p) msgLen
        encUnit unitPartyEncoding (clearOffersRecvEncoding p.evaluatorLen msgLen)) := by
  let ot := clearOffersFixedOT p.evaluatorLen msgLen
  let E_ot := Yao.batchOTEncoding (OT := ot) (fun _ => p) msgLen encUnit unitPartyEncoding
    (clearOffersRecvEncoding p.evaluatorLen msgLen)
  refine ProtocolFamily.SemiHonestSecure.of_perfect (S := clearOffersFixedOTSim p msgLen I h01)
    ?_ fun n d x => ?_
  · have hpi : ComputableInPolyTime (fun (y : SimInput (Yao.batchOTFamily (fun _ => p) msgLen ot) I)
        (i : I) =>
          match i with
          | ⟨0, hj⟩ => (⟨E_ot.input.rep y.secParam y.desc 0 (y.inputs ⟨0, hj⟩), encUnit (),
              encUnit ()⟩ : Yao.BatchOTSenderView)
          | ⟨1, hj⟩ => (⟨E_ot.input.rep y.secParam y.desc 1 (y.inputs ⟨1, hj⟩), encUnit (),
              encList (encProd encBits encBits)
                (E_ot.input.rep y.secParam y.desc 0 (y.inputs ⟨0, h01 hj⟩))⟩ :
              Yao.BatchOTReceiverView))
        (encSimInput E_ot) (encDPi fun i : I => E_ot.view.enc i.val) := by
      refine ComputableInPolyTime.dpi fun ⟨j, hj⟩ => ?_
      have hin := E_ot.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E_ot .id')
        ⟨j, hj⟩
      fin_cases j
      · exact Yao.encBatchOTSenderView_mk_polyTime hin (.const (encUnit ())) (.const (encUnit ()))
      · have hin0 := E_ot.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E_ot .id')
          ⟨0, h01 hj⟩
        exact Yao.encBatchOTReceiverView_mk_polyTime hin (.const (encUnit ()))
          (hin0.of_enc_eq fun _ => rfl)
    refine hpi.isPPTOn.congr fun ⟨n, d, xI, yI⟩ => ?_
    simp only [clearOffersFixedOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding,
      unitPartyEncoding, clearOffersRecvEncoding, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map]
    refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
    fin_cases j <;> rfl
  · have hpi : ProbComp.eval (OracleComp.pi (ot n d).sampleCoins) = PMF.pure (fun _ => ()) := by
      simp [ot, clearOffersFixedOT, OracleComp.pi_succ, OracleComp.pi_zero]
    have hsteps : (clearOffersFixedOT p.evaluatorLen msgLen n d).steps.evalWith noOracleWorld
        (fun i => (x i, ())) =
        PMF.pure fun i =>
          (Round.deliverMessage (Msg := Fin p.evaluatorLen → Bool → BitString (msgLen n))
            (x 0) i, ()) := by
      refine (Steps.evalWith_message _ _ _ _).trans ?_
      simp only [Steps.evalWith_done, PMF.pure_map]
    change ProbComp.eval (idealJoint (batchOTFunctionality p.evaluatorLen (BitString (msgLen n))) I
      (clearOffersFixedOTSim p msgLen I h01 n d) x) =
      (clearOffersFixedOT p.evaluatorLen msgLen n d).realJoint noOracleWorld I x
    rw [Protocol.realJoint, Protocol.evalWith_eq,
      show ProbComp.eval
        (OracleComp.pi (clearOffersFixedOT p.evaluatorLen msgLen n d).sampleCoins) =
        PMF.pure (fun _ => ()) from hpi, PMF.pure_bind, hsteps, PMF.pure_map, PMF.pure_map]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic,
      clearOffersFixedOTSim, clearOffersFixedOT, pure_bind, ProbComp.eval_pure,
      Prod.map_apply, id_eq, Protocol.outputOfView, Steps.outputAt]
    refine congrArg PMF.pure (Prod.ext (funext fun ⟨j, hj⟩ => ?_) (funext fun i => ?_))
    · fin_cases j
      · exact PartyView.ext rfl rfl (Prod.ext
          (funext fun h => ((by decide : (0 : Fin 2) ≠ 1) h).elim) rfl)
      · exact PartyView.ext rfl rfl (Prod.ext (funext fun _ => rfl) rfl)
    · fin_cases i <;> rfl

-- Positive plain-model (`noOracleWorld`), non-degenerate (`evaluatorLen = 1`, growing
-- `msgLen n = n + 2`) witness for both garbler (`{0}`), empty (`∅`), and full-coalition
-- (`Finset.univ`) composition theorems on `PointPermute.scheme constPRF`.
example :
    let G := PointPermute.scheme constPRF
    let ot := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen
    let rEnc := clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen
    let W : WorldFamily (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen ot) :=
      fun _ _ => noOracleWorld
    let E₁ := Yao.composedOneSidedEncoding G (fun _ => andParamsConst) andMsgLen (OT := ot) encUnit
      unitPartyEncoding rEnc
    let E₂ := Yao.composedEncoding G (fun _ => andParamsConst) andMsgLen (OT := ot) encUnit
      unitPartyEncoding rEnc
    (Yao.composedOneSidedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.oneSidedFunctionality G andParamsConst) (fun _ => PMF.pure ()) {0} E₁ ∧
      (Yao.composedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.functionality G andParamsConst) (fun _ => PMF.pure ()) {0} E₂ ∧
      (Yao.composedOneSidedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.oneSidedFunctionality G andParamsConst) (fun _ => PMF.pure ()) ∅ E₁ ∧
      (Yao.composedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.functionality G andParamsConst) (fun _ => PMF.pure ()) ∅ E₂ ∧
      (Yao.composedOneSidedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.oneSidedFunctionality G andParamsConst) (fun _ => PMF.pure ())
        Finset.univ E₁ ∧
      (Yao.composedFamily G (fun _ => andParamsConst) andMsgLen ot).SemiHonestSecure W
        (fun _ _ => Yao.functionality G andParamsConst) (fun _ => PMF.pure ()) Finset.univ E₂ := by
  have heff : (PointPermute.scheme constPRF).IsEfficient encValidCircuit :=
    PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])
  have hcor := (PointPermute.scheme_isValid constPRF).correct
  have htok : ∀ n, 0 < n → (PointPermute.scheme constPRF).HasTokenLength n andParamsConst.fn
      (andMsgLen n) := fun n _ => andGate_hasTokenLength andParamsConst rfl n
  exact ⟨Yao.composedOneSidedFamily_semiHonestSecure_garbler rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen {0} (by decide)),
    Yao.composedFamily_semiHonestSecure_garbler rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen {0} (by decide)),
    Yao.composedOneSidedFamily_semiHonestSecure_empty rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen ∅ (by decide)),
    Yao.composedFamily_semiHonestSecure_empty rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen ∅ (by decide)),
    Yao.composedOneSidedFamily_semiHonestSecure_univ rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen Finset.univ (by decide)),
    Yao.composedFamily_semiHonestSecure_univ rfl hcor heff _ (.const andParamsConst)
      andMsgLen andMsgLen_polyTime htok _ _ _ _ _ _
      (clearOffersFixedOT_semiHonestSecure andParamsConst andMsgLen Finset.univ (by decide))⟩

-- Negative witness 1 (unbounded `List Bool` OT impossibility for fixed-length-output protocols):
-- lifting the exact same plain-model fixed-length protocol `clearOffersFixedOT 1 andMsgLen` to the
-- unbounded `batchOTFunctionality 1 (List Bool)` interface fails `{0}` security with advantage 1
-- at every `n` via an explicit uniform strict-PPT `{0}` environment offering length `n + 3` words.
private abbrev liftedClearFixedOTFamily : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc n _ := clearOffersSchedule 1 (andMsgLen n)
  In _ _ := (batchOTSpec 1 (List Bool)).Query ()
  Coins _ _ _ := Unit
  Out _ _ := (batchOTSpec 1 (List Bool)).Answer ()
  protocol n d := Yao.liftFixedLenBatchOT 1 (andMsgLen n) (clearOffersFixedOT 1 andMsgLen n d)

private theorem liftedOfferList_injective :
    Function.Injective (fun q : Fin 1 → Bool → List Bool =>
      List.ofFn fun j => (q j false, q j true)) := fun _ _ h =>
  funext fun j => funext fun b =>
    let hj := congrFun (List.ofFn_injective h) j
    match b with
    | false => congrArg Prod.fst hj
    | true => congrArg Prod.snd hj

private theorem liftedSenderView_injective (n : ℕ) (d : Unit) :
    Function.Injective (fun v : PartyView (liftedClearFixedOTFamily.In n d)
        (liftedClearFixedOTFamily.Coins n d) (liftedClearFixedOTFamily.sc n d) 0 =>
      (⟨List.ofFn fun j => (v.input j false, v.input j true), encUnit v.coins, encUnit ()⟩ :
        Yao.BatchOTSenderView)) := fun _ _ h =>
  PartyView.ext (liftedOfferList_injective (congrArg Yao.BatchOTSenderView.offers h)) rfl
    (Prod.ext (funext fun h' => ((by decide : (0 : Fin 2) ≠ 1) h').elim) rfl)

private def liftedClearFixedOTEncoding : liftedClearFixedOTFamily.Encoding where
  desc := encUnit
  input :=
    { Rep := fun | 0 => List (List Bool × List Bool) | 1 => List Bool
      enc := fun | 0 => encList (encProd encBits encBits) | 1 => encBits
      rep := fun _ _ =>
        fun
        | 0 => ⟨fun q => List.ofFn fun j => (q j false, q j true), liftedOfferList_injective⟩
        | 1 => ⟨List.ofFn, fun _ _ h => List.ofFn_injective h⟩ }
  output :=
    { Rep := fun | 0 => Unit | 1 => List (List Bool)
      enc := fun | 0 => encUnit | 1 => encList encBits
      rep := fun _ _ =>
        fun
        | 0 => Function.Embedding.refl Unit
        | 1 => ⟨List.ofFn, fun _ _ h => List.ofFn_injective h⟩ }
  view :=
    { Rep := fun | 0 => Yao.BatchOTSenderView | 1 => Yao.BatchOTReceiverView
      enc := fun | 0 => Yao.encBatchOTSenderView | 1 => Yao.encBatchOTReceiverView
      rep := fun n d =>
        fun
        | 0 => ⟨fun v => ⟨List.ofFn fun j => (v.input j false, v.input j true),
            encUnit v.coins, encUnit ()⟩, liftedSenderView_injective n d⟩
        | 1 => ⟨fun v => ⟨List.ofFn v.input, encUnit v.coins,
            (clearOffersRecvEncoding 1 andMsgLen).enc 1
              ((clearOffersRecvEncoding 1 andMsgLen).rep n d 1 v.received)⟩, fun _ _ h =>
            PartyView.ext (List.ofFn_injective (congrArg Yao.BatchOTReceiverView.choices h)) rfl
              (((clearOffersRecvEncoding 1 andMsgLen).rep n d 1).injective
                (((clearOffersRecvEncoding 1 andMsgLen).enc 1).injective
                  (congrArg Yao.BatchOTReceiverView.received h)))⟩ }

private def unboundedListLenEnv :
    Environment liftedClearFixedOTFamily (fun _ => PMF.pure ()) {0} where
  choose n _ _ := pure ⟨Fin.cases (motive := (batchOTSpec 1 (List Bool)).Query ())
    (fun _ _ => List.replicate (n + 3) false) (fun _ _ => false), []⟩
  guess n _ _ r := pure ((r.2 1 ⟨0, Nat.one_pos⟩).length == n + 3)

private theorem isPPT_unboundedListLenEnv :
    unboundedListLenEnv.IsPPT liftedClearFixedOTEncoding := by
  let E := liftedClearFixedOTEncoding
  refine ⟨?_, ?_⟩
  · have hrep : ComputableInPolyTime (fun p : ℕ × Unit => List.replicate (p.1 + 3) false)
        (encProd encUnary encUnit) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_add.comp
          (.pair (.fst encUnary encUnit) (ComputableInPolyTime.const (encOut := encUnary) 3)))
    have hin : ComputableInPolyTime (fun p : ℕ × Unit =>
        (fun i : Fin 2 => match i with
          | 0 => ([(List.replicate (p.1 + 3) false, List.replicate (p.1 + 3) false)] :
              E.input.Rep 0)
          | 1 => ([false] : E.input.Rep 1), ([] : List Bool)))
        (encProd encUnary encUnit) (encProd (encDPi E.input.enc) encBits) := by
      have hdp : ComputableInPolyTime (fun p : ℕ × Unit =>
          (fun i : Fin 2 => match i with
            | 0 => ([(List.replicate (p.1 + 3) false, List.replicate (p.1 + 3) false)] :
                E.input.Rep 0)
            | 1 => ([false] : E.input.Rep 1)))
          (encProd encUnary encUnit) (encDPi E.input.enc) := by
        refine .dpi fun i => ?_
        fin_cases i
        · have hpp : ComputableInPolyTime (fun p : ℕ × Unit =>
              (List.replicate (p.1 + 3) false, List.replicate (p.1 + 3) false))
              (encProd encUnary encUnit) (encProd encBits encBits) := .pair hrep hrep
          exact (ComputableInPolyTime.cons (encProd encBits encBits)).comp
            (.pair hpp
              (ComputableInPolyTime.const (encOut := encList (encProd encBits encBits)) []))
        · exact ComputableInPolyTime.const (encOut := encBits) [false]
      exact .pair hdp (ComputableInPolyTime.const (encOut := encBits) [])
    refine (isPPTOn_encSupportedDesc_of_total hin.isPPTOn).congr fun ⟨⟨n, d⟩, _⟩ => ?_
    simp only [unboundedListLenEnv, E, liftedClearFixedOTEncoding, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> rfl
  · have hn := encGuessInput_secParam_polyTime (I := {0}) E .id'
    have hout1 : ComputableInPolyTime (fun x : GuessInput liftedClearFixedOTFamily {0} =>
        E.output.rep x.secParam x.desc 1 (x.outputs 1)) (encGuessInput E) (encList encBits) :=
      E.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := {0}) E .id') 1
    have hhead : ComputableInPolyTime (fun x : GuessInput liftedClearFixedOTFamily {0} =>
        (E.output.rep x.secParam x.desc 1 (x.outputs 1)).headD []) (encGuessInput E) encBits :=
      (ComputableInPolyTime.headD (encA := encBits) ([] : List Bool)).comp hout1
    have hlen : ComputableInPolyTime (fun x : GuessInput liftedClearFixedOTFamily {0} =>
        ((E.output.rep x.secParam x.desc 1 (x.outputs 1)).headD []).length)
        (encGuessInput E) encUnary :=
      ComputableInPolyTime.length_bits.comp hhead
    refine (hlen.beq (ComputableInPolyTime.unary_add.comp
        (.pair hn (ComputableInPolyTime.const (encOut := encUnary) 3)))).isPPTOn.congr
      fun x => ?_
    simp only [unboundedListLenEnv, E, liftedClearFixedOTEncoding, ProbComp.eval_pure]
    rfl

example :
    ¬ liftedClearFixedOTFamily.SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => batchOTFunctionality 1 (List Bool)) (fun _ => PMF.pure ()) {0}
      liftedClearFixedOTEncoding := by
  rintro ⟨S, _, hsec⟩
  have hneg := hsec unboundedListLenEnv isPPT_unboundedListLenEnv
  have hadv : ∀ n, Game.advantage
      (liftedClearFixedOTFamily.realGame (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) {0}
        unboundedListLenEnv n)
      (liftedClearFixedOTFamily.idealGame (fun _ _ => batchOTFunctionality 1 (List Bool))
        (fun _ => PMF.pure ()) {0} S unboundedListLenEnv n) = 1 := fun n => by
    have hpi : ProbComp.eval (OracleComp.pi (clearOffersFixedOT 1 andMsgLen n ()).sampleCoins) =
        PMF.pure (fun _ => ()) := by
      simp [clearOffersFixedOT, OracleComp.pi_succ, OracleComp.pi_zero]
    have hreal : liftedClearFixedOTFamily.realGame (fun _ _ => noOracleWorld)
        (fun _ => PMF.pure ()) {0} unboundedListLenEnv n = PMF.pure false := by
      have hsteps : (clearOffersFixedOT 1 andMsgLen n ()).steps.evalWith noOracleWorld
          (fun i => (Yao.batchOTQueryToFixed 1 (andMsgLen n) i
            (Fin.cases (motive := (batchOTSpec 1 (List Bool)).Query ())
              (fun _ _ => List.replicate (n + 3) false) (fun _ _ => false) i), ())) =
          PMF.pure fun i =>
            (Round.deliverMessage (Msg := Fin 1 → Bool → BitString (andMsgLen n))
              (Yao.batchOTQueryToFixed 1 (andMsgLen n) 0
                (fun _ _ => List.replicate (n + 3) false)) i, ()) := by
        refine (Steps.evalWith_message _ _ _ _).trans ?_
        simp only [Steps.evalWith_done, PMF.pure_map]
        rfl
      simp only [ProtocolFamily.realGame, liftedClearFixedOTFamily, PMF.pure_bind]
      rw [dite_eq_left_of_eq_true (eq_true (by simp : () ∈ (PMF.pure ()).support))]
      simp only [unboundedListLenEnv, ProbComp.eval_pure, PMF.pure_bind]
      rw [Yao.realJoint_liftFixedLenBatchOT, Protocol.realJoint, Protocol.evalWith_eq, hpi,
        PMF.pure_bind, hsteps, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
      simp only [Yao.liftOTOutcome, Yao.batchOTAnswerFromFixed]
      refine congrArg PMF.pure ?_
      change ((List.ofFn _).length == n + 3) = false
      simp [andMsgLen]
    have hideal : liftedClearFixedOTFamily.idealGame
        (fun _ _ => batchOTFunctionality 1 (List Bool)) (fun _ => PMF.pure ()) {0} S
        unboundedListLenEnv n = PMF.pure true := by
      simp only [ProtocolFamily.idealGame, liftedClearFixedOTFamily, PMF.pure_bind]
      rw [dite_eq_left_of_eq_true (eq_true (by simp : () ∈ (PMF.pure ()).support))]
      simp only [unboundedListLenEnv, idealJoint, batchOTFunctionality,
        Functionality.ofDeterministic, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, batchOTAnswer, PMF.bind_const]
      refine congrArg PMF.pure ?_
      change ((List.replicate (n + 3) false).length == n + 3) = true
      simp
    rw [hreal, hideal, Game.advantage]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    norm_num
  exact not_negligible_const one_ne_zero
    (negligible_of_eventually_le hneg (Filter.eventually_atTop.mpr ⟨0, fun n _ => (hadv n).ge⟩))

-- Negative witness 2 (fixed-length OT `{1}` boundary): `clearOffersFixedOT 1 andMsgLen` is
-- perfectly secure at `{0}`, `∅`, and `Finset.univ` in `noOracleWorld`, yet fails fixed-length
-- `{1}` security with advantage `1 / 2` at every `n`.
private noncomputable def clearOffersBreakEvalEnv :
    Environment (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
      (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)) (fun _ => PMF.pure ()) {1} where
  choose n _ _ := do
    let bits ← BitString.sampleList 1
    let b := bits.headD false
    return ⟨Fin.cases
      (motive := (batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Query ())
      (fun _ sel _ => sel && b) (fun _ _ => false), [b]⟩
  guess _ _ st r :=
    pure (st == [((r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl ⟨0, Nat.one_pos⟩ true)
      ⟨0, Nat.succ_pos _⟩])

private theorem isPPT_clearOffersBreakEvalEnv_choose :
    let E := Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
      (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
      (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)
    IsPPTOn (encSupportedDesc E (fun _ : ℕ => PMF.pure ()))
      (encProd (encDPi E.input.enc) encBits)
      (fun x => (fun p => (fun i => E.input.rep x.val.1 x.val.2 i (p.inputs i), p.state)) <$>
        clearOffersBreakEvalEnv.choose x.val.1 x.val.2 x.property) := by
  let E := Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
    (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
    (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)
  have hlen : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool => andMsgLen p.1.1)
      (encProd (encProd encUnary encUnit) encBits) encUnary :=
    andMsgLen_polyTime.comp ((ComputableInPolyTime.fst encUnary encUnit).comp
      (.fst (encProd encUnary encUnit) encBits))
  have hb : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool => p.2.headD false)
      (encProd (encProd encUnary encUnit) encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) false).comp
      (.snd (encProd encUnary encUnit) encBits)
  have hm0 : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool =>
      List.replicate (andMsgLen p.1.1) false)
      (encProd (encProd encUnary encUnit) encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hlen
  have hm1 : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool =>
      List.replicate (andMsgLen p.1.1) (p.2.headD false))
      (encProd (encProd encUnary encUnit) encBits) encBits :=
    (ComputableInPolyTime.ite hb
      ((ComputableInPolyTime.bitsReplicate true).comp hlen) hm0).of_enc_eq fun p => by
        cases p.2.headD false <;> rfl
  have hdp : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool =>
      (fun i : Fin 2 => match i with
        | 0 => ([(List.replicate (andMsgLen p.1.1) false,
            List.replicate (andMsgLen p.1.1) (p.2.headD false))] : E.input.Rep 0)
        | 1 => ([false] : E.input.Rep 1)))
      (encProd (encProd encUnary encUnit) encBits) (encDPi E.input.enc) := by
    refine .dpi fun i => ?_
    fin_cases i
    · exact (ComputableInPolyTime.cons (encProd encBits encBits)).comp
        (.pair (ComputableInPolyTime.pair (enc := encProd encBits encBits) hm0 hm1)
          (ComputableInPolyTime.const (encOut := encList (encProd encBits encBits)) []))
    · exact ComputableInPolyTime.const (encOut := encBits) [false]
  have hst : ComputableInPolyTime (fun p : (ℕ × Unit) × List Bool => [p.2.headD false])
      (encProd (encProd encUnary encUnit) encBits) encBits :=
    (ComputableInPolyTime.ite hb
      (ComputableInPolyTime.const (encOut := encBits) [true])
      (ComputableInPolyTime.const (encOut := encBits) [false])).of_enc_eq fun p => by
        cases p.2.headD false <;> rfl
  have hbits : IsPPTOn (encProd encUnary encUnit) encBits fun _ => BitString.sampleList 1 :=
    isPPTOn_sampleList.preprocess (ComputableInPolyTime.const (encOut := encUnary) 1)
  refine (isPPTOn_encSupportedDesc_of_total (hbits.map_pair (.pair hdp hst))).congr
    fun ⟨⟨n, d⟩, _⟩ => ?_
  simp only [clearOffersBreakEvalEnv, E, Yao.batchOTEncoding, Yao.batchOTInputEncoding,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map_bind]
  refine congrArg (PMF.bind (ProbComp.eval (BitString.sampleList 1))) (funext fun w => ?_)
  rw [PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
  fin_cases i
  · change [(List.replicate (andMsgLen n) false,
      List.replicate (andMsgLen n) (w.headD false))] =
      List.ofFn fun _ : Fin 1 =>
        (List.ofFn fun _ : Fin (andMsgLen n) => false,
         List.ofFn fun _ : Fin (andMsgLen n) => w.headD false)
    simp [List.ofFn_const]
  · rfl

private theorem isPPT_clearOffersBreakEvalEnv_guess :
    let E := Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
      (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
      (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)
    IsPPTOn (encGuessInput E) encBool
      (fun x => clearOffersBreakEvalEnv.guess x.secParam x.desc x.state (x.views, x.outputs)) := by
  let E := Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
    (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
    (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)
  have hst := encGuessInput_state_polyTime (I := {1}) E .id'
  have hv := E.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := {1}) E .id') ⟨1, Finset.mem_singleton_self 1⟩
  have hdec := (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime.comp
    (Yao.encBatchOTReceiverView_received_polyTime hv)
  have hpair : ComputableInPolyTime (fun x =>
      (((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
        (E.view.rep x.secParam x.desc 1
          (x.views ⟨1, Finset.mem_singleton_self 1⟩)).received).headD ([], [])).2.headD false)
      (encGuessInput E) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) false).comp
      ((ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.headD (encA := encProd encBits encBits) ([], [])).comp hdec))
  have hsing : ComputableInPolyTime (fun x =>
      [(((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
        (E.view.rep x.secParam x.desc 1
          (x.views ⟨1, Finset.mem_singleton_self 1⟩)).received).headD ([], [])).2.headD false])
      (encGuessInput E) encBits :=
    (ComputableInPolyTime.ite hpair
      (ComputableInPolyTime.const (encOut := encBits) [true])
      (ComputableInPolyTime.const (encOut := encBits) [false])).of_enc_eq fun _ => by
        cases (((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode _).headD
          ([], [])).2.headD false <;> rfl
  refine (hst.beq hsing).isPPTOn.congr fun x => ?_
  simp only [clearOffersBreakEvalEnv, E, Yao.batchOTEncoding, Yao.batchOTViewEncoding,
    clearOffersRecvEncoding, Fin.cases_succ, ProbComp.eval_pure]
  change PMF.pure (x.state == [(((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
    (encList (encProd encBits encBits) _)).headD ([], [])).2.headD false]) = _
  rw [Decoder.decode_enc]
  simp only [andMsgLen, List.ofFn_succ]
  rfl

private theorem isPPT_clearOffersBreakEvalEnv :
    clearOffersBreakEvalEnv.IsPPT
      (Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
        (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
        (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)) :=
  ⟨isPPT_clearOffersBreakEvalEnv_choose, isPPT_clearOffersBreakEvalEnv_guess⟩

private theorem succProbability_sampleBit_beq (b₀ : Bool) :
    Game.succProbability ((ProbComp.eval (BitString.sampleList 1)).bind
      fun w => PMF.pure (([w.headD false] : List Bool) == [b₀])) = (1 / 2 : NNReal) := by
  simp only [Game.succProbability, PMF.bind_apply, PMF.pure_apply, BitString.eval_sampleList]
  rw [tsum_eq_single [b₀]]
  · simp [BitString.uniformList_apply, ENNReal.toNNReal_ofNat]
  · intro w hw
    by_cases hlen : w.length = 1
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hc : c ≠ b₀ := fun h => hw (by rw [h])
      simp [hc]
    · simp [BitString.uniformList_apply, hlen]

private theorem clearOffersBreakEvalEnv_realGame_eq (n : ℕ) :
    (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
      (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).realGame
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) {1} clearOffersBreakEvalEnv n =
      PMF.pure true := by
  have hpi : ProbComp.eval
      (OracleComp.pi (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen n ()).sampleCoins)
      = PMF.pure (fun _ => ()) := by
    simp [clearOffersFixedOT, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [ProtocolFamily.realGame, Yao.batchOTFamily, PMF.pure_bind]
  rw [dite_eq_left_of_eq_true (eq_true (by simp : () ∈ (PMF.pure ()).support))]
  simp only [clearOffersBreakEvalEnv, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine (congrArg (PMF.bind _) (funext fun w => ?_)).trans (PMF.bind_const _ _)
  have hsteps : (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen n ()).steps.evalWith
      noOracleWorld
      (fun i => (Fin.cases
        (motive := (batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Query ())
        (fun _ sel _ => sel && w.headD false) (fun _ _ => false) i, ())) =
      PMF.pure fun i =>
        (Round.deliverMessage
          (Msg := Fin andParamsConst.evaluatorLen → Bool → BitString (andMsgLen n))
          (fun _ sel _ => sel && w.headD false) i, ()) := by
    refine (Steps.evalWith_message _ _ _ _).trans ?_
    simp only [Steps.evalWith_done, PMF.pure_map]
    rfl
  rw [Protocol.realJoint, Protocol.evalWith_eq, hpi, PMF.pure_bind, hsteps, PMF.pure_map,
    PMF.pure_map, PMF.pure_bind]
  simp [Round.deliverMessage]

private theorem clearOffersBreakEvalEnv_idealGame_succProb
    (S : SimulatorFamily (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
      (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)) {1}) (n : ℕ) :
    Game.succProbability ((Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
      (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).idealGame
      (fun n _ => batchOTFunctionality andParamsConst.evaluatorLen (BitString (andMsgLen n)))
      (fun _ => PMF.pure ()) {1} S clearOffersBreakEvalEnv n) = (1 / 2 : NNReal) := by
  let xI : (i : ({1} : Finset (Fin 2))) →
      (batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Query () i.val :=
    fun ⟨i, hi⟩ => by
      have hi' : i = 1 := Finset.mem_singleton.mp hi; subst hi'; exact fun _ => false
  let yI : (i : ({1} : Finset (Fin 2))) →
      (batchOTSpec andParamsConst.evaluatorLen (BitString (andMsgLen n))).Answer () i.val :=
    fun ⟨i, hi⟩ => by
      have hi' : i = 1 := Finset.mem_singleton.mp hi; subst hi'; exact fun _ _ => false
  have hS : ∀ b : Bool,
      S n ()
          (({1} : Finset (Fin 2)).restrict (Fin.cases
            (motive := (batchOTSpec andParamsConst.evaluatorLen
              (BitString (andMsgLen n))).Query ())
            (fun _ sel _ => sel && b) (fun _ _ => false)))
          (({1} : Finset (Fin 2)).restrict (batchOTAnswer (Fin.cases
            (motive := (batchOTSpec andParamsConst.evaluatorLen
              (BitString (andMsgLen n))).Query ())
            (fun _ sel _ => sel && b) (fun _ _ => false)))) =
        S n () xI yI := fun b => by
    refine congrArg₂ (S n ()) (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_) <;>
      (have hi' : i = 1 := Finset.mem_singleton.mp hi; subst hi'; rfl)
  have heq : (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
      (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).idealGame
      (fun n _ => batchOTFunctionality andParamsConst.evaluatorLen (BitString (andMsgLen n)))
      (fun _ => PMF.pure ()) {1} S clearOffersBreakEvalEnv n =
      (ProbComp.eval (S n () xI yI)).bind fun v =>
        (ProbComp.eval (BitString.sampleList 1)).bind fun w =>
          PMF.pure ([w.headD false] ==
            [((v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl ⟨0, Nat.one_pos⟩ true)
              ⟨0, Nat.succ_pos _⟩]) := by
    simp only [ProtocolFamily.idealGame, Yao.batchOTFamily, PMF.pure_bind]
    rw [dite_eq_left_of_eq_true (eq_true (by simp : () ∈ (PMF.pure ()).support))]
    simp only [clearOffersBreakEvalEnv, idealJoint, batchOTFunctionality,
      Functionality.ofDeterministic, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, hS]
    rw [PMF.bind_comm]
  rw [heq]
  exact Game.succProbability_bind_eq_of_support _ fun _ _ => succProbability_sampleBit_beq _

example :
    ¬ (Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
        (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).SemiHonestSecure
      (fun _ _ => noOracleWorld)
      (fun n _ => batchOTFunctionality andParamsConst.evaluatorLen (BitString (andMsgLen n)))
      (fun _ => PMF.pure ()) {1}
      (Yao.batchOTEncoding (OT := clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)
        (fun _ => andParamsConst) andMsgLen encUnit unitPartyEncoding
        (clearOffersRecvEncoding andParamsConst.evaluatorLen andMsgLen)) := by
  rintro ⟨S, _, hsec⟩
  have hneg := hsec clearOffersBreakEvalEnv isPPT_clearOffersBreakEvalEnv
  have hadv : ∀ n, Game.advantage
      ((Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
        (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).realGame
        (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) {1} clearOffersBreakEvalEnv n)
      ((Yao.batchOTFamily (fun _ => andParamsConst) andMsgLen
        (clearOffersFixedOT andParamsConst.evaluatorLen andMsgLen)).idealGame
        (fun n _ => batchOTFunctionality andParamsConst.evaluatorLen (BitString (andMsgLen n)))
        (fun _ => PMF.pure ()) {1} S clearOffersBreakEvalEnv n) = 1 / 2 := fun n => by
    rw [Game.advantage, clearOffersBreakEvalEnv_realGame_eq,
      clearOffersBreakEvalEnv_idealGame_succProb]
    have htrue : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
    rw [htrue]
    exact NNReal.coe_injective (by rw [coe_nnDist, NNReal.dist_eq]; push_cast; norm_num)
  exact not_negligible_const (by norm_num : (1 / 2 : NNReal) ≠ 0)
    (negligible_of_eventually_le hneg (Filter.eventually_atTop.mpr ⟨0, fun n _ => (hadv n).ge⟩))

end CslibFrontierTests.Crypto.Yao
