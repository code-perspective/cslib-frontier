/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.LabelLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Modular composition of Yao's protocol over a fixed-length batched oblivious-transfer family

This module is a step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of
[BellareHoangRogaway2012] (#6045, #5293), composing `Yao.oneSidedProtocol` and `Yao.protocol` over
an arbitrary fixed-length batched oblivious-transfer protocol family `OT` realizing
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` for a polynomial-time token
length schedule `msgLen : ℕ → ℕ` matching `Scheme.HasTokenLength n (c n).fn (msgLen n)`.

**Scope and deviations from the cited theorems.**
* Fixed-length string OT (`BitString (msgLen n)`) is adapted to Yao's `List Bool` transfer round
  via `Yao.liftFixedLenBatchOT`; under `Scheme.HasTokenLength n (c n).fn (msgLen n)`, every token
  offered by the garbler has length `msgLen n` so the coercion is lossless. Unlike an unbounded
  `List Bool` OT premise, fixed-length `BitString (msgLen n)` batched OT is satisfiable in
  `noOracleWorld` (the plain model) jointly at `{0}` and `{1}`.
* Projective encoding uses the fixed-width word layout `G.encode = projectiveEncode` rather than
  arbitrary per-coordinate token widths.
* The evaluator's input bits are transferred via one batched `batchOTSpec` call rather than
  separate per-bit 1-out-of-2 OT calls.
* The circuit schedule `c : ℕ → Params G` and token length `msgLen : ℕ → ℕ` are deterministic and
  polynomial-time; the security notion is stand-alone static-coalition uniform strict-PPT
  `ProtocolFamily.SemiHonestSecure` (non-uniform adversaries and UC composition are out of scope).
* The theorems in this file cover corrupted garbler (`{0}`) only; empty, corrupted-evaluator
  (`{1}`), full-coalition, and all-coalition steps live in
  `CslibFrontier/Crypto/Protocols/MPC/Yao/BatchOTComposition/Evaluator.lean`.

Given a garbling scheme `G`, a uniform circuit-parameter schedule `c : ℕ → Yao.Params G`, a
polynomial-time token length `msgLen : ℕ → ℕ`, and a fixed-length batched-OT protocol family `OT`,
this module defines:

* `Yao.batchOTQueryToFixed`, `Yao.batchOTAnswerToFixed`, `Yao.batchOTAnswerFromFixed`,
  `Yao.liftFixedLenBatchOT`: fixed-length `BitString L` to `List Bool` batched-OT adapter;
* `Yao.batchOTFamily`, `Yao.composedOneSidedFamily`, `Yao.composedFamily`: the fixed-length
  batched-OT family and the one-sided and two-output composed Yao protocol families;
* `Yao.batchOTEncoding`, `Yao.composedOneSidedEncoding`, `Yao.composedEncoding`: machine encodings
  built from caller-supplied coin and transcript encodings (`coinsOT`, `recvOT`) of `OT`;
* `Yao.oneSidedTransferEnv`, `Yao.transferEnv`: explicit uniform reductions mapping any environment
  `Z` for a coalition `I : Finset (Fin 2)` against `composedOneSidedFamily` or `composedFamily` to
  an environment against `batchOTFamily`, together with uniform strict-PPT certificates
  `Yao.isPPT_oneSidedTransferEnv` and `Yao.isPPT_transferEnv` for every coalition `I`;
* `Yao.eval_batchOTGame_oneSidedTransferEnv`, `Yao.eval_batchOTGame_transferEnv`: exact both-world
  (`realGame` and `idealGame`) distribution equalities linking `oneSidedTransferEnv` and
  `transferEnv` to the fixed-coin reductions `Yao.oneSidedTransferDistinguisher` and
  `Yao.transferDistinguisher` of `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean`;
* `Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Yao.composedFamily_semiHonestSecure_garbler`: asymptotic semi-honest security against a
  corrupted garbler (`{0}`) from `ProtocolFamily.SemiHonestSecure` of fixed-length `batchOTFamily`
  at `{0}` and `Scheme.HasTokenLength`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.batchOTQueryToFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.batchOTAnswerToFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.batchOTAnswerFromFixed`,
  `Cslib.Crypto.Protocols.MPC.Yao.liftFixedLenBatchOT`
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedYaoFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily`
* `Cslib.Crypto.Protocols.MPC.Yao.batchOTEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEncoding`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEncoding`
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.TransferDistInput`,
  `Cslib.Crypto.Protocols.MPC.Yao.encTransferDistInput`
* `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndOffers`,
  `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers`,
  `Cslib.Crypto.Protocols.MPC.Yao.liftOTSim`: shared garbler message/offer helpers and
  single-coalition fixed-length batched-OT simulator lifter for `composeSim`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndOffers_polyTime`,
  `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndOffers_ofFn`,
  `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers_polyTime`,
  `Cslib.Crypto.Protocols.MPC.Yao.garblerMsgAndFixedOffers_ofFn`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_oneSidedTransferDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_transferDistinguisher`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTGame_transferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTIdealGame_oneSidedTransferEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_batchOTIdealGame_transferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_expandSimSteps_batchOT`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_composedYao_realGame`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_of_hybrid`
* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_garbler`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], ePrint 2004/175, §4.2, Protocol 2 & Theorem 7.
* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012], §7.1, Fig. 16 & Theorem 14.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
  Turing.MultiTapeTM _root_.Cslib.Crypto.Protocols.MPC.Composition

section FixedLenAdapter

/-- Coerce a `List Bool` batched-OT query to fixed-length `BitString L` via `BitString.ofList`. -/
@[expose] def batchOTQueryToFixed (k L : ℕ) (i : Fin 2)
    (q : (batchOTSpec k (List Bool)).Query () i) :
    (batchOTSpec k (BitString L)).Query () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (List Bool)).Query () i → (batchOTSpec k (BitString L)).Query () i)
    (fun offers j b => BitString.ofList L (offers j b)) (fun _ choices => choices) i q

/-- Coerce a `List Bool` batched-OT answer to fixed-length `BitString L` via `BitString.ofList`. -/
@[expose] def batchOTAnswerToFixed (k L : ℕ) (i : Fin 2)
    (a : (batchOTSpec k (List Bool)).Answer () i) :
    (batchOTSpec k (BitString L)).Answer () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (List Bool)).Answer () i → (batchOTSpec k (BitString L)).Answer () i)
    (fun u => u) (fun _ ans j => BitString.ofList L (ans j)) i a

/-- Coerce a fixed-length `BitString L` batched-OT answer back to `List Bool` via `List.ofFn`. -/
@[expose] def batchOTAnswerFromFixed (k L : ℕ) (i : Fin 2)
    (a : (batchOTSpec k (BitString L)).Answer () i) :
    (batchOTSpec k (List Bool)).Answer () i :=
  Fin.cases (motive := fun i =>
    (batchOTSpec k (BitString L)).Answer () i → (batchOTSpec k (List Bool)).Answer () i)
    (fun u => u) (fun _ ans j => List.ofFn (ans j)) i a

/-- Postcompose every party's terminal output function in a `Steps` tree. -/
@[expose] def mapStepsOutput {m : ℕ} {spec : MultiOracleSpec} {State Out₁ Out₂ : Fin m → Type}
    {sc : Schedule m spec} (f : (i : Fin m) → Out₁ i → Out₂ i) :
    Steps State Out₁ sc → Steps State Out₂ sc
  | .done out => .done fun i st => f i (out i st)
  | .message send next => .message send (mapStepsOutput f next)
  | .oracle query next => .oracle query (mapStepsOutput f next)

private theorem outputAt_mapStepsOutput {m : ℕ} {spec : MultiOracleSpec}
    {State Out₁ Out₂ : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → Out₁ i → Out₂ i) (steps : Steps State Out₁ sc)
    (i : Fin m) (st : State i) (r : sc.Received i) :
    (mapStepsOutput f steps).outputAt i st r = f i (steps.outputAt i st r) := by
  induction steps <;> simp [mapStepsOutput, Steps.outputAt, *]

private theorem run_mapStepsOutput {m : ℕ} {spec : MultiOracleSpec}
    {State Out₁ Out₂ : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → Out₁ i → Out₂ i) (steps : Steps State Out₁ sc)
    (st : (i : Fin m) → State i) :
    (mapStepsOutput f steps).run st = steps.run st := by
  induction steps with
  | done _ => rfl
  | message _ _ ih => simp [mapStepsOutput, Steps.run, ih]
  | oracle _ _ ih => simp [mapStepsOutput, Steps.run, ih]

private theorem evalWith_mapStepsOutput {m : ℕ} {spec : MultiOracleSpec}
    {State Out₁ Out₂ : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → Out₁ i → Out₂ i) (steps : Steps State Out₁ sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (mapStepsOutput f steps).evalWith W st = steps.evalWith W st := by
  simp [Steps.evalWith, run_mapStepsOutput]

/-- Adapt a fixed-length `BitString L` batched-OT protocol `P` to the `List Bool` batched-OT
interface of `Yao.oneSidedProtocol` and `Yao.protocol` by coercing offered strings with
`BitString.ofList L` and converting receiver outputs back via `List.ofFn`. Under
`Scheme.HasTokenLength`, every offered garbler token has length `L` and the coercion is lossless. -/
@[expose] def liftFixedLenBatchOT {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k L : ℕ)
    (P : Protocol 2 spec sc ((batchOTSpec k (BitString L)).Query ()) Coins
      ((batchOTSpec k (BitString L)).Answer ())) :
    Protocol 2 spec sc ((batchOTSpec k (List Bool)).Query ()) Coins
      ((batchOTSpec k (List Bool)).Answer ()) where
  sampleCoins := P.sampleCoins
  steps := mapStepsOutput (batchOTAnswerFromFixed k L)
    (P.steps.mapState fun i (p : (batchOTSpec k (List Bool)).Query () i × Coins i) =>
      (batchOTQueryToFixed k L i p.1, p.2))

/-- Lift a fixed-length batched-OT joint outcome (coalition views and all-party outputs) to the
`List Bool` batched-OT outcome type for outer query tuple `q`. -/
@[expose] def liftOTOutcome {spec : MultiOracleSpec} {sc : Schedule 2 spec} {Coins : Fin 2 → Type}
    {J : Finset (Fin 2)} (k L : ℕ) (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (res : ((s : J) → PartyView ((batchOTSpec k (BitString L)).Query ()) Coins sc s.val) ×
      ((s : Fin 2) → (batchOTSpec k (BitString L)).Answer () s)) :
    ((s : J) → PartyView ((batchOTSpec k (List Bool)).Query ()) Coins sc s.val) ×
      ((s : Fin 2) → (batchOTSpec k (List Bool)).Answer () s) :=
  (fun s => ⟨q s.val, (res.1 s).coins, (res.1 s).received⟩,
   fun i => batchOTAnswerFromFixed k L i (res.2 i))

/-- Real execution of `liftFixedLenBatchOT k L P` equals `P.realJoint` on the coerced query tuple
mapped by `liftOTOutcome`. -/
theorem realJoint_liftFixedLenBatchOT {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k L : ℕ)
    (P : Protocol 2 spec sc ((batchOTSpec k (BitString L)).Query ()) Coins
      ((batchOTSpec k (BitString L)).Answer ()))
    (W : MultiOracleWorld spec) (I : Finset (Fin 2))
    (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i) :
    (liftFixedLenBatchOT k L P).realJoint W I q =
      (P.realJoint W I (fun i => batchOTQueryToFixed k L i (q i))).map
        (liftOTOutcome k L q) := by
  simp only [Protocol.realJoint, Protocol.evalWith_eq, liftFixedLenBatchOT, liftOTOutcome,
    evalWith_mapStepsOutput, Steps.evalWith_mapState, Protocol.outputOfView,
    outputAt_mapStepsOutput, Steps.outputAt_mapState, pmf_norm]
  rfl

private theorem length_garblerOffer_of_hasTokenLength {Fn : Type} {G : Scheme Fn} {n : ℕ}
    {c : Params G} {L : ℕ} (hG : G.HasTokenLength n c.fn L) {gCoins : List Bool}
    (hg : gCoins.length = G.coins n c.fn) (j : Fin c.evaluatorLen) (b : Bool) :
    (garblerOffer G n c gCoins j b).length = L := by
  have he := hG _ (G.mem_support_eval_garble_iff.mpr ⟨gCoins, hg, rfl⟩)
  have hpos : 0 < 2 * G.inLen c.fn := by
    have hj : (j : ℕ) < G.inLen c.fn - c.garblerLen := j.isLt
    omega
  exact (BitString.length_listRow _ _ _).trans (he ▸ Nat.mul_div_cancel_left L hpos)

private theorem batchOTAnswerFromFixed_batchOTAnswer_of_len {k L : ℕ}
    (q : (i : Fin 2) → (batchOTSpec k (List Bool)).Query () i)
    (hq : ∀ j b, (q 0 j b).length = L) :
    (fun i => batchOTAnswerFromFixed k L i
        (batchOTAnswer (fun s => batchOTQueryToFixed k L s (q s)) i)) = batchOTAnswer q := by
  funext i
  fin_cases i
  · rfl
  · funext j
    exact BitString.ofFn_ofList (hq j (q 1 j))

end FixedLenAdapter

section Families

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- A fixed-length batched oblivious-transfer protocol family matching the transfer count
`(c n).evaluatorLen` and token length `msgLen n` of a uniform Yao parameter schedule `c`. -/
abbrev batchOTFamily (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc := sc₂
  In n _ := (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()
  Coins := Coins₂
  Out n _ := (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()
  protocol := OT

/-- One-sided Yao's protocol composed with a fixed-length batched-OT protocol family `OT` (adapted
to Yao's `List Bool` transfer round via `liftFixedLenBatchOT`). -/
noncomputable abbrev composedOneSidedFamily (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedOneSidedProtocol G n (c n)
    (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d))

/-- Two-output Yao's protocol composed with a fixed-length batched-OT protocol family `OT` (adapted
to Yao's `List Bool` transfer round via `liftFixedLenBatchOT`). -/
noncomputable abbrev composedFamily (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (schedule (c n))
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n))
  Out _ _ _ := List Bool
  protocol n d := composedProtocol G n (c n)
    (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d))

end Families

/-! ### Machine encodings -/

section Encodings

/-- Sender's view words in `batchOTFamily`: list of `(m₀, m₁)` pairs, encoded coins, and encoded
received transcript. -/
structure BatchOTSenderView where
  /-- The sender's offered message pairs. -/
  offers : List (List Bool × List Bool)
  /-- Encoded word of the sender's coins. -/
  coins : List Bool
  /-- Encoded word of the sender's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTSenderView`: `offers`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTSenderView : BatchOTSenderView where
  offers : (encList (encProd encBits encBits)), coins : encBits, received : encBits

/-- Receiver's view words in `batchOTFamily`: choice bits, encoded coins, and encoded received
transcript. -/
structure BatchOTReceiverView where
  /-- The receiver's choice bits. -/
  choices : List Bool
  /-- Encoded word of the receiver's coins. -/
  coins : List Bool
  /-- Encoded word of the receiver's received transcript. -/
  received : List Bool

/-- Encoding of `BatchOTReceiverView`: `choices`, `coins`, `received`, all but the last framed. -/
enc_structure encBatchOTReceiverView : BatchOTReceiverView where
  choices : encBits, coins : encBits, received : encBits

/-- Garbler's view words in `composedOneSidedFamily`: input bits, Yao coins, and encoded batched-OT
coins and received transcript. -/
structure ComposedOneSidedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedOneSidedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedOneSidedGarblerView : ComposedOneSidedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits

/-- Garbler's view words in `composedFamily`: `ComposedOneSidedGarblerView` plus the returned
output word. -/
structure ComposedGarblerView where
  /-- The garbler's input bits. -/
  input : List Bool
  /-- The garbler's garbling coins. -/
  coins : List Bool
  /-- Encoded word of the garbler's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the garbler's batched-OT received transcript. -/
  otRecv : List Bool
  /-- The output word received from the evaluator in the return round. -/
  output : List Bool

/-- Encoding of `ComposedGarblerView`: all fields in order, all but the last framed. -/
enc_structure encComposedGarblerView : ComposedGarblerView where
  input : encBits, coins : encBits, otCoins : encBits, otRecv : encBits, output : encBits

/-- Evaluator's view words in `composedOneSidedFamily` and `composedFamily`: input bits, garbler's
message fields, and encoded batched-OT coins and received transcript. -/
structure ComposedEvaluatorView where
  /-- The evaluator's input bits. -/
  input : List Bool
  /-- The garbled function `F`. -/
  fn : List Bool
  /-- The garbler's input tokens. -/
  garblerLabels : List (List Bool)
  /-- The decoding information `d`. -/
  decInfo : List Bool
  /-- Encoded word of the evaluator's batched-OT coins. -/
  otCoins : List Bool
  /-- Encoded word of the evaluator's batched-OT received transcript. -/
  otRecv : List Bool

/-- Encoding of `ComposedEvaluatorView`: all fields in order, all but the last framed. -/
enc_structure encComposedEvaluatorView : ComposedEvaluatorView where
  input : encBits, fn : encBits, garblerLabels : (encList encBits), decInfo : encBits,
  otCoins : encBits, otRecv : encBits

/-- Party representation types for `batchOTInputEncoding`. -/
abbrev BatchOTInputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (List (List Bool × List Bool)) (fun _ => List Bool) i

/-- Party representation types for `batchOTOutputEncoding`. -/
abbrev BatchOTOutputRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) Unit (fun _ => List (List Bool)) i

/-- Party representation types for `batchOTViewEncoding`. -/
abbrev BatchOTViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) BatchOTSenderView (fun _ => BatchOTReceiverView) i

/-- Party representation types for `composedOneSidedEncoding`'s views. -/
abbrev ComposedOneSidedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedOneSidedGarblerView
    (fun _ => ComposedEvaluatorView) i

/-- Party representation types for `composedEncoding`'s views. -/
abbrev ComposedViewRep : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) ComposedGarblerView
    (fun _ => ComposedEvaluatorView) i

private theorem pullScheduleReceived_refl_injective {spec : MultiOracleSpec}
    (sc : Schedule 2 spec) (i : Fin 2) :
    Function.Injective
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) sc (s := i) rfl) := by
  induction sc with
  | nil => intro ⟨⟩ ⟨⟩ _; rfl
  | cons r rest ih =>
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    cases r <;> exact Prod.ext ha (ih hb)

/-- Listing offered fixed-length `(m₀, m₁)` pairs determines a sender's batched-OT query. -/
private theorem batchOTFixedOffers_injective {k L : ℕ} :
    Function.Injective (fun (q : Fin k → Bool → BitString L) =>
      List.ofFn fun j => (List.ofFn (q j false), List.ofFn (q j true))) := fun _ _ h =>
  funext fun j => funext fun b =>
    let hj := congrFun (List.ofFn_injective h) j
    b.casesOn (List.ofFn_injective (congrArg Prod.fst hj))
      (List.ofFn_injective (congrArg Prod.snd hj))

/-- Listing received fixed-length tokens determines a receiver's batched-OT answer. -/
private theorem batchOTFixedAnswers_injective {k L : ℕ} :
    Function.Injective (fun (y : Fin k → BitString L) => List.ofFn fun j => List.ofFn (y j)) :=
  fun _ _ h => funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective h) j)

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Input encoding for `batchOTFamily`: list of fixed-length offered pairs for party `0`, choice
bits for party `1`. -/
@[expose] def batchOTInputEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ) :
    PartyEncoding Desc 2 fun n _ =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () where
  Rep := BatchOTInputRep
  enc i := Fin.cases (motive := fun i => BatchOTInputRep i ↪ List Bool)
    (encList (encProd encBits encBits)) (fun _ => encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () i ↪ BatchOTInputRep i)
    ⟨fun q => List.ofFn fun j => (List.ofFn (q j false), List.ofFn (q j true)), by
      exact batchOTFixedOffers_injective⟩
    (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) i

/-- Output encoding for `batchOTFamily`: `Unit` for party `0`, list of fixed-length received tokens
for party `1`. -/
@[expose] def batchOTOutputEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ) :
    PartyEncoding Desc 2 fun n _ =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () where
  Rep := BatchOTOutputRep
  enc i := Fin.cases (motive := fun i => BatchOTOutputRep i ↪ List Bool)
    encUnit (fun _ => encList encBits) i
  rep n _ i := Fin.cases
    (motive := fun i =>
      (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () i ↪ BatchOTOutputRep i)
    (Function.Embedding.refl Unit)
    (fun _ => ⟨fun y => List.ofFn fun j => List.ofFn (y j), by
      exact batchOTFixedAnswers_injective⟩) i

/-- View encoding for `batchOTFamily` from coin and received-transcript encodings `coinsOT` and
`recvOT`. -/
@[expose] noncomputable def batchOTViewEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    PartyEncoding Desc 2 fun n d i =>
      PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
        (sc₂ n d) i where
  Rep := BatchOTViewRep
  enc i := Fin.cases (motive := fun i => BatchOTViewRep i ↪ List Bool)
    encBatchOTSenderView (fun _ => encBatchOTReceiverView) i
  rep n d i := Fin.cases
    (motive := fun i => PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
        (Coins₂ n d) (sc₂ n d) i ↪ BatchOTViewRep i)
    ⟨fun v => ⟨List.ofFn fun j => (List.ofFn (v.input j false), List.ofFn (v.input j true)),
        coinsOT.enc 0 (coinsOT.rep n d 0 v.coins), recvOT.enc 0 (recvOT.rep n d 0 v.received)⟩, by
      rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
      obtain ⟨hx, hc, hr⟩ := BatchOTSenderView.mk.inj h
      exact PartyView.ext (batchOTFixedOffers_injective hx)
        ((coinsOT.rep n d 0).injective ((coinsOT.enc 0).injective hc))
        ((recvOT.rep n d 0).injective ((recvOT.enc 0).injective hr))⟩
    (Fin.cases (motive := fun j =>
        PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
          (Coins₂ n d) (sc₂ n d) j.succ ↪ BatchOTViewRep j.succ)
      ⟨fun v => ⟨List.ofFn v.input,
          coinsOT.enc 1 (coinsOT.rep n d 1 v.coins), recvOT.enc 1 (recvOT.rep n d 1 v.received)⟩, by
        rintro ⟨x₁, c₁, r₁⟩ ⟨x₂, c₂, r₂⟩ h
        obtain ⟨hx, hc, hr⟩ := BatchOTReceiverView.mk.inj h
        exact PartyView.ext (List.ofFn_injective hx)
          ((coinsOT.rep n d 1).injective ((coinsOT.enc 1).injective hc))
          ((recvOT.rep n d 1).injective ((recvOT.enc 1).injective hr))⟩
      fun k => k.elim0) i

/-- Machine encoding of `batchOTFamily c msgLen OT`. -/
@[expose] noncomputable def batchOTEncoding (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (batchOTFamily c msgLen OT).Encoding where
  desc := encDesc
  input := batchOTInputEncoding c msgLen
  output := batchOTOutputEncoding c msgLen
  view := batchOTViewEncoding c msgLen coinsOT recvOT

/-- View words for party `0` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedGarblerViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 0) :
    ComposedOneSidedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `1` in `composedOneSidedFamily`. -/
@[expose] noncomputable def composedOneSidedEvaluatorViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) 1) :
    ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- View words for party `0` in `composedFamily`. -/
@[expose] noncomputable def composedGarblerViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 0) : ComposedGarblerView :=
  let (gCoins, subCoins, _) := v.coins
  let (_, rest) := v.received
  let (otRecv, ret) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  let (yMsg, _) := ret
  ⟨List.ofFn v.input, gCoins, coinsOT.enc 0 (coinsOT.rep n d 0 (subCoins 0 rfl)),
    recvOT.enc 0 (recvOT.rep n d 0
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv)),
    yMsg rfl⟩

/-- View words for party `1` in `composedFamily`. -/
@[expose] noncomputable def composedEvaluatorViewWords (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (v : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
      (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) 1) : ComposedEvaluatorView :=
  let (_, subCoins, _) := v.coins
  let (msgFn, rest) := v.received
  let msg := msgFn rfl
  let (otRecv, _) := Schedule.Received.split (sc₁ := (sc₂ n d).map
    (Round.embed (Function.Embedding.refl (Fin 2)))) rest
  ⟨List.ofFn v.input, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (subCoins 1 rfl)),
    recvOT.enc 1 (recvOT.rep n d 1
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl otRecv))⟩

/-- Shared extensionality lemma for composed Yao party views (one-sided and two-output). -/
private theorem composedView_ext {c : ℕ → Params G} {n : ℕ} {d : Desc} {i : Fin 2}
    {scTail : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {v₁ v₂ : PartyView (Input (c n))
      (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins
        (.message 0 1 Message :: .oracle () (Function.Embedding.refl (Fin 2)) :: scTail))
      (Schedule.compose (fun _ => sc₂ n d)
        (.message 0 1 Message :: .oracle () (Function.Embedding.refl (Fin 2)) :: scTail)) i}
    (hx : v₁.input = v₂.input) (hc : v₁.coins.1 = v₂.coins.1)
    (hsc : coinsOT.enc i (coinsOT.rep n d i (v₁.coins.2.1 i rfl)) =
      coinsOT.enc i (coinsOT.rep n d i (v₂.coins.2.1 i rfl)))
    (hsub : v₁.coins.2.2 = v₂.coins.2.2) (hm : v₁.received.1 = v₂.received.1)
    (hrec : recvOT.enc i (recvOT.rep n d i
        (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
          (Schedule.Received.split (sc₁ := (sc₂ n d).map
            (Round.embed (Function.Embedding.refl (Fin 2)))) v₁.received.2).1)) =
      recvOT.enc i (recvOT.rep n d i
        (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
          (Schedule.Received.split (sc₁ := (sc₂ n d).map
            (Round.embed (Function.Embedding.refl (Fin 2)))) v₂.received.2).1)))
    (hrest : (Schedule.Received.split (sc₁ := (sc₂ n d).map
        (Round.embed (Function.Embedding.refl (Fin 2)))) v₁.received.2).2 =
      (Schedule.Received.split (sc₁ := (sc₂ n d).map
        (Round.embed (Function.Embedding.refl (Fin 2)))) v₂.received.2).2) :
    v₁ = v₂ := by
  refine PartyView.ext hx
    (Prod.ext hc (Prod.ext (by
      funext s hs
      subst hs
      exact (coinsOT.rep n d s).injective ((coinsOT.enc s).injective hsc)) hsub))
    (Prod.ext hm ?_)
  rw [← Schedule.Received.append_split v₁.received.2,
    ← Schedule.Received.append_split v₂.received.2]
  exact congrArg (fun p => p.1.append p.2) (Prod.ext
    (pullScheduleReceived_refl_injective (sc₂ n d) i
      ((recvOT.rep n d i).injective ((recvOT.enc i).injective hrec))) hrest)

/-- Injectivity of `composedOneSidedGarblerViewWords`. -/
private theorem composedOneSidedGarblerViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedOneSidedGarblerViewWords c coinsOT recvOT n d) := by
  intro _ _ h
  obtain ⟨hx, hc, hsc, hrec⟩ := ComposedOneSidedGarblerView.mk.inj h
  exact composedView_ext (List.ofFn_injective hx) hc hsc rfl
    (Round.received_message_eq_of_ne (by decide) _ _) hrec rfl

/-- Injectivity of `composedOneSidedEvaluatorViewWords`. -/
private theorem composedOneSidedEvaluatorViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedOneSidedEvaluatorViewWords c coinsOT recvOT n d) := by
  intro _ _ h
  obtain ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  exact composedView_ext (List.ofFn_injective hx) rfl hsc rfl
    (Round.received_message_ext fun _ => Message.ext hfn hlab hdec) hrec rfl

/-- Injectivity of `composedGarblerViewWords`. -/
private theorem composedGarblerViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedGarblerViewWords c coinsOT recvOT n d) := by
  intro _ _ h
  obtain ⟨hx, hc, hsc, hrec, hy⟩ := ComposedGarblerView.mk.inj h
  exact composedView_ext (List.ofFn_injective hx) hc hsc rfl
    (Round.received_message_eq_of_ne (by decide) _ _) hrec
    (Prod.ext (Round.received_message_ext fun _ => hy) rfl)

/-- Injectivity of `composedEvaluatorViewWords`. -/
private theorem composedEvaluatorViewWords_injective (c : ℕ → Params G)
    (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc) :
    Function.Injective (composedEvaluatorViewWords c coinsOT recvOT n d) := by
  intro _ _ h
  obtain ⟨hx, hfn, hlab, hdec, hsc, hrec⟩ := ComposedEvaluatorView.mk.inj h
  exact composedView_ext (List.ofFn_injective hx) rfl hsc rfl
    (Round.received_message_ext fun _ => Message.ext hfn hlab hdec) hrec
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)

/-- Machine encoding of `composedOneSidedFamily G c msgLen OT`. -/
@[expose] noncomputable def composedOneSidedEncoding (G : Scheme Fn) (c : ℕ → Params G)
    (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedOneSidedFamily G c msgLen OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedOneSidedViewRep
      enc i := Fin.cases (motive := fun i => ComposedOneSidedViewRep i ↪ List Bool)
        encComposedOneSidedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) i ↪
          ComposedOneSidedViewRep i)
        ⟨composedOneSidedGarblerViewWords c coinsOT recvOT n d, by
          exact composedOneSidedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule (c n))) j.succ ↪
            ComposedOneSidedViewRep j.succ)
          ⟨composedOneSidedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedOneSidedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

/-- Machine encoding of `composedFamily G c msgLen OT`. -/
@[expose] noncomputable def composedEncoding (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) :
    (composedFamily G c msgLen OT).Encoding where
  desc := encDesc
  input :=
    { Rep := (inputEncoding G).Rep
      enc := (inputEncoding G).enc
      rep := fun n _ => (inputEncoding G).rep n (c n) }
  output :=
    { Rep := (outputEncoding G).Rep
      enc := (outputEncoding G).enc
      rep := fun n _ => (outputEncoding G).rep n (c n) }
  view :=
    { Rep := ComposedViewRep
      enc i := Fin.cases (motive := fun i => ComposedViewRep i ↪ List Bool)
        encComposedGarblerView (fun _ => encComposedEvaluatorView) i
      rep n d i := Fin.cases
        (motive := fun i => PartyView (Input (c n))
            (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
            (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) i ↪ ComposedViewRep i)
        ⟨composedGarblerViewWords c coinsOT recvOT n d, by
          exact composedGarblerViewWords_injective c coinsOT recvOT n d⟩
        (Fin.cases (motive := fun j => PartyView (Input (c n))
              (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule (c n)))
              (Schedule.compose (fun _ => sc₂ n d) (schedule (c n))) j.succ ↪
            ComposedViewRep j.succ)
          ⟨composedEvaluatorViewWords c coinsOT recvOT n d, by
            exact composedEvaluatorViewWords_injective c coinsOT recvOT n d⟩
          fun k => k.elim0) i }

end Encodings

/-! ### Explicit batched-OT transfer environments and uniform PPT certificates -/

section TransferReductions

/-- Saved state passed between the choosing and guessing stages of `oneSidedTransferEnv` and
`transferEnv`: the outer environment's state, both parties' input words, the garbler's coins, and
the garbler's message fields. -/
private structure TransferEnvState where
  envState : List Bool
  garblerInput : List Bool
  evaluatorInput : List Bool
  garblerCoins : List Bool
  msgFn : List Bool
  msgLabels : List (List Bool)
  msgDecInfo : List Bool

/-- Encoding and total polynomial-time decoder for `TransferEnvState`. -/
private dec_structure encTransferEnvState transferEnvStateDecoder : TransferEnvState where
  envState : Decoder.bits,
  garblerInput : Decoder.bits,
  evaluatorInput : Decoder.bits,
  garblerCoins : Decoder.bits,
  msgFn : Decoder.bits,
  msgLabels : (Decoder.list Decoder.bits),
  msgDecInfo : Decoder.bits

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Input tuple rebuilt from decoded `TransferEnvState` bit strings. -/
private def inputOfState (c : Params G) (st : TransferEnvState) : (i : Fin 2) → Input c i :=
  fun i => Fin.cases (motive := fun i => Input c i)
    (BitString.ofList c.garblerLen st.garblerInput)
    (fun _ => BitString.ofList c.evaluatorLen st.evaluatorInput) i

/-- **Uniform batched-OT reduction for `composedOneSidedFamily`**: lifts an environment `Z` for any
coalition `I : Finset (Fin 2)` to an environment against fixed-length `batchOTFamily c msgLen OT`.
Its choosing stage runs `Z.choose`, draws the garbler's coins, computes `transferQueries` coerced to
`BitString (msgLen n)`, and saves the inputs, coins, and garbler message in `encTransferEnvState`;
its guessing stage decodes that state, converts the receiver's `BitString (msgLen n)` OT answers to
`List Bool`, computes the evaluator's output, reassembles the composed views, and runs `Z.guess`. -/
noncomputable def oneSidedTransferEnv (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (I : Finset (Fin 2)) {setup : ℕ → PMF Desc}
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I where
  choose n d hd := do
    let ch ← Z.choose n d hd
    let gCoins ← BitString.sampleList (G.coins n (c n).fn)
    let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
    return ⟨fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) ch.inputs (coinTuple gCoins) i),
      encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0), List.ofFn (ch.inputs 1),
        gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩
  guess n d st r :=
    let s := transferEnvStateDecoder.decode st
    let x := inputOfState (c n) s
    let msg : Message := ⟨s.msgFn, s.msgLabels, s.msgDecInfo⟩
    let y := evaluatorOutput G msg (fun j => List.ofFn (r.2 1 j))
    let otSub : (t : subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
          (Coins₂ n d) (sc₂ n d) t.val :=
      fun t => r.1 ⟨t.val, mem_subCoalition.1 t.property⟩
    Z.guess n d s.envState
      (fun i : I =>
        ⟨x i.val,
          (coinTuple s.garblerCoins i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun t => (otSub t).coins) i,
              ())),
          (Round.deliverMessage (spec := spec₂ n d) (sender := 0) (receiver := 1) msg i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun t => (otSub t).received) i).append ())⟩,
        oneSidedOutputs y)

/-- **Uniform batched-OT reduction for `composedFamily`**: two-output twin of
`oneSidedTransferEnv`, additionally delivering the decoded output `y` to party `0` in the return
round and passing `fun _ => y` as both parties' outputs. -/
noncomputable def transferEnv (G : Scheme Fn) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (I : Finset (Fin 2)) {setup : ℕ → PMF Desc}
    (Z : Environment (composedFamily G c msgLen OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I where
  choose n d hd := do
    let ch ← Z.choose n d hd
    let gCoins ← BitString.sampleList (G.coins n (c n).fn)
    let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
    return ⟨fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) ch.inputs (coinTuple gCoins) i),
      encTransferEnvState ⟨ch.state, List.ofFn (ch.inputs 0), List.ofFn (ch.inputs 1),
        gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩
  guess n d st r :=
    let s := transferEnvStateDecoder.decode st
    let x := inputOfState (c n) s
    let msg : Message := ⟨s.msgFn, s.msgLabels, s.msgDecInfo⟩
    let y := evaluatorOutput G msg (fun j => List.ofFn (r.2 1 j))
    let otSub : (t : subCoalition (Function.Embedding.refl (Fin 2)) I) →
        PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
          (Coins₂ n d) (sc₂ n d) t.val :=
      fun t => r.1 ⟨t.val, mem_subCoalition.1 t.property⟩
    Z.guess n d s.envState
      (fun i : I =>
        ⟨x i.val,
          (coinTuple s.garblerCoins i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun t => (otSub t).coins) i,
              ())),
          (Round.deliverMessage (spec := spec₂ n d) (sender := 0) (receiver := 1) msg i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun t => (otSub t).received) i).append
              (Round.deliverMessage (spec := spec₂ n d) (sender := 1) (receiver := 0) y i.val,
                ()))⟩,
        fun _ => y)

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime encTransferEnvState_mk_polyTime
  encTransferEnvState_envState_polyTime encTransferEnvState_garblerInput_polyTime
  encTransferEnvState_evaluatorInput_polyTime encTransferEnvState_garblerCoins_polyTime
  encTransferEnvState_msgFn_polyTime encTransferEnvState_msgLabels_polyTime
  encTransferEnvState_msgDecInfo_polyTime encBatchOTSenderView_coins_polyTime
  encBatchOTSenderView_received_polyTime encComposedOneSidedGarblerView_mk_polyTime
  encComposedOneSidedGarblerView_input_polyTime encComposedOneSidedGarblerView_coins_polyTime
  encComposedOneSidedGarblerView_otCoins_polyTime encComposedOneSidedGarblerView_otRecv_polyTime
  encComposedGarblerView_mk_polyTime

/-- Compute `(garblerLabels, offerPairs)` directly on word inputs. -/
def garblerMsgAndOffers (g : Scheme.Garbled) (N glen k : ℕ) (x₀ : List Bool) :
    List (List Bool) × List (List Bool × List Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun j =>
     (projectiveToken g.encInfo N (glen + j) false,
      projectiveToken g.encInfo N (glen + j) true))

/-- `garblerMsgAndOffers` is computable in polynomial time from encoded garbled circuit,
dimensions, and garbler input word. -/
@[local fun_prop]
theorem garblerMsgAndOffers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Scheme.Garbled} {N glen k : γ → ℕ} {x₀ : γ → List Bool}
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hx₀ : ComputableInPolyTime x₀ enc encBits) :
    ComputableInPolyTime (fun a => garblerMsgAndOffers (g a) (N a) (glen a) (k a) (x₀ a)) enc
      (encProd (encList encBits) (encList (encProd encBits encBits))) := by
  have hproj : ComputableInPolyTime
      (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
      (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
    polytime [projectiveToken]
  realize_ppt [garblerMsgAndOffers]

private theorem garblerMsgAndOffers_snd (n : ℕ) (c : Params G) (x₀ : List Bool)
    (gCoins : List Bool) :
    (garblerMsgAndOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen x₀).2 =
      List.ofFn fun j =>
        (garblerOffer G n c gCoins j false, garblerOffer G n c gCoins j true) :=
  List.ext_getElem (by simp [garblerMsgAndOffers]) fun j h₁ _ => by
    simp [garblerMsgAndOffers, garblerOffer]

/-- `garblerMsgAndOffers` on `List.ofFn x₀` agrees with `garblerMessage` labels and `garblerOffer`
pairs. -/
theorem garblerMsgAndOffers_ofFn (n : ℕ) (c : Params G) (x₀ : BitString c.garblerLen)
    (gCoins : List Bool) :
    garblerMsgAndOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen
        (List.ofFn x₀) =
      ((garblerMessage G n c x₀ gCoins).labels,
        List.ofFn fun j =>
          (garblerOffer G n c gCoins j false, garblerOffer G n c gCoins j true)) :=
  Prod.ext (List.ext_getElem (by simp [garblerMsgAndOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [garblerMsgAndOffers] using h₁
      simp [garblerMsgAndOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (garblerMsgAndOffers_snd n c (List.ofFn x₀) gCoins)

/-- Compute `(garblerLabels, fixedLenOfferPairs)` directly on word inputs, coercing each offered
token to length `L` via `BitString.ofList L`. -/
def garblerMsgAndFixedOffers (g : Scheme.Garbled) (N glen k L : ℕ) (x₀ : List Bool) :
    List (List Bool) × List (List Bool × List Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun j =>
     (List.ofFn (BitString.ofList L (projectiveToken g.encInfo N (glen + j) false)),
      List.ofFn (BitString.ofList L (projectiveToken g.encInfo N (glen + j) true))))

/-- `garblerMsgAndFixedOffers` is computable in polynomial time from encoded garbled circuit,
dimensions, token length, and garbler input word. -/
@[local fun_prop]
theorem garblerMsgAndFixedOffers_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Scheme.Garbled} {N glen k L : γ → ℕ} {x₀ : γ → List Bool}
    (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hx₀ : ComputableInPolyTime x₀ enc encBits) :
    ComputableInPolyTime (fun a => garblerMsgAndFixedOffers (g a) (N a) (glen a) (k a) (L a) (x₀ a))
      enc (encProd (encList encBits) (encList (encProd encBits encBits))) := by
  have hproj : ComputableInPolyTime
      (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
      (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
    polytime [projectiveToken]
  have hfix : ComputableInPolyTime
      (fun (L, w) => List.ofFn (BitString.ofList L w)) (encProd encUnary encBits) encBits := by
    simp_rw [← BitString.listRow_zero]
    realize_ppt
  realize_ppt [garblerMsgAndFixedOffers]

private theorem garblerMsgAndFixedOffers_snd (n : ℕ) (c : Params G) (L : ℕ) (x₀ : List Bool)
    (gCoins : List Bool) :
    (garblerMsgAndFixedOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen L
        x₀).2 =
      List.ofFn fun j =>
        (List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j false)),
         List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j true))) :=
  List.ext_getElem (by simp [garblerMsgAndFixedOffers]) fun j h₁ _ => by
    simp [garblerMsgAndFixedOffers, garblerOffer]

/-- `garblerMsgAndFixedOffers` on `List.ofFn x₀` agrees with `garblerMessage` labels and
fixed-length `garblerOffer` pairs. -/
theorem garblerMsgAndFixedOffers_ofFn (n : ℕ) (c : Params G) (L : ℕ) (x₀ : BitString c.garblerLen)
    (gCoins : List Bool) :
    garblerMsgAndFixedOffers (G.gb n c.fn gCoins) (G.inLen c.fn) c.garblerLen c.evaluatorLen L
        (List.ofFn x₀) =
      ((garblerMessage G n c x₀ gCoins).labels,
        List.ofFn fun j =>
          (List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j false)),
           List.ofFn (BitString.ofList L (garblerOffer G n c gCoins j true)))) :=
  Prod.ext (List.ext_getElem (by simp [garblerMsgAndFixedOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [garblerMsgAndFixedOffers] using h₁
      simp [garblerMsgAndFixedOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (garblerMsgAndFixedOffers_snd n c L (List.ofFn x₀) gCoins)

/-- Assemble party input representations for `batchOTInputEncoding`. -/
private def batchOTInputRepOf (offers : List (List Bool × List Bool)) (choices : List Bool)
    (i : Fin 2) : BatchOTInputRep i :=
  Fin.cases (motive := BatchOTInputRep) offers (fun _ => choices) i

/-- Shared PPT proof for the choosing stage of `oneSidedTransferEnv` and `transferEnv`. -/
private theorem isPPT_transferEnv_choose {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {setup : ℕ → PMF Desc} {α : ℕ → Desc → Type}
    {inputs : ∀ n d, α n d → (i : Fin 2) → Input (c n) i} {state : ∀ n d, α n d → List Bool}
    {chooseZ : (n : ℕ) → (d : Desc) → d ∈ (setup n).support → ProbComp (α n d)}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hchoose : IsPPTOn (encSupportedDesc (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT
      recvOT) setup) (encProd (encDPi (inputEncoding G).enc) encBits)
      fun p => (fun ch => ((fun i => (inputEncoding G).rep p.val.1 (c p.val.1) i
        (inputs p.val.1 p.val.2 ch i)), state p.val.1 p.val.2 ch)) <$>
        chooseZ p.val.1 p.val.2 p.property) :
    IsPPTOn (encSupportedDesc (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT) setup)
      (encProd (encDPi (batchOTInputEncoding c msgLen).enc) encBits)
      fun p =>
        (fun ch : InputChoice (batchOTFamily c msgLen OT) p.val.1 p.val.2 =>
          ((fun i => (batchOTInputEncoding c msgLen).rep p.val.1 p.val.2 i (ch.inputs i)),
            ch.state)) <$>
          (do
            let ch ← chooseZ p.val.1 p.val.2 p.property
            let gCoins ← BitString.sampleList (G.coins p.val.1 (c p.val.1).fn)
            let msg := garblerMessage G p.val.1 (c p.val.1) (inputs p.val.1 p.val.2 ch 0) gCoins
            return ⟨fun i => batchOTQueryToFixed (c p.val.1).evaluatorLen (msgLen p.val.1) i
                (transferQueries p.val.1 (c p.val.1) (inputs p.val.1 p.val.2 ch)
                  (coinTuple gCoins) i),
              encTransferEnvState ⟨state p.val.1 p.val.2 ch,
                List.ofFn (inputs p.val.1 p.val.2 ch 0),
                List.ofFn (inputs p.val.1 p.val.2 ch 1),
                gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩) := by
  let encSD := encSupportedDesc (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT) setup
  let E_arg := encProd (encProd encSD
    (encProd (encDPi (inputEncoding G).enc) encBits)) encBits
  have _ : ComputableInPolyTime
      (fun p : SupportedDesc (batchOTFamily c msgLen OT) setup => p.val) encSD
      (encProd encUnary encDesc) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have := heff.gb
  have := heff.inLen
  have := heff.coins
  have hc_arg : ComputableInPolyTime (fun a => c a.1.1.val.1) E_arg (encParams encFn) := by
    polytime
  have hel_arg := encParams_evaluatorLen_polyTime hc_arg heff.inLen
  have hx0_arg : ComputableInPolyTime (fun a => a.1.2.1 0) E_arg encBits := by polytime
  have hx1_arg : ComputableInPolyTime (fun a => a.1.2.1 1) E_arg encBits := by polytime
  have hrep : ComputableInPolyTime
      (fun a => batchOTInputRepOf (garblerMsgAndFixedOffers (G.gb a.1.1.val.1 (c a.1.1.val.1).fn
          a.2) (G.inLen (c a.1.1.val.1).fn) (c a.1.1.val.1).garblerLen (c a.1.1.val.1).evaluatorLen
          (msgLen a.1.1.val.1) (a.1.2.1 0)).2
        (a.1.2.1 1)) E_arg (encDPi (batchOTInputEncoding (Desc := Desc) c msgLen).enc) :=
    ComputableInPolyTime.dpi fun i => by
      fin_cases i
      · change ComputableInPolyTime (fun a => (garblerMsgAndFixedOffers _ _ _ _ _ _).2) _ _
        polytime
      · exact hx1_arg
  have hst : ComputableInPolyTime (fun a =>
        let g := G.gb a.1.1.val.1 (c a.1.1.val.1).fn a.2
        let mo := garblerMsgAndFixedOffers g (G.inLen (c a.1.1.val.1).fn)
          (c a.1.1.val.1).garblerLen (c a.1.1.val.1).evaluatorLen (msgLen a.1.1.val.1) (a.1.2.1 0)
        (⟨a.1.2.2, a.1.2.1 0, a.1.2.1 1, a.2, g.fn, mo.1, g.decInfo⟩ : TransferEnvState))
      E_arg encTransferEnvState := by polytime
  have hcoins : IsPPTOn (encProd encSD
      (encProd (encDPi (inputEncoding G).enc) encBits)) encBits
      (fun a => BitString.sampleList (G.coins a.1.val.1 (c a.1.val.1).fn)) :=
    isPPTOn_sampleList.preprocess (by polytime)
  refine ((hchoose.bind_pair (hcoins.map_pair .id')).map
    (hrep.prod hst.encoding_comp)).congr fun ⟨⟨n, d⟩, hd⟩ => ?_
  simp only [batchOTInputEncoding, inputEncoding, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun gCoins => ?_))
  have hmo := garblerMsgAndFixedOffers_ofFn n (c n) (msgLen n) (inputs n d ch 0) gCoins
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i
    · exact congrArg Prod.snd hmo
    · rfl
  · exact congrArg (fun ls => encTransferEnvState ⟨state n d ch, List.ofFn (inputs n d ch 0),
        List.ofFn (inputs n d ch 1), gCoins, (G.gb n (c n).fn gCoins).fn, ls,
        (G.gb n (c n).fn gCoins).decInfo⟩) (congrArg Prod.fst hmo)

/-- Helper computing the decoded output word `y` from `GuessInput (batchOTFamily c msgLen OT) I`. -/
private noncomputable def evalOutputFromGuess {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} (x : GuessInput (batchOTFamily c msgLen OT) I) : List Bool :=
  let s := transferEnvStateDecoder.decode x.state
  (G.decode s.msgDecInfo (G.evalGarbled s.msgFn
    (s.msgLabels ++ List.ofFn fun j => List.ofFn (x.outputs 1 j)).flatten)).getD []

private theorem evalOutputFromGuess_polyTime {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    (heff : G.IsEfficient encFn) :
    ComputableInPolyTime (evalOutputFromGuess (G := G) (c := c) (msgLen := msgLen) (OT := OT)
        (I := I))
      (encGuessInput (batchOTEncoding c msgLen encDesc coinsOT recvOT)) encBits := by
  let E := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E .id')
  have hot1 : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c msgLen OT) I =>
      List.ofFn fun j => List.ofFn (x.outputs 1 j)) (encGuessInput E) (encList encBits) :=
    E.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := I) E .id') 1
  have := heff.decode
  have := heff.evalGarbled
  have := (ComputableInDegree.listAppend encBits).computableInPolyTime
  have := (ComputableInDegree.optionGetD encBits []).computableInPolyTime
  have hflat : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c msgLen OT) I =>
      ((transferEnvStateDecoder.decode x.state).msgLabels ++
        List.ofFn fun j => List.ofFn (x.outputs 1 j)).flatten)
      (encGuessInput E) encBits :=
    ComputableInPolyTime.bitsFlatten (by polytime)
  polytime [evalOutputFromGuess]

/-- Truncate-or-pad a computed word to a computed length via `BitString.ofList`. -/
private theorem ofFn_ofList_polyTime {γ : Type} {enc : γ ↪ List Bool} {len : γ → ℕ}
    {w : γ → List Bool} (hlen : ComputableInPolyTime len enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (BitString.ofList (len a) (w a))) enc encBits :=
  (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw
    ((ComputableInPolyTime.bitsReplicate false).comp hlen)) hlen).of_enc_eq
    fun a => congrArg encBits (BitString.ofFn_ofList_eq_take (len a) (w a))

/-- Shared evaluator-view word record built from a batched-OT `GuessInput`. -/
private noncomputable def evaluatorViewFromGuess {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (h1 : (1 : Fin 2) ∈ I) (x : GuessInput (batchOTFamily c msgLen OT) I) :
    ComposedEvaluatorView :=
  let s := transferEnvStateDecoder.decode x.state
  ⟨List.ofFn (BitString.ofList (c x.secParam).evaluatorLen s.evaluatorInput),
    s.msgFn, s.msgLabels, s.msgDecInfo,
    coinsOT.enc 1 (coinsOT.rep x.secParam x.desc 1 (x.views ⟨1, h1⟩).coins),
    recvOT.enc 1 (recvOT.rep x.secParam x.desc 1 (x.views ⟨1, h1⟩).received)⟩

/-- Encoding equality reducing `pullScheduleReceived ∘ pushScheduleReceivedRestrict` for any
coalition `I` and member `i ∈ I`. -/
private theorem enc_recvOT_pull_push {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (n : ℕ) (d : Desc)
    (I : Finset (Fin 2))
    (views : (i : I) → PartyView
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
      (Coins₂ n d) (sc₂ n d) i.val)
    (i : Fin 2) (hi : i ∈ I) :
    recvOT.enc i (recvOT.rep n d i
      (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
          (fun t => (views ⟨t.val, mem_subCoalition.1 t.property⟩).received) ⟨i, hi⟩))) =
      recvOT.enc i (recvOT.rep n d i (views ⟨i, hi⟩).received) :=
  congrArg (fun r => recvOT.enc i (recvOT.rep n d i r))
    (pullScheduleReceived_pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
      (sc₂ n d) (fun t => (views ⟨t.val, mem_subCoalition.1 t.property⟩).received) (s := i) hi)

/-- Shared garbler base-view builder for `isPPT_oneSidedTransferEnv` and `isPPT_transferEnv`. -/
private noncomputable def garblerViewBaseFromGuess {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (h0 : (0 : Fin 2) ∈ I) (x : GuessInput (batchOTFamily c msgLen OT) I) :
    ComposedOneSidedGarblerView :=
  let s := transferEnvStateDecoder.decode x.state
  ⟨List.ofFn (BitString.ofList (c x.secParam).garblerLen s.garblerInput), s.garblerCoins,
    coinsOT.enc 0 (coinsOT.rep x.secParam x.desc 0 (x.views ⟨0, h0⟩).coins),
    recvOT.enc 0 (recvOT.rep x.secParam x.desc 0 (x.views ⟨0, h0⟩).received)⟩

/-- Shared PPT proof for the guessing stage of `oneSidedTransferEnv` and `transferEnv`. -/
private theorem isPPT_transferEnv_guess_composed {P : ProtocolFamily 2} {encFn : Fn ↪ List Bool}
    {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {spec₂ : ℕ → P.Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : P.Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : P.Desc) → Fin 2 → Type}
    {OT : (n : ℕ) → (d : P.Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} {coinsOT : PartyEncoding P.Desc 2 Coins₂}
    {recvOT : PartyEncoding P.Desc 2 fun n d i => (sc₂ n d).Received i}
    {E_c : P.Encoding} {setup : ℕ → PMF P.Desc} {Z : Environment P setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hZ : IsPPTOn (encGuessInput E_c) encBool
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs))
    {viewsOf : (x : GuessInput (batchOTFamily c msgLen OT) I) → (i : I) →
      PartyView (P.In x.secParam x.desc) (P.Coins x.secParam x.desc) (P.sc x.secParam x.desc) i.val}
    {outsOf : (x : GuessInput (batchOTFamily c msgLen OT) I) →
      (i : Fin 2) → P.Out x.secParam x.desc i}
    (gOf : ComposedOneSidedGarblerView × List Bool → E_c.view.Rep 0)
    (hgOf : ComputableInPolyTime gOf (encProd encComposedOneSidedGarblerView encBits)
      (E_c.view.enc 0))
    (eOf : ComposedEvaluatorView → E_c.view.Rep 1)
    (heOf : ComputableInPolyTime eOf encComposedEvaluatorView (E_c.view.enc 1))
    (outOf : List Bool → (i : Fin 2) → E_c.output.Rep i)
    (houtOf : ComputableInPolyTime outOf encBits (encDPi E_c.output.enc))
    (houtEq : ∀ x, E_c.output.encAll x.secParam x.desc (outsOf x) =
      encDPi E_c.output.enc (outOf (evalOutputFromGuess x)))
    (hgEq : ∀ x h0, gOf (garblerViewBaseFromGuess coinsOT recvOT h0 x, evalOutputFromGuess x) =
      E_c.view.rep x.secParam x.desc 0 (viewsOf x ⟨0, h0⟩))
    (heEq : ∀ x h1, eOf (evaluatorViewFromGuess coinsOT recvOT h1 x) =
      E_c.view.rep x.secParam x.desc 1 (viewsOf x ⟨1, h1⟩)) :
    IsPPTOn (encGuessInput (batchOTEncoding c msgLen E_c.desc coinsOT recvOT)) encBool
      fun x => Z.guess x.secParam x.desc (transferEnvStateDecoder.decode x.state).envState
        (viewsOf x, outsOf x) := by
  let E_ot := batchOTEncoding (OT := OT) c msgLen E_c.desc coinsOT recvOT
  obtain ⟨W, hW, hWeq⟩ := hZ.exists_bool_factor (encGuessInput_apply (I := I) E_c)
  have hsec := encGuessInput_secParam_polyTime (I := I) E_ot .id'
  have hdesc := encGuessInput_desc_polyTime (I := I) E_ot .id'
  have hst := transferEnvStateDecoder.computableInPolyTime.comp
    (encGuessInput_state_polyTime (I := I) E_ot .id')
  have hy := evalOutputFromGuess_polyTime (G := G) (c := c) (msgLen := msgLen) (OT := OT) (I := I)
    (encDesc := E_c.desc) (coinsOT := coinsOT) (recvOT := recvOT) heff
  let viewRep : (x : GuessInput (batchOTFamily c msgLen OT) I) → (i : I) → E_c.view.Rep i :=
    fun x i => Fin.cases (motive := fun j => j ∈ I → E_c.view.Rep j)
      (fun h0 => gOf (garblerViewBaseFromGuess coinsOT recvOT h0 x, evalOutputFromGuess x))
      (Fin.cases (motive := fun k => k.succ ∈ I → E_c.view.Rep k.succ)
        (fun h1 => eOf (evaluatorViewFromGuess coinsOT recvOT h1 x)) (fun k => k.elim0))
      i.val i.property
  have hv (p : Fin 2) (hp : p ∈ I) := E_ot.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := I) E_ot .id') ⟨p, hp⟩
  have hviews : ComputableInPolyTime viewRep (encGuessInput E_ot)
      (encDPi fun i : I => E_c.view.enc i) :=
    ComputableInPolyTime.dpi fun ⟨j, hj⟩ => by
      fin_cases j
      · have hg : ComputableInPolyTime (garblerViewBaseFromGuess coinsOT recvOT hj)
            (encGuessInput E_ot) encComposedOneSidedGarblerView :=
          encComposedOneSidedGarblerView_mk_polyTime
            (ofFn_ofList_polyTime (encParams_garblerLen_polyTime (hc.comp hsec))
              (encTransferEnvState_garblerInput_polyTime hst))
            (encTransferEnvState_garblerCoins_polyTime hst)
            (encBatchOTSenderView_coins_polyTime (hv 0 hj))
            (encBatchOTSenderView_received_polyTime (hv 0 hj))
        exact hgOf.comp (hg.prod hy)
      · have he : ComputableInPolyTime (evaluatorViewFromGuess coinsOT recvOT hj)
            (encGuessInput E_ot) encComposedEvaluatorView :=
          encComposedEvaluatorView_mk_polyTime
            (ofFn_ofList_polyTime (encParams_evaluatorLen_polyTime (hc.comp hsec) heff.inLen)
              (encTransferEnvState_evaluatorInput_polyTime hst))
            (encTransferEnvState_msgFn_polyTime hst) (encTransferEnvState_msgLabels_polyTime hst)
            (encTransferEnvState_msgDecInfo_polyTime hst)
            (encBatchOTReceiverView_coins_polyTime (hv 1 hj))
            (encBatchOTReceiverView_received_polyTime (hv 1 hj))
        exact heOf.comp he
  have hvenc := hviews.encoding_comp
  have houts := (houtOf.comp hy).encoding_comp
  have hprep : ComputableInPolyTime (fun x : GuessInput (batchOTFamily c msgLen OT) I =>
        (x.secParam, x.desc, (transferEnvStateDecoder.decode x.state).envState,
          encDPi (fun i : I => E_c.view.enc i) (viewRep x),
          encDPi E_c.output.enc (outOf (evalOutputFromGuess x))))
      (encGuessInput E_ot) (encGuessInputFields (P := P) E_c) := by polytime
  refine (hW.preprocess hprep).congr fun x => ?_
  refine congrArg ProbComp.eval
    (Eq.trans (congrArg W ?_) (hWeq ⟨x.secParam, x.desc,
      (transferEnvStateDecoder.decode x.state).envState, viewsOf x, outsOf x⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (houtEq x).symm)))
  refine congrArg (encDPi fun i : I => E_c.view.enc i) (funext (f := viewRep x)
    (g := fun i => E_c.view.rep x.secParam x.desc i (viewsOf x i)) fun ⟨j, hj⟩ => ?_)
  fin_cases j
  · exact hgEq x hj
  · exact heEq x hj

/-- **Uniform strict-PPT certificate for `oneSidedTransferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z`
is PPT for `composedOneSidedEncoding`. -/
theorem isPPT_oneSidedTransferEnv {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {setup : ℕ → PMF Desc} {Z : Environment (composedOneSidedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    (oneSidedTransferEnv G c msgLen OT I Z).IsPPT
      (batchOTEncoding c msgLen encDesc coinsOT recvOT) where
  choose := isPPT_transferEnv_choose (coinsOT := coinsOT) (recvOT := recvOT) heff hc hmsgLen
    hZ.choose
  guess := isPPT_transferEnv_guess_composed heff hc hZ.guess Prod.fst (.fst _ _) id .id'
    oneSidedOutputs
    (ComputableInPolyTime.dpi fun i => by
      fin_cases i
      · exact .const []
      · exact .id') (fun _ => rfl)
    (fun x h0 => by
      change garblerViewBaseFromGuess coinsOT recvOT h0 x =
        composedOneSidedGarblerViewWords c coinsOT recvOT x.secParam x.desc _
      simp only [garblerViewBaseFromGuess, composedOneSidedGarblerViewWords,
        Schedule.Received.split_append]
      exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 0 h0).symm)
    (fun x h1 => by
      change evaluatorViewFromGuess coinsOT recvOT h1 x =
        composedOneSidedEvaluatorViewWords c coinsOT recvOT x.secParam x.desc _
      simp only [evaluatorViewFromGuess, composedOneSidedEvaluatorViewWords,
        Schedule.Received.split_append]
      exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 1 h1).symm)

/-- **Uniform strict-PPT certificate for `transferEnv`**: holds for **every** coalition
`I : Finset (Fin 2)` whenever `G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z`
is PPT for `composedEncoding`. -/
theorem isPPT_transferEnv {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {setup : ℕ → PMF Desc} {Z : Environment (composedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    (transferEnv G c msgLen OT I Z).IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) where
  choose := isPPT_transferEnv_choose (coinsOT := coinsOT) (recvOT := recvOT) heff hc hmsgLen
    hZ.choose
  guess := isPPT_transferEnv_guess_composed heff hc hZ.guess
    (fun (g, y) => ⟨g.input, g.coins, g.otCoins, g.otRecv, y⟩) (by polytime) id .id'
    (fun y _ => y) (ComputableInPolyTime.dpi fun _ => .id') (fun _ => rfl)
    (fun x h0 => by
      change (⟨_, _, _, _, _⟩ : ComposedGarblerView) =
        composedGarblerViewWords c coinsOT recvOT x.secParam x.desc _
      simp only [garblerViewBaseFromGuess, composedGarblerViewWords, Schedule.Received.split_append]
      exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _)
        (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 0 h0).symm)
    (fun x h1 => by
      change evaluatorViewFromGuess coinsOT recvOT h1 x =
        composedEvaluatorViewWords c coinsOT recvOT x.secParam x.desc _
      simp only [evaluatorViewFromGuess, composedEvaluatorViewWords, Schedule.Received.split_append]
      exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc I x.views 1 h1).symm)

/-! ### Exact both-world equalities linking transfer environments to `PlainComposition` -/

private theorem inputOfState_ofFn (c : Params G) (envSt gCoins fn dec : List Bool)
    (labels : List (List Bool)) (x : (i : Fin 2) → Input c i) :
    inputOfState c ⟨envSt, List.ofFn (x 0), List.ofFn (x 1), gCoins, fn, labels, dec⟩ = x := by
  funext i
  fin_cases i
  · exact BitString.ofList_ofFn (x 0)
  · exact BitString.ofList_ofFn (x 1)

private theorem eval_batchOTIdealGame_transferEnv_core (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ)
    (chooseZ : (d : Desc) → d ∈ (setup n).support →
      ProbComp (((i : Fin 2) → Input (c n) i) × List Bool))
    (E : Environment (batchOTFamily c msgLen OT) setup I)
    (hchoose : ∀ d (hd : d ∈ (setup n).support), E.choose n d hd = do
      let p ← chooseZ d hd
      let gCoins ← BitString.sampleList (G.coins n (c n).fn)
      let msg := garblerMessage G n (c n) (p.fst 0) gCoins
      return ⟨fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
          (transferQueries n (c n) p.fst (coinTuple gCoins) i),
        encTransferEnvState ⟨p.snd, List.ofFn (p.fst 0), List.ofFn (p.fst 1),
          gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → List Bool → List Bool →
      ((s : I) → PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
        (Coins₂ n d) (sc₂ n d) s.val) → ProbComp Bool)
    (hguess : ∀ d x st gCoins (_ : gCoins.length = G.coins n (c n).fn)
      (otV : (s : I) → PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
        (Coins₂ n d) (sc₂ n d) s.val),
      let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) x (coinTuple gCoins) i)
      E.guess n d (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
          (garblerMessage G n (c n) (x 0) gCoins).fn,
          (garblerMessage G n (c n) (x 0) gCoins).labels,
          (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩)
        (otV, batchOTAnswer q) = dist d x gCoins st otV) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        E n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (chooseZ d hd)).bind fun p =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) p.fst (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV => ProbComp.eval (dist d p.fst gCoins p.snd otV)
        else PMF.pure false := by
  simp only [ProtocolFamily.idealGame]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, hchoose d hd, idealJoint, batchOTFunctionality,
    Functionality.ofDeterministic, BitString.eval_sampleList, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun p =>
    PMF.bind_congr_on_support _ _ _ fun gCoins hgCoins =>
      congrArg (PMF.bind _) (funext fun otV => congrArg ProbComp.eval
        (hguess d p.fst p.snd gCoins (BitString.mem_support_uniformList_iff.mp hgCoins) otV)))

private theorem eval_batchOTGame_transferEnv_core (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (b : Bool)
    {J : Finset (Fin 2)} (hJ : J = I) {α : Desc → Type}
    (chooseZ : (d : Desc) → d ∈ (setup n).support → ProbComp (α d))
    (inputs : ∀ d, α d → (i : Fin 2) → Input (c n) i) (state : ∀ d, α d → List Bool)
    (E : Environment (batchOTFamily c msgLen OT) setup I)
    (hchoose : ∀ d (hd : d ∈ (setup n).support), E.choose n d hd = do
      let ch ← chooseZ d hd
      let gCoins ← BitString.sampleList (G.coins n (c n).fn)
      let msg := garblerMessage G n (c n) (inputs d ch 0) gCoins
      return ⟨fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
          (transferQueries n (c n) (inputs d ch) (coinTuple gCoins) i),
        encTransferEnvState ⟨state d ch, List.ofFn (inputs d ch 0), List.ofFn (inputs d ch 1),
          gCoins, msg.fn, msg.labels, msg.decInfo⟩⟩)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
          (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () s) →
        ProbComp Bool)
    (hguess : ∀ d x st gCoins
      (otRes : ((s : I) → PartyView
            ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ())
            (Coins₂ n d) (sc₂ n d) s.val) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () s)),
      E.guess n d (encTransferEnvState ⟨st, List.ofFn (x 0), List.ofFn (x 1), gCoins,
          (garblerMessage G n (c n) (x 0) gCoins).fn,
          (garblerMessage G n (c n) (x 0) gCoins).labels,
          (garblerMessage G n (c n) (x 0) gCoins).decInfo⟩) otRes =
        dist d x (coinTuple gCoins) st
          (fun s => otRes.1 ⟨s.val, hJ ▸ s.property⟩, otRes.2)) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I E n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       E n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (chooseZ d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) (inputs d ch) r i)
              (if b then (OT n d).realJoint (W₂ n d) J q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) J
                  (hJ.symm ▸ S_OT n d) q)).bind
                fun otRes => ProbComp.eval (dist d (inputs d ch) r (state d ch) otRes)
        else PMF.pure false := by
  subst hJ
  rw [eval_pi_sampleCoins G]
  cases b <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, ProtocolFamily.realGame, ProtocolFamily.idealGame]
     refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
     simp only [hd, ↓reduceDIte, hchoose d hd, BitString.eval_sampleList, pmf_norm, hguess])

/-- **Exact both-world (`realGame` / `idealGame`) equality for `oneSidedTransferEnv`**: for every
garbling scheme `G`, parameters `c`, token length `msgLen`, fixed-length batched-OT protocol family
`OT`, world `W₂`, setup `setup`, coalition `I`, batched-OT simulator `S_OT`, placeholder simulator
`S₂`, environment `Z`, parameter `n`, and world selector `b : Bool`, running `oneSidedTransferEnv`
in `batchOTFamily`'s real (`true`) or ideal (`false`) game has the exact law of drawing `(d, ch, r)`
and running `oneSidedTransferDistinguisher` on the lifted fixed-length batched-OT outcome. -/
theorem eval_batchOTGame_oneSidedTransferEnv (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I
        (oneSidedTransferEnv G c msgLen OT I Z) n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       (oneSidedTransferEnv G c msgLen OT I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if b then (OT n d).realJoint (W₂ n d)
                  (subCoalition (Function.Embedding.refl (Fin 2)) I) q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                  (subCoalition (Function.Embedding.refl (Fin 2)) I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                fun otRes =>
                  ProbComp.eval (oneSidedTransferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                    (Z.guess n d ch.state)
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false :=
  eval_batchOTGame_transferEnv_core c msgLen OT W₂ setup I S_OT n b (subCoalition_refl I)
    (Z.choose n) (fun _ ch => ch.inputs) (fun _ ch => ch.state)
    (oneSidedTransferEnv G c msgLen OT I Z)
    (fun _ _ => by simp [oneSidedTransferEnv])
    (fun d x r st otRes => oneSidedTransferDistinguisher n (c n) (S₂ n d) I x r (Z.guess n d st)
      (liftOTOutcome (c n).evaluatorLen (msgLen n) (transferQueries n (c n) x r) otRes))
    fun d x st gCoins otRes => by
      simp only [oneSidedTransferEnv, oneSidedTransferDistinguisher, roundDistinguisher, kernelProg,
        liftOTOutcome, batchOTAnswerFromFixed, transferEnvStateDecoder.decode_enc,
        inputOfState_ofFn, pure_bind]
      exact congrArg (Z.guess n d st) (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))

/-- **Exact both-world (`realGame` / `idealGame`) equality for `transferEnv`**: two-output twin of
`eval_batchOTGame_oneSidedTransferEnv`, linking `transferEnv` to `Yao.transferDistinguisher` across
both `realGame` (`b = true`) and `idealGame` (`b = false`). -/
theorem eval_batchOTGame_transferEnv (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (Z : Environment (composedFamily G c msgLen OT) setup I) (n : ℕ) (b : Bool) :
    (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I (transferEnv G c msgLen OT I Z) n
     else (batchOTFamily c msgLen OT).idealGame
       (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
       (transferEnv G c msgLen OT I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if b then (OT n d).realJoint (W₂ n d)
                  (subCoalition (Function.Embedding.refl (Fin 2)) I) q
               else ProbComp.eval (idealJoint
                  (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                  (subCoalition (Function.Embedding.refl (Fin 2)) I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                fun otRes =>
                  ProbComp.eval (transferDistinguisher n (c n) (S₂ n d) I ch.inputs r
                    (Z.guess n d ch.state)
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false := by
  change _ = (setup n).bind fun d => open scoped Classical in
    if hd : d ∈ (setup n).support then
      (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
        (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).bind _
    else PMF.pure false
  exact eval_batchOTGame_transferEnv_core c msgLen OT W₂ setup I S_OT n b (subCoalition_refl I)
    (Z.choose n) (fun _ ch => ch.inputs) (fun _ ch => ch.state) (transferEnv G c msgLen OT I Z)
    (fun _ _ => by simp [transferEnv])
    (fun d x r st otRes => transferDistinguisher n (c n) (S₂ n d) I x r (Z.guess n d st)
      (liftOTOutcome (c n).evaluatorLen (msgLen n) (transferQueries n (c n) x r) otRes))
    fun d x st gCoins otRes => by
      simp only [transferEnv, transferDistinguisher, roundDistinguisher, kernelProg, liftOTOutcome,
        batchOTAnswerFromFixed, transferEnvStateDecoder.decode_enc, inputOfState_ofFn, pure_bind]
      exact congrArg (Z.guess n d st) (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))

/-! ### Direct uniform PPT certificates for transfer distinguishers -/

/-- Bundled input to `oneSidedTransferDistinguisher` and `transferDistinguisher` at security
parameter `secParam`, setup description `desc`, outer Yao inputs `inputs` and coins `coins`,
environment state `envState`, and fixed-length batched-OT views/outputs `(otViews, otOutputs)`. -/
structure TransferDistInput (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type) (I : Finset (Fin 2)) where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public setup description of the batched-OT family. -/
  desc : Desc
  /-- The garbler and evaluator inputs. -/
  inputs : (i : Fin 2) → Input (c secParam) i
  /-- The outer Yao protocol coins (the garbler's coins and unit for the evaluator). -/
  coins : (i : Fin 2) → Coins i
  /-- The environment's saved state. -/
  envState : List Bool
  /-- The corrupted coalition's views of the fixed-length batched-OT subprotocol. -/
  otViews : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
    PartyView ((batchOTSpec (c secParam).evaluatorLen (BitString (msgLen secParam))).Query ())
      (Coins₂ secParam desc) (sc₂ secParam desc) s
  /-- Both parties' outputs from the fixed-length batched-OT subprotocol. -/
  otOutputs : (s : Fin 2) →
    (batchOTSpec (c secParam).evaluatorLen (BitString (msgLen secParam))).Answer () s

/-- Underlying product encoding of `TransferDistInput`'s serialized fields. -/
private noncomputable abbrev encTransferDistFields (encDesc : Desc ↪ List Bool) :
    (ℕ × Desc × ((i : Fin 2) → (inputEncoding G).Rep i) × List Bool × List Bool × List Bool ×
      List Bool) ↪ List Bool :=
  encProd encUnary (encProd encDesc (encProd (encDPi (inputEncoding G).enc)
    (encProd encBits (encProd encBits (encProd encBits encBits)))))

/-- Machine encoding of `TransferDistInput`: the security parameter, setup description, Yao inputs,
garbler coins, environment state, and fixed-length batched-OT views and outputs. -/
noncomputable def encTransferDistInput (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (I : Finset (Fin 2)) :
    TransferDistInput c msgLen sc₂ Coins₂ I ↪ List Bool where
  toFun x := encTransferDistFields (G := G) encDesc
    (x.secParam, x.desc, fun i => (inputEncoding G).rep x.secParam (c x.secParam) i (x.inputs i),
      x.coins 0, x.envState,
      (batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition x.secParam x.desc I
        (fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩),
      (batchOTOutputEncoding c msgLen).encAll x.secParam x.desc x.otOutputs)
  inj' := by
    rintro ⟨n₁, d₁, x₁, r₁, st₁, v₁, o₁⟩ ⟨n₂, d₂, x₂, r₂, st₂, v₂, o₂⟩ h
    have h' := (encTransferDistFields (G := G) encDesc).injective h
    obtain ⟨hn, h₁⟩ := Prod.mk.inj h'
    subst hn
    obtain ⟨hd, h₂⟩ := Prod.mk.inj h₁
    subst hd
    obtain ⟨hx, h₃⟩ := Prod.mk.inj h₂
    obtain ⟨hr0, h₄⟩ := Prod.mk.inj h₃
    obtain ⟨hst, h₅⟩ := Prod.mk.inj h₄
    obtain ⟨hv, ho⟩ := Prod.mk.inj h₅
    subst hst
    have hxin : x₁ = x₂ := funext fun i =>
      ((inputEncoding G).rep n₁ (c n₁) i).injective (congrFun hx i)
    have hr : r₁ = r₂ := funext fun i => by
      fin_cases i
      · exact hr0
      · change (r₁ 1 : Unit) = (r₂ 1 : Unit)
        rfl
    have hviews : v₁ = v₂ := by
      have hv' := ((batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition n₁ d₁ I).injective hv
      funext s
      exact congrFun hv' ⟨s.val, mem_subCoalition.1 s.property⟩
    have houts : o₁ = o₂ := ((batchOTOutputEncoding c msgLen).encAll n₁ d₁).injective ho
    subst hxin hr hviews houts
    rfl

private def guessInputOfTransferDist (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (I : Finset (Fin 2)) (x : TransferDistInput c msgLen sc₂ Coins₂ I) :
    GuessInput (batchOTFamily c msgLen OT) I :=
  let msg := garblerMessage G x.secParam (c x.secParam) (x.inputs 0) (x.coins 0)
  ⟨x.secParam, x.desc,
    encTransferEnvState ⟨x.envState, List.ofFn (x.inputs 0), List.ofFn (x.inputs 1),
      x.coins 0, msg.fn, msg.labels, msg.decInfo⟩,
    fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩,
    x.otOutputs⟩

private theorem guessInputOfTransferDist_polyTime {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i} (I : Finset (Fin 2))
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn)) :
    ComputableInPolyTime (guessInputOfTransferDist c msgLen OT I)
      (encTransferDistInput c msgLen encDesc coinsOT recvOT I)
      (encGuessInput (batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT)) := by
  let E_in := encTransferDistInput c msgLen encDesc coinsOT recvOT I
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  have hfields : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      (x.secParam, x.desc, fun i => (inputEncoding G).rep x.secParam (c x.secParam) i (x.inputs i),
        x.coins 0, x.envState,
        (batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition x.secParam x.desc I
          (fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩),
        (batchOTOutputEncoding c msgLen).encAll x.secParam x.desc x.otOutputs))
      E_in (encTransferDistFields (G := G) encDesc) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I => x.secParam)
      E_in encUnary := hfields.fst'
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I => x.desc)
      E_in encDesc := hfields.snd'.fst'
  have hin : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      fun i => (inputEncoding G).rep x.secParam (c x.secParam) i (x.inputs i))
      E_in (encDPi (inputEncoding G).enc) := hfields.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      List.ofFn (x.inputs 0))
      E_in encBits := (ComputableInPolyTime.dpi_apply (inputEncoding G).enc 0).comp hin
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      List.ofFn (x.inputs 1))
      E_in encBits := (ComputableInPolyTime.dpi_apply (inputEncoding G).enc 1).comp hin
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I => x.coins 0)
      E_in encBits := hfields.snd'.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I => x.envState)
      E_in encBits := hfields.snd'.snd'.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      (batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition x.secParam x.desc I
        (fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩))
      E_in encBits := hfields.snd'.snd'.snd'.snd'.snd'.fst'
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      (batchOTOutputEncoding c msgLen).encAll x.secParam x.desc x.otOutputs)
      E_in encBits := hfields.snd'.snd'.snd'.snd'.snd'.snd'
  have := heff.gb
  have := heff.inLen
  have _ : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      (c x.secParam).evaluatorLen) E_in encUnary :=
    encParams_evaluatorLen_polyTime (by polytime) heff.inLen
  have hprep : ComputableInPolyTime (fun x : TransferDistInput c msgLen sc₂ Coins₂ I =>
      (x.secParam, x.desc,
        encTransferEnvState ⟨x.envState, List.ofFn (x.inputs 0), List.ofFn (x.inputs 1),
          x.coins 0, (G.gb x.secParam (c x.secParam).fn (x.coins 0)).fn,
          (garblerMsgAndOffers (G.gb x.secParam (c x.secParam).fn (x.coins 0))
            (G.inLen (c x.secParam).fn) (c x.secParam).garblerLen (c x.secParam).evaluatorLen
            (List.ofFn (x.inputs 0))).1,
          (G.gb x.secParam (c x.secParam).fn (x.coins 0)).decInfo⟩,
        (batchOTViewEncoding c msgLen coinsOT recvOT).encCoalition x.secParam x.desc I
          (fun s => x.otViews ⟨s.val, (subCoalition_refl I).symm ▸ s.property⟩),
        (batchOTOutputEncoding c msgLen).encAll x.secParam x.desc x.otOutputs))
      E_in (encGuessInputFields E_ot) := by polytime
  refine hprep.of_enc_eq fun x => ?_
  rw [encGuessInput_apply E_ot]
  refine congrArg (encGuessInputFields E_ot)
    (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))))
  have hlbl := congrArg Prod.fst
    (garblerMsgAndOffers_ofFn x.secParam (c x.secParam) (x.inputs 0) (x.coins 0))
  dsimp only [guessInputOfTransferDist]
  rw [hlbl]
  rfl

private theorem coinTuple_eq (r : (i : Fin 2) → Coins i) : coinTuple (r 0) = r := by
  funext i
  fin_cases i
  · rfl
  · change (() : Unit) = r 1
    rfl

private theorem inputOfState_transferDist (c : ℕ → Params G) (msgLen : ℕ → ℕ) (I : Finset (Fin 2))
    (x : TransferDistInput c msgLen sc₂ Coins₂ I) :
    inputOfState (c x.secParam) ⟨x.envState, List.ofFn (x.inputs 0), List.ofFn (x.inputs 1),
      x.coins 0, (garblerMessage G x.secParam (c x.secParam) (x.inputs 0) (x.coins 0)).fn,
      (garblerMessage G x.secParam (c x.secParam) (x.inputs 0) (x.coins 0)).labels,
      (garblerMessage G x.secParam (c x.secParam) (x.inputs 0) (x.coins 0)).decInfo⟩ = x.inputs :=
  inputOfState_ofFn (c x.secParam) _ _ _ _ _ x.inputs

/-- **Direct uniform strict-PPT certificate for `oneSidedTransferDistinguisher`**: holds for every
coalition `I : Finset (Fin 2)` and every placeholder simulator family `S₂` whenever
`G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z` is PPT for
`composedOneSidedEncoding`. -/
theorem isPPTOn_oneSidedTransferDistinguisher {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {setup : ℕ → PMF Desc} {Z : Environment (composedOneSidedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encTransferDistInput c msgLen encDesc coinsOT recvOT I) encBool
      fun x => oneSidedTransferDistinguisher x.secParam (c x.secParam) (S₂ x.secParam x.desc) I
        x.inputs x.coins (Z.guess x.secParam x.desc x.envState)
        (liftOTOutcome (c x.secParam).evaluatorLen (msgLen x.secParam)
          (transferQueries x.secParam (c x.secParam) x.inputs x.coins) (x.otViews, x.otOutputs)) :=
  ((isPPT_oneSidedTransferEnv heff hc hmsgLen hZ).guess.preprocess
    (guessInputOfTransferDist_polyTime OT I heff hc)).congr fun x => by
    simp only [guessInputOfTransferDist, oneSidedTransferEnv, oneSidedTransferDistinguisher,
      roundDistinguisher, kernelProg, liftOTOutcome, batchOTAnswerFromFixed,
      transferEnvStateDecoder.decode_enc, inputOfState_transferDist, coinTuple_eq, pure_bind]
    exact congrArg ProbComp.eval (congrArg (Z.guess x.secParam x.desc x.envState)
      (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)))

/-- **Direct uniform strict-PPT certificate for `transferDistinguisher`**: holds for every
coalition `I : Finset (Fin 2)` and every placeholder simulator family `S₂` whenever
`G.IsEfficient encFn`, `c` and `msgLen` are polynomial time, and `Z` is PPT for
`composedEncoding`. -/
theorem isPPTOn_transferDistinguisher {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (S₂ : (n : ℕ) → (d : Desc) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
        (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    {I : Finset (Fin 2)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {setup : ℕ → PMF Desc} {Z : Environment (composedFamily G c msgLen OT) setup I}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encTransferDistInput c msgLen encDesc coinsOT recvOT I) encBool
      fun x => transferDistinguisher x.secParam (c x.secParam) (S₂ x.secParam x.desc) I
        x.inputs x.coins (Z.guess x.secParam x.desc x.envState)
        (liftOTOutcome (c x.secParam).evaluatorLen (msgLen x.secParam)
          (transferQueries x.secParam (c x.secParam) x.inputs x.coins) (x.otViews, x.otOutputs)) :=
  ((isPPT_transferEnv heff hc hmsgLen hZ).guess.preprocess
    (guessInputOfTransferDist_polyTime OT I heff hc)).congr fun x => by
    simp only [guessInputOfTransferDist, transferEnv, transferDistinguisher, roundDistinguisher,
      kernelProg, liftOTOutcome, batchOTAnswerFromFixed, transferEnvStateDecoder.decode_enc,
      inputOfState_transferDist, coinTuple_eq, pure_bind]
    exact congrArg ProbComp.eval (congrArg (Z.guess x.secParam x.desc x.envState)
      (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)))

/-- **Exact `idealGame` equality for `oneSidedTransferEnv`** under `Scheme.HasTokenLength` without
requiring a world `W₂`. -/
theorem eval_batchOTIdealGame_oneSidedTransferEnv (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (Z : Environment (composedOneSidedFamily G c msgLen OT) setup I) (n : ℕ)
    (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (oneSidedTransferEnv G c msgLen OT I Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV =>
                ProbComp.eval (Z.guess n d ch.state
                  (fun i : I =>
                    ⟨ch.inputs i.val, (coinTuple gCoins i.val,
                      (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
                        (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
                      (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                          (sender := 0) (receiver := 1) msg i.val,
                        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
                          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
                          i).append ())⟩,
                    oneSidedOutputs (evaluatorOutput G msg
                      fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j))))
        else PMF.pure false := by
  have h := eval_batchOTIdealGame_transferEnv_core c msgLen OT setup I S_OT n
    (fun d hd => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d hd)
    (oneSidedTransferEnv G c msgLen OT I Z) (fun _ _ => by simp [oneSidedTransferEnv])
    (fun d x gCoins st otV => Z.guess n d st
      (fun i : I =>
        ⟨x i.val, (coinTuple gCoins i.val, (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
          (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
              (sender := 0) (receiver := 1) (garblerMessage G n (c n) (x 0) gCoins) i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
              i).append ())⟩,
        oneSidedOutputs (evaluatorOutput G (garblerMessage G n (c n) (x 0) gCoins)
          fun j => garblerOffer G n (c n) gCoins j (x 1 j))))
    (fun d x st gCoins hgCoins otV => by
      simp only [oneSidedTransferEnv, transferEnvStateDecoder.decode_enc, inputOfState_ofFn]
      have hans : (fun j : Fin (c n).evaluatorLen =>
          List.ofFn (batchOTAnswer (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
            (transferQueries n (c n) x (coinTuple gCoins) i)) 1 j)) =
          fun j => garblerOffer G n (c n) gCoins j (x 1 j) :=
        funext fun j => BitString.ofFn_ofList
          (length_garblerOffer_of_hasTokenLength hlabel hgCoins j (x 1 j))
      refine congrArg (Z.guess n d st) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · obtain ⟨j, _⟩ := i
        fin_cases j <;> rfl
      · fin_cases i
        · rfl
        · exact congrArg (evaluatorOutput G _) hans)
  simpa only [pmf_norm] using h

/-- **Exact `idealGame` equality for `transferEnv`**: two-output twin of
`eval_batchOTIdealGame_oneSidedTransferEnv`, without requiring a world `W₂`. -/
theorem eval_batchOTIdealGame_transferEnv (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (Z : Environment (composedFamily G c msgLen OT) setup I) (n : ℕ)
    (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (transferEnv G c msgLen OT I Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              let msg := garblerMessage G n (c n) (ch.inputs 0) gCoins
              let out := evaluatorOutput G msg
                fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j)
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs (coinTuple gCoins) i)
              (ProbComp.eval (S_OT n d (I.restrict q) (I.restrict (batchOTAnswer q)))).bind
                fun otV =>
                ProbComp.eval (Z.guess n d ch.state
                  (fun i : I =>
                    ⟨ch.inputs i.val, (coinTuple gCoins i.val,
                      (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
                        (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
                      (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                          (sender := 0) (receiver := 1) msg i.val,
                        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
                          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
                          i).append
                          (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                            (sender := 1) (receiver := 0) out i.val, ()))⟩,
                    fun _ => out))
        else PMF.pure false := by
  have h := eval_batchOTIdealGame_transferEnv_core c msgLen OT setup I S_OT n
    (fun d hd => (fun ch => (ch.inputs, ch.state)) <$> Z.choose n d hd)
    (transferEnv G c msgLen OT I Z) (fun _ _ => by simp [transferEnv])
    (fun d x gCoins st otV => Z.guess n d st
      (fun i : I =>
        ⟨x i.val, (coinTuple gCoins i.val, (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins) i, ())),
          (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
              (sender := 0) (receiver := 1) (garblerMessage G n (c n) (x 0) gCoins) i.val,
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
              (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
              i).append
              (Round.deliverMessage (spec := batchOTSpec (c n).evaluatorLen (List Bool))
                (sender := 1) (receiver := 0)
                (evaluatorOutput G (garblerMessage G n (c n) (x 0) gCoins)
                  fun j => garblerOffer G n (c n) gCoins j (x 1 j)) i.val, ()))⟩,
        fun _ => evaluatorOutput G (garblerMessage G n (c n) (x 0) gCoins)
          fun j => garblerOffer G n (c n) gCoins j (x 1 j)))
    (fun d x st gCoins hgCoins otV => by
      simp only [transferEnv, transferEnvStateDecoder.decode_enc, inputOfState_ofFn]
      have hans : (fun j : Fin (c n).evaluatorLen =>
          List.ofFn (batchOTAnswer (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
            (transferQueries n (c n) x (coinTuple gCoins) i)) 1 j)) =
          fun j => garblerOffer G n (c n) gCoins j (x 1 j) :=
        funext fun j => BitString.ofFn_ofList
          (length_garblerOffer_of_hasTokenLength hlabel hgCoins j (x 1 j))
      have hout : evaluatorOutput G (garblerMessage G n (c n) (x 0) gCoins)
            (fun j => List.ofFn (batchOTAnswer (fun i =>
              batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) x (coinTuple gCoins) i)) 1 j)) =
          evaluatorOutput G (garblerMessage G n (c n) (x 0) gCoins)
            (fun j => garblerOffer G n (c n) gCoins j (x 1 j)) :=
        congrArg (evaluatorOutput G _) hans
      refine congrArg (Z.guess n d st) (Prod.ext (funext fun i => ?_) (funext fun _ => hout))
      obtain ⟨j, _⟩ := i
      fin_cases j
      · exact PartyView.ext rfl rfl (Prod.ext rfl (congrArg
          (Schedule.Received.append _) (Prod.ext (funext fun _ => hout) rfl)))
      · exact PartyView.ext rfl rfl (Prod.ext rfl (congrArg
          (Schedule.Received.append _)
          (Prod.ext (funext fun h => ((by decide : (1 : Fin 2) ≠ 0) h).elim) rfl))))
  simpa only [pmf_norm] using h

end TransferReductions

/-! ### Composed simulators and asymptotic modular composition -/

section CompositionTheorems

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime garblerMsgAndOffers_polyTime
  garblerMsgAndFixedOffers_polyTime
  encBatchOTSenderView_coins_polyTime encBatchOTSenderView_received_polyTime
  encComposedOneSidedGarblerView_mk_polyTime encComposedGarblerView_mk_polyTime

variable {Fn : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

/-- Extend a single-coalition fixed-length batched-OT simulator family `S_OT` at `I` to the
`List Bool` batched-OT signature required by `composeSim`, coercing queries and answers with
`batchOTQueryToFixed` / `batchOTAnswerToFixed` on `J = I` and falling back to an arbitrary
supported `realJoint` view on coalitions other than `I` (never reached when `composeSim` runs on
`I`). -/
noncomputable def liftOTSim (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (d : Desc) (_ : Unit)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
      (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J :=
  if h : J = I then
    fun xJ yJ => do
      let vs ← (h.symm ▸ S_OT n d)
        (fun s => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (xJ s))
        (fun s => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (yJ s))
      return fun s => ⟨xJ s, (vs s).coins, (vs s).received⟩
  else fun xI _ => pure (Classical.choose ((liftFixedLenBatchOT (c n).evaluatorLen (msgLen n)
    (OT n d)).realJoint (W₂ n d) J (fun i =>
      if hi : i ∈ J then xI ⟨i, hi⟩
      else Fin.cases
        (motive := fun s => (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s)
        (fun _ _ => []) (fun _ _ => false) i)).support_nonempty).1

/-- On any coalition `J = I`, `liftOTSim` runs `S_OT` on fixed-length coerced inputs and outputs
and preserves the outer `List Bool` input field in each party's view. -/
private theorem liftOTSim_eq_of_eq (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (d : Desc)
    {J : Finset (Fin 2)} (hJ : J = I) :
    liftOTSim c msgLen W₂ S_OT n d () J = fun xJ yJ => do
      let vs ← (hJ.symm ▸ S_OT n d)
        (fun s => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (xJ s))
        (fun s => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (yJ s))
      return fun s => ⟨xJ s, (vs s).coins, (vs s).received⟩ :=
  dite_eq_left hJ

private theorem eval_idealJoint_liftOTSim (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) (n : ℕ) (d : Desc)
    {J : Finset (Fin 2)} (hJ : J = I)
    (q : (i : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () i)
    (hq : ∀ j b, (q 0 j b).length = msgLen n) :
    ProbComp.eval (idealJoint (batchOTWorld (c n).evaluatorLen (List Bool) ()) J
        (liftOTSim c msgLen W₂ S_OT n d () J) q) =
      (ProbComp.eval (idealJoint
        (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) J
        (hJ.symm ▸ S_OT n d)
        (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i (q i)))).map
        (liftOTOutcome (c n).evaluatorLen (msgLen n) q) := by
  have hans : (fun s : J => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val
      (J.restrict (batchOTAnswer q) s)) =
      J.restrict (batchOTAnswer (fun i =>
        batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i (q i))) := by
    funext ⟨s, hs⟩
    fin_cases s <;> rfl
  simp only [idealJoint, batchOTWorld, batchOTFunctionality, Functionality.ofDeterministic,
    liftOTSim_eq_of_eq c msgLen W₂ S_OT n d hJ, liftOTOutcome, pmf_norm]
  rw [hans, batchOTAnswerFromFixed_batchOTAnswer_of_len q hq]
  rfl

/-! #### Corrupted garbler (`{0}`) -/

/-- Singleton input tuple for `{0}` in `batchOTFamily`, carrying fixed-length coerced
`garblerOffer`. -/
private def garblerOTInput (G : Scheme Fn) (n : ℕ) (c : Params G) (L : ℕ) (gCoins : List Bool)
    (j : ({0} : Finset (Fin 2))) : (batchOTSpec c.evaluatorLen (BitString L)).Query () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸
    fun t b => BitString.ofList L (garblerOffer G n c gCoins t b)

/-- Singleton output tuple for `{0}` in `batchOTFamily`, carrying `()`. -/
private def garblerOTOutput (c : Params G) (L : ℕ) (j : ({0} : Finset (Fin 2))) :
    (batchOTSpec c.evaluatorLen (BitString L)).Answer () j.val :=
  (Finset.mem_singleton.mp j.property).symm ▸ ()

/-- Shared sampler of `(gCoins, otView₀)` for both garbler simulators. -/
private theorem isPPTOn_garblerCoins_and_otView {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encProd encUnary encDesc) (encProd encBits encBatchOTSenderView)
      (fun (n, d) => do
        let gCoins ← BitString.sampleList (G.coins n (c n).fn)
        let otV ← S_OT n d (garblerOTInput G n (c n) (msgLen n) gCoins)
          (garblerOTOutput (c n) (msgLen n))
        return (gCoins, (batchOTViewEncoding c msgLen coinsOT recvOT).rep n d 0
          (otV ⟨0, Finset.mem_singleton_self 0⟩))) := by
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  let E_in := encProd (encProd encUnary encDesc) encBits
  have := heff.coins
  have := heff.gb
  have := heff.inLen
  have hc' : ComputableInPolyTime (fun p : (ℕ × Desc) × List Bool => c p.1.1)
      E_in (encParams encFn) := by polytime
  have hel' := encParams_evaluatorLen_polyTime hc' heff.inLen
  have hoffers : ComputableInPolyTime (fun p : (ℕ × Desc) × List Bool =>
      (garblerMsgAndFixedOffers (G.gb p.1.1 (c p.1.1).fn p.2) (G.inLen (c p.1.1).fn)
        (c p.1.1).garblerLen (c p.1.1).evaluatorLen (msgLen p.1.1) []).2)
      E_in (encList (encProd encBits encBits)) := by polytime
  have hpiIn : ComputableInPolyTime (fun (p : (ℕ × Desc) × List Bool) =>
      E_ot.input.encCoalition p.1.1 p.1.2 {0}
        (garblerOTInput G p.1.1 (c p.1.1) (msgLen p.1.1) p.2))
      E_in encBits :=
    (ComputableInPolyTime.pi (fun _ : ({0} : Finset (Fin 2)) =>
      hoffers.encoding_comp)).encoding_comp.of_enc_eq fun ((n, d), gCoins) =>
      (PartyEncoding.encCoalition_singleton E_ot.input n d 0 _).trans
        (congrArg (encPi encBits) (funext fun _ =>
          congrArg (encList (encProd encBits encBits))
            (garblerMsgAndFixedOffers_snd n (c n) (msgLen n) [] gCoins).symm))
  have hpiOut : ComputableInPolyTime (fun (p : (ℕ × Desc) × List Bool) =>
      E_ot.output.encCoalition p.1.1 p.1.2 {0} (garblerOTOutput (c p.1.1) (msgLen p.1.1)))
      E_in encBits :=
    (ComputableInPolyTime.const (encIn := E_in) (encOut := encBits)
      (encPi encBits fun _ : ({0} : Finset (Fin 2)) => encUnit ())).of_enc_eq
      fun _ => PartyEncoding.encCoalition_singleton E_ot.output _ _ 0 _
  have hcoins : IsPPTOn (encProd encUnary encDesc) encBits
      (fun p => BitString.sampleList (G.coins p.1 (c p.1).fn)) :=
    isPPTOn_sampleList.preprocess (by polytime)
  have hsimIn := encSimInput_mk_polyTime E_ot (by polytime) (by polytime) hpiIn hpiOut
  have hmap : ComputableInPolyTime
      (fun q : ((ℕ × Desc) × List Bool) × ((i : ({0} : Finset (Fin 2))) → E_ot.view.Rep i) =>
        (q.1.2, (q.2 ⟨0, Finset.mem_singleton_self (0 : Fin 2)⟩ : BatchOTSenderView)))
      (encProd E_in (encDPi fun i : ({0} : Finset (Fin 2)) => E_ot.view.enc i))
      (encProd encBits encBatchOTSenderView) := by polytime
  exact (hcoins.bind_pair ((hS_OT.preprocess hsimIn).map_pair hmap)).congr fun (n, d) => by
    simp only [E_ot, batchOTEncoding, pmf_norm, ← PMF.bind_pure_comp]
    refine Eq.trans ?_ (ProbComp.eval_bind _ _).symm
    refine congrArg (PMF.bind _) (funext fun gCoins =>
      Eq.trans ?_ (ProbComp.eval_bind _ _).symm)
    exact congrArg (PMF.bind _) (funext fun otV => (ProbComp.eval_pure _).symm)

/-- Shared `expandSimSteps` evaluation at the Yao batched-OT oracle round for any coalition `I`. -/
theorem eval_expandSimSteps_batchOT (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (n : ℕ) (d : Desc) {scRest : Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (rest : Steps (fun i =>
      ((Input (c n) i × Coins i) ×
        (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received i)
        × (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
          (Function.Embedding.refl (Fin 2))).Received i)
      (fun _ => List Bool) scRest)
    (st : (i : I) → (Input (c n) i.val × Coins i.val) ×
      (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received
        i.val)
    (recv : (i : I) →
      (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
        (Function.Embedding.refl (Fin 2))).Received i.val × scRest.Received i.val)
    (qOT : (s : I) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query () s.val)
    (aOT : (s : I) → (batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer () s.val)
    (hq : ∀ s : I, batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val
      (transferQuery G n (c n) s.val (st s)) = qOT s)
    (ha : ∀ s : I, batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val
      ((recv s).1 s.val rfl) = aOT s)
    (tailCoins : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) scRest i.val)
    (tailRecv : (i : I) →
      Schedule.Received (Schedule.compose (fun _ => sc₂ n d) scRest) i.val)
    (hrest : ∀ st', expandSimSteps (liftOTSim c msgLen W₂ S_OT n d) I rest st'
        (fun i => (recv i).2) = pure (fun i => (tailCoins i, tailRecv i))) :
    ProbComp.eval (expandSimSteps (liftOTSim c msgLen W₂ S_OT n d) I
      (.oracle (transferQuery G n (c n)) rest) st recv) =
      (ProbComp.eval (S_OT n d qOT aOT)).map fun otV i =>
        ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
            (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).coins) i, tailCoins i),
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
            (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).received) i).append
            (tailRecv i)) := by
  rw [expandSimSteps.eq_def]
  simp only [hrest, pure_bind, pmf_norm, ← PMF.bind_pure_comp]
  have hstep : ∀ (J : Finset (Fin 2)) (hJ : J = I)
      (q : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s.val)
      (a : (s : J) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s.val),
      (∀ s, batchOTQueryToFixed (c n).evaluatorLen (msgLen n) s.val (q s) =
        qOT ⟨s.val, hJ ▸ s.property⟩) →
      (∀ s, batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) s.val (a s) =
        aOT ⟨s.val, hJ ▸ s.property⟩) →
      ∀ {β : Type} (f : ((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
          (Coins₂ n d) (sc₂ n d) s.val) → β),
        (ProbComp.eval (liftOTSim c msgLen W₂ S_OT n d () J q a)).map f =
          (ProbComp.eval (S_OT n d qOT aOT)).map fun otV =>
            f (fun s => ⟨q s, (otV ⟨s.val, hJ ▸ s.property⟩).coins,
              (otV ⟨s.val, hJ ▸ s.property⟩).received⟩) := by
    rintro J rfl q a hqq haa β f
    rw [liftOTSim_eq_of_eq c msgLen W₂ S_OT n d rfl]
    simp only [pmf_norm]
    have hq' : (fun x : J => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) x.val (q x)) =
        qOT := funext hqq
    have ha' : (fun x : J => batchOTAnswerToFixed (c n).evaluatorLen (msgLen n) x.val (a x)) =
        aOT := funext haa
    rw [hq', ha', ← PMF.bind_pure_comp]
    rfl
  exact hstep _ (subCoalition_refl I) _ _
    (fun s => hq ⟨s.val, mem_subCoalition.1 s.property⟩)
    (fun s => ha ⟨s.val, mem_subCoalition.1 s.property⟩) _

/-- Parameterized composed Yao protocol family unifying `composedOneSidedFamily` and
`composedFamily` across modular composition proofs. -/
noncomputable abbrev composedYaoFamily (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool)) : ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (sc₁ n)
  In n _ := Input (c n)
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (sc₁ n)
  Out _ _ _ := List Bool
  protocol n d := (π n).compose fun _ =>
    liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)

/-- Shared PPT proof for both one-sided and two-output composed garbler simulators. -/
private theorem isPPT_composedYaoGarblerSim {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c msgLen OT)}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {0}}
    {scRest : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (rest : (n : ℕ) → Steps (fun i =>
      ((Input (c n) i × Coins i) ×
        (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1 Message).Received i)
        × (Round.oracle (spec := batchOTSpec (c n).evaluatorLen (List Bool)) ()
          (Function.Embedding.refl (Fin 2))).Received i)
      (fun _ => List Bool) (scRest n))
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool))
      (.message 0 1 Message :: .oracle () (Function.Embedding.refl (Fin 2)) :: scRest n)
      (Input (c n)) Coins (fun _ => List Bool))
    (hsteps : ∀ n, (π n).steps =
      .message (fun ((x, r) : Input (c n) 0 × Coins 0) => garblerMessage G n (c n) x r)
        (.oracle (transferQuery G n (c n)) (rest n)))
    (S₁ : (n : ℕ) → CoalitionSimulator
      (.message 0 1 Message :: .oracle () (Function.Embedding.refl (Fin 2)) :: scRest n)
      (Input (c n)) Coins (fun _ => List Bool) {0})
    (E_c : (composedYaoFamily c msgLen OT π).Encoding)
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen E_c.desc coinsOT recvOT))
    (vOf : (x : SimInput (composedYaoFamily c msgLen OT π) {0}) → List Bool →
      PartyView (Input (c x.secParam)) Coins
        (.message 0 1 Message :: .oracle () (Function.Embedding.refl (Fin 2)) :: scRest x.secParam)
        0)
    (hS₁ : ∀ x, S₁ x.secParam x.inputs x.outputs = do
      let gCoins ← BitString.sampleList (G.coins x.secParam (c x.secParam).fn)
      return singletonView (vOf x gCoins))
    (hvCoins : ∀ x gCoins, (vOf x gCoins).coins = gCoins)
    (tailCoins : (x : SimInput (composedYaoFamily c msgLen OT π) {0}) →
      (i : ({0} : Finset (Fin 2))) →
      Schedule.SubCoins (fun _ => Coins₂ x.secParam x.desc) (scRest x.secParam) i.val)
    (tailRecv : (x : SimInput (composedYaoFamily c msgLen OT π) {0}) →
      (i : ({0} : Finset (Fin 2))) →
      Schedule.Received (Schedule.compose (fun _ => sc₂ x.secParam x.desc) (scRest x.secParam))
        i.val)
    (hrest : ∀ x gCoins st', expandSimSteps (liftOTSim c msgLen W₂ S_OT x.secParam x.desc) {0}
      (rest x.secParam) st' (fun i => ((singletonView (vOf x gCoins) i).received.2).2) =
        pure (fun i => (tailCoins x i, tailRecv x i)))
    (build : E_c.input.Rep 0 × List Bool × BatchOTSenderView × E_c.output.Rep 0 → E_c.view.Rep 0)
    (hbuild : ComputableInPolyTime build
      (encProd (E_c.input.enc 0)
        (encProd encBits (encProd encBatchOTSenderView (E_c.output.enc 0))))
      (E_c.view.enc 0))
    (hview : ∀ x gCoins
      (otV : (i : ({0} : Finset (Fin 2))) →
        PartyView ((batchOTSpec (c x.secParam).evaluatorLen (BitString (msgLen x.secParam))).Query
            ())
          (Coins₂ x.secParam x.desc) (sc₂ x.secParam x.desc) i.val),
      E_c.view.rep x.secParam x.desc 0
          ⟨x.inputs ⟨0, Finset.mem_singleton_self 0⟩,
            ((vOf x gCoins).coins,
              (pushTupleRestrict (Function.Embedding.refl (Fin 2)) {0}
                (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).coins)
                ⟨0, Finset.mem_singleton_self 0⟩, tailCoins x ⟨0, Finset.mem_singleton_self 0⟩)),
            ((vOf x gCoins).received.1,
              (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {0}
                (sc₂ x.secParam x.desc)
                (fun s => (otV ⟨s.val, mem_subCoalition.1 s.property⟩).received)
                ⟨0, Finset.mem_singleton_self 0⟩).append
                (tailRecv x ⟨0, Finset.mem_singleton_self 0⟩))⟩ =
        build (E_c.input.rep x.secParam x.desc 0 (x.inputs ⟨0, Finset.mem_singleton_self 0⟩),
          gCoins, (batchOTViewEncoding c msgLen coinsOT recvOT).rep x.secParam x.desc 0
            (otV ⟨0, Finset.mem_singleton_self 0⟩),
          E_c.output.rep x.secParam x.desc 0 (x.outputs ⟨0, Finset.mem_singleton_self 0⟩))) :
    SimulatorFamily.IsPPT (P := composedYaoFamily c msgLen OT π) E_c
      fun n d => composeSim (π n) (S₁ n) (liftOTSim c msgLen W₂ S_OT n d) := by
  have hpair := (isPPTOn_garblerCoins_and_otView (G := G) (c := c) (msgLen := msgLen) (OT := OT)
      heff hc hmsgLen hS_OT).preprocess
    ((encSimInput_secParam_polyTime (I := {0}) E_c .id').prod
      (encSimInput_desc_polyTime (I := {0}) E_c .id'))
  have hx₀ := E_c.input.encCoalition_apply_polyTime
    (encSimInput_inputs_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
  have hy₀ := E_c.output.encCoalition_apply_polyTime
    (encSimInput_outputs_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
  have hpi : ComputableInPolyTime
      (fun (p : SimInput (composedYaoFamily c msgLen OT π) {0} × (List Bool × BatchOTSenderView))
        (i : ({0} : Finset (Fin 2))) => (Finset.mem_singleton.mp i.property).symm ▸
          build (E_c.input.rep p.1.secParam p.1.desc 0
              (p.1.inputs ⟨0, Finset.mem_singleton_self 0⟩), p.2.1, p.2.2,
            E_c.output.rep p.1.secParam p.1.desc 0 (p.1.outputs ⟨0, Finset.mem_singleton_self 0⟩)))
      (encProd (encSimInput E_c) (encProd encBits encBatchOTSenderView))
      (encDPi fun i : ({0} : Finset (Fin 2)) => E_c.view.enc i) :=
    ComputableInPolyTime.dpi fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp hj
      exact hbuild.comp (by polytime)
  refine (hpair.map_pair hpi).congr fun x => ?_
  simp only [composeSim, hS₁ x, hsteps, pmf_norm, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun gCoins => ?_)
  rw [expandSimSteps]
  simp only [pmf_norm]
  rw [eval_expandSimSteps_batchOT c msgLen W₂ S_OT x.secParam x.desc (rest x.secParam) _ _
    (garblerOTInput G x.secParam (c x.secParam) (msgLen x.secParam) gCoins)
    (garblerOTOutput (c x.secParam) (msgLen x.secParam))
    (fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp hj
      change batchOTQueryToFixed (c x.secParam).evaluatorLen (msgLen x.secParam) 0
          (garblerOffer G x.secParam (c x.secParam) (vOf x gCoins).coins) = _
      rw [hvCoins x gCoins]
      rfl)
    (fun ⟨j, hj⟩ => by
      obtain rfl := Finset.mem_singleton.mp hj
      rfl)
    (tailCoins x) (tailRecv x) (hrest x gCoins), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun otV => congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_))
  obtain rfl := Finset.mem_singleton.mp hj
  exact (hview x gCoins otV).symm

private theorem isPPT_composedOneSidedGarblerSim {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c msgLen OT)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    SimulatorFamily.IsPPT (P := composedOneSidedFamily G c msgLen OT)
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)
      fun n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n))
        (liftOTSim c msgLen W₂ S_OT n d) :=
  isPPT_composedYaoGarblerSim (scRest := fun _ => [])
    (fun n => .done (oneSidedFinalOutput G (c n))) (fun n => oneSidedProtocol G n (c n))
    (fun _ => rfl) (fun n => oneSidedGarblerSim G n (c n))
    (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) heff hc hmsgLen hS_OT
    (fun x gCoins => oneSidedGarblerView (c x.secParam) (x.inputs ⟨0, Finset.mem_singleton_self 0⟩)
      gCoins)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => ()) (fun _ _ => ()) (fun _ _ _ => rfl)
    (fun (x₀, gCoins, otV, _) => (⟨x₀, gCoins, otV.coins, otV.received⟩ :
      ComposedOneSidedGarblerView))
    (by polytime)
    fun x gCoins otV => by
      change composedOneSidedGarblerViewWords c coinsOT recvOT x.secParam x.desc _ = _
      simp only [composedOneSidedGarblerViewWords, Schedule.Received.split_append]
      exact congrArg _ (enc_recvOT_pull_push recvOT x.secParam x.desc {0} otV 0
        (Finset.mem_singleton_self 0))

private theorem isPPT_composedGarblerSim {encFn : Fn ↪ List Bool} {c : ℕ → Params G}
    {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    {W₂ : WorldFamily (batchOTFamily c msgLen OT)} {encDesc : Desc ↪ List Bool}
    {coinsOT : PartyEncoding Desc 2 Coins₂}
    {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {0}}
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    SimulatorFamily.IsPPT (P := composedFamily G c msgLen OT)
      (composedEncoding G c msgLen encDesc coinsOT recvOT)
      fun n d => composeSim (protocol G n (c n)) (garblerSim G n (c n))
        (liftOTSim c msgLen W₂ S_OT n d) :=
  isPPT_composedYaoGarblerSim (scRest := fun _ => [.message 1 0 (List Bool)])
    (fun n => .message (fun (((_, msg), ot) : AfterTransfer (c n) 1) =>
      evaluatorOutput G (msg rfl) (ot 1 rfl)) (.done (finalOutput G (c n))))
    (fun n => protocol G n (c n)) (fun _ => rfl) (fun n => garblerSim G n (c n))
    (composedEncoding G c msgLen encDesc coinsOT recvOT) heff hc hmsgLen hS_OT
    (fun x gCoins => garblerView (c x.secParam) (x.inputs ⟨0, Finset.mem_singleton_self 0⟩)
      gCoins (x.outputs ⟨0, Finset.mem_singleton_self 0⟩))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => ())
    (fun x i => (fun (_ : i.val = 0) => x.outputs ⟨0, Finset.mem_singleton_self 0⟩, ()))
    (fun _ _ _ => by
      simp only [expandSimSteps, pure_bind]
      exact congrArg pure (funext fun ⟨j, hj⟩ => by
        obtain rfl := Finset.mem_singleton.mp hj
        rfl))
    (fun (x₀, gCoins, otV, y₀) => (⟨x₀, gCoins, otV.coins, otV.received, y₀⟩ : ComposedGarblerView))
    (by polytime)
    fun x gCoins otV => by
      change composedGarblerViewWords c coinsOT recvOT x.secParam x.desc _ = _
      simp only [composedGarblerViewWords, Schedule.Received.split_append]
      exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _)
        (enc_recvOT_pull_push recvOT x.secParam x.desc {0} otV 0 (Finset.mem_singleton_self 0))

/-- Exact real-game equality reducing `composedYaoFamily` to fixed-length `batchOTFamily` via a
transfer environment `Z_ot` for any static coalition `I`. -/
theorem eval_composedYao_realGame {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) {I : Finset (Fin 2)}
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool))
    (Z : Environment (composedYaoFamily c msgLen OT π) setup I)
    (Z_ot : Environment (batchOTFamily c msgLen OT) setup I) (n : ℕ)
    (dist : (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) → List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ d x r st,
      (kernelRun (fun _ => (liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)).realJoint
          (W₂ n d)) I (π n).steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (Z.guess n d st
            (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        ((liftFixedLenBatchOT (c n).evaluatorLen (msgLen n) (OT n d)).realJoint (W₂ n d)
          (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x r)).bind fun otRes =>
            ProbComp.eval (dist d x r st otRes))
    (hgame : (batchOTFamily c msgLen OT).realGame W₂ setup I Z_ot n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (π n).sampleCoins)).bind fun r =>
              ((OT n d).realJoint (W₂ n d) (subCoalition (Function.Embedding.refl (Fin 2)) I)
                (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                  (transferQueries n (c n) ch.inputs r i))).bind fun otRes =>
                  ProbComp.eval (dist d ch.inputs r ch.state
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
        else PMF.pure false) :
    (composedYaoFamily c msgLen OT π).realGame W₂ setup I Z n =
      (batchOTFamily c msgLen OT).realGame W₂ setup I Z_ot n := by
  rw [hgame]
  simp only [ProtocolFamily.realGame]
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, Protocol.realJoint_compose_eq_kernelRun, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun r => ?_))
  rw [hbind d ch.inputs r ch.state, realJoint_liftFixedLenBatchOT, PMF.bind_map]
  rfl

/-- Shared asymptotic hybrid-OT composition theorem reducing a composed Yao family to fixed-length
`batchOTFamily` at any static coalition `I`, given `Scheme.HasTokenLength` (for `n ≥ 1`), an exact
`batchOTWorld`-hybrid simulator `S₁` (for `n ≥ 1`), and a PPT composed simulator family `S_of` with
matching `idealJoint` law. -/
theorem composedFamily_semiHonestSecure_of_hybrid {c : ℕ → Params G} {msgLen : ℕ → ℕ}
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) {I : Finset (Fin 2)}
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    {sc₁ : (n : ℕ) → Schedule 2 (batchOTSpec (c n).evaluatorLen (List Bool))}
    (π : (n : ℕ) → Protocol 2 (batchOTSpec (c n).evaluatorLen (List Bool)) (sc₁ n) (Input (c n))
      Coins (fun _ => List Bool))
    (hsample : ∀ n, (π n).sampleCoins 0 = BitString.sampleList (G.coins n (c n).fn))
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (f : (n : ℕ) → Functionality 2 (Input (c n)) (fun _ => List Bool))
    (S₁ : (n : ℕ) → CoalitionSimulator (sc₁ n) (Input (c n)) Coins (fun _ => List Bool) I)
    (hS₁ : ∀ {n}, 0 < n → ∀ x, ProbComp.eval (idealJoint (f n) I (S₁ n) x) =
      (π n).realJoint (batchOTWorld (c n).evaluatorLen (List Bool)) I x)
    (E_c : (composedYaoFamily c msgLen OT π).Encoding)
    (S_of : SimulatorFamily (batchOTFamily c msgLen OT) I →
      SimulatorFamily (composedYaoFamily c msgLen OT π) I)
    (hS_ppt : ∀ S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I,
      S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) → (S_of S_OT).IsPPT E_c)
    (hS_c : ∀ {S_OT n d x}, ProbComp.eval (idealJoint (f n) I (S_of S_OT n d) x) =
      ProbComp.eval (idealJoint (f n) I
        (composeSim (π n) (S₁ n) (liftOTSim c msgLen W₂ S_OT n d)) x))
    (envOf : Environment (composedYaoFamily c msgLen OT π) setup I →
      Environment (batchOTFamily c msgLen OT) setup I)
    (hEnv_ppt : ∀ Z, Z.IsPPT E_c →
      (envOf Z).IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (dist : (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I) →
      (Z : Environment (composedYaoFamily c msgLen OT π) setup I) →
      (n : ℕ) → (d : Desc) → ((i : Fin 2) → Input (c n) i) → ((i : Fin 2) → Coins i) →
      List Bool →
      ((s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
            (sc₂ n d) s.val) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool)
    (hbind : ∀ S_OT Z n d x r st
      (κ : (_ : Unit) → (J : Finset (Fin 2)) →
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s) →
        PMF (((s : J) → PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ())
            (Coins₂ n d) (sc₂ n d) s) ×
          ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s))),
      (kernelRun κ I (π n).steps (fun i => (x i, r i))).bind
          (fun res => ProbComp.eval (Z.guess n d st
            (fun i : I => ⟨x i.val, (r i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) =
        (κ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (transferQueries n (c n) x r)).bind fun otRes =>
            ProbComp.eval (dist S_OT Z n d x r st otRes))
    (hgame : ∀ S_OT Z n (b : Bool),
      (if b then (batchOTFamily c msgLen OT).realGame W₂ setup I (envOf Z) n
       else (batchOTFamily c msgLen OT).idealGame
         (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
         (envOf Z) n) =
        (setup n).bind fun d => open scoped Classical in
          if hd : d ∈ (setup n).support then
            (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
              (ProbComp.eval (OracleComp.pi (π n).sampleCoins)).bind fun r =>
                let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                  (transferQueries n (c n) ch.inputs r i)
                (if b then (OT n d).realJoint (W₂ n d)
                    (subCoalition (Function.Embedding.refl (Fin 2)) I) q
                 else ProbComp.eval
                    (idealJoint (batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
                    (subCoalition (Function.Embedding.refl (Fin 2)) I)
                    ((subCoalition_refl I).symm ▸ S_OT n d) q)).bind
                  fun otRes => ProbComp.eval (dist S_OT Z n d ch.inputs r ch.state
                    (liftOTOutcome (c n).evaluatorLen (msgLen n)
                      (transferQueries n (c n) ch.inputs r) otRes))
          else PMF.pure false)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup I
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedYaoFamily c msgLen OT π).SemiHonestSecure W₂ (fun n _ => f n) setup I E_c := by
  obtain ⟨S_OT, hS_OT_ppt, hS_OT_sec⟩ := hOT
  refine ⟨S_of S_OT, hS_ppt S_OT hS_OT_ppt, fun Z hZ =>
    negligible_of_eventually_le (hS_OT_sec _ (hEnv_ppt Z hZ)) ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hreal := eval_composedYao_realGame W₂ setup π Z (envOf Z) n (dist S_OT Z n)
    (fun d x r st => hbind S_OT Z n d x r st _)
    (by simpa only [↓reduceIte] using hgame S_OT Z n true)
  have hideal : (composedYaoFamily c msgLen OT π).idealGame (fun m _ => f m) setup I
        (S_of S_OT) Z n =
      (batchOTFamily c msgLen OT).idealGame
        (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m))) setup I S_OT
        (envOf Z) n := by
    have h := hgame S_OT Z n false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    simp only [ProtocolFamily.idealGame]
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    rw [hS_c, ← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind,
      hS₁ hn ch.inputs, Protocol.bind_realJoint_composeDistinguisher_eq_kernelRun]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hgCoins : (r 0 : List Bool).length = G.coins n (c n).fn := by
      have hr0 := (ProbComp.mem_support_pi_iff _ r).mp hr 0
      rw [hsample n] at hr0
      change (r 0 : List Bool) ∈ (ProbComp.eval (BitString.sampleList (G.coins n (c n).fn))).support
        at hr0
      rw [BitString.eval_sampleList] at hr0
      exact BitString.mem_support_uniformList_iff.mp hr0
    have hqLen : ∀ j b, (transferQueries n (c n) ch.inputs r 0 j b).length = msgLen n :=
      fun j b => length_garblerOffer_of_hasTokenLength (hlabel n hn) hgCoins j b
    rw [hbind S_OT Z n d ch.inputs r ch.state
      (fun op J q => ProbComp.eval (idealJoint (batchOTWorld (c n).evaluatorLen (List Bool) op) J
        (liftOTSim c msgLen W₂ S_OT n d op J) q)),
      eval_idealJoint_liftOTSim c msgLen W₂ S_OT n d (subCoalition_refl I) _ hqLen, PMF.bind_map]
    rfl
  rw [hreal, hideal]

/-- Step towards Theorem 7 of [LindellPinkas2009] and Theorem 14 of [BellareHoangRogaway2012] for
a corrupted garbler (`{0}`) in `composedOneSidedFamily` (#6045, #5293), not the full two-party
theorem: given an efficient, projective, correct garbling scheme `G`, uniform polynomial-time
parameter and token-length schedules `c` and `msgLen` matching `Scheme.HasTokenLength`, and any
semi-honest secure fixed-length batched-OT protocol family `OT` for
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` at `{0}`,
`composedOneSidedFamily G c msgLen OT` is semi-honest secure at `{0}`. The proof reduces directly
to `OT` through the certified uniform reduction `Yao.oneSidedTransferEnv`
(`Yao.isPPT_oneSidedTransferEnv`). Deviations: fixed-width `projectiveEncode`, batched (not
per-bit) OT, deterministic polynomial-time `(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and
stand-alone uniform strict-PPT environments. -/
theorem composedOneSidedFamily_semiHonestSecure_garbler {encFn : Fn ↪ List Bool}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (heff : G.IsEfficient encFn)
    (c : ℕ → Params G) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup {0}
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedOneSidedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) setup {0}
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  composedFamily_semiHonestSecure_of_hybrid W₂ setup encDesc coinsOT recvOT
    (fun n => oneSidedProtocol G n (c n)) (fun _ => rfl) hlabel
    (fun n => oneSidedFunctionality G (c n))
    (fun n => oneSidedGarblerSim G n (c n))
    (fun hn => idealJoint_oneSidedGarblerSim hproj hcorrect hn (c _))
    (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)
    (fun S_OT n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n))
      (liftOTSim c msgLen W₂ S_OT n d))
    (fun _ hS_OT => isPPT_composedOneSidedGarblerSim heff hc hmsgLen hS_OT) rfl
    (oneSidedTransferEnv G c msgLen OT {0})
    (fun _ hZ => isPPT_oneSidedTransferEnv heff hc hmsgLen hZ)
    (fun S_OT Z n d x r st => oneSidedTransferDistinguisher n (c n)
      (liftOTSim c msgLen W₂ S_OT n d) {0} x r (Z.guess n d st))
    (fun _ _ _ _ _ _ _ _ => by
      simp only [oneSidedProtocol, kernelRun, oneSidedTransferDistinguisher, roundDistinguisher,
        kernelProg, pmf_norm]
      rfl)
    (fun S_OT Z n => eval_batchOTGame_oneSidedTransferEnv c msgLen OT W₂ setup {0} S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n)
    hOT

/-- Step towards Theorem 7 of [LindellPinkas2009] for a corrupted garbler (`{0}`) in
`composedFamily` (#6045, #5293), not the full two-party theorem: given an efficient, projective,
correct garbling scheme `G`, uniform polynomial-time parameter and token-length schedules `c` and
`msgLen` matching `Scheme.HasTokenLength`, and any semi-honest secure fixed-length batched-OT
protocol family `OT` for `batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` at `{0}`,
`composedFamily G c msgLen OT` is semi-honest secure at `{0}`. The proof reduces directly to `OT`
through the certified uniform reduction `Yao.transferEnv` (`Yao.isPPT_transferEnv`). Deviations:
fixed-width `projectiveEncode`, batched (not per-bit) OT, deterministic polynomial-time
`(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and stand-alone uniform strict-PPT
environments. -/
theorem composedFamily_semiHonestSecure_garbler {encFn : Fn ↪ List Bool}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (heff : G.IsEfficient encFn)
    (c : ℕ → Params G) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
      ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc)
    (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂)
    (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup {0}
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => functionality G (c n)) setup {0}
      (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  composedFamily_semiHonestSecure_of_hybrid W₂ setup encDesc coinsOT recvOT
    (fun n => protocol G n (c n)) (fun _ => rfl) hlabel (fun n => functionality G (c n))
    (fun n => garblerSim G n (c n)) (fun hn => idealJoint_garblerSim hproj hcorrect hn (c _))
    (composedEncoding G c msgLen encDesc coinsOT recvOT)
    (fun S_OT n d => composeSim (protocol G n (c n)) (garblerSim G n (c n))
      (liftOTSim c msgLen W₂ S_OT n d))
    (fun _ hS_OT => isPPT_composedGarblerSim heff hc hmsgLen hS_OT) rfl
    (transferEnv G c msgLen OT {0}) (fun _ hZ => isPPT_transferEnv heff hc hmsgLen hZ)
    (fun S_OT Z n d x r st => transferDistinguisher n (c n) (liftOTSim c msgLen W₂ S_OT n d) {0}
      x r (Z.guess n d st))
    (fun _ _ _ _ _ _ _ _ => by
      simp only [protocol, kernelRun, transferDistinguisher, roundDistinguisher, kernelProg,
        pure_bind, pmf_norm]
      rfl)
    (fun S_OT Z n => eval_batchOTGame_transferEnv c msgLen OT W₂ setup {0} S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n)
    hOT

end CompositionTheorems

end Cslib.Crypto.Protocols.MPC.Yao
