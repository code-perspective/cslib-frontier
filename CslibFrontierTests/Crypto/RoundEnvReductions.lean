/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Protocols.MPC.BatchOT.SequentialSecurityPPT
import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.WordMachinery
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainChallenge
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Games
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for the reductions from a sampled environment of a challenged round

A client of `Composition.ForallChallenge`, `composeRoundEnvProg`, `Protocol.realJointProg`,
`PrimeOrderGroupFamily.roundEnvToDDHDistinguisher` and
`PrimeOrderGroupFamily.roundEnvToKDFDistinguisher` under module encapsulation.

* The boundaries of `ForallChallenge`: it holds at the end of the steps, and a message round passes
  it to the remaining steps from the states after the delivery. Along the steps of `maskedOT`, one
  oracle round followed by one message round, it is the predicate at the corrupted slots
  `subCoalition parties I` and the queries of the current states; a predicate that never holds
  makes it false. A definition that skipped the oracle round, or that read the coalition `I`
  instead of its slots, fails these checks.
* The real execution of the fair-coin DDH transfer in the plain model is a program:
  `Protocol.eval_realJointProg` at `ddhOTProbProtocol` in `noOracleWorld`.
* The support hypothesis of `advantage_bind_roundGame_ddhOTProb_le` holds for an environment that
  really challenges: the program `composeRoundEnvProg` of hop `0` of `maskedOT` over the fair-coin
  DDH transfer, for a corrupted receiver. The theorem is applied to it.
* The support hypothesis of `advantage_bind_roundGame_kdfMaskedOT_eq_kdf` holds for an environment
  that returns a challenge with the corrupted slots `{1}` and a chosen value of the right length.
  The theorem is applied to it.
* `advantage_bind_roundGame_kdfMaskedOT_le_kdf` applies to the same environment with the fair-coin
  pads `F.kdfPadsProb n d`, whose distance `2 / 2 ^ n` from the uniform pads is
  `advantage_bind_kdfPadsProb_le`; the bound is ascribed with `2 / 2 ^ n + 2 / 2 ^ n`.
* An environment that has decided its bit: both distinguishers return it and ignore their inputs.
* A challenge with the corrupted slots `{0}` is rejected: the DDH distinguisher returns `false`, so
  its guard on the coalition is exercised.
* `advantage_bind_padHiding_le_kdf` and `advantage_bind_padTransfer_le_ddh` apply to a decided
  environment, whose support has no challenge.
* `eval_composeSeqBatchOTRoundEnvProg` is applied to a batch over the fair-coin DDH transfer, and
  `Yao.forallChallenge_protocol_iff` shows that a predicate that never holds fails at the batched
  transfer of Yao's hybrid protocol.
* `advantage_bind_compose_seqBatchOT_maskedOT_le_sum_roundGame` is applied to Yao's protocol over
  the masked transfer with `F.kdfMask` and `F.kdfPadsProb` over the fair-coin DDH transfer, with
  the group description drawn from a setup program.
* The real game of `Yao.kdfDDHProbFamily` is, by `rfl`, the setup, the choosing stage of the
  environment, the real joint distribution of the four-level composed protocol with the fair-coin
  pads in the plain model, and the guessing stage.
* `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le` is applied to an arbitrary setup
  law and environment, and its bound `(c n).evaluatorLen * (2 / 2 ^ n)` is ascribed.
* Non-vacuous strict-PPT certificate witnesses for `ddhOTProbReduction`,
  `maskedOTToDDHProbDistinguisher`, and `roundEnvToDDHDistinguisher` (discharging `F.DDH setup`),
  plus a boundary witness confirming `maskedOTDDHProbReceiverViewWords` preserves unreduced raw
  coin bit strings (`[]` vs `[false]`).
* External `module` non-vacuity witnesses for `CompositionSystem`
  (`CompositionSystem.isPPT_composeRoundEnvToSubEnv`,
  `CompositionSystem.eval_composeRoundEnvToSubEnv_eq`,
  `ProtocolFamily.SemiHonestSecure.compose_fixedSchedule`): both a generic 1-oracle-round
  pass-through witness over an arbitrary 2-party subprotocol family `Sub` (supplying `hSub` only
  for the single occurring sub-coalition `I`) and a 0-hypothesis concrete `Bool`-valued pass-through
  instance over `noOracleWorld` with a non-constant input-reading PPT environment `Z`.
* External `module` non-vacuity witnesses for
  `CslibFrontier.Crypto.Protocols.MPC.BatchOT.SequentialSecurityPPT`
  exercising `SeqBatchOTSubRealPPT`, `seqBatchOTSubEnv`, `isPPT_seqBatchOTSubEnv`,
  `eval_seqBatchOTSubEnv_eq`, `advantage_seqBatchOT_le_mul`,
  `ProtocolFamily.SemiHonestSecure.seqBatchOT`, `SeqBatchOTSystem` (and its family/encoding
  projections), `SeqBatchOTSystem.composeSeqBatchOTRoundEnvToSubEnv`,
  `SeqBatchOTSystem.isPPT_composeSeqBatchOTRoundEnvToSubEnv`,
  `SeqBatchOTSystem.eval_composeSeqBatchOTRoundEnvToSubEnv_eq`,
  `SeqBatchOTSystem.advantage_compose_seqBatchOT_le_add_sum_subEnv`, and
  `ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule` on a zero-hypothesis
  concrete 1-round `SeqBatchOTSystem` over `noOracleWorld` with a non-constant choice-bit-reading
  PPT environment `Z`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RoundEnvReductions

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability

/-- At the end of the steps `ForallChallenge` holds, whatever the predicate. -/
example {m : ℕ} {spec : MultiOracleSpec} (I : Finset (Fin m))
    (Q : (op : spec.Op) → Finset (Fin (spec.arity op)) →
      ((s : Fin (spec.arity op)) → spec.Query op s) → Prop)
    {State Out : Fin m → Type} (output : (i : Fin m) → State i → Out i)
    (st : (i : Fin m) → State i) :
    ForallChallenge I Q (Steps.done (spec := spec) output) st :=
  trivial

/-- A message round is passed through: the predicate is asked of the remaining steps, from the
states after the delivery. -/
example {m : ℕ} {spec : MultiOracleSpec} (I : Finset (Fin m))
    (Q : (op : spec.Op) → Finset (Fin (spec.arity op)) →
      ((s : Fin (spec.arity op)) → spec.Query op s) → Prop)
    {State Out : Fin m → Type} {s₀ r₀ : Fin m} {Msg : Type} {sc : Schedule m spec}
    (send : State s₀ → Msg)
    (next : Steps (fun i => State i × (Round.message (spec := spec) s₀ r₀ Msg).Received i) Out sc)
    (st : (i : Fin m) → State i) :
    ForallChallenge I Q (Steps.message send next) st ↔
      ForallChallenge I Q next (fun i => (st i, Round.deliverMessage (send (st s₀)) i)) :=
  Iff.rfl

/-- Along `maskedOT`, `ForallChallenge` is the predicate at the slots of the coalition and the
queries of the current states; the message round and the end of the steps add nothing. -/
example {G M : Type} (mask unmask : G → M → M) (samplePads : ProbComp (G × G))
    (I : Finset (Fin 2))
    (Q : Unit → Finset (Fin 2) → ((s : Fin 2) → OTIn G s) → Prop)
    (st : (i : Fin 2) → OTIn M i × MaskedOTCoins G i) :
    ForallChallenge (spec₁ := otSpec G) I Q (maskedOT mask unmask samplePads).steps st ↔
      Q () (subCoalition (Function.Embedding.refl (Fin 2)) I)
        (fun s => maskedOTQuery s (st s)) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => trivial⟩⟩

/-- A predicate that never holds fails at the oracle round of `maskedOT`. -/
example {G M : Type} (mask unmask : G → M → M) (samplePads : ProbComp (G × G))
    (I : Finset (Fin 2)) (st : (i : Fin 2) → OTIn M i × MaskedOTCoins G i) :
    ¬ ForallChallenge (spec₁ := otSpec G) I (fun _ _ _ => False)
      (maskedOT mask unmask samplePads).steps st :=
  fun h => h.1

/-- The real joint distribution of the fair-coin DDH transfer in the plain model is the law of a
program. -/
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (I : Finset (Fin 2))
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval ((F.ddhOTProbProtocol n d).realJointProg noOracleWorld I x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld I x :=
  Protocol.eval_realJointProg _ _ _ _

/-- Non-vacuity of `advantage_bind_roundGame_ddhOTProb_le`: the environment of hop `0` of
`maskedOT` over the fair-coin DDH transfer, as a program, challenges the corrupted receiver only,
so the theorem applies to it. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (n : ℕ) {M : Type}
    (mask unmask : (d : F.Desc) → F.Carrier d → M → M)
    (samplePads : (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ d {1} = F.ddhOTReceiverSimProb n d) (x : (i : Fin 2) → OTIn M i)
    (D : (d : F.Desc) → ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn M)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) M))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) M)) i) ×
      ((i : Fin 2) → OTOut M i) → ProbComp Bool) :=
  F.advantage_bind_roundGame_ddhOTProb_le setup n S₂ hS₂
    (fun n d => composeRoundEnvProg (maskedOT (mask d) (unmask d) (samplePads d))
      (otWorld (F.Carrier d))
      (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
      (fun _ => S₂ d) {1} x (D d) 0)
    fun d c hc => by
      rw [eval_composeRoundEnvProg (maskedOT (mask d) (unmask d) (samplePads d))
        (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
        (fun _ J q => Protocol.eval_realJointProg _ _ J q)] at hc
      exact ForallChallenge.of_mem_support_composeRoundEnv (Q := fun _ J _ => J = {1})
        (maskedOT (mask d) (unmask d) (samplePads d)) _ _ _ _ {1} _ _ _
        (fun _ _ => ⟨Finset.ext fun _ => mem_subCoalition, fun _ => trivial⟩) hc

/-- Non-vacuity of `advantage_bind_roundGame_kdfMaskedOT_eq_kdf`: an environment that returns a
challenge with the corrupted slots `{1}` and a chosen value of length `msgLen n` satisfies the
support hypothesis, so the theorem applies to it. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)))
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (q : (s : Fin 2) → OTIn (List Bool) s)
    (hq : (otOutputs (M := List Bool) q 1 : List Bool).length = msgLen n)
    (g : (d : F.Desc) → ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool) :=
  F.advantage_bind_roundGame_kdfMaskedOT_eq_kdf setup H msgLen n Sm hSm
    (fun _ d => pure (.inr ⟨(), {1}, q, g d⟩)) hH
    fun d _ c hc => by
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
      obtain rfl := Sum.inr.inj hc
      exact ⟨rfl, hq⟩

/-- Non-vacuity of `advantage_bind_roundGame_kdfMaskedOT_le_kdf` at the fair-coin pads: the same
environment satisfies its hypotheses, the pads are within `2 / 2 ^ n` of the uniform ones, and the
bound has the two statistical terms. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (hH : ∀ d (r : F.Carrier d), (H (d, F.encode d r)).length = msgLen n)
    (q : (s : Fin 2) → OTIn (List Bool) s)
    (hq : (otOutputs (M := List Bool) q 1 : List Bool).length = msgLen n)
    (g : (d : F.Desc) → ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → ProbComp Bool) :=
  (F.advantage_bind_roundGame_kdfMaskedOT_le_kdf setup H msgLen n (fun d => F.kdfPadsProb n d)
    (fun d k => F.advantage_bind_kdfPadsProb_le n d k) Sm hSm
    (fun _ d => pure (.inr ⟨(), {1}, q, g d⟩)) (fun d _ => hH d)
    (fun d _ c hc => by
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
      obtain rfl := Sum.inr.inj hc
      exact ⟨rfl, hq⟩) :
    Game.advantage _ _ ≤ Game.advantage (F.kdfIdealGame setup msgLen _ n)
      (F.kdfRealGame setup H _ n) + (2 / 2 ^ n + 2 / 2 ^ n))

/-- A decided environment: the DDH distinguisher returns its bit and ignores the triple. -/
example (F : PrimeOrderGroupFamily) (b : Bool) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    F.roundEnvToDDHDistinguisher (fun _ _ => pure (.inl b)) n d u v w = pure b := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, pure_bind]

/-- A decided environment: the key-derivation distinguisher returns its bit and ignores its
inputs. -/
example (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (b : Bool) (n : ℕ)
    (d : F.Desc) (u v : F.Carrier d) (key : List Bool) :
    F.roundEnvToKDFDistinguisher H (fun _ _ => pure (.inl b)) n d u v key = pure b := by
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher, pure_bind]

/-- A challenge with the corrupted slots `{0}` is rejected: the DDH distinguisher returns
`false`. -/
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (x : (d : F.Desc) → (i : Fin 2) → OTIn (F.Carrier d) i)
    (g : (d : F.Desc) → ((s : ({0} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s) → ProbComp Bool) :
    F.roundEnvToDDHDistinguisher (fun _ d => pure (.inr ⟨(), {0}, x d, g d⟩)) n d u v w =
      pure false := by
  have h : ¬ (({0} : Finset (Fin 2)) = {1}) := by decide
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, pure_bind, h, ↓reduceDIte]

/-- The pad-hiding hop applies to a decided environment: no challenge is in its support. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hH : ∀ d (r : F.Carrier d), (H (d, F.encode d r)).length = msgLen n) (b : Bool) :=
  F.advantage_bind_padHiding_le_kdf setup H msgLen n Sm hSm S₂ (fun d _ => hH d)
    (fun _ _ => pure (.inl b)) fun d _ c hc => by
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
      cases hc

/-- The pad-transfer hop applies to a decided environment: no challenge is in its support. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (n : ℕ)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) (b : Bool) :=
  F.advantage_bind_padTransfer_le_ddh setup H F.kdfPadsProb n S₂ hS₂ (fun _ _ => pure (.inl b))
    fun d c hc => by
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
      cases hc

/-- The environment of a transfer of a batch over the fair-coin DDH transfer is a program. -/
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m k : ℕ}
    {sc₁ : Schedule m (batchOTSpec k (F.Carrier d))} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m (batchOTSpec k (F.Carrier d)) sc₁ In Coins₁ Out)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In
        (Schedule.ComposedCoins
          (fun _ => Schedule.ComposedCoins
            (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (fun _ => Unit)
            (seqBatchOTSchedule k (F.Carrier d))) Coins₁ sc₁)
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (seqBatchOTSchedule k (F.Carrier d))) sc₁) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) (t j : ℕ) :=
  eval_composeSeqBatchOTRoundEnvProg k (F.Carrier d) P noOracleWorld (F.ddhOTProbProtocol n d) S₂
    I x D t j

section Yao

open Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC.Yao

/-- Yao's hybrid protocol has an oracle round: a predicate that never holds fails along its
steps. -/
example {Fn : Type} (Gs : Scheme Fn) (n : ℕ) (c : Params Gs) (I : Finset (Fin 2))
    (x : (i : Fin 2) → Input c i) (r : (i : Fin 2) → Coins i) :
    ¬ ForallChallenge I (fun _ _ _ => False) (protocol Gs n c).steps (fun i => (x i, r i)) :=
  fun h => (Yao.forallChallenge_protocol_iff n c I _ x r).1 h

/-- The sum over the transfers of Yao's protocol over the masked transfer over the fair-coin DDH
transfer, with the group description drawn from a setup program. -/
example {Fn : Type} {Gs : Scheme Fn} (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (x : (n : ℕ) → F.Desc → (i : Fin 2) → Input (c n) i)
    (D : (n : ℕ) → (d : F.Desc) → ((i : ({1} : Finset (Fin 2))) → PartyView (Input (c n))
        (Schedule.ComposedCoins
          (fun _ => Schedule.ComposedCoins
            (fun _ => Schedule.ComposedCoins
              (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
              (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
            (fun _ => Unit) (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
          Coins (schedule (c n)))
        (Schedule.compose
          (fun _ => Schedule.compose
            (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (maskedOTSchedule (F.Carrier d) (List Bool)))
            (seqBatchOTSchedule (c n).evaluatorLen (List Bool)))
          (schedule (c n))) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n N : ℕ) (hN : (schedule (c n)).oracleRounds ≤ N) :=
  advantage_bind_compose_seqBatchOT_maskedOT_le_sum_roundGame
    ((ProbComp.eval (setup n)).map Sum.inr) (c n).evaluatorLen
    (fun _ : F.Desc => protocol Gs n (c n)) (fun d => F.kdfMask H d) (fun d => F.kdfMask H d)
    (fun d => F.kdfPadsProb n d) (fun _ => noOracleWorld) (fun d => F.ddhOTProbProtocol n d)
    (fun d => Sm n d) (fun d => S₂ n d) (fun _ => functionality Gs (c n)) (fun _ => T₁ n)
    (fun _ => {1}) (x n) (D n) N (fun _ => hN)

/-- The real game of the plain-model family unfolds to the setup, the choice of the environment,
the real joint distribution of the composed protocol with the fair-coin pads, and the guess. -/
example {Fn : Type} {Gs : Scheme Fn} (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) (I : Finset (Fin 2))
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup I) (n : ℕ) :
    (kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup I Z n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (((protocol Gs n (c n)).compose fun _ =>
              (seqBatchOT (c n).evaluatorLen (List Bool)).compose fun _ =>
                (F.kdfMaskedOTProb H n d).compose fun _ =>
                  F.ddhOTProbProtocol n d).realJoint noOracleWorld I ch.inputs).bind fun r =>
              ProbComp.eval (Z.guess n d ch.state r)
        else PMF.pure false :=
  rfl

/-- The garbler bound for Yao's protocol in the plain model against an environment, for any setup
law: `2 / 2 ^ n` per transfer. -/
example {Fn : Type} {Gs : Scheme Fn}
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
    {n : ℕ} (hn : 0 < n)
    (hT₁ : T₁ n {0} = garblerSim Gs n (c n))
    (hSm : ∀ d, Sm n d {0} = maskedOTSenderSimWith (F.kdfPadBitsProb n d))
    (hS₂ : ∀ d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : Gs.HasTokenLength n (c n).fn (msgLen n)) :=
  (Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen c
    T₁ Sm S₂ Z hn hT₁ hSm hS₂ hH hlabel :
    Game.advantage
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0} _ Z n)
        ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0} Z n) ≤
      (c n).evaluatorLen * (2 / 2 ^ n))

end Yao

section DDHProbPPT

open PrimeOrderGroupFamily Turing.MultiTapeTM

/-- Distinct raw coin bit strings (`[]` vs `[false]`) with identical `ZMod (F.order d)` residue `0`
remain distinct in `maskedOTDDHProbReceiverViewWords`. -/
example (F : PrimeOrderGroupFamily) (d : F.Desc) (u : F.Carrier d)
    (reply : (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d))
    (msg : List Bool × List Bool) :
    let mkView (bs : List Bool) :
        PartyView (OTIn (List Bool))
          (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool))) 1 :=
      { input := false
        coins := ((), (fun s hs => by obtain rfl : s = 1 := hs; exact bs, ()))
        received := (fun _ => u, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide),
          fun _ => reply, fun _ => msg, ()) }
    (BitString.binaryValue ([] : List Bool) : ZMod (F.order d)) =
      (BitString.binaryValue [false] : ZMod (F.order d)) ∧
    F.maskedOTDDHProbReceiverViewWords encBits d (mkView []) ≠
      F.maskedOTDDHProbReceiverViewWords encBits d (mkView [false]) := by
  refine ⟨rfl, fun h => ?_⟩
  rcases MaskedOTDDHProbReceiverViewWords.mk.inj h with ⟨hp, -, -⟩
  rcases DDHOTReceiverViewWords.mk.inj hp with ⟨-, hb, -⟩
  cases hb

/-- Non-vacuous witness for `isPPTOn_ddhOTProbReduction` and application of `F.DDH setup`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup) :
    let inputs (d : F.Desc) : (i : Fin 2) → OTIn (F.Carrier d) i :=
      Fin.cases (motive := fun i => OTIn (F.Carrier d) i) (0, F.generator d) fun _ => true
    let D : GuessInput F.ddhOTProbFamily {1} → ProbComp Bool :=
      fun y => pure (y.state == [true, false])
    let red : F.DDHDistinguisher := fun n d =>
      F.ddhOTProbReduction n d (inputs d) (fun r => D ⟨n, d, [true, false], r.1, r.2⟩)
    red.IsPPT ∧ Negligible fun n =>
      Game.advantage (F.ddhRealGame setup red n) (F.ddhRandomGame setup red n) := by
  have hd : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters) F.encDDHInput
      F.encDesc := F.encDDHInput_groupParameters_polyTime .id'
  have hin : ComputableInPolyTime
      (fun (x : F.DDHInput) (i : Fin 2) => F.ddhOTEncoding.input.rep x.secParam x.groupParameters i
        (Fin.cases (motive := fun i => OTIn (F.Carrier x.groupParameters) i)
          (0, F.generator x.groupParameters) (fun _ => true) i))
      F.encDDHInput (encDPi F.ddhOTEncoding.input.enc) := by
    refine ComputableInPolyTime.dpi fun i =>
      Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i
    · exact (computableInPolyTime_encode_zero hd).prod (computableInPolyTime_encode_generator hd)
    · exact ComputableInPolyTime.const true
  have hD : IsPPTOn (encGuessInput F.ddhOTEncoding) encBool
      (fun y : GuessInput F.ddhOTProbFamily {1} => pure (y.state == [true, false])) :=
    (ComputableInPolyTime.beq (encGuessInput_state_polyTime F.ddhOTEncoding .id')
      (ComputableInPolyTime.const [true, false])).isPPTOn
  have hred := F.isPPTOn_ddhOTProbReduction .id' hin (ComputableInPolyTime.const [true, false]) hD
  exact ⟨hred, hDDH _ hred⟩

/-- Non-vacuous witness for `isPPTOn_maskedOTToDDHProbDistinguisher` using `F.kdfMask` with a
polynomial-time key-derivation function and an arbitrary uncertified simulator family `S₂`,
and application of `F.DDH setup`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (H : F.Desc × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J) :
    let inputs : (i : Fin 2) → OTIn (List Bool) i :=
      Fin.cases (motive := fun i => OTIn (List Bool) i) ([true, true], [false, false]) fun _ => true
    let coins (d : F.Desc) : (i : Fin 2) → MaskedOTCoins (F.Carrier d) i :=
      Fin.cases (motive := fun i => MaskedOTCoins (F.Carrier d) i) (0, F.generator d) fun _ => ()
    let D : F.MaskedOTDDHProbGuessInput (List Bool) → ProbComp Bool :=
      fun y => pure (y.output == [false, false])
    let red : F.DDHDistinguisher := fun n d =>
      F.maskedOTToDDHProbDistinguisher n d (F.kdfMask H d) (F.kdfMask H d) (S₂ n d)
        inputs (coins d)
        (fun r => D ⟨n, d, [false], r.1 ⟨1, Finset.mem_singleton_self 1⟩, r.2 1⟩)
    red.IsPPT ∧ Negligible fun n =>
      Game.advantage (F.ddhRealGame setup red n) (F.ddhRandomGame setup red n) := by
  have hd := F.encDDHInput_groupParameters_polyTime .id'
  have hmask : ComputableInPolyTime
      (fun p : F.MaskedOTPadInput (List Bool) => F.kdfMask H p.desc p.pad p.msg)
      (F.encMaskedOTPadInput encBits) encBits := by
    unfold PrimeOrderGroupFamily.kdfMask
    have hkey : ComputableInPolyTime
        (fun p : F.MaskedOTPadInput (List Bool) => H (p.desc, F.encode p.desc p.pad))
        (F.encMaskedOTPadInput encBits) encBits :=
      hH.comp ((encMaskedOTPadInput_desc_polyTime F encBits .id').prod
        (encMaskedOTPadInput_pad_polyTime F encBits .id'))
    have hmsg := encMaskedOTPadInput_msg_polyTime F encBits .id'
    have hlen : ComputableInPolyTime
        (fun p : F.MaskedOTPadInput (List Bool) => (H (p.desc, F.encode p.desc p.pad)).length)
        (F.encMaskedOTPadInput encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hkey
    fun_prop
  have hD : IsPPTOn (F.encMaskedOTDDHProbGuessInput encBits) encBool
      (fun y : F.MaskedOTDDHProbGuessInput (List Bool) => pure (y.output == [false, false])) :=
    (ComputableInPolyTime.beq (encMaskedOTDDHProbGuessInput_output_polyTime F encBits .id')
      (ComputableInPolyTime.const [false, false])).isPPTOn
  let inputs : (i : Fin 2) → OTIn (List Bool) i :=
    Fin.cases (motive := fun i => OTIn (List Bool) i) ([true, true], [false, false]) fun _ => true
  let coins (d : F.Desc) : (i : Fin 2) → MaskedOTCoins (F.Carrier d) i :=
    Fin.cases (motive := fun i => MaskedOTCoins (F.Carrier d) i) (0, F.generator d) fun _ => ()
  have hred := F.isPPTOn_maskedOTToDDHProbDistinguisher (enc := F.encDDHInput) (encM := encBits)
    (mask := F.kdfMask H) (unmask := F.kdfMask H) (x := id)
    (fun x => S₂ x.secParam x.groupParameters) (inputs := fun _ => inputs)
    (coins := fun x => coins x.groupParameters) (state := fun _ => [false])
    (D := fun y => pure (y.output == [false, false])) .id'
    (.const [true, true]) (.const [false, false]) (.const true)
    (computableInPolyTime_encode_zero hd) (computableInPolyTime_encode_generator hd)
    (.const [false]) hmask hmask hD
  exact ⟨hred, hDDH _ hred⟩

/-- A coin-flipping `DDHOTReceiverRoundEnv` exercising both the decided (`Sum.inl`) and challenged
(`Sum.inr`) branches: on `true` it immediately decides `true`, and on `false` it challenges the
pad transfer on `(0, g)` with choice bit `false` and state `[true]`. -/
noncomputable def coinFlipDDHOTRoundEnv (F : PrimeOrderGroupFamily) : F.DDHOTReceiverRoundEnv where
  choose _ d := do
    let decideNow ← ProbComp.uniform Bool
    if decideNow then
      pure (.inl true)
    else
      pure (.inr ⟨Fin.cases (motive := fun i => OTIn (F.Carrier d) i) (0, F.generator d)
        (fun _ => false), [true]⟩)
  guess _ _ st _ := pure (st == [true])

/-- `coinFlipDDHOTRoundEnv` satisfies `DDHOTReceiverRoundEnv.IsPPT`, certifying
`roundEnvToDDHDistinguisher` and yielding negligible round-game advantage under `F.DDH setup`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    (F.roundEnvToDDHDistinguisher (coinFlipDDHOTRoundEnv F).toRoundEnv).IsPPT ∧
    Negligible fun n => Game.advantage
      ((setup n).bind fun d => (ProbComp.eval ((coinFlipDDHOTRoundEnv F).toRoundEnv n d)).bind
        (roundGame fun op J q =>
          ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q)))
      ((setup n).bind fun d => (ProbComp.eval ((coinFlipDDHOTRoundEnv F).toRoundEnv n d)).bind
        (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) := by
  let encIn := encProd encUnary F.encDesc
  let encP := encProd encIn encBool
  let encC := encProd (encDPi F.ddhOTEncoding.input.enc) encBits
  have hd : ComputableInPolyTime
      (fun (⟨⟨_, d⟩, _⟩ : (ℕ × F.Desc) × Bool) => d) encP F.encDesc :=
    (ComputableInPolyTime.snd encUnary F.encDesc).comp (ComputableInPolyTime.fst encIn encBool)
  have hchal : ComputableInPolyTime
      (fun (⟨⟨n, d⟩, _⟩ : (ℕ × F.Desc) × Bool) =>
        ((fun i => F.ddhOTEncoding.input.rep n d i
          (Fin.cases (motive := fun i => OTIn (F.Carrier d) i)
            (0, F.generator d) (fun _ => false) i)), ([true] : List Bool)))
      encP encC := by
    refine (ComputableInPolyTime.dpi fun i => ?_).prod (.const [true])
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i
    · exact (computableInPolyTime_encode_zero hd).prod (computableInPolyTime_encode_generator hd)
    · exact ComputableInPolyTime.const false
  have hstep : ComputableInPolyTime
      (fun (⟨⟨n, d⟩, b⟩ : (ℕ × F.Desc) × Bool) =>
        if b then Sum.inl true
        else Sum.inr ((fun i => F.ddhOTEncoding.input.rep n d i
          (Fin.cases (motive := fun i => OTIn (F.Carrier d) i)
            (0, F.generator d) (fun _ => false) i)), ([true] : List Bool)))
      encP F.encDDHOTReceiverRoundChoice :=
    (ComputableInPolyTime.snd encIn encBool).ite'
      ((ComputableInPolyTime.sumInl encBool encC).comp (.const true))
      ((ComputableInPolyTime.sumInr encBool encC).comp hchal)
  have hE : (coinFlipDDHOTRoundEnv F).IsPPT :=
    { choose := ((isPPTOn_uniform_bool encIn).map_pair hstep).congr fun ⟨n, d⟩ => by
        simp only [coinFlipDDHOTRoundEnv, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun b => ?_)
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_map,
          Sum.map_inl, Sum.map_inr, id]
      guess := (ComputableInPolyTime.beq (encGuessInput_state_polyTime F.ddhOTEncoding .id')
        (.const [true])).isPPTOn }
  exact ⟨F.isPPT_roundEnvToDDHDistinguisher hE,
    DDH.negligible_bind_roundGame_ddhOTProb hDDH S₂ hS₂ hE⟩

end DDHProbPPT

section CompositionPPT

open Turing.MultiTapeTM

private theorem passThroughStepsPPT_query {Desc : Type}
    {Query : ℕ → Desc → Fin 2 → Type}
    (encDesc : Desc ↪ List Bool) (qEnc : PartyEncoding Desc 2 Query) (s : Fin 2) :
    ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => Query n d s × Unit) =>
        qEnc.enc s (qEnc.rep p.secParam p.desc s p.val.1))
      (encParamValue encDesc (fun n d =>
        encProd ((qEnc.rep n d s).trans (qEnc.enc s))
          ((Function.Embedding.refl Unit).trans encUnit)))
      encBits := by
  let encSt (n : ℕ) (d : Desc) := encProd ((qEnc.rep n d s).trans (qEnc.enc s))
    ((Function.Embedding.refl Unit).trans encUnit)
  have _ := encParamValue_val_polyTime encDesc encSt .id'
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hcomp : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => Query n d s × Unit) =>
        ((Decoder.pair Decoder.bits Decoder.bits).decode (encSt p.secParam p.desc p.val)).1)
      (encParamValue encDesc encSt) encBits := by polytime
  refine hcomp.of_enc_eq fun p => ?_
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).decode_enc
    (qEnc.enc s (qEnc.rep p.secParam p.desc s p.val.1), encUnit p.val.2)
  simpa only [encSt, encProd_apply, encBits_apply, Function.Embedding.trans_apply] using
    (congrArg Prod.fst hdec).symm

private theorem passThroughStepsPPT_output {Desc : Type}
    {Query Answer : ℕ → Desc → Fin 2 → Type}
    (encDesc : Desc ↪ List Bool) (qEnc : PartyEncoding Desc 2 Query)
    (aEnc : PartyEncoding Desc 2 Answer) (i : Fin 2) :
    ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => (Query n d i × Unit) ×
          (Round.oracle (spec := indexedOracleSpec Unit (fun _ => 2)
            (fun n d _ => Query n d) (fun n d _ => Answer n d) n d) ()
            (Function.Embedding.refl (Fin 2))).Received i) =>
        aEnc.enc i (aEnc.rep p.secParam p.desc i (p.val.2 i rfl)))
      (encParamValue encDesc (fun n d => encProd
        (encProd ((qEnc.rep n d i).trans (qEnc.enc i))
          ((Function.Embedding.refl Unit).trans encUnit))
        (encSlotTuple (Function.Embedding.refl (Fin 2))
          (fun s => (aEnc.rep n d s).trans (aEnc.enc s)) i)))
      encBits := by
  let encSt (n : ℕ) (d : Desc) := encProd
    (encProd ((qEnc.rep n d i).trans (qEnc.enc i))
      ((Function.Embedding.refl Unit).trans encUnit))
    (encSlotTuple (Function.Embedding.refl (Fin 2))
      (fun s => (aEnc.rep n d s).trans (aEnc.enc s)) i)
  have _ := encParamValue_val_polyTime encDesc encSt .id'
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hcomp : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => (Query n d i × Unit) ×
          (Round.oracle (spec := indexedOracleSpec Unit (fun _ => 2)
            (fun n d _ => Query n d) (fun n d _ => Answer n d) n d) ()
            (Function.Embedding.refl (Fin 2))).Received i) =>
        ((Decoder.pair Decoder.bits Decoder.bits).decode (encSt p.secParam p.desc p.val)).2)
      (encParamValue encDesc encSt) encBits := by polytime
  refine hcomp.of_enc_eq fun p => ?_
  have h1 := congrArg Prod.snd ((Decoder.pair Decoder.bits Decoder.bits).decode_enc
    (encProd ((qEnc.rep p.secParam p.desc i).trans (qEnc.enc i))
      ((Function.Embedding.refl Unit).trans encUnit) p.val.1,
     encSlotTuple (Function.Embedding.refl (Fin 2))
      (fun s => (aEnc.rep p.secParam p.desc s).trans (aEnc.enc s)) i p.val.2))
  simp only [encSt, encProd_apply, encBits_apply] at h1 ⊢
  rw [h1]
  have hslot : slotOf (Function.Embedding.refl (Fin 2)) i = some ⟨i, rfl⟩ :=
    slotOf_eq_some (Function.Embedding.refl (Fin 2)) rfl
  simp only [encSlotTuple, Function.Embedding.coeFn_mk, hslot, Function.Embedding.trans_apply]

/-- One-oracle-round pass-through `OuterStepsPPT` for a 2-party protocol that forwards its inputs
to a single 2-party oracle call `()` and outputs the oracle answer. -/
private noncomputable def passThroughStepsPPT {Desc : Type}
    {Query Answer : ℕ → Desc → Fin 2 → Type}
    (encDesc : Desc ↪ List Bool) (qEnc : PartyEncoding Desc 2 Query)
    (aEnc : PartyEncoding Desc 2 Answer) :
    OuterStepsPPT encDesc (fun _ : Unit => qEnc) (fun _ : Unit => aEnc) aEnc
      (.oracle () (Function.Embedding.refl (Fin 2)) .nil)
      (fun n d i => Query n d i × Unit)
      (fun n d i => encProd ((qEnc.rep n d i).trans (qEnc.enc i))
        ((Function.Embedding.refl Unit).trans encUnit))
      (fun _ _ => .oracle (fun _ st => st.1) (.done fun i st => st.2 i rfl)) :=
  OuterStepsPPT.oracle (encDesc := encDesc) (qEnc := fun _ : Unit => qEnc)
    (aEnc := fun _ : Unit => aEnc) (outEnc := aEnc) (op := ())
    (parties := Function.Embedding.refl (Fin 2)) (rest := .nil)
    (State := fun n d i => Query n d i × Unit)
    (encState := fun n d i => encProd ((qEnc.rep n d i).trans (qEnc.enc i))
      ((Function.Embedding.refl Unit).trans encUnit))
    (fun _ _ _ st => st.1) (passThroughStepsPPT_query encDesc qEnc)
    (OuterStepsPPT.done (encDesc := encDesc) (qEnc := fun _ : Unit => qEnc)
      (aEnc := fun _ : Unit => aEnc) (outEnc := aEnc)
      (State := fun n d i => (Query n d i × Unit) ×
        (Round.oracle (spec := indexedOracleSpec Unit (fun _ => 2)
          (fun n d _ => Query n d) (fun n d _ => Answer n d) n d) ()
          (Function.Embedding.refl (Fin 2))).Received i)
      (encState := fun n d i => encProd
        (encProd ((qEnc.rep n d i).trans (qEnc.enc i))
          ((Function.Embedding.refl Unit).trans encUnit))
        (encSlotTuple (Function.Embedding.refl (Fin 2))
          (fun s => (aEnc.rep n d s).trans (aEnc.enc s)) i))
      (fun _ _ i st => st.2 i rfl) (passThroughStepsPPT_output encDesc qEnc aEnc))

/-- External `module` non-vacuity witness for `CompositionSystem`: a concrete 1-oracle-round
pass-through outer protocol over an arbitrary 2-party subprotocol family `Sub` instantiating
`isPPT_composeRoundEnvToSubEnv` and `ProtocolFamily.SemiHonestSecure.compose_fixedSchedule`
using only subprotocol security for the single occurring sub-coalition `I`. -/
example (Sub : ProtocolFamily 2) (E_Sub : SubProtocolEncoding Sub)
    (W₂ : (n : ℕ) → (d : Sub.Desc) → MultiOracleWorld (Sub.spec n d))
    (f₂ : FunctionalityFamily Sub) (setup : ℕ → PMF Sub.Desc) (I : Finset (Fin 2))
    (hSubReal : IsPPTOn (encParamValue E_Sub.desc (fun n d => E_Sub.input.encAll n d))
      (encProd encBits encBits) fun p =>
        (fun r => (E_Sub.toEncoding.view.encCoalition p.secParam p.desc Finset.univ r.1,
          E_Sub.output.encAll p.secParam p.desc r.2)) <$>
          (Sub.protocol p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val)
    (hFunc : IsPPTOn (encParamValue E_Sub.desc (fun n d => E_Sub.input.encAll n d)) encBits fun p =>
      (fun ans => E_Sub.output.encAll p.secParam p.desc ans) <$> f₂ p.secParam p.desc p.val)
    (S₂ : SimulatorFamily Sub I)
    (hSub : Sub.SemiHonestSecure W₂ f₂ setup I E_Sub.toEncoding) :
    let S : CompositionSystem 2 :=
      { Desc := Sub.Desc, Op := Unit, arity := fun _ => 2
        Query := fun n d _ => Sub.In n d, Answer := fun n d _ => Sub.Out n d
        sc₁ := .oracle () (Function.Embedding.refl (Fin 2)) .nil
        In := Sub.In, Coins₁ := fun _ _ _ => Unit, Out := Sub.Out
        outer := fun _ _ =>
          { sampleCoins := fun _ => pure ()
            steps := .oracle (fun _ st => st.1) (.done fun i st => st.2 i rfl) }
        spec₂ := Sub.spec, sc₂ := fun _ => Sub.sc, Coins₂ := fun _ => Sub.Coins
        sub := fun _ => Sub.protocol }
    let E : S.Encoding :=
      { desc := E_Sub.desc, input := E_Sub.input
        coins₁ := { Rep := fun _ => Unit, enc := fun _ => encUnit, rep := fun _ _ _ => .refl Unit }
        output := E_Sub.output, query := fun _ => E_Sub.input, answer := fun _ => E_Sub.output
        coins₂ := fun _ => E_Sub.coins, received₂ := fun _ => E_Sub.received
        stepsPPT := passThroughStepsPPT E_Sub.desc E_Sub.input E_Sub.output }
    (∀ (Z : Environment S.composedFamily setup I) (hZ : Z.IsPPT E.composedEncoding),
      (S.composeRoundEnvToSubEnv E W₂ (fun _ => f₂)
        (fun _ J => if h : J = I then some (h ▸ S₂) else none) I
        ⟨fun _ => (ComputableInPolyTime.const (encUnit ())).isPPTOn.congr fun _ => by
            dsimp only [S, E]
            simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map],
          fun _ => hSubReal, fun _ => hFunc⟩ Z hZ 0 Nat.zero_lt_one).IsPPT (E.subEncoding ())) ∧
    (S.outerFamily.SemiHonestSecure (S.idealWorld fun _ => f₂) f₂ setup I E.outerEncoding →
      S.composedFamily.SemiHonestSecure W₂ f₂ setup I E.composedEncoding) := by
  intro S E
  have hComp : S.ComponentsPPT E W₂ (fun _ => f₂) :=
    ⟨fun _ => (ComputableInPolyTime.const (encUnit ())).isPPTOn.congr fun _ => by
        dsimp only [S, E]
        simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map],
      fun _ => hSubReal, fun _ => hFunc⟩
  refine ⟨fun Z hZ => S.isPPT_composeRoundEnvToSubEnv E W₂ (fun _ => f₂)
      (fun _ J => if h : J = I then some (h ▸ S₂) else none) I hComp Z hZ 0 Nat.zero_lt_one,
    fun hOuter => ProtocolFamily.SemiHonestSecure.compose_fixedSchedule S E W₂ f₂ (fun _ => f₂)
      setup I hComp hOuter fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        have hJ : S.sc₁.nthSubCoalition I 0 hj = I := by
          ext x
          simp only [S, ScheduleFamily.nthSubCoalition, ScheduleFamily.nthParties,
            mem_subCoalition, Function.Embedding.refl_apply]
        simpa only [hJ] using hSub⟩

private abbrev unitPartyEnc : PartyEncoding Unit 2 (fun _ _ _ => Unit) where
  Rep _ := Unit
  enc _ := encUnit
  rep _ _ _ := .refl Unit

private abbrev boolPartyEnc : PartyEncoding Unit 2 (fun _ _ _ => Bool) where
  Rep _ := Bool
  enc _ := encBool
  rep _ _ _ := .refl Bool

private abbrev boolTrivialSub : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := []
  In _ _ _ := Bool
  Coins _ _ _ := Unit
  Out _ _ _ := Bool
  protocol _ _ := { sampleCoins := fun _ => pure (), steps := .done fun _ st => st.1 }

private noncomputable abbrev boolPassThroughSystem : CompositionSystem 2 where
  Desc := Unit
  Op := Unit
  arity _ := 2
  Query _ _ _ _ := Bool
  Answer _ _ _ _ := Bool
  sc₁ := .oracle () (Function.Embedding.refl (Fin 2)) .nil
  In _ _ _ := Bool
  Coins₁ _ _ _ := Unit
  Out _ _ _ := Bool
  outer _ _ :=
    { sampleCoins := fun _ => pure ()
      steps := .oracle (fun _ st => st.1) (.done fun i st => st.2 i rfl) }
  spec₂ _ _ := noOracleSpec
  sc₂ _ _ _ := []
  Coins₂ _ _ _ _ := Unit
  sub _ := boolTrivialSub.protocol

private noncomputable abbrev boolPassThroughEnc : boolPassThroughSystem.Encoding where
  desc := encUnit
  input := boolPartyEnc
  coins₁ := unitPartyEnc
  output := boolPartyEnc
  query _ := boolPartyEnc
  answer _ := boolPartyEnc
  coins₂ _ := unitPartyEnc
  received₂ _ := unitPartyEnc
  stepsPPT := passThroughStepsPPT encUnit boolPartyEnc boolPartyEnc

private theorem boolPassThroughCompPPT :
    boolPassThroughSystem.ComponentsPPT boolPassThroughEnc (fun _ _ => noOracleWorld)
      (fun _ _ _ => Functionality.ofDeterministic fun x i => x i) := by
  have hval := encParamValue_val_polyTime encUnit (fun n d => boolPartyEnc.encAll n d) .id'
  have hsub : ComputableInPolyTime
      (fun p : ParamValue Unit (fun _ _ => Fin 2 → Bool) =>
        ((boolPassThroughEnc.subEncoding ()).view.encCoalition p.secParam p.desc Finset.univ
          (fun s => ⟨p.val s, (), ()⟩), boolPartyEnc.encAll p.secParam p.desc p.val))
      (encParamValue encUnit (fun n d => boolPartyEnc.encAll n d)) (encProd encBits encBits) := by
    have hviews : ComputableInPolyTime
        (fun p : ParamValue Unit (fun _ _ => Fin 2 → Bool) =>
          fun s : (Finset.univ : Finset (Fin 2)) =>
            SubViewWords.mk (encBool (p.val s.val)) (encUnit ()) (encUnit ()))
        (encParamValue encUnit (fun n d => boolPartyEnc.encAll n d))
        (encDPi fun _ : (Finset.univ : Finset (Fin 2)) => encSubViewWords) :=
      ComputableInPolyTime.dpi fun s => by
        have _ := (boolPartyEnc.encAll_apply_polyTime hval s.val).encoding_comp
        polytime
    exact (hviews.encoding_comp.of_enc_eq fun _ => rfl).pair hval
  refine ⟨fun _ => (by realize_ppt : IsPPTOn _ _ (fun _ => pure (encUnit ()))).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map],
    fun _ => hsub.isPPTOn.congr fun p => by
      rw [ProbComp.eval_map, Protocol.eval_realJointProg]
      simp only [Protocol.realJoint, Protocol.evalWith_eq, Steps.evalWith_done,
        ProbComp.eval_pi_pure, PMF.pure_bind, PMF.pure_map]
      rfl,
    fun _ => hval.isPPTOn.congr fun _ => by
      simp only [Functionality.ofDeterministic, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map]⟩

private noncomputable def boolPassThroughSubSim : boolPassThroughSystem.SubSimulators :=
  fun _ _ _ _ xJ _ => pure fun s => ⟨xJ s, (), ()⟩

private theorem boolPassThroughSubSimPPT :
    (boolPassThroughSubSim () {1}).IsPPT (boolPassThroughEnc.subEncoding ()) := by
  have hdet : ComputableInPolyTime
      (fun y : SimInput (boolPassThroughSystem.subFamily ()) {1} =>
        fun s : ({1} : Finset (Fin 2)) =>
          SubViewWords.mk (encBool (y.inputs s)) (encUnit ()) (encUnit ()))
      (encSimInput (boolPassThroughEnc.subEncoding ()))
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encSubViewWords) :=
    ComputableInPolyTime.dpi fun s => by
      have _ := (boolPartyEnc.encCoalition_apply_polyTime
        (encSimInput_inputs_polyTime (boolPassThroughEnc.subEncoding ()) .id') s).encoding_comp
      polytime
  exact hdet.isPPTOn.congr fun _ => by
    simp only [boolPassThroughSubSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl

private theorem boolPassThroughOuterSecure :
    boolPassThroughSystem.outerFamily.SemiHonestSecure
      (boolPassThroughSystem.idealWorld fun _ _ _ => Functionality.ofDeterministic fun x i => x i)
      (fun _ _ => Functionality.ofDeterministic fun x i => x i) (fun _ => PMF.pure ()) {1}
      boolPassThroughEnc.outerEncoding := by
  let S₁ : SimulatorFamily boolPassThroughSystem.outerFamily {1} :=
    fun _ _ xI yI => pure fun i =>
      ⟨xI i, (), (fun s hs => yI ⟨s, by subst hs; exact i.property⟩, ())⟩
  have hS₁PPT : S₁.IsPPT boolPassThroughEnc.outerEncoding := by
    have hdet : ComputableInPolyTime
        (fun y : SimInput boolPassThroughSystem.outerFamily {1} =>
          fun i : ({1} : Finset (Fin 2)) =>
            SubViewWords.mk (encBool (y.inputs i)) (encUnit ())
              (encProd encBits encBits (encBool (y.outputs i), encUnit ())))
        (encSimInput boolPassThroughEnc.outerEncoding)
        (encDPi fun _ : ({1} : Finset (Fin 2)) => encSubViewWords) :=
      ComputableInPolyTime.dpi fun i => by
        have hin := (boolPartyEnc.encCoalition_apply_polyTime
          (encSimInput_inputs_polyTime boolPassThroughEnc.outerEncoding .id') i).encoding_comp
        have hout := (boolPartyEnc.encCoalition_apply_polyTime
          (encSimInput_outputs_polyTime boolPassThroughEnc.outerEncoding .id') i).encoding_comp
        have hrec : ComputableInPolyTime
            (fun y : SimInput boolPassThroughSystem.outerFamily {1} =>
              encProd encBits encBits (encBool (y.outputs i), encUnit ()))
            (encSimInput boolPassThroughEnc.outerEncoding) encBits :=
          (hout.pair (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))).encoding_comp
        exact encSubViewWords_mk_polyTime hin
          (ComputableInPolyTime.const (encOut := encBits) (encUnit ())) hrec
    exact hdet.isPPTOn.congr fun y => by
      simp only [S₁, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      congr 1
      funext i
      have hslot : slotOf (Function.Embedding.refl (Fin 2)) i.val = some ⟨i.val, rfl⟩ :=
        slotOf_eq_some (Function.Embedding.refl (Fin 2)) rfl
      change SubViewWords.mk (encBool (y.inputs i)) (encUnit ())
          (encProd encBits encBits (encBool (y.outputs i), encUnit ())) =
        SubViewWords.mk (encBool (y.inputs i)) (encUnit ())
          (encProd (encSlotTuple (Function.Embedding.refl (Fin 2))
            (fun _ => (Function.Embedding.refl Bool).trans encBool) i.val) encUnit
            (fun s hs => y.outputs ⟨s, by subst hs; exact i.property⟩, ()))
      simp only [encProd_apply, encBits_apply, encSlotTuple, Function.Embedding.coeFn_mk, hslot,
        Function.Embedding.trans_apply, Function.Embedding.refl_apply]
  exact ProtocolFamily.SemiHonestSecure.of_perfect hS₁PPT fun _ _ x => by
    simp only [idealJoint, Functionality.ofDeterministic, S₁, Protocol.realJoint,
      CompositionSystem.idealWorld, Protocol.evalWith_eq, Steps.evalWith_oracle,
      Steps.evalWith_done, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_pi_pure, PMF.pure_bind, PMF.pure_map]
    rfl

/-- Zero-hypothesis concrete external-`module` non-vacuity witness for `CompositionSystem`:
instantiates `isPPT_composeRoundEnvToSubEnv`, `eval_composeRoundEnvToSubEnv_eq`, and
`ProtocolFamily.SemiHonestSecure.compose_fixedSchedule` (supplying `hSub` only for the occurring
sub-coalition `{1}`) on the non-degenerate 2-party `Bool`-valued pass-through protocol over
`noOracleWorld` with a non-constant input-reading PPT environment `Z`. -/
example :
    let W₂ : (n : ℕ) → (d : Unit) → MultiOracleWorld noOracleSpec := fun _ _ => noOracleWorld
    let f₂ : FunctionalityFamily (boolPassThroughSystem.subFamily ()) :=
      fun _ _ => Functionality.ofDeterministic fun x i => x i
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let Z : Environment boolPassThroughSystem.composedFamily setup {1} :=
      { choose := fun _ _ _ => pure ⟨fun i => decide (i = 1), []⟩
        guess := fun _ _ _ r => pure (r.2 1) }
    boolPassThroughSystem.SubSimulatorsIsPPT boolPassThroughEnc {1} boolPassThroughSubSim ∧
    ∃ (hComp : boolPassThroughSystem.ComponentsPPT boolPassThroughEnc W₂ (fun _ => f₂))
      (hZ : Z.IsPPT boolPassThroughEnc.composedEncoding),
      (boolPassThroughSystem.composeRoundEnvToSubEnv boolPassThroughEnc W₂ (fun _ => f₂)
        (fun op J => some (boolPassThroughSubSim op J)) {1} hComp Z hZ 0 Nat.zero_lt_one).IsPPT
        (boolPassThroughEnc.subEncoding ()) ∧
      ((setup 0).bind fun d => open scoped Classical in
          if hd : d ∈ (setup 0).support then
            (ProbComp.eval ((boolPassThroughSystem.composeRoundEnvToSubEnv boolPassThroughEnc W₂
              (fun _ => f₂) (fun op J => some (boolPassThroughSubSim op J)) {1} hComp Z hZ 0
              Nat.zero_lt_one).choose 0 d hd)).bind fun ch =>
              ((boolPassThroughSystem.sub () 0 d).realJoint (W₂ 0 d)
                (boolPassThroughSystem.sc₁.nthSubCoalition {1} 0 Nat.zero_lt_one) ch.inputs).bind
                fun r => ProbComp.eval ((boolPassThroughSystem.composeRoundEnvToSubEnv
                  boolPassThroughEnc W₂ (fun _ => f₂)
                  (fun op J => some (boolPassThroughSubSim op J)) {1} hComp Z hZ 0
                  Nat.zero_lt_one).guess 0 d ch.state r)
          else PMF.pure false) =
        ((setup 0).bind fun d => open scoped Classical in
          if hd : d ∈ (setup 0).support then
            (ProbComp.eval (Z.choose 0 d hd)).bind fun ch =>
              (composeRoundEnv (boolPassThroughSystem.outer 0 d)
                (boolPassThroughSystem.idealWorld (fun _ => f₂) 0 d) (W₂ 0 d)
                (fun op => boolPassThroughSystem.sub op 0 d)
                (fun op J => boolPassThroughSubSim op J 0 d) {1} ch.inputs
                (Z.guess 0 d ch.state) 0).bind
                (roundGame fun op J q => (boolPassThroughSystem.sub op 0 d).realJoint (W₂ 0 d) J q)
          else PMF.pure false) ∧
      boolPassThroughSystem.composedFamily.SemiHonestSecure W₂ f₂ setup {1}
        boolPassThroughEnc.composedEncoding := by
  intro W₂ f₂ setup Z
  have hCoal (hj : 0 < boolPassThroughSystem.sc₁.oracleRounds) :
      boolPassThroughSystem.sc₁.nthSubCoalition {1} 0 hj = {1} := by
    ext x
    simp only [boolPassThroughSystem, ScheduleFamily.nthSubCoalition, ScheduleFamily.nthParties,
      mem_subCoalition, Function.Embedding.refl_apply]
  have hS₂ : boolPassThroughSystem.SubSimulatorsIsPPT boolPassThroughEnc {1}
      boolPassThroughSubSim := fun j hj => by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    change (boolPassThroughSubSim () (boolPassThroughSystem.sc₁.nthSubCoalition {1} 0 hj)).IsPPT
      (boolPassThroughEnc.subEncoding ())
    rw [hCoal hj]
    exact boolPassThroughSubSimPPT
  have hZ : Z.IsPPT boolPassThroughEnc.composedEncoding :=
    { choose := (isPPTOn_encSupportedDesc_of_total (ComputableInPolyTime.const
          (encOut := encProd (encDPi boolPassThroughEnc.composedEncoding.input.enc) encBits)
          (fun i : Fin 2 => decide (i = 1), [])).isPPTOn).congr fun _ => by
        simp only [Z, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
          Function.Embedding.refl_apply]
      guess := (boolPartyEnc.encAll_apply_polyTime
        (encGuessInput_outputs_polyTime boolPassThroughEnc.composedEncoding .id') 1).isPPTOn }
  have hSubOne : (boolPassThroughSystem.subFamily ()).SemiHonestSecure W₂ f₂ setup {1}
      (boolPassThroughEnc.subEncoding ()) :=
    ProtocolFamily.SemiHonestSecure.of_perfect boolPassThroughSubSimPPT fun _ _ _ => by
      simp only [idealJoint, f₂, Functionality.ofDeterministic, boolPassThroughSubSim,
        Protocol.realJoint, Protocol.evalWith_eq, Steps.evalWith_done, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_pi_pure, PMF.pure_bind, PMF.pure_map]
      rfl
  exact ⟨hS₂, boolPassThroughCompPPT, hZ,
    boolPassThroughSystem.isPPT_composeRoundEnvToSubEnv boolPassThroughEnc W₂ (fun _ => f₂)
      (fun op J => some (boolPassThroughSubSim op J)) {1} boolPassThroughCompPPT Z hZ 0
      Nat.zero_lt_one,
    boolPassThroughSystem.eval_composeRoundEnvToSubEnv_eq boolPassThroughEnc W₂ (fun _ => f₂)
      boolPassThroughSubSim {1} hS₂ boolPassThroughCompPPT setup Z hZ 0 Nat.zero_lt_one 0
      (fun d op J q => (boolPassThroughSystem.sub op 0 d).realJoint (W₂ 0 d) J q),
    ProtocolFamily.SemiHonestSecure.compose_fixedSchedule boolPassThroughSystem
      boolPassThroughEnc W₂ f₂ (fun _ => f₂) setup {1} boolPassThroughCompPPT
      boolPassThroughOuterSecure fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        change (boolPassThroughSystem.subFamily ()).SemiHonestSecure W₂ f₂ setup
          (boolPassThroughSystem.sc₁.nthSubCoalition {1} 0 hj) (boolPassThroughEnc.subEncoding ())
        rw [hCoal hj]
        exact hSubOne⟩

end CompositionPPT

section SeqBatchOTPPT

open Turing.MultiTapeTM

private def unitOTMsgEnc : SeqBatchOTMsgEncoding Unit encUnit (fun _ _ => Unit) where
  Rep := Unit
  enc := encUnit
  rep _ _ := .refl Unit
  default _ _ := ()
  default_polyTime := by
    change ComputableInPolyTime (fun _ : ℕ × Unit => ([] : List Bool))
      (encProd encUnary encUnit) encBits
    polytime

private noncomputable def unitOTProto :
    Protocol 2 noOracleSpec [] (OTIn Unit) (fun _ => Unit) (OTOut Unit) where
  sampleCoins _ := pure ()
  steps := .done fun s _ => Fin.cases () (fun _ => ()) s

private theorem unitOTSubRealPPT : SeqBatchOTSubRealPPT encUnit unitOTMsgEnc
    (fun _ _ => unitOTProto) (fun _ _ => noOracleWorld) unitPartyEnc unitPartyEnc := by
  have hval := encParamValue_val_polyTime encUnit
    (fun n d => (otInEncoding unitOTMsgEnc).encAll n d) .id'
  have hviews : ComputableInPolyTime
      (fun p : ParamValue Unit (fun _ _ => (i : Fin 2) → OTIn Unit i) =>
        fun s : (Finset.univ : Finset (Fin 2)) =>
          SubViewWords.mk ((otInEncoding unitOTMsgEnc).enc s.val
            ((otInEncoding unitOTMsgEnc).rep p.secParam p.desc s.val (p.val s.val)))
            (encUnit ()) (encUnit ()))
      (encParamValue encUnit (fun n d => (otInEncoding unitOTMsgEnc).encAll n d))
      (encDPi fun _ : (Finset.univ : Finset (Fin 2)) => encSubViewWords) :=
    ComputableInPolyTime.dpi fun s =>
      encSubViewWords_mk_polyTime
        ((otInEncoding unitOTMsgEnc).encAll_apply_polyTime hval s.val).encoding_comp
        (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))
        (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))
  have hout := ComputableInPolyTime.const
    (encIn := encParamValue encUnit (fun n d => (otInEncoding unitOTMsgEnc).encAll n d))
    (encOut := encBits) ((encPi encBits) (fun _ : Fin 2 => ([] : List Bool)))
  exact ((hviews.encoding_comp.of_enc_eq fun _ => rfl).pair hout).isPPTOn.congr fun p => by
    rw [ProbComp.eval_map, Protocol.eval_realJointProg]
    simp only [Protocol.realJoint, Protocol.evalWith_eq, Steps.evalWith_done,
      Protocol.outputOfView, Prod.map, id, unitOTProto,
      ProbComp.eval_pi_pure, PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext rfl ?_)
    rw [Detail.encAll_eq_encPi]
    refine congrArg (encPi encBits) (funext fun s => ?_)
    fin_cases s <;> rfl

private noncomputable def unitOTSubSim (J : Finset (Fin 2)) :
    SimulatorFamily (seqBatchOTSingleFamily (Desc := Unit) (fun _ _ => Unit)
      (fun _ _ => noOracleSpec) (fun _ _ => []) (fun _ _ _ => Unit)
      (fun _ _ => unitOTProto)) J :=
  fun _ _ xJ _ => pure fun s => ⟨xJ s, (), ()⟩

private theorem unitOTSubSimPPT (J : Finset (Fin 2)) :
    (unitOTSubSim J).IsPPT (otSubEncoding (sub := fun _ _ => unitOTProto) unitOTMsgEnc
      unitPartyEnc unitPartyEnc).toEncoding := by
  have hdet : ComputableInPolyTime
      (fun y : SimInput (seqBatchOTSingleFamily (Desc := Unit) (fun _ _ => Unit)
          (fun _ _ => noOracleSpec) (fun _ _ => []) (fun _ _ _ => Unit)
          (fun _ _ => unitOTProto)) J =>
        fun s : J => SubViewWords.mk ((otInEncoding unitOTMsgEnc).enc s.val
          ((otInEncoding unitOTMsgEnc).rep y.secParam y.desc s.val (y.inputs s)))
          (encUnit ()) (encUnit ()))
      (encSimInput (otSubEncoding (sub := fun _ _ => unitOTProto) unitOTMsgEnc
        unitPartyEnc unitPartyEnc).toEncoding)
      (encDPi fun _ : J => encSubViewWords) :=
    ComputableInPolyTime.dpi fun s =>
      encSubViewWords_mk_polyTime
        ((otSubEncoding (sub := fun _ _ => unitOTProto) unitOTMsgEnc unitPartyEnc
          unitPartyEnc).toEncoding.input.encCoalition_apply_polyTime
          (encSimInput_inputs_polyTime _ .id') s).encoding_comp
        (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))
        (ComputableInPolyTime.const (encOut := encBits) (encUnit ()))
  exact hdet.isPPTOn.congr fun _ => by
    simp only [unitOTSubSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl

private theorem unitOTSubSecure (J : Finset (Fin 2)) :
    (seqBatchOTSingleFamily (Desc := Unit) (fun _ _ => Unit) (fun _ _ => noOracleSpec)
      (fun _ _ => []) (fun _ _ _ => Unit) (fun _ _ => unitOTProto)).SemiHonestSecure
        (fun _ _ => noOracleWorld) (fun _ _ => otFunctionality Unit) (fun _ => PMF.pure ()) J
        (otSubEncoding (sub := fun _ _ => unitOTProto) unitOTMsgEnc
          unitPartyEnc unitPartyEnc).toEncoding :=
  ProtocolFamily.SemiHonestSecure.of_perfect (unitOTSubSimPPT J) fun _ _ x => by
    simp only [idealJoint, otFunctionality, Functionality.ofDeterministic, unitOTSubSim,
      Protocol.realJoint, Protocol.evalWith_eq, Steps.evalWith_done, Protocol.outputOfView,
      Prod.map, id, unitOTProto, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_pi_pure, PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext rfl (funext fun s => ?_))
    fin_cases s
    · rfl
    · exact Subsingleton.elim _ ()

private noncomputable def unitSeqBatchOTSystem : SeqBatchOTSystem 2 where
  Desc := Unit
  k _ := 1
  M _ _ := Unit
  sc₁ := .oracle () (Function.Embedding.refl (Fin 2)) .nil
  In _ _ := (batchOTSpec 1 Unit).Query ()
  Coins₁ _ _ _ := Unit
  Out _ _ := (batchOTSpec 1 Unit).Answer ()
  outer _ _ :=
    { sampleCoins := fun _ => pure ()
      steps := .oracle (fun _ st => st.1) (.done fun i st => st.2 i rfl) }
  spec₂ _ _ := noOracleSpec
  sc₂ _ _ := []
  Coins₂ _ _ _ := Unit
  sub _ _ := unitOTProto

private noncomputable def unitSeqBatchOTEnc : unitSeqBatchOTSystem.Encoding where
  desc := encUnit
  msg := unitOTMsgEnc
  input := batchQueryEncoding (fun _ => 1) unitOTMsgEnc
  coins₁ := unitPartyEnc
  output := batchAnswerEncoding (fun _ => 1) unitOTMsgEnc
  coins₂ := unitPartyEnc
  received₂ := unitPartyEnc
  k_polyBounded := polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by
    dsimp only [unitSeqBatchOTSystem]
    simp⟩
  stepsPPT := passThroughStepsPPT encUnit (batchQueryEncoding (fun _ => 1) unitOTMsgEnc)
    (batchAnswerEncoding (fun _ => 1) unitOTMsgEnc)

private theorem unitSeqBatchOTOuterCoins : ∀ i : Fin 2, IsPPTOn
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary unitSeqBatchOTEnc.desc)
    Turing.MultiTapeTM.encBits fun p =>
      (fun c => (unitSeqBatchOTEnc.coins₁.enc i)
        ((unitSeqBatchOTEnc.coins₁.rep p.1 p.2 i) c)) <$>
      (unitSeqBatchOTSystem.outer p.1 p.2).sampleCoins i :=
  fun _ => (ComputableInPolyTime.const (Turing.MultiTapeTM.encUnit ())).isPPTOn.congr fun _ => by
    dsimp only [unitSeqBatchOTSystem, unitSeqBatchOTEnc]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl

private noncomputable def unitSeqBatchOTOuterSim :
    SimulatorFamily unitSeqBatchOTSystem.outerFamily {1} :=
  fun _ _ xI yI => pure fun i =>
    ⟨xI i, (), (fun s hs => yI ⟨s, Finset.mem_singleton.mpr
      (hs.trans (Finset.mem_singleton.mp i.property))⟩, ())⟩

private theorem unitSeqBatchOTOuterSimPPT :
    unitSeqBatchOTOuterSim.IsPPT unitSeqBatchOTEnc.outerEncoding := by
  have hdet : ComputableInPolyTime
      (fun y : SimInput unitSeqBatchOTSystem.outerFamily {1} => fun i : ({1} : Finset (Fin 2)) =>
        SubViewWords.mk ((unitSeqBatchOTEnc.outerEncoding.input.enc i.val)
          ((unitSeqBatchOTEnc.outerEncoding.input.rep y.secParam y.desc i.val) (y.inputs i)))
          (encUnit ())
          ((encProd encBits encBits)
            ((unitSeqBatchOTEnc.outerEncoding.output.enc i.val)
              ((unitSeqBatchOTEnc.outerEncoding.output.rep y.secParam y.desc i.val) (y.outputs i)),
              encUnit ())))
      (encSimInput unitSeqBatchOTEnc.outerEncoding)
      (encDPi fun _ : ({1} : Finset (Fin 2)) => encSubViewWords) :=
    ComputableInPolyTime.dpi fun i =>
      let hin := (unitSeqBatchOTEnc.outerEncoding.input.encCoalition_apply_polyTime
        (encSimInput_inputs_polyTime unitSeqBatchOTEnc.outerEncoding .id') i).encoding_comp
      let hout := (unitSeqBatchOTEnc.outerEncoding.output.encCoalition_apply_polyTime
        (encSimInput_outputs_polyTime unitSeqBatchOTEnc.outerEncoding .id') i).encoding_comp
      let hrec := (hout.pair (ComputableInPolyTime.const (encOut := encBits)
        (encUnit ()))).encoding_comp
      encSubViewWords_mk_polyTime hin
        (ComputableInPolyTime.const (encOut := encBits) (encUnit ())) hrec
  exact hdet.isPPTOn.congr fun y => by
    simp only [unitSeqBatchOTOuterSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    congr 1
    funext i
    have hslot : slotOf (Function.Embedding.refl (Fin 2)) i.val = some ⟨i.val, rfl⟩ :=
      slotOf_eq_some (Function.Embedding.refl (Fin 2)) rfl
    change SubViewWords.mk _ _ ((encProd encBits encBits)
        ((unitSeqBatchOTEnc.output.enc i.val)
          ((unitSeqBatchOTEnc.output.rep y.secParam y.desc i.val) (y.outputs i)), encUnit ())) =
      SubViewWords.mk _ _ (encProd (encSlotTuple (Function.Embedding.refl (Fin 2))
        (fun s => (unitSeqBatchOTEnc.output.rep y.secParam y.desc s).trans
          (unitSeqBatchOTEnc.output.enc s)) i.val) encUnit
        (fun s hs => y.outputs ⟨s, Finset.mem_singleton.mpr
          (hs.trans (Finset.mem_singleton.mp i.property))⟩, ()))
    simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
      encSlotTuple, Function.Embedding.coeFn_mk, hslot, Function.Embedding.trans_apply]
    rfl

private theorem evalWith_oracle_done {m : ℕ} {spec : MultiOracleSpec}
    {op : spec.Op} {parties : Fin (spec.arity op) ↪ Fin m} {State Out : Fin m → Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (out : (i : Fin m) → State i × (Round.oracle op parties).Received i → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (Steps.oracle query (.done out)).evalWith W st =
      (ProbComp.eval (W op fun s => query s (st (parties s)))).bind fun ans =>
        PMF.pure fun i => (Round.deliverOracle parties ans i, ()) := by
  simp only [Steps.evalWith_oracle, Steps.evalWith_done, PMF.pure_map]

private theorem unitSeqBatchOTOuterSecure :
    unitSeqBatchOTSystem.outerFamily.SemiHonestSecure
      (unitSeqBatchOTSystem.toCompositionSystem.idealWorld fun _ =>
        unitSeqBatchOTSystem.idealBatchFunc)
      (fun _ _ => batchOTFunctionality 1 Unit) (fun _ => PMF.pure ()) {1}
      unitSeqBatchOTEnc.outerEncoding :=
  ProtocolFamily.SemiHonestSecure.of_perfect unitSeqBatchOTOuterSimPPT fun n d x => by
    simp only [idealJoint, unitSeqBatchOTOuterSim, Protocol.realJoint, Protocol.evalWith_eq]
    have hsteps :
        ((unitSeqBatchOTSystem.outer n d).steps.evalWith
          (unitSeqBatchOTSystem.toCompositionSystem.idealWorld
            (fun _ => unitSeqBatchOTSystem.idealBatchFunc) n d)
          fun i => (x i, ())) =
        (ProbComp.eval (batchOTFunctionality 1 Unit x)).bind fun ans =>
          PMF.pure fun i =>
            (Round.deliverOracle (spec := unitSeqBatchOTSystem.outerFamily.spec n d) (op := ())
              (Function.Embedding.refl (Fin 2)) ans i, ()) :=
      evalWith_oracle_done (spec := unitSeqBatchOTSystem.outerFamily.spec n d) (op := ())
        (parties := Function.Embedding.refl (Fin 2))
        (State := fun i => (batchOTSpec 1 Unit).Query () i × Unit)
        (Out := unitSeqBatchOTSystem.outerFamily.Out n d)
        (fun _ st => st.1) (fun i st => st.2 i rfl)
        (unitSeqBatchOTSystem.toCompositionSystem.idealWorld
          (fun _ => unitSeqBatchOTSystem.idealBatchFunc) n d)
        (fun i => (x i, ()))
    dsimp only [unitSeqBatchOTSystem] at hsteps
    simp only [unitSeqBatchOTSystem, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_pi_pure, PMF.pure_bind, hsteps, PMF.map_bind, PMF.pure_map]
    rfl

private noncomputable def unitSeqBatchOTEnv :
    Environment unitSeqBatchOTSystem.composedFamily (fun _ => PMF.pure ()) {1} where
  choose _ _ _ := pure ⟨Fin.cases (fun _ _ => ()) (fun _ _ => true), []⟩
  guess _ _ _ r := pure ((r.1 ⟨1, Finset.mem_singleton.mpr rfl⟩).input 0)

private theorem unitSeqBatchOTEnv_isPPT :
    unitSeqBatchOTEnv.IsPPT unitSeqBatchOTEnc.composedEncoding := by
  have hChoose : IsPPTOn (encSupportedDesc unitSeqBatchOTEnc.composedEncoding
      (fun _ => PMF.pure ()))
      (encProd (encDPi unitSeqBatchOTEnc.composedEncoding.input.enc) encBits)
      (fun x => (fun c => (fun i => unitSeqBatchOTEnc.composedEncoding.input.rep x.val.1 x.val.2 i
        (c.inputs i), c.state)) <$> unitSeqBatchOTEnv.choose x.val.1 x.val.2 x.property) :=
    (isPPTOn_encSupportedDesc_of_total (ComputableInPolyTime.const
      (encIn := encProd encUnary encUnit)
      (encOut := encProd (encDPi unitSeqBatchOTEnc.composedEncoding.input.enc) encBits)
      (fun i : Fin 2 => unitSeqBatchOTEnc.composedEncoding.input.rep 0 () i
        (Fin.cases (fun _ _ => ()) (fun _ _ => true) i), [])).isPPTOn).congr fun _ => by
      simp only [unitSeqBatchOTEnv, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
  have hV1 := (unitSeqBatchOTEnc.composedEncoding.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime unitSeqBatchOTEnc.composedEncoding .id')
    ⟨1, Finset.mem_singleton.mpr rfl⟩).encoding_comp
  have hIn1 := (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
    ((Detail.decSubViewWords.computableInPolyTime.comp hV1).of_enc_eq fun _ => rfl)
  exact ⟨hChoose, (ComputableInPolyTime.bitsGetDWithInput hIn1 (ComputableInPolyTime.const 0)
    false).isPPTOn.congr fun y => by
      dsimp only [unitSeqBatchOTEnv, Function.comp_apply]
      rw [Detail.decSubViewWords.decode_enc]
      rfl⟩

/-- Concrete zero-hypothesis external-`module` non-vacuity witness for `SeqBatchOTSystem`:
instantiates `isPPT_composeSeqBatchOTRoundEnvToSubEnv`, `eval_composeSeqBatchOTRoundEnvToSubEnv_eq`,
`advantage_compose_seqBatchOT_le_add_sum_subEnv`, and
`ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule` on a 1-round `SeqBatchOTSystem`
over `noOracleWorld` with a choice-bit-reading PPT environment. -/
example :
    let S := unitSeqBatchOTSystem
    let E := unitSeqBatchOTEnc
    let W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d) := fun _ _ => noOracleWorld
    let setup : ℕ → PMF S.Desc := fun _ => PMF.pure ()
    let f₂ := fun _ _ => batchOTFunctionality 1 Unit
    let sim := S.toCompositionSystem.composeSimFamily {1} unitSeqBatchOTOuterSim
      (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (unitOTSubSim J))
    let Z₁ := S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding {1}
      (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (unitOTSubSim J)))
      unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT
    let Zj := S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (unitOTSubSim J)) {1}
      unitSeqBatchOTOuterCoins unitOTSubRealPPT unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT 0
      Nat.zero_lt_one
    Zj.IsPPT E.singleOTEncoding ∧
    ((setup 0).bind fun d => open scoped Classical in
        if hd : d ∈ (setup 0).support then
          (ProbComp.eval (Zj.choose 0 d hd)).bind fun ch =>
            ((S.sub 0 d).realJoint (W₂ 0 d) (S.sc₁.nthSubCoalition {1} 0 Nat.zero_lt_one)
              ch.inputs).bind fun r => ProbComp.eval (Zj.guess 0 d ch.state r)
        else PMF.pure false) =
      ((PMF.uniformOfFintype (Fin (dyadicSize (S.k 0)))).bind fun idx =>
        if idx.val < S.k 0 then
          (setup 0).bind fun d => open scoped Classical in
            if hd : d ∈ (setup 0).support then
              (ProbComp.eval (unitSeqBatchOTEnv.choose 0 d hd)).bind fun ch =>
                (composeSeqBatchOTRoundEnv (S.k 0) (S.M 0 d) (S.outer 0 d) (W₂ 0 d) (S.sub 0 d)
                  (fun J => unitOTSubSim J 0 d) {1} ch.inputs (unitSeqBatchOTEnv.guess 0 d ch.state)
                  0 idx.val).bind (roundGame fun _ J q => (S.sub 0 d).realJoint (W₂ 0 d) J q)
            else PMF.pure false
        else PMF.pure false) ∧
    Game.advantage (S.composedFamily.realGame W₂ setup {1} unitSeqBatchOTEnv 0)
        (S.composedFamily.idealGame f₂ setup {1} sim unitSeqBatchOTEnv 0) ≤
      Game.advantage (S.outerFamily.realGame (S.toCompositionSystem.idealWorld fun _ =>
          S.idealBatchFunc) setup {1} Z₁ 0)
          (S.outerFamily.idealGame f₂ setup {1} unitSeqBatchOTOuterSim Z₁ 0) +
        ∑ j : Fin S.sc₁.oracleRounds, (dyadicSize (S.k 0) : NNReal) * Game.advantage
          (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition {1} j.val j.isLt)
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (unitOTSubSim J)) {1}
              unitSeqBatchOTOuterCoins unitOTSubRealPPT unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT
              j.val j.isLt) 0)
          (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
            (S.sc₁.nthSubCoalition {1} j.val j.isLt)
            (unitOTSubSim (S.sc₁.nthSubCoalition {1} j.val j.isLt))
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (unitOTSubSim J)) {1}
              unitSeqBatchOTOuterCoins unitOTSubRealPPT unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT
              j.val j.isLt) 0) ∧
    S.composedFamily.SemiHonestSecure W₂ f₂ setup {1} E.composedEncoding := by
  dsimp only
  exact ⟨unitSeqBatchOTSystem.isPPT_composeSeqBatchOTRoundEnvToSubEnv unitSeqBatchOTEnc
      (fun _ _ => noOracleWorld) (fun J => some (unitOTSubSim J)) {1} unitSeqBatchOTOuterCoins
      unitOTSubRealPPT unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT 0 Nat.zero_lt_one,
    unitSeqBatchOTSystem.eval_composeSeqBatchOTRoundEnvToSubEnv_eq unitSeqBatchOTEnc
      (fun _ _ => noOracleWorld) unitOTSubSim {1} (fun _ _ => unitOTSubSimPPT _)
      unitSeqBatchOTOuterCoins unitOTSubRealPPT (fun _ => PMF.pure ()) unitSeqBatchOTEnv
      unitSeqBatchOTEnv_isPPT 0 Nat.zero_lt_one 0
      (fun d _ q => unitOTProto.realJoint noOracleWorld _ q),
    unitSeqBatchOTSystem.advantage_compose_seqBatchOT_le_add_sum_subEnv unitSeqBatchOTEnc
      (fun _ _ => noOracleWorld) (fun _ _ => batchOTFunctionality 1 Unit)
      (fun _ => PMF.pure ()) {1} unitSeqBatchOTOuterCoins unitOTSubRealPPT unitSeqBatchOTOuterSim
      unitOTSubSim (fun _ _ => unitOTSubSimPPT _) unitSeqBatchOTEnv unitSeqBatchOTEnv_isPPT 0,
    ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule unitSeqBatchOTSystem
      unitSeqBatchOTEnc (fun _ _ => noOracleWorld) (fun _ _ => batchOTFunctionality 1 Unit)
      (fun _ => PMF.pure ()) {1} unitSeqBatchOTOuterCoins unitOTSubRealPPT
      unitSeqBatchOTOuterSecure fun _ _ => unitOTSubSecure _⟩

private noncomputable def unitBatchOTEnv :
    Environment (seqBatchOTComposedFamily (Desc := Unit) (fun _ => 1) (fun _ _ => Unit)
      (fun _ _ => noOracleSpec) (fun _ _ => []) (fun _ _ _ => Unit)
      (fun _ _ => unitOTProto)) (fun _ => PMF.pure ()) {1} where
  choose _ _ _ := pure ⟨Fin.cases (fun _ _ => ()) (fun _ _ => true), []⟩
  guess _ _ _ r := pure ((r.1 ⟨1, Finset.mem_singleton.mpr rfl⟩).input 0)

private theorem unitBatchOTEnv_isPPT :
    unitBatchOTEnv.IsPPT (batchSubEncoding (sub := fun _ _ => unitOTProto) (fun _ => 1)
      unitOTMsgEnc unitPartyEnc unitPartyEnc).toEncoding := by
  let E := (batchSubEncoding (sub := fun _ _ => unitOTProto) (fun _ => 1) unitOTMsgEnc
    unitPartyEnc unitPartyEnc).toEncoding
  have hChoose : IsPPTOn (encSupportedDesc E (fun _ => PMF.pure ()))
      (encProd (encDPi E.input.enc) encBits)
      (fun x => (fun c => (fun i => E.input.rep x.val.1 x.val.2 i (c.inputs i), c.state)) <$>
        unitBatchOTEnv.choose x.val.1 x.val.2 x.property) :=
    (isPPTOn_encSupportedDesc_of_total (ComputableInPolyTime.const
      (encIn := encProd encUnary encUnit)
      (encOut := encProd (encDPi E.input.enc) encBits)
      (fun i : Fin 2 => E.input.rep 0 () i
        (Fin.cases (fun _ _ => ()) (fun _ _ => true) i), [])).isPPTOn).congr fun _ => by
      simp only [unitBatchOTEnv, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
  have hV1 := (E.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime E .id') ⟨1, Finset.mem_singleton.mpr rfl⟩).encoding_comp
  have hIn1 := (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
    ((Detail.decSubViewWords.computableInPolyTime.comp hV1).of_enc_eq fun _ => rfl)
  exact ⟨hChoose, (ComputableInPolyTime.bitsGetDWithInput hIn1 (ComputableInPolyTime.const 0)
    false).isPPTOn.congr fun y => by
      dsimp only [unitBatchOTEnv, Function.comp_apply]
      rw [Detail.decSubViewWords.decode_enc]
      rfl⟩

/-- External `module` non-vacuity witness for standalone `seqBatchOTSubEnv`,
`isPPT_seqBatchOTSubEnv`, `eval_seqBatchOTSubEnv_eq`, `advantage_seqBatchOT_le_mul`, and
`ProtocolFamily.SemiHonestSecure.seqBatchOT`. -/
example :
    let k : ℕ → ℕ := fun _ => 1
    let W₂ : (n : ℕ) → (d : Unit) → MultiOracleWorld noOracleSpec := fun _ _ => noOracleWorld
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let fam := seqBatchOTComposedFamily (Desc := Unit) k (fun _ _ => Unit)
      (fun _ _ => noOracleSpec) (fun _ _ => []) (fun _ _ _ => Unit) (fun _ _ => unitOTProto)
    let subFam := seqBatchOTSingleFamily (Desc := Unit) (fun _ _ => Unit)
      (fun _ _ => noOracleSpec) (fun _ _ => []) (fun _ _ _ => Unit) (fun _ _ => unitOTProto)
    let E := (batchSubEncoding (sub := fun _ _ => unitOTProto) k unitOTMsgEnc unitPartyEnc
      unitPartyEnc).toEncoding
    let subEnv := seqBatchOTSubEnv k unitOTMsgEnc (fun _ _ => unitOTProto) W₂
      unitPartyEnc unitPartyEnc {1} (some (unitOTSubSim {1})) unitOTSubRealPPT unitBatchOTEnv
      unitBatchOTEnv_isPPT
    subEnv.IsPPT (otSubEncoding (sub := fun _ _ => unitOTProto) unitOTMsgEnc unitPartyEnc
      unitPartyEnc).toEncoding ∧
    ((setup 0).bind fun d => open scoped Classical in
        if hd : d ∈ (setup 0).support then
          (ProbComp.eval (subEnv.choose 0 d hd)).bind fun ch =>
            (unitOTProto.realJoint (W₂ 0 d) {1} ch.inputs).bind fun r =>
              ProbComp.eval (subEnv.guess 0 d ch.state r)
        else PMF.pure false) =
      ((PMF.uniformOfFintype (Fin (dyadicSize (k 0)))).bind fun idx =>
        if idx.val < k 0 then
          (setup 0).bind fun d => open scoped Classical in
            if hd : d ∈ (setup 0).support then
              (ProbComp.eval (unitBatchOTEnv.choose 0 d hd)).bind fun ch =>
                (composeRoundEnv (seqBatchOT (k 0) Unit) (otWorld Unit) (W₂ 0 d)
                    (fun _ => unitOTProto) (fun _ J => liftSingleOTSim unitOTMsgEnc
                      (fun _ _ => unitOTProto) W₂ (unitOTSubSim {1}) J 0 d)
                    {1} ch.inputs (unitBatchOTEnv.guess 0 d ch.state) idx.val).bind
                  (roundGame fun _ J q => unitOTProto.realJoint (W₂ 0 d) J q)
            else PMF.pure false
        else PMF.pure false) ∧
    Game.advantage (fam.realGame W₂ setup {1} unitBatchOTEnv 0)
        (fam.idealGame (fun n _ => batchOTFunctionality (k n) Unit) setup {1}
          (seqBatchOTComposedSimFamily k unitOTMsgEnc (fun _ _ => unitOTProto) W₂
            (unitOTSubSim {1}))
          unitBatchOTEnv 0) ≤
      (dyadicSize (k 0) : NNReal) * Game.advantage
        (subFam.realGame W₂ setup {1} subEnv 0)
        (subFam.idealGame (fun _ _ => otFunctionality Unit) setup {1} (unitOTSubSim {1})
          subEnv 0) ∧
    fam.SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (k n) Unit) setup {1} E := by
  dsimp only
  exact ⟨isPPT_seqBatchOTSubEnv (fun _ => 1) unitOTMsgEnc
      (fun _ _ => unitOTProto) (fun _ _ => noOracleWorld) unitPartyEnc unitPartyEnc {1}
      (some (unitOTSubSim {1})) unitOTSubRealPPT unitBatchOTEnv unitBatchOTEnv_isPPT,
    eval_seqBatchOTSubEnv_eq (fun _ => 1) unitOTMsgEnc (fun _ _ => unitOTProto)
      (fun _ _ => noOracleWorld) unitPartyEnc unitPartyEnc {1} (unitOTSubSim {1})
      (unitOTSubSimPPT {1}) unitOTSubRealPPT (fun _ => PMF.pure ()) unitBatchOTEnv
      unitBatchOTEnv_isPPT 0 (fun _ J q => unitOTProto.realJoint noOracleWorld J q),
    advantage_seqBatchOT_le_mul (fun _ => 1) unitOTMsgEnc (fun _ _ => unitOTProto)
      (fun _ _ => noOracleWorld) unitPartyEnc unitPartyEnc (fun _ => PMF.pure ()) {1}
      (unitOTSubSim {1}) (unitOTSubSimPPT {1}) unitOTSubRealPPT unitBatchOTEnv
      unitBatchOTEnv_isPPT 0,
    ProtocolFamily.SemiHonestSecure.seqBatchOT (fun _ => 1)
      (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩)
      unitOTMsgEnc (fun _ _ => unitOTProto) (fun _ _ => noOracleWorld) unitPartyEnc unitPartyEnc
      (fun _ => PMF.pure ()) {1} unitOTSubRealPPT (unitOTSubSecure {1})⟩

end SeqBatchOTPPT

end CslibFrontierTests.Crypto.RoundEnvReductions
