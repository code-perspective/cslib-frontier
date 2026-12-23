/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
public import CslibFrontier.Crypto.Protocols.MPC.Yao.Security
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficiency of the composed simulators of Yao's protocol in the plain model

This module is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] (#6045, criterion 2), not that theorem. It certifies that the composed
simulator family `Yao.kdfDDHProbSim` of the plain-model family `Yao.kdfDDHProbFamily Gs F H c`
is uniform strict PPT for the machine encoding `Yao.kdfDDHProbEncoding Gs F H c` at both
single-party coalitions, under the uniform circuit-family convention of
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`:

* `Yao.isPPT_kdfDDHProbSim_garbler` (corrupted garbler `{0}`): when `c` is computed in polynomial
  time from `1ⁿ` and `Gs` computes its input length and coin count in polynomial time, the
  composed simulator draws `Gs.coins n (c n).fn` coins for the garbler and repeats the
  per-transfer sender simulation `(c n).evaluatorLen` times (`IsPPTOn.replicate` and
  `PrimeOrderGroupFamily.isPPTOn_sampleExpBits`).
* `Yao.isPPT_kdfDDHProbSim_evaluator` (corrupted evaluator `{1}`): when `c` is computed in
  polynomial time from `1ⁿ`, `Gs` reads input lengths in polynomial time, `Φ` is computed in
  polynomial time, the garbling simulator `S` is PPT, the key derivation `H` is computed in
  polynomial time and `msgLen` is computed in polynomial time in unary, the composed simulator
  runs `S`, splits its simulated garbled input into tokens (`BitString.listRows`) and traverses
  the `(c n).evaluatorLen` transfers (`IsPPTOn.mapMWith`) with the per-transfer masked-DDH-OT
  receiver simulation.

No reduction is certified here and no hardness assumption is applied; reduction PPT certificates
are in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer.lean`, and asymptotic
security is assembled in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`
(#6045).

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbSim_garbler`: the composed simulator for a
  corrupted garbler is uniform strict PPT for `Yao.kdfDDHProbEncoding`.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbSim_evaluator`: the composed simulator for a
  corrupted evaluator is uniform strict PPT for `Yao.kdfDDHProbEncoding`.

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Garbling Turing.MultiTapeTM
open _root_.Cslib.Crypto.Protocols.MPC.Composition

/-! ### Words of a single corrupted party across sequential transfers -/

section Engine

variable {M : Type} {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}

/-- Filtering the two-party slot range for equality with `i` along the identity embedding yields
`[f i rfl]`. -/
theorem finRange_two_filterMap_eq {α : Type} (i : Fin 2)
    (f : (s : Fin 2) → Function.Embedding.refl (Fin 2) s = i → α) :
    (List.finRange 2).filterMap
        (fun s => if h : Function.Embedding.refl (Fin 2) s = i then some (f s h) else none) =
      [f i rfl] := by
  fin_cases i <;> rfl

variable (inner : (J : Finset (Fin 2)) → CoalitionSimulator sc₂ (OTIn M) Coins₂ (OTOut M) J)
  (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)

/-- The words of party `i`'s view in one transfer: the word of its coins and the words of the
messages it receives. -/
@[expose] def transferWords (i : Fin 2) (v : PartyView (OTIn M) Coins₂ sc₂ i) :
    List Bool × List (List Bool) :=
  (ec i v.coins, Schedule.receivedWords sc₂ e v.received)

/-- Expanding `seqOTSteps` with `inner` yields the per-transfer coin and received-message words
traversed over `List.finRange k` by any distributionally equal per-transfer word sampler `step`,
collected into a list of coin words and a flattened list of received words. -/
private theorem eval_words_expandSimSteps_seqOTSteps {Out : Fin 2 → Type} (I : Finset (Fin 2))
    (i : I) : (k : ℕ) → {State : Fin 2 → Type} →
    (query : Fin k → (s : Fin 2) → State s → OTIn M s) →
    (output : (s : Fin 2) → State s → (Fin k → OTOut M s) → Out s) →
    (stI : (j : I) → State j.val) → (ans : (j : I) → Fin k → OTOut M j.val) →
    (step : Fin k → ProbComp (List Bool × List (List Bool))) →
    (∀ t, ProbComp.eval ((fun v => transferWords e ec i.val
          (v ⟨i.val, mem_subCoalition.2 i.property⟩)) <$>
        inner (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s.val (stI ⟨s.val, mem_subCoalition.1 s.property⟩))
          (fun s => ans ⟨s.val, mem_subCoalition.1 s.property⟩ t)) =
      ProbComp.eval (step t)) →
    ProbComp.eval ((fun sub => (Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k M)
          (sub i).1, Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) (sub i).2)) <$>
        expandSimSteps (fun _ => inner) I (seqOTSteps k query output) stI
          (fun j => seqOTReceived k j.val (ans j))) =
      ProbComp.eval ((fun ws => (ws.map Prod.fst, (ws.map Prod.snd).flatten)) <$>
        (List.finRange k).mapM step)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, State, query, output, stI, ans, step, hstep => by
    have ih := eval_words_expandSimSteps_seqOTSteps I i k
      (State := fun s => State s ×
        (Round.oracle (spec := otSpec M) () (Function.Embedding.refl (Fin 2))).Received s)
      (fun t s st => query t.succ s st.1)
      (fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))
      (fun j => (stI j, (seqOTReceived (k + 1) j.val (ans j)).1)) (fun j t => ans j t.succ)
      (fun t => step t.succ) (fun t => hstep t.succ)
    simp only [seqOTSteps, expandSimSteps, List.finRange_succ, List.mapM_cons, List.mapM_map,
      map_bind, ProbComp.eval_bind, bind_pure_comp]
    have h0 := hstep 0
    simp only [ProbComp.eval_map] at h0
    rw [← h0, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    have h := congrArg (PMF.map fun p : List (List Bool) × List (List Bool) =>
      (ec i.val (v ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: p.1,
        Schedule.receivedWords sc₂ e (v ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ p.2)) ih
    simp only [ProbComp.eval_map, PMF.map_comp] at h ⊢
    refine (Eq.trans ?_ h).trans rfl
    refine congrArg (PMF.map · _) (funext fun rest => Prod.ext ?_ ?_)
    · change _ ++ _ = _
      rw [finRange_two_filterMap_eq i.val]
      rfl
    · exact (Schedule.receivedWords_append _ _ _ _ _).trans
        (congrArg (· ++ _) (Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
          I i i.val rfl sc₂ e (fun s => (v s).received)))

end Engine

/-! ### Shared single-transfer encodings and outer protocol expansion -/

/-- The message encodings of one masked-DDH transfer at group parameters `d`. -/
noncomputable abbrev otMsgEnc (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool))).MessageEncodings :=
  Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d)
    (maskedOTSchedule (F.Carrier d) (List Bool)) (encProd encBits encBits, ())

/-- The coin encoding of party `s` in one masked-DDH transfer at group parameters `d`. -/
noncomputable abbrev otCoinsEnc (F : PrimeOrderGroupFamily) (d : F.Desc) (s : Fin 2) :
    Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)) s ↪ List Bool :=
  Schedule.encComposedCoins (Coins₁ := MaskedOTBitCoins)
    (Fin.cases (motive := fun s => MaskedOTBitCoins s ↪ List Bool) (encProd encBits encBits)
      (fun _ => encUnit) s)
    (fun _ => ddhOTSlotCoinsEnc)

/-- Encoding of one transfer's `(coinsWord, recvWords)` pair: the party's encoded coin word
(`encBits`) framed before the list of encoded received message words (`encList encBits`). -/
noncomputable abbrev encTransferWords : (List Bool × List (List Bool)) ↪ List Bool :=
  encProd encBits (encList encBits)

/-- For party `j` in `{j}`, the encoded `kdfDDHProbEncoding` view of a composed execution whose
inner step is `seqBatchOT` reduces to `encPlainViewWords` built from the inner transfer coin and
received words. -/
theorem encView_kdfDDHProbEncoding_singleton {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc) (j : Fin 2)
    (x : Input (c n) j) (coins₁ : Coins j)
    (rMsg : (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 0 1
      Message).Received j)
    (subCoins : (s : subCoalition (Function.Embedding.refl (Fin 2)) ({j} : Finset (Fin 2))) →
      Schedule.ComposedCoins
        (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))
        (fun _ => Unit) (seqBatchOTSchedule (c n).evaluatorLen (List Bool)) s.val)
    (subRecv : (s : subCoalition (Function.Embedding.refl (Fin 2)) ({j} : Finset (Fin 2))) →
      Schedule.Received
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule (c n).evaluatorLen (List Bool))) s.val)
    (rOut : (Round.message (spec := batchOTSpec (c n).evaluatorLen (List Bool)) 1 0
      (List Bool)).Received j) :
    (kdfDDHProbEncoding Gs F H c).view.enc j ((kdfDDHProbEncoding Gs F H c).view.rep n d j
      ⟨x,
        (coins₁,
          (pushTupleRestrict (Function.Embedding.refl (Fin 2)) {j} subCoins
              ⟨j, Finset.mem_singleton_self j⟩, ())),
        (rMsg,
          Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {j} _ subRecv
              ⟨j, Finset.mem_singleton_self j⟩)
            (rOut, ()))⟩) =
      encPlainViewWords
        ⟨(inputEncoding Gs).rep n (c n) j x,
          encProd encBits (encList encBits)
            (Fin.cases (motive := fun k => Coins k ↪ List Bool) encBits (fun _ => encUnit) j coins₁,
              [encProd encBits (encList encBits) ([],
                Schedule.subCoinsWords (fun _ => otCoinsEnc F d)
                  (seqBatchOTSchedule (c n).evaluatorLen (List Bool))
                  (subCoins ⟨j, mem_subCoalition.2 (Finset.mem_singleton_self j)⟩).2)]),
          (if h : j = 1 then [encMessage (rMsg h)] else []) ++
            Schedule.receivedWords _
              (seqBatchOTMessageEncodings (otMsgEnc F d) (c n).evaluatorLen)
              (subRecv ⟨j, mem_subCoalition.2 (Finset.mem_singleton_self j)⟩) ++
            (if h : j = 0 then [rOut h] else [])⟩ := by
  refine congrArg encPlainViewWords (PlainViewWords.mk.injEq .. |>.mpr ⟨rfl, ?_, ?_⟩)
  · change encProd encBits (encList encBits) (_, _ ++ []) = _
    rw [finRange_two_filterMap_eq j]
    rfl
  · fin_cases j
    · simp only [Fin.zero_eta, show (0 : Fin 2) ≠ 1 by decide, dite_false, dite_true,
        List.nil_append]
      exact (Schedule.receivedWords_append
        (sc₁ := (Schedule.compose _ (seqBatchOTSchedule (c n).evaluatorLen (List Bool))).map _)
        (Schedule.MessageEncodings.embed _ _ _) _ _ _).trans
        (congrArg (· ++ _) (Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
          {0} ⟨0, Finset.mem_singleton_self 0⟩ 0 rfl _ _ _))
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true,
        List.singleton_append, List.append_nil]
      exact congrArg (encMessage _ :: ·) (((Schedule.receivedWords_append
        (sc₁ := (Schedule.compose _ (seqBatchOTSchedule (c n).evaluatorLen (List Bool))).map _)
        (Schedule.MessageEncodings.embed _ _ _) _ _ _).trans
        (congrArg (· ++ _) (Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
          {1} ⟨1, Finset.mem_singleton_self 1⟩ 1 rfl _ _ _))).trans (List.append_nil _))

/-- Evaluating a simulator family at a coalition equal to `I₀` replaces it by its known value. -/
private theorem eval_sim_of_eq {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type}
    (S : (J : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out J)
    {I₀ J : Finset (Fin 2)} (hJ : J = I₀)
    {S₀ : CoalitionSimulator sc In Coins Out I₀} (hS : S I₀ = S₀)
    {qJ : (s : J) → In s.val} {aJ : (s : J) → Out s.val} {α : Type}
    (f : ((s : J) → PartyView In Coins sc s.val) → PMF α) :
    (ProbComp.eval (S J qJ aJ)).bind f =
      (ProbComp.eval (S₀ (fun s => qJ ⟨s.val, hJ.symm ▸ s.property⟩)
        (fun s => aJ ⟨s.val, hJ.symm ▸ s.property⟩))).bind
          fun v => f (fun s => v ⟨s.val, hJ ▸ s.property⟩) := by
  subst hJ
  rw [hS]

/-- Expanding `expandSimSteps` of `Yao.protocol` at a singleton coalition `{i}` for a fixed outer
view `v₁` and formatting the encoded view table equals mapping the per-transfer word sampler `step`
over `List.finRange (c n).evaluatorLen` and assembling `PlainViewWords`. -/
theorem eval_expandSimSteps_kdfDDHProb_singleton {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (n : ℕ) (d : F.Desc) (i : Fin 2)
    (xs : (j : ({i} : Finset (Fin 2))) → Input (c n) j.val)
    (v₁ : (j : ({i} : Finset (Fin 2))) → PartyView (Input (c n)) Coins (schedule (c n)) j.val)
    (step : Fin (c n).evaluatorLen → ProbComp (List Bool × List (List Bool)))
    (hstep : ∀ t, ProbComp.eval ((fun v => transferWords (otMsgEnc F d) (otCoinsEnc F d) i
          (v ⟨i, mem_subCoalition.2 (mem_subCoalition.2 (Finset.mem_singleton_self i))⟩)) <$>
        composeSim (F.kdfMaskedOTProb H n d)
          (Sm n d (subCoalition (Function.Embedding.refl (Fin 2))
            (subCoalition (Function.Embedding.refl (Fin 2)) {i})))
          (fun _ => S₂ n d)
          (fun s =>
            let vj := v₁ ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩
            let (rMsg, _, _, _) := vj.received
            batchOTQueryAt t s.val (transferQuery Gs n (c n) s.val
              ((xs ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩, vj.coins), rMsg)))
          (fun s =>
            let (_, rBatch, _, _) :=
              (v₁ ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩).received
            batchOTRoundAnswers s.val (rBatch s.val rfl) t)) =
      ProbComp.eval (step t)) :
    ProbComp.eval ((fun sub => (encDPi fun j : ({i} : Finset (Fin 2)) =>
          (kdfDDHProbEncoding Gs F H c).view.enc j.val)
        (fun j => (kdfDDHProbEncoding Gs F H c).view.rep n d j.val
          ⟨xs j, ((v₁ j).coins, (sub j).1), (sub j).2⟩)) <$>
        expandSimSteps
          (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
            (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
            (fun _ J => composeSim (F.kdfMaskedOTProb H n d) (Sm n d J)
              (fun _ => S₂ n d)))
          {i} (protocol Gs n (c n)).steps (fun j => (xs j, (v₁ j).coins))
          (fun j => (v₁ j).received)) =
      ProbComp.eval ((fun ws => encPi encBits fun _ : ({i} : Finset (Fin 2)) =>
          encPlainViewWords
            ⟨(inputEncoding Gs).rep n (c n) i (xs ⟨i, Finset.mem_singleton_self i⟩),
              encProd encBits (encList encBits)
                (Fin.cases (motive := fun j => Coins j ↪ List Bool) encBits (fun _ => encUnit) i
                    (v₁ ⟨i, Finset.mem_singleton_self i⟩).coins,
                  [encProd encBits (encList encBits) ([], ws.map Prod.fst)]),
              let (rMsg, _, rOut, _) := (v₁ ⟨i, Finset.mem_singleton_self i⟩).received
              (if h : i = 1 then [encMessage (rMsg h)] else []) ++ (ws.map Prod.snd).flatten ++
                (if h : i = 0 then [rOut h] else [])⟩) <$>
        (List.finRange (c n).evaluatorLen).mapM step) := by
  let inner := fun (K : Finset (Fin 2)) =>
    composeSim (F.kdfMaskedOTProb H n d) (Sm n d K) (fun _ => S₂ n d)
  have hseq := eval_words_expandSimSteps_seqOTSteps inner (otMsgEnc F d) (otCoinsEnc F d)
    (subCoalition (Function.Embedding.refl (Fin 2)) ({i} : Finset (Fin 2)))
    ⟨i, mem_subCoalition.2 (Finset.mem_singleton_self i)⟩ (c n).evaluatorLen
    (State := fun s => (batchOTSpec (c n).evaluatorLen (List Bool)).Query () s × Unit)
    (fun j s st => batchOTQueryAt j s st.1) (fun s _ ans => batchOTAnswerOfRounds s ans)
    (fun s => (transferQuery Gs n (c n) s.val
      ((xs ⟨s.val, mem_subCoalition.1 s.property⟩,
        (v₁ ⟨s.val, mem_subCoalition.1 s.property⟩).coins),
        (v₁ ⟨s.val, mem_subCoalition.1 s.property⟩).received.1), ()))
    (fun s => batchOTRoundAnswers s.val
      ((v₁ ⟨s.val, mem_subCoalition.1 s.property⟩).received.2.1 s.val rfl))
    step hstep
  have houter := congrArg (PMF.map fun p : List (List Bool) × List (List Bool) =>
      encPi encBits fun _ : ({i} : Finset (Fin 2)) =>
        encPlainViewWords
          ⟨(inputEncoding Gs).rep n (c n) i (xs ⟨i, Finset.mem_singleton_self i⟩),
            encProd encBits (encList encBits)
              (Fin.cases (motive := fun j => Coins j ↪ List Bool) encBits (fun _ => encUnit) i
                  (v₁ ⟨i, Finset.mem_singleton_self i⟩).coins,
                [encProd encBits (encList encBits) ([], p.1)]),
            (if h : i = 1 then [encMessage ((v₁ ⟨i, Finset.mem_singleton_self i⟩).received.1 h)]
              else []) ++ p.2 ++
              (if h : i = 0 then [(v₁ ⟨i, Finset.mem_singleton_self i⟩).received.2.2.1 h]
                else [])⟩) hseq
  simp only [bind_pure_comp, Functor.map_map, protocol, expandSimSteps, composeSim, seqBatchOTSim,
    seqBatchOT, pmf_norm] at houter ⊢
  refine Eq.trans (congrArg (PMF.map · _) (funext fun sub => ?_)) houter
  simp only [encDPi_apply]
  refine congrArg (encPi encBits) (funext fun ⟨j, hj⟩ => ?_)
  obtain rfl := Finset.mem_singleton.mp hj
  exact encView_kdfDDHProbEncoding_singleton F H c n d j ..

/-- Expanding `Yao.kdfDDHProbSim` at a singleton coalition `{i}` binds the outer simulator
`T₁ n {i}` and formats the resulting encoded view table from the outer view `v₁` and a per-transfer
word sampler `step`. -/
private theorem eval_kdfDDHProbSim_singleton {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (n : ℕ) (d : F.Desc) (i : Fin 2)
    (xs : (j : ({i} : Finset (Fin 2))) → Input (c n) j.val)
    (ys : (j : ({i} : Finset (Fin 2))) → List Bool)
    (step : ((j : ({i} : Finset (Fin 2))) → PartyView (Input (c n)) Coins (schedule (c n)) j.val) →
      Fin (c n).evaluatorLen → ProbComp (List Bool × List (List Bool)))
    (hstep : ∀ v₁ t, ProbComp.eval ((fun v => transferWords (otMsgEnc F d) (otCoinsEnc F d) i
          (v ⟨i, mem_subCoalition.2 (mem_subCoalition.2 (Finset.mem_singleton_self i))⟩)) <$>
        composeSim (F.kdfMaskedOTProb H n d)
          (Sm n d (subCoalition (Function.Embedding.refl (Fin 2))
            (subCoalition (Function.Embedding.refl (Fin 2)) {i})))
          (fun _ => S₂ n d)
          (fun s =>
            let vj := v₁ ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩
            let (rMsg, _, _, _) := vj.received
            batchOTQueryAt t s.val (transferQuery Gs n (c n) s.val
              ((xs ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩, vj.coins), rMsg)))
          (fun s =>
            let (_, rBatch, _, _) :=
              (v₁ ⟨s.val, mem_subCoalition.1 (mem_subCoalition.1 s.property)⟩).received
            batchOTRoundAnswers s.val (rBatch s.val rfl) t)) =
      ProbComp.eval (step v₁ t)) :
    ProbComp.eval ((fun v => (encDPi fun j : ({i} : Finset (Fin 2)) =>
          (kdfDDHProbEncoding Gs F H c).view.enc j.val)
        (fun j => (kdfDDHProbEncoding Gs F H c).view.rep n d j.val (v j))) <$>
        kdfDDHProbSim F H c T₁ Sm S₂ {i} n d xs ys) =
      (ProbComp.eval (T₁ n {i} xs ys)).bind fun v₁ =>
        ProbComp.eval ((fun ws => encPi encBits fun _ : ({i} : Finset (Fin 2)) =>
            encPlainViewWords
              ⟨(inputEncoding Gs).rep n (c n) i (xs ⟨i, Finset.mem_singleton_self i⟩),
                encProd encBits (encList encBits)
                  (Fin.cases (motive := fun j => Coins j ↪ List Bool) encBits (fun _ => encUnit) i
                      (v₁ ⟨i, Finset.mem_singleton_self i⟩).coins,
                    [encProd encBits (encList encBits) ([], ws.map Prod.fst)]),
                (if h : i = 1 then [encMessage ((v₁ ⟨i, Finset.mem_singleton_self i⟩).received.1 h)]
                  else []) ++ (ws.map Prod.snd).flatten ++
                  (if h : i = 0 then [(v₁ ⟨i, Finset.mem_singleton_self i⟩).received.2.2.1 h]
                    else [])⟩) <$>
          (List.finRange (c n).evaluatorLen).mapM (step v₁)) := by
  rw [kdfDDHProbSim, composeSim, map_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun v₁ => ?_)
  simp only [bind_pure_comp, Functor.map_map]
  exact eval_expandSimSteps_kdfDDHProb_singleton F H c Sm S₂ n d i xs v₁ (step v₁) (hstep v₁)

/-! ### Corrupted garbler (`{0}`) -/

section Garbler

/-- Party `0` in the singleton coalition `{0}`. -/
private abbrev garblerMem : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩

/-- Deterministic word assembly for one simulated sender transfer from eight raw exponent bit
strings: two raw pad-exponent bit strings (retained verbatim), five DDH sender bit strings, and one
receiver exponent. -/
private def garblerTransferWordsDet (F : PrimeOrderGroupFamily) (d : F.Desc)
    (bs : List (List Bool)) : List Bool × List Bool :=
  let q := F.order d
  let g := F.generator d
  let u := (BitString.binaryValue (bs.getD 2 []) : ZMod q) • g
  let v := (BitString.binaryValue (bs.getD 7 []) : ZMod q) • g
  (encProd encBits (encList encBits)
      (encProd encBits encBits (bs.getD 0 [], bs.getD 1 []),
        [encDDHOTSenderBitCoins ⟨bs.getD 2 [], bs.getD 3 [], bs.getD 4 [], bs.getD 5 [],
          bs.getD 6 []⟩]),
    encProd encBits encBits (F.encode d v, F.encode d (u - v)))

/-- Single-transfer word sampler for a corrupted garbler: draws eight raw exponent bit strings via
`F.sampleExpBits n d` and formats the sender's coin word and received message word. -/
private noncomputable def garblerTransferWords (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) :=
  garblerTransferWordsDet F d <$> OracleComp.replicate 8 (F.sampleExpBits n d)

/-- `garblerTransferWordsDet` of computed arguments is computed in polynomial time. -/
private theorem garblerTransferWordsDet_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {bs : γ → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hbs : ComputableInPolyTime bs enc (encList encBits)) :
    ComputableInPolyTime (fun a => garblerTransferWordsDet F (d a) (bs a)) enc
      (encProd encBits encBits) := by
  have := @encDDHOTSenderBitCoins_mk_polyTime
  realize_ppt [garblerTransferWordsDet]

/-- `garblerTransferWords` is uniform strict PPT on `(1ⁿ, d)`. -/
private theorem isPPTOn_garblerTransferWords (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p => garblerTransferWords F p.1 p.2) := by
  have := @PrimeOrderGroupFamily.isPPTOn_sampleExpBits
  have := @garblerTransferWordsDet_polyTime
  realize_ppt [garblerTransferWords]

/-- In one masked-DDH transfer for a corrupted sender, the composed simulator's view words have
the same distribution as `garblerTransferWords F n d`. -/
private theorem eval_transferWords_maskedOT_garbler (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (hSm : Sm {0} = maskedOTSenderSimWith (F.kdfPadBitsProb n d))
    (hS₂ : S₂ {0} = F.ddhOTSenderSimProb n d) {J : Finset (Fin 2)} (hJ : J = {0})
    (qJ : (s : J) → OTIn (List Bool) s.val) (aJ : (s : J) → OTOut (List Bool) s.val) :
    ProbComp.eval ((fun v => transferWords (otMsgEnc F d) (otCoinsEnc F d) 0
          (v ⟨0, hJ.symm ▸ Finset.mem_singleton_self 0⟩)) <$>
        composeSim (F.kdfMaskedOTProb H n d)
          (Sm J) (fun _ => S₂) qJ aJ) =
      ProbComp.eval ((fun p => (p.1, [p.2])) <$> garblerTransferWords F n d) := by
  subst hJ
  simp only [composeSim, hSm, maskedOTSenderSimWith, PrimeOrderGroupFamily.kdfMaskedOTProb,
    maskedOTWith, expandSimSteps, PrimeOrderGroupFamily.kdfPadBitsProb, garblerTransferWords,
    garblerTransferWordsDet, OracleComp.replicate_succ, OracleComp.replicate_zero, pmf_norm]
  refine congrArg _ (funext fun p₀ => congrArg _ (funext fun p₁ => ?_))
  rw [eval_sim_of_eq S₂ (subCoalition_refl {0}) hS₂]
  simp only [PrimeOrderGroupFamily.ddhOTSenderSimProb,
    PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins, ddhOTSenderSimWithCoinsOf,
    DDHOTSenderBitCoins.toSenderCoins, pmf_norm]
  refine congrArg _ (funext fun a => congrArg _ (funext fun r₀ => congrArg _ (funext fun s₀ =>
    congrArg _ (funext fun r₁ => congrArg _ (funext fun s₁ => congrArg _ (funext fun b =>
      congrArg PMF.pure ?_))))))
  refine Prod.ext ?_ rfl
  change encProd encBits (encList encBits) (_, _ ++ []) = _
  rw [finRange_two_filterMap_eq 0]
  rfl

/-- Assemble a corrupted garbler's `PlainViewWords` from its input word, output word, garbling
coins and per-transfer `(coinsWord, recvWord)` pairs. -/
private def garblerPlainViewWords (x₀ y₀ coins : List Bool) (ts : List (List Bool × List Bool)) :
    PlainViewWords :=
  ⟨x₀,
    encProd encBits (encList encBits)
      (coins, [encProd encBits (encList encBits) ([], ts.map Prod.fst)]),
    ts.map Prod.snd ++ [y₀]⟩

/-- The one-entry encoded view table of `garblerPlainViewWords` is computed in polynomial time. -/
private theorem garblerSimWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {x₀ y₀ coins : γ → List Bool} {ts : γ → List (List Bool × List Bool)}
    (hx₀ : ComputableInPolyTime x₀ enc encBits) (hy₀ : ComputableInPolyTime y₀ enc encBits)
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hts : ComputableInPolyTime ts enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime
      (fun a => encPi encBits fun _ : ({0} : Finset (Fin 2)) =>
        encPlainViewWords (garblerPlainViewWords (x₀ a) (y₀ a) (coins a) (ts a))) enc encBits := by
  have := @encPlainViewWords_mk_polyTime
  exact (ComputableInPolyTime.pi fun _ => by realize_ppt [garblerPlainViewWords]).encoding_comp

/-- The encoded view word of the composed garbler simulator equals sampling `Gs.coins n (c n).fn`
coins, replicating `garblerTransferWords` `(c n).evaluatorLen` times and formatting
`garblerPlainViewWords`. -/
private theorem eval_kdfDDHProbSim_garbler {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hT₁ : ∀ n, T₁ n {0} = garblerSim Gs n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSimWith (F.kdfPadBitsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (x : SimInput (kdfDDHProbFamily Gs F H c) {0}) :
    ProbComp.eval ((fun v => (encDPi fun i : ({0} : Finset (Fin 2)) =>
          (kdfDDHProbEncoding Gs F H c).view.enc i.val)
        (fun i => (kdfDDHProbEncoding Gs F H c).view.rep x.secParam x.desc i.val (v i))) <$>
        kdfDDHProbSim F H c T₁ Sm S₂ {0} x.secParam x.desc x.inputs x.outputs) =
      ProbComp.eval (BitString.sampleList (Gs.coins x.secParam (c x.secParam).fn) >>= fun coins =>
        (fun ts => encPi encBits fun _ : ({0} : Finset (Fin 2)) =>
          encPlainViewWords (garblerPlainViewWords
            ((kdfDDHProbEncoding Gs F H c).input.rep x.secParam x.desc 0 (x.inputs garblerMem))
            ((kdfDDHProbEncoding Gs F H c).output.rep x.secParam x.desc 0 (x.outputs garblerMem))
            coins ts)) <$>
          OracleComp.replicate (c x.secParam).evaluatorLen
            (garblerTransferWords F x.secParam x.desc)) := by
  obtain ⟨n, d, xs, ys⟩ := x
  rw [eval_kdfDDHProbSim_singleton F H c T₁ Sm S₂ n d 0 xs ys
    (fun _ _ => (fun p => (p.1, [p.2])) <$> garblerTransferWords F n d)
    (fun _ _ => eval_transferWords_maskedOT_garbler F H n d (Sm n d) (S₂ n d) (hSm n d) (hS₂ n d)
      ((subCoalition_refl _).trans (subCoalition_refl {0})) _ _),
    hT₁ n]
  simp only [garblerSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun coins => ?_)
  have hrep : ∀ k : ℕ,
      ProbComp.eval ((List.finRange k).mapM fun _ =>
          (fun p => (p.1, [p.2])) <$> garblerTransferWords F n d) =
        ProbComp.eval ((fun ts => ts.map fun p => (p.1, [p.2])) <$>
          OracleComp.replicate k (garblerTransferWords F n d)) := by
    intro k
    rw [← OracleComp.replicate_map]
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.finRange_succ, List.mapM_cons, List.mapM_map, OracleComp.replicate_succ,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ← PMF.bind_pure_comp,
        Function.comp_def, ih]
  simp only [ProbComp.eval_map, hrep, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ts => ?_)
  have hflat : (ts.map fun p : List Bool × List Bool => [p.2]).flatten = ts.map Prod.snd := by
    induction ts <;> simp [*]
  simp only [Function.comp_def, List.map_map, hflat, show (0 : Fin 2) ≠ 1 by decide, dite_false,
    dite_true, List.nil_append, garblerPlainViewWords]
  rfl

/-- **The composed simulator for a corrupted garbler is uniform strict PPT** for
`Yao.kdfDDHProbEncoding Gs F H c` when `c` is computed in polynomial time from `1ⁿ` and `Gs`
computes its input length and coin count in polynomial time. -/
theorem isPPT_kdfDDHProbSim_garbler {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hT₁ : ∀ n, T₁ n {0} = garblerSim Gs n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSimWith (F.kdfPadBitsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d) :
    (kdfDDHProbSim F H c T₁ Sm S₂ {0}).IsPPT (kdfDDHProbEncoding Gs F H c) := by
  let E := kdfDDHProbEncoding Gs F H c
  let S₀ := SimInput (kdfDDHProbFamily Gs F H c) {0}
  have hx₀ := E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') garblerMem
  have hy₀ := E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E .id') garblerMem
  have hsec₀ : ComputableInPolyTime (fun x : S₀ => x.secParam) (encSimInput E) encUnary :=
    encSimInput_secParam_polyTime E .id'
  have hcountCoins : ComputableInPolyTime (fun x : S₀ => Gs.coins x.secParam (c x.secParam).fn)
      (encSimInput E) encUnary :=
    hcoins.comp (hsec₀.prod (encParams_fn_polyTime (hc.comp hsec₀)))
  have hsec₁ : ComputableInPolyTime (fun p : S₀ × List Bool => p.1.secParam)
      (encProd (encSimInput E) encBits) encUnary :=
    encSimInput_secParam_polyTime E (.fst _ _)
  have hdesc₁ : ComputableInPolyTime (fun p : S₀ × List Bool => p.1.desc)
      (encProd (encSimInput E) encBits) F.encDesc :=
    encSimInput_desc_polyTime E (.fst _ _)
  have hcountOT : ComputableInPolyTime (fun p : S₀ × List Bool => (c p.1.secParam).evaluatorLen)
      (encProd (encSimInput E) encBits) encUnary :=
    encParams_evaluatorLen_polyTime (hc.comp hsec₁) hinLen
  have htrans := isPPTOn_garblerTransferWords F
  have hrep : IsPPTOn (encProd (encSimInput E) encBits) (encList (encProd encBits encBits))
      (fun p : S₀ × List Bool => OracleComp.replicate (c p.1.secParam).evaluatorLen
        (garblerTransferWords F p.1.secParam p.1.desc)) := by
    realize_ppt
  have hword : ComputableInPolyTime
      (fun p : (S₀ × List Bool) × List (List Bool × List Bool) =>
        encPi encBits fun _ : ({0} : Finset (Fin 2)) =>
          encPlainViewWords (garblerPlainViewWords
            (E.input.rep p.1.1.secParam p.1.1.desc 0 (p.1.1.inputs garblerMem))
            (E.output.rep p.1.1.secParam p.1.1.desc 0 (p.1.1.outputs garblerMem))
            p.1.2 p.2))
      (encProd (encProd (encSimInput E) encBits) (encList (encProd encBits encBits))) encBits :=
    garblerSimWord_polyTime (hx₀.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      (hy₀.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)
  have hprog : IsPPTOn (encSimInput E) encBits
      (fun x : S₀ => BitString.sampleList (Gs.coins x.secParam (c x.secParam).fn) >>= fun coins =>
        (fun ts => encPi encBits fun _ : ({0} : Finset (Fin 2)) =>
          encPlainViewWords (garblerPlainViewWords
            (E.input.rep x.secParam x.desc 0 (x.inputs garblerMem))
            (E.output.rep x.secParam x.desc 0 (x.outputs garblerMem))
            coins ts)) <$>
          OracleComp.replicate (c x.secParam).evaluatorLen
            (garblerTransferWords F x.secParam x.desc)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun x => ?_)
  rw [← eval_kdfDDHProbSim_garbler F H c T₁ Sm S₂ hT₁ hSm hS₂ x]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]

end Garbler

/-! ### Corrupted evaluator (`{1}`) -/

section Evaluator

/-- Party `1` in the singleton coalition `{1}`. -/
private abbrev evaluatorMem : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩

/-- The encoded third DDH-OT message (two ciphertext pairs) in one simulated receiver transfer. -/
private def evaluatorTransferCT (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool)
    (padBits : List Bool) (ddh : List (List Bool)) : List Bool :=
  let q := F.order d
  let g := F.generator d
  let pad := (BitString.binaryValue padBits : ZMod q) • g
  let e := (BitString.binaryValue (ddh.getD 2 []) : ZMod q) • g +
    (BitString.binaryValue (ddh.getD 3 []) : ZMod q) •
      (BitString.binaryValue (ddh.getD 0 []) : ZMod q) • g
  let chosen₁ := F.encode d e
  let chosen₂ := F.encode d ((BitString.binaryValue (ddh.getD 1 []) : ZMod q) • e + pad)
  let other₁ := F.encode d ((BitString.binaryValue (ddh.getD 4 []) : ZMod q) • g)
  let other₂ := F.encode d ((BitString.binaryValue (ddh.getD 5 []) : ZMod q) • g)
  encProd (encProd encBits encBits) (encProd encBits encBits)
    ((if σ then other₁ else chosen₁, if σ then other₂ else chosen₂),
      (if σ then chosen₁ else other₁, if σ then chosen₂ else other₂))

/-- `evaluatorTransferCT` of computed arguments is computed in polynomial time. -/
private theorem evaluatorTransferCT_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {σ : γ → Bool} {padBits : γ → List Bool}
    {ddh : γ → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hpadBits : ComputableInPolyTime padBits enc encBits)
    (hddh : ComputableInPolyTime ddh enc (encList encBits)) :
    ComputableInPolyTime (fun a => evaluatorTransferCT F (d a) (σ a) (padBits a) (ddh a))
      enc encBits := by
  have := @PrimeOrderGroupFamily.computableInPolyTime_encode_add
  realize_ppt [evaluatorTransferCT]

/-- Deterministic word assembly for one simulated receiver transfer from the choice bit `σ`, the
received token `y`, two pad-exponent bit strings `pads`, a fresh uniform mask `u` and six DDH
exponent bit strings `ddh`. -/
private def evaluatorTransferWordsDet (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (σ : Bool) (y : List Bool)
    (pads : List (List Bool)) (u : List Bool) (ddh : List (List Bool)) :
    List Bool × List (List Bool) :=
  let padBits := if σ then pads.getD 1 [] else pads.getD 0 []
  let pad := (BitString.binaryValue padBits : ZMod (F.order d)) • F.generator d
  let key := H (d, F.encode d pad)
  let masked := BitString.listXor key.length [key, y]
  let maskMsg := encProd encBits encBits (if σ then (u, masked) else (masked, u))
  (encProd encBits (encList encBits) ([], [ddh.getD 1 []]),
    [F.encode d ((BitString.binaryValue (ddh.getD 0 []) : ZMod (F.order d)) • F.generator d),
      evaluatorTransferCT F d σ padBits ddh, maskMsg])

/-- Single-transfer word sampler for a corrupted evaluator: draws two pad-exponent bit strings, a
fresh `msgLen n`-bit mask and six DDH exponent bit strings, and formats the receiver's coin word
and three received message words. -/
noncomputable def evaluatorTransferWords (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (item : Bool × List Bool) : ProbComp (List Bool × List (List Bool)) := do
  let pads ← OracleComp.replicate 2 (F.sampleExpBits n d)
  let u ← BitString.sampleList (msgLen n)
  let ddh ← OracleComp.replicate 6 (F.sampleExpBits n d)
  pure (evaluatorTransferWordsDet F H d item.1 item.2 pads u ddh)

/-- `evaluatorTransferWordsDet` of computed arguments is computed in polynomial time when `H` is. -/
private theorem evaluatorTransferWordsDet_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {d : γ → F.Desc} {σ : γ → Bool} {y : γ → List Bool}
    {pads : γ → List (List Bool)} {u : γ → List Bool} {ddh : γ → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hσ : ComputableInPolyTime σ enc encBool)
    (hy : ComputableInPolyTime y enc encBits)
    (hpads : ComputableInPolyTime pads enc (encList encBits))
    (hu : ComputableInPolyTime u enc encBits)
    (hddh : ComputableInPolyTime ddh enc (encList encBits)) :
    ComputableInPolyTime (fun a => evaluatorTransferWordsDet F H (d a) (σ a) (y a)
      (pads a) (u a) (ddh a)) enc encTransferWords := by
  have := @evaluatorTransferCT_polyTime
  realize_ppt [evaluatorTransferWordsDet]

/-- `evaluatorTransferWords` is uniform strict PPT on `((1ⁿ, d), (σ, y))`. -/
theorem isPPTOn_evaluatorTransferWords (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encProd encBool encBits))
      encTransferWords
      (fun ((n, d), item) => evaluatorTransferWords F H msgLen n d item) := by
  have := @PrimeOrderGroupFamily.isPPTOn_sampleExpBits
  have := @evaluatorTransferWordsDet_polyTime
  realize_ppt [evaluatorTransferWords]

/-- In one masked-DDH transfer for a corrupted receiver, the composed simulator's view words have
the same distribution as `evaluatorTransferWords F H msgLen n d`. -/
theorem eval_transferWords_maskedOT_evaluator (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (hSm : Sm {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d) {J : Finset (Fin 2)} (hJ : J = {1})
    (qJ : (s : J) → OTIn (List Bool) s.val) (aJ : (s : J) → OTOut (List Bool) s.val) :
    ProbComp.eval ((fun v => transferWords (otMsgEnc F d) (otCoinsEnc F d) 1
          (v ⟨1, hJ.symm ▸ Finset.mem_singleton_self 1⟩)) <$>
        composeSim (F.kdfMaskedOTProb H n d)
          (Sm J) (fun _ => S₂) qJ aJ) =
      ProbComp.eval (evaluatorTransferWords F H msgLen n d
        (qJ ⟨1, hJ.symm ▸ Finset.mem_singleton_self 1⟩,
          aJ ⟨1, hJ.symm ▸ Finset.mem_singleton_self 1⟩)) := by
  subst hJ
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, qJ evaluatorMem = σ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : List Bool, aJ evaluatorMem = y := ⟨_, rfl⟩
  have hq : qJ = fun s => (Finset.mem_singleton.mp s.property).symm ▸ σ := by
    funext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact hσ
  have ha : aJ = fun s => (Finset.mem_singleton.mp s.property).symm ▸ y := by
    funext ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    exact hy
  clear hσ hy
  subst hq
  subst ha
  simp only [composeSim, hSm, maskedOTReceiverSimWith, PrimeOrderGroupFamily.kdfMaskedOTProb,
    maskedOTWith, expandSimSteps, PrimeOrderGroupFamily.kdfPadBitsProb,
    PrimeOrderGroupFamily.kdfPadsOfBits, evaluatorTransferWords, evaluatorTransferWordsDet,
    evaluatorTransferCT, PrimeOrderGroupFamily.kdfMask, OracleComp.replicate_succ,
    OracleComp.replicate_zero, pmf_norm]
  refine congrArg _ (funext fun p₀ => congrArg _ (funext fun p₁ => congrArg _ (funext fun u => ?_)))
  rw [eval_sim_of_eq S₂ (subCoalition_refl {1}) hS₂]
  simp only [PrimeOrderGroupFamily.ddhOTReceiverSimProb, ddhOTReceiverSimWithCoinsOf, pmf_norm]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun r =>
    congrArg _ (funext fun s => congrArg _ (funext fun k => congrArg _ (funext fun c =>
      congrArg PMF.pure ?_))))))
  refine Prod.ext ?_ (by cases σ <;> rfl)
  change encProd encBits (encList encBits) ([], _ ++ []) = _
  rw [finRange_two_filterMap_eq 1]
  rfl

/-- The `(choiceBit, token)` inputs for the `N - g` evaluator transfers read from `x₁` and `V`. -/
@[expose] def evaluatorTransferItems (N g : ℕ) (x₁ : List Bool) (V : PrvView) :
    List (Bool × List Bool) :=
  let tokens := BitString.listRows N (V.input.length / N) V.input
  (List.range (N - g)).map fun t => (x₁.getD t false, tokens.getD (g + t) [])

/-- `evaluatorTransferItems` of computed arguments is computed in polynomial time. -/
theorem evaluatorTransferItems_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {N g : γ → ℕ} {x₁ : γ → List Bool} {V : γ → PrvView}
    (hN : ComputableInPolyTime N enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => evaluatorTransferItems (N a) (g a) (x₁ a) (V a)) enc
      (encList (encProd encBool encBits)) := by
  have hxList : ComputableInPolyTime x₁ enc (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp hx₁
  polytime [evaluatorTransferItems]

/-- Assemble a corrupted evaluator's `PlainViewWords` from `(N, g, x₁, V)` and the per-transfer
`(coinsWord, recvWords)` pairs. -/
@[expose] def evaluatorPlainViewWords (N g : ℕ) (x₁ : List Bool) (V : PrvView)
    (ts : List (List Bool × List (List Bool))) : PlainViewWords :=
  let tokens := BitString.listRows N (V.input.length / N) V.input
  ⟨x₁,
    encProd encBits (encList encBits)
      ([], [encProd encBits (encList encBits) ([], ts.map Prod.fst)]),
    encMessage ⟨V.fn, tokens.take g, V.decInfo⟩ :: (ts.map Prod.snd).flatten⟩

/-- The one-entry encoded view table of `evaluatorPlainViewWords` is computed in polynomial time. -/
theorem evaluatorSimWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {N g : γ → ℕ} {x₁ : γ → List Bool} {V : γ → PrvView}
    {ts : γ → List (List Bool × List (List Bool))}
    (hN : ComputableInPolyTime N enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) (hV : ComputableInPolyTime V enc encPrvView)
    (hts : ComputableInPolyTime ts enc (encList encTransferWords)) :
    ComputableInPolyTime
      (fun a => encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
        encPlainViewWords (evaluatorPlainViewWords (N a) (g a) (x₁ a) (V a) (ts a)))
      enc encBits := by
  have := @encMessage_mk_polyTime
  have := @encPlainViewWords_mk_polyTime
  exact (ComputableInPolyTime.pi fun _ => by realize_ppt [evaluatorPlainViewWords]).encoding_comp

/-- Mapping `f` over `List.finRange p.evaluatorLen` on `(x₁ t, tokens.getD (p.garblerLen + t) [])`
equals mapping `f` over `evaluatorTransferItems (Gs.inLen p.fn) p.garblerLen (List.ofFn x₁) V`. -/
theorem mapM_finRange_evaluatorTransferItems {Fn : Type} {Gs : Scheme Fn} {α : Type}
    (p : Params Gs) (x₁ : BitString p.evaluatorLen) (V : PrvView)
    (f : Bool × List Bool → ProbComp α) :
    let tokens := BitString.listRows (Gs.inLen p.fn) (V.input.length / Gs.inLen p.fn) V.input
    (List.finRange p.evaluatorLen).mapM
        (fun t : Fin p.evaluatorLen => f (x₁ t, tokens.getD (p.garblerLen + t) [])) =
      (evaluatorTransferItems (Gs.inLen p.fn) p.garblerLen (List.ofFn x₁) V).mapM f := by
  intro tokens
  trans ((List.finRange p.evaluatorLen).map fun t : Fin p.evaluatorLen =>
      (x₁ t, tokens.getD (p.garblerLen + t) [])).mapM f
  · rw [List.mapM_map]
    rfl
  congr 1
  refine List.ext_getElem (by simp [evaluatorTransferItems, Params.evaluatorLen]) fun j h₁ _ => ?_
  have hj : j < (List.ofFn x₁).length := by simpa using h₁
  simp only [evaluatorTransferItems, List.getElem_map, List.getElem_finRange, List.getElem_range,
    Fin.cast_mk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem_ofFn,
    Option.getD_some, tokens]

/-- The encoded view word of the composed evaluator simulator equals running `S`, mapping
`evaluatorTransferWords` over `evaluatorTransferItems` and formatting `evaluatorPlainViewWords`. -/
private theorem eval_kdfDDHProbSim_evaluator {Fn Λ : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (x : SimInput (kdfDDHProbFamily Gs F H c) {1}) :
    ProbComp.eval ((fun v => (encDPi fun i : ({1} : Finset (Fin 2)) =>
          (kdfDDHProbEncoding Gs F H c).view.enc i.val)
        (fun i => (kdfDDHProbEncoding Gs F H c).view.rep x.secParam x.desc i.val (v i))) <$>
        kdfDDHProbSim F H c T₁ Sm S₂ {1} x.secParam x.desc x.inputs x.outputs) =
      ProbComp.eval (S x.secParam
          ((kdfDDHProbEncoding Gs F H c).output.rep x.secParam x.desc 1 (x.outputs evaluatorMem))
          (Φ.phi (c x.secParam).fn) >>= fun V =>
        (fun ts => encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
          encPlainViewWords (evaluatorPlainViewWords (Gs.inLen (c x.secParam).fn)
            (c x.secParam).garblerLen
            ((kdfDDHProbEncoding Gs F H c).input.rep x.secParam x.desc 1 (x.inputs evaluatorMem))
            V ts)) <$>
          (evaluatorTransferItems (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen
            ((kdfDDHProbEncoding Gs F H c).input.rep x.secParam x.desc 1 (x.inputs evaluatorMem))
            V).mapM (evaluatorTransferWords F H msgLen x.secParam x.desc)) := by
  obtain ⟨n, d, xs, ys⟩ := x
  rw [eval_kdfDDHProbSim_singleton F H c T₁ Sm S₂ n d 1 xs ys
    (fun v₁ t => evaluatorTransferWords F H msgLen n d
      (xs evaluatorMem t, (v₁ evaluatorMem).received.2.1 1 rfl t))
    (fun _ _ => eval_transferWords_maskedOT_evaluator F H msgLen n d (Sm n d) (S₂ n d)
      (hSm n d) (hS₂ n d) ((subCoalition_refl _).trans (subCoalition_refl {1})) _ _),
    hT₁ n]
  simp only [evaluatorSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun V => ?_)
  change ProbComp.eval (_ <$> (List.finRange (c n).evaluatorLen).mapM fun t =>
      evaluatorTransferWords F H msgLen n d
        (xs evaluatorMem t, (BitString.listRows (Gs.inLen (c n).fn)
          (V.input.length / Gs.inLen (c n).fn) V.input).getD ((c n).garblerLen + t) [])) = _
  rw [mapM_finRange_evaluatorTransferItems (c n) (xs evaluatorMem) V
    (evaluatorTransferWords F H msgLen n d)]
  simp only [ProbComp.eval_map]
  refine congrArg (PMF.map · _) (funext fun ts => ?_)
  simp only [show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true, List.singleton_append,
    List.append_nil, evaluatorPlainViewWords]
  rfl

/-- **The composed simulator for a corrupted evaluator is uniform strict PPT** for
`Yao.kdfDDHProbEncoding Gs F H c` when `c` is computed in polynomial time from `1ⁿ`, `Gs` reads
input lengths in polynomial time, `Φ` is computed in polynomial time, the garbling simulator `S`
is PPT, `H` is computed in polynomial time and `msgLen` is computed in polynomial time in unary. -/
theorem isPPT_kdfDDHProbSim_evaluator {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun (k, y, φ) => S k y φ))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hT₁ : ∀ n, T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    (kdfDDHProbSim F H c T₁ Sm S₂ {1}).IsPPT (kdfDDHProbEncoding Gs F H c) := by
  let E := kdfDDHProbEncoding Gs F H c
  let S₁ := SimInput (kdfDDHProbFamily Gs F H c) {1}
  let encS₁ := encSimInput (I := {1}) E
  have hx₁ := E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') evaluatorMem
  have hy₁ :=
    E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E .id') evaluatorMem
  have hsec₀ := encSimInput_secParam_polyTime E (.id' (α := S₁))
  let p₁ := ComputableInPolyTime.fst encS₁ encPrvView
  let p₂ := p₁.comp (ComputableInPolyTime.fst _ (encProd encBool encBits))
  let q₂ := p₁.comp (ComputableInPolyTime.fst _ (encList encTransferWords))
  have hsec₁ := encSimInput_secParam_polyTime E p₁
  have hsec₂ := encSimInput_secParam_polyTime E p₂
  have hsecw := encSimInput_secParam_polyTime E q₂
  have hS' : IsPPTOn encS₁ encPrvView (fun x : S₁ =>
      S x.secParam (E.output.rep x.secParam x.desc 1 (x.outputs evaluatorMem))
        (Φ.phi (c x.secParam).fn)) := hS.preprocess
    (hsec₀.prod (hy₁.prod (hΦ.comp (encParams_fn_polyTime (hc.comp hsec₀)))))
  have hitems : ComputableInPolyTime (fun p : S₁ × PrvView =>
      evaluatorTransferItems (Gs.inLen (c p.1.secParam).fn) (c p.1.secParam).garblerLen
        (E.input.rep p.1.secParam p.1.desc 1 (p.1.inputs evaluatorMem)) p.2)
      (encProd encS₁ encPrvView) (encList (encProd encBool encBits)) :=
    evaluatorTransferItems_polyTime (hinLen.comp (encParams_fn_polyTime (hc.comp hsec₁)))
      (encParams_garblerLen_polyTime (hc.comp hsec₁)) (hx₁.comp p₁) (.snd _ _)
  have hstep : IsPPTOn (encProd (encProd encS₁ encPrvView) (encProd encBool encBits))
      encTransferWords
      (fun p : (S₁ × PrvView) × (Bool × List Bool) =>
        evaluatorTransferWords F H msgLen p.1.1.secParam p.1.1.desc p.2) :=
    (isPPTOn_evaluatorTransferWords F hH hmsgLen).preprocess
      (prepare := fun p : (S₁ × PrvView) × (Bool × List Bool) =>
        ((p.1.1.secParam, p.1.1.desc), p.2))
      ((hsec₂.prod (encSimInput_desc_polyTime E p₂)).prod (.snd _ _))
  have hword : ComputableInPolyTime
      (fun p : (S₁ × PrvView) × List (List Bool × List (List Bool)) =>
        encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
          encPlainViewWords (evaluatorPlainViewWords (Gs.inLen (c p.1.1.secParam).fn)
            (c p.1.1.secParam).garblerLen
            (E.input.rep p.1.1.secParam p.1.1.desc 1 (p.1.1.inputs evaluatorMem)) p.1.2 p.2))
      (encProd (encProd encS₁ encPrvView) (encList encTransferWords))
      encBits :=
    evaluatorSimWord_polyTime (hinLen.comp (encParams_fn_polyTime (hc.comp hsecw)))
      (encParams_garblerLen_polyTime (hc.comp hsecw))
      (hx₁.comp q₂) ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)
  have hprog : IsPPTOn (encSimInput E) encBits
      (fun x : S₁ => S x.secParam (E.output.rep x.secParam x.desc 1 (x.outputs evaluatorMem))
        (Φ.phi (c x.secParam).fn) >>= fun V =>
        (fun ts => encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
          encPlainViewWords (evaluatorPlainViewWords (Gs.inLen (c x.secParam).fn)
            (c x.secParam).garblerLen (E.input.rep x.secParam x.desc 1 (x.inputs evaluatorMem))
            V ts)) <$>
          (evaluatorTransferItems (Gs.inLen (c x.secParam).fn) (c x.secParam).garblerLen
            (E.input.rep x.secParam x.desc 1 (x.inputs evaluatorMem)) V).mapM
            (evaluatorTransferWords F H msgLen x.secParam x.desc)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun x => ?_)
  rw [← eval_kdfDDHProbSim_evaluator F H msgLen c Φ S T₁ Sm S₂ hT₁ hSm hS₂ x]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]

end Evaluator

namespace Simulators.Internal

open Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

/-- Closed default simulator family for `Yao.protocol` equal to `garblerSim` at `{0}`. -/
@[expose] noncomputable def garblerT₁ (c : ℕ → Params Gs) (n : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I :=
  if h : I = {0} then h ▸ garblerSim Gs n (c n)
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, x₀ => garblerView (c n) x₀ [] []
    | 1, x₁ => evaluatorView (c n) x₁ ⟨[], [], []⟩ fun _ => []

/-- Closed default simulator family for `F.kdfMaskedOTProb` equal to `maskedOTSenderSimWith` at
`{0}`. -/
@[expose] noncomputable def garblerSm (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J :=
  if h : J = {0} then h ▸ maskedOTSenderSimWith (F.kdfPadBitsProb n d)
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, m => maskedOTSenderViewWith (G := F.Carrier d) m ([], [])
    | 1, σ => maskedOTReceiverViewWith (C := List Bool × List Bool) σ (F.generator d) ([], [])

/-- Closed default simulator family for `ddhOTProbProtocol` equal to `F.ddhOTSenderSimProb` at
`{0}`. -/
@[expose] noncomputable def garblerS₂ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h : J = {0} then h ▸ F.ddhOTSenderSimProb n d
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, m => ddhOTSenderViewWith m ⟨[], [], [], [], []⟩ (F.generator d, F.generator d)
    | 1, σ => ddhOTReceiverViewWith σ [] (F.generator d)
      ((F.generator d, F.generator d), (F.generator d, F.generator d))

/-- Closed default simulator family for `Yao.protocol` equal to `evaluatorSim` at `{1}`. -/
@[expose] noncomputable def evaluatorT₁ {Λ : Type} (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ) (n : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I :=
  if h : I = {1} then h ▸ evaluatorSim Gs Φ S n (c n)
  else garblerT₁ c n I

/-- Closed default simulator family for `F.kdfMaskedOTProb` equal to `maskedOTReceiverSimWith` at
`{1}`. -/
@[expose] noncomputable def evaluatorSm (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J :=
  if h : J = {1} then
    h ▸ maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)
      (BitString.sampleList (msgLen n))
  else garblerSm F n d J

/-- Closed default simulator family for `ddhOTProbProtocol` equal to `F.ddhOTReceiverSimProb` at
`{1}`. -/
@[expose] noncomputable def evaluatorS₂ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h : J = {1} then h ▸ F.ddhOTReceiverSimProb n d
  else garblerS₂ F n d J

/-- Environment-independent second-stage preparation for `Yao.kdfDDHProbEnvToPrvSim`. -/
noncomputable def kdfDDHProbEnvToPrvSimGuessPrep (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (p : ℕ × ComposedReductionState F.Desc × Option PrvView) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) :=
  let (n, st, optV) := p
  let V := optV.getD ⟨[], [], []⟩
  let x₁ := BitString.ofList (c n).evaluatorLen st.evaluatorInput
  do
    let suff ← (evaluatorTransferItems (Gs.inLen (c n).fn) (c n).garblerLen
      (List.ofFn x₁) V).mapM (evaluatorTransferWords F H msgLen n st.desc)
    return (n, st.desc, st.envState, encPi encBits (fun _ : ({1} : Finset (Fin 2)) =>
      encPlainViewWords (evaluatorPlainViewWords (Gs.inLen (c n).fn) (c n).garblerLen
        (List.ofFn x₁) V suff)), encPi encBits fun _ : Fin 2 => st.output)

/-- Uniform strict-PPT certificate for `kdfDDHProbEnvToPrvSimGuessPrep`. -/
theorem isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs} (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsPPTOn (encProd encUnary
        (encProd (encComposedReductionState F.encDesc) (encSilentOption encPrvView)))
      (encGuessInputFields (kdfDDHProbEncoding Gs F H c))
      (kdfDDHProbEnvToPrvSimGuessPrep F H msgLen c) := by
  let eIn :=
    encProd encUnary (encProd (encComposedReductionState F.encDesc) (encSilentOption encPrvView))
  let p₀ := ComputableInPolyTime.fst encUnary
    (encProd (encComposedReductionState F.encDesc) (encSilentOption encPrvView))
  let pSt := (ComputableInPolyTime.fst (encComposedReductionState F.encDesc)
    (encSilentOption encPrvView)).comp (ComputableInPolyTime.snd encUnary _)
  have hV : ComputableInPolyTime (fun p : ℕ × ComposedReductionState F.Desc × Option PrvView =>
      p.2.2.getD ⟨[], [], []⟩) eIn encPrvView := by
    have henc := @encPrvView_mk_polyTime
    polytime
  let hk := (encParams_evaluatorLen_polyTime hc hinLen).comp p₀
  let hx₁ := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend
    (encComposedReductionState_evaluatorInput_polyTime F.encDesc pSt)
    ((ComputableInPolyTime.bitsReplicate false).comp hk)) hk
  let hitems := evaluatorTransferItems_polyTime (hinLen.comp (encParams_fn_polyTime (hc.comp p₀)))
    (encParams_garblerLen_polyTime (hc.comp p₀)) hx₁ hV
  let hstep := (isPPTOn_evaluatorTransferWords F hH hmsgLen).preprocess
    (((p₀.comp (.fst eIn (encProd encBool encBits))).prod
      (encComposedReductionState_desc_polyTime F.encDesc (pSt.comp (.fst _ _)))).prod (.snd _ _))
  let pFst := ComputableInPolyTime.fst eIn (encList encTransferWords)
  let pSt' := pSt.comp pFst
  let hword := evaluatorSimWord_polyTime (hinLen.comp (encParams_fn_polyTime
    (hc.comp (p₀.comp pFst)))) (encParams_garblerLen_polyTime (hc.comp (p₀.comp pFst)))
    (hx₁.comp pFst) (hV.comp pFst) (.snd _ _)
  let hret := (p₀.comp pFst).prod ((encComposedReductionState_desc_polyTime F.encDesc pSt').prod
    ((encComposedReductionState_envState_polyTime F.encDesc pSt').prod (hword.prod
      ((ComputableInPolyTime.pi fun _ : Fin 2 =>
        encComposedReductionState_output_polyTime F.encDesc pSt').encoding_comp))))
  exact ((hstep.mapMWith (program := fun p => evaluatorTransferWords F H msgLen p.1 p.2.1.desc)
    hitems).bind_pair hret.isPPTOn).congr fun ⟨n, st, optV⟩ => by
    simp only [kdfDDHProbEnvToPrvSimGuessPrep, pmf_norm]
    rw [BitString.ofFn_ofList_eq_take]

/-- Distributional factorization of `(kdfDDHProbEnvToPrvSim ...).guess` through
`kdfDDHProbEnvToPrvSimGuessPrep` whenever `Z.guess` agrees with `W`. -/
theorem eval_kdfDDHProbEnvToPrvSim_guess_factor (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool)) MaskedOTBitCoins
      (OTOut (List Bool)) J) (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
        (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
        (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (n : ℕ) (st : ComposedReductionState F.Desc) (optV : Option PrvView) :
    ProbComp.eval ((kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n).guess st optV) =
      ProbComp.eval (kdfDDHProbEnvToPrvSimGuessPrep F H msgLen c (n, (st, optV)) >>= W) := by
  let V := optV.getD ⟨[], [], []⟩
  let x₁ := BitString.ofList (c n).evaluatorLen st.evaluatorInput
  have hexp := eval_expandSimSteps_kdfDDHProb_singleton F H c Sm S₂ n st.desc 1
    (fun j => Fin.cases (motive := fun i => Input (c n) i) (fun _ => false) (fun _ => x₁) j.val)
    (singletonView (viewOfPrvView (c n) x₁ V)) (fun t => evaluatorTransferWords F H msgLen n st.desc
      (x₁ t, (BitString.listRows (Gs.inLen (c n).fn)
        (V.input.length / Gs.inLen (c n).fn) V.input).getD ((c n).garblerLen + t) []))
    (fun _ => eval_transferWords_maskedOT_evaluator F H msgLen n st.desc (Sm n st.desc)
      (S₂ n st.desc) (hSm n st.desc) (hS₂ n st.desc)
      ((subCoalition_refl _).trans (subCoalition_refl {1})) _ _)
  rw [mapM_finRange_evaluatorTransferItems (c n) x₁ V
    (evaluatorTransferWords F H msgLen n st.desc)] at hexp
  have hbind := congrArg (PMF.bind · fun vw => ProbComp.eval (W (n, st.desc, st.envState, vw,
    encPi encBits fun _ : Fin 2 => st.output))) hexp.symm
  rw [show (inputEncoding Gs).rep n (c n) 1 (Fin.cases (motive := fun i => Input (c n) i)
    (fun _ => false) (fun _ => x₁) 1) = List.ofFn x₁ from rfl] at hbind
  simp only [kdfDDHProbEnvToPrvSim, kdfDDHProbEnvToPrvSimGuessPrep, composeDistinguisher, pmf_norm,
    show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true, List.singleton_append, List.append_nil,
    evaluatorPlainViewWords] at hbind ⊢
  refine (congrArg (PMF.bind _) (funext fun _ => congrArg ProbComp.eval ?_)).trans hbind.symm
  rw [hWeq ⟨n, st.desc, st.envState, _, fun _ => st.output⟩]
  rfl

end Simulators.Internal

end Cslib.Crypto.Protocols.MPC.Yao
