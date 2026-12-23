/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer.Bound
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Yao's protocol in the plain model: uniform strict-PPT certificates for KDF and DDH distinguishers

This module proves uniform strict-PPT certificates for the KDF and DDH distinguishers appearing in
`Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`
(`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/Bound.lean`):

* `Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
  `Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`: uniform strict-PPT certificates
  (`KDFDistinguisher.IsPPT`, `DDHDistinguisher.IsPPT`) for the key-derivation and DDH
  distinguishers built from `Yao.kdfDDHDrawnTransferEnv` via `F.padHidingEnv` and
  `F.padTransferEnv`, reusing `F.isPPT_padHidingEnv` and `F.isPPT_padTransferEnv`
  (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`) through the word-level step
  program `DrawnTransfer.Internal.drawnTransferStepRoundEnv`.

The `DrawnTransfer.Internal` declarations are shared with
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Factor.lean` for environment-independent
factorization of the KDF and DDH reductions.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

attribute [local fun_prop] Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime

/-! ### Word-level model of `kdfDDHDrawnTransferEnv` -/

/-- One ElGamal-like ciphertext pair `(F.encode d e, F.encode d c)` in a real DDH-OT run. -/
private def realTransferCiphertext (F : PrimeOrderGroupFamily) (d : F.Desc)
    (aBits rBits sBits padBits : List Bool) (w : F.Carrier d) : List Bool × List Bool :=
  let q := F.order d
  let g := F.generator d
  let a : ZMod q := BitString.binaryValue aBits
  let r : ZMod q := BitString.binaryValue rBits
  let s : ZMod q := BitString.binaryValue sBits
  let pad := (BitString.binaryValue padBits : ZMod q) • g
  (F.encode d (r • g + s • (a • g)), F.encode d (r • w + s • (a • w) + pad))

/-- Deterministic word assembly for one real execution of `maskedOT` over `F.ddhOTProbProtocol`
from the sender's messages `(m₀, m₁)`, the receiver's choice bit `σ`, and eight raw exponent bit
strings: two pad exponents, five DDH sender bit strings, and one receiver bit string. Returns
`((coinsWord, recvWords), receiverOutput)`. -/
private def realTransferWordsDet (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (d : F.Desc) (m₀ m₁ : List Bool) (σ : Bool)
    (bs : List (List Bool)) : (List Bool × List (List Bool)) × List Bool :=
  let q := F.order d
  let g := F.generator d
  let pad₀ := (BitString.binaryValue (bs.getD 0 []) : ZMod q) • g
  let pad₁ := (BitString.binaryValue (bs.getD 1 []) : ZMod q) • g
  let u := (BitString.binaryValue (bs.getD 2 []) : ZMod q) • g
  let v := (BitString.binaryValue (bs.getD 7 []) : ZMod q) • g
  let ct₀ := if σ then
      realTransferCiphertext F d (bs.getD 2 []) (bs.getD 3 []) (bs.getD 4 []) (bs.getD 0 []) (u - v)
    else realTransferCiphertext F d (bs.getD 2 []) (bs.getD 3 []) (bs.getD 4 []) (bs.getD 0 []) v
  let ct₁ := if σ then
      realTransferCiphertext F d (bs.getD 2 []) (bs.getD 5 []) (bs.getD 6 []) (bs.getD 1 []) v
    else realTransferCiphertext F d (bs.getD 2 []) (bs.getD 5 []) (bs.getD 6 []) (bs.getD 1 [])
      (u - v)
  let ct := encProd (encProd encBits encBits) (encProd encBits encBits) (ct₀, ct₁)
  let mask₀ := F.kdfMask H d pad₀ m₀
  let mask₁ := F.kdfMask H d pad₁ m₁
  let out := if σ then F.kdfMask H d pad₁ mask₁ else F.kdfMask H d pad₀ mask₀
  ((encProd encBits (encList encBits) ([], [bs.getD 7 []]),
    [F.encode d u, ct, encProd encBits encBits (mask₀, mask₁)]), out)

/-- Single-transfer word sampler for a real execution of `maskedOT` over `F.ddhOTProbProtocol`. -/
private noncomputable def realTransferWords (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc) :
    (List Bool × List Bool) × Bool →
    ProbComp ((List Bool × List (List Bool)) × List Bool)
  | ((m₀, m₁), σ) =>
    realTransferWordsDet F H d m₀ m₁ σ <$>
      OracleComp.replicate 8 (F.sampleExpBits n d)

/-- `realTransferWords` is uniform strict PPT on `((1ⁿ, d), ((m₀, m₁), σ))`. -/
private theorem isPPTOn_realTransferWords (F : PrimeOrderGroupFamily)
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encProd (encProd encBits encBits) encBool))
      (encProd encTransferWords encBits)
      (fun ((n, d), item) => realTransferWords F H n d item) := by
  have := @PrimeOrderGroupFamily.isPPTOn_sampleExpBits
  have := @PrimeOrderGroupFamily.computableInPolyTime_encode_add
  have := @PrimeOrderGroupFamily.computableInPolyTime_encode_sub
  realize_ppt [realTransferWords, realTransferWordsDet, realTransferCiphertext,
    PrimeOrderGroupFamily.kdfMask]

/-- Evaluating `OracleComp.pi` on a two-party sampler whose second coordinate is pure. -/
private theorem eval_pi_two_pure_snd {α : Fin 2 → Type} {α₀ : Type}
    (f : (i : Fin 2) → ProbComp (α i)) (p : ProbComp α₀) (u : (i : Fin 1) → α i.succ)
    (hα : α 0 = α₀ := by rfl) (hf0 : hα ▸ f 0 = p := by rfl)
    (hf1 : f (0 : Fin 1).succ = pure (u 0) := by rfl) :
    ProbComp.eval (OracleComp.pi f) =
      (ProbComp.eval p).bind fun x => PMF.pure (Fin.cons (α := α) (hα.symm ▸ x) u) := by
  subst hα
  subst hf0
  rw [OracleComp.pi_succ, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun x => (ProbComp.eval_map _ _).trans ?_)
  have htail : (fun i : Fin 1 => f i.succ) = fun i => pure (u i) := funext fun i =>
    Fin.cases (motive := fun i : Fin 1 => f i.succ = pure (u i)) hf1 (fun j => j.elim0) i
  rw [htail, ProbComp.eval_pi_pure (α := fun i : Fin 1 => α i.succ) u, PMF.pure_map]

/-- Mapping one real execution of `F.kdfMaskedOTProb` over `F.ddhOTProbProtocol` for the receiver
(`{1}`) to its view words and receiver output equals `realTransferWords`. -/
private theorem eval_transferWords_real_maskedOT_evaluator (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    {J : Finset (Fin 2)} (hJ : J = {1}) (q : (s : Fin 2) → OTIn (List Bool) s) :
    ProbComp.eval ((fun r => (transferWords (otMsgEnc F d) (otCoinsEnc F d) 1
          (r.1 ⟨1, hJ ▸ Finset.mem_singleton_self 1⟩), (r.2 1 : List Bool))) <$>
        ((F.kdfMaskedOTProb H n d).compose fun _ =>
          F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q) =
      ProbComp.eval (realTransferWords F H n d (q 0, q 1)) := by
  subst hJ
  obtain ⟨⟨m₀, m₁⟩, σ, rfl⟩ : ∃ m σ, q = Fin.cases (motive := OTIn (List Bool)) m (fun _ => σ) :=
    ⟨q 0, q 1, funext fun i => by fin_cases i <;> rfl⟩
  change _ = ProbComp.eval (realTransferWords F H n d ((m₀, m₁), σ))
  rw [ProbComp.eval_map, Protocol.eval_realJointProg, Protocol.realJoint_compose_eq_kernelRun]
  simp only [Protocol.realJoint]
  rw [eval_pi_two_pure_snd _ (F.kdfPadBitsProb n d) (fun _ => ())]
  simp only [PrimeOrderGroupFamily.kdfMaskedOTProb, maskedOTWith, kernelRun,
    PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith,
    PrimeOrderGroupFamily.kdfPadBitsProb, PrimeOrderGroupFamily.kdfPadsOfBits,
    PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins, realTransferWords, realTransferWordsDet,
    realTransferCiphertext, OracleComp.replicate_succ, OracleComp.replicate_zero, pmf_norm,
    Prod.map, id]
  iterate 8 refine congrArg _ (funext fun _ => ?_)
  cases σ <;> exact congrArg PMF.pure (Prod.ext (Prod.ext (congrArg
    (fun l => encProd encBits (encList encBits) ([], l))
    ((List.append_nil _).trans (finRange_two_filterMap_eq 1 _))) rfl) rfl)

/-! ### Word-level evaluation of `seqOTSteps` and evaluated challenges -/

/-- Convert a list of receiver OT outputs into the indexed `Fin k → OTOut (List Bool) s` family. -/
private def otAnsOfList (k : ℕ) (ys : List (List Bool)) (s : Fin 2) (t : Fin k) :
    OTOut (List Bool) s :=
  Fin.cases (motive := fun s => OTOut (List Bool) s) () (fun _ => ys.getD t.val []) s

private theorem otAnsOfList_cons_deliver (k : ℕ)
    (ans : (s : Fin 2) → (otSpec (List Bool)).Answer () s)
    (ys : List (List Bool)) (s : Fin 2) (hs : (Function.Embedding.refl (Fin 2)) s = s) :
    Fin.cons (α := fun _ => (otSpec (List Bool)).Answer () s)
      (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) ans s s hs)
      (otAnsOfList k ys s) = otAnsOfList (k + 1) (List.cons (α := List Bool) (ans 1) ys) s := by
  funext t
  refine Fin.cases ?_ (fun _ => ?_) t <;> fin_cases s <;> rfl

private theorem otAnsOfList_cons_deliver_map_succ (k : ℕ)
    (ans : (s : Fin 2) → (otSpec (List Bool)).Answer () s)
    (wrap : List (List Bool) → List (List Bool)) (f : Fin (k + 1) → List Bool) (ts : List (Fin k))
    (s : Fin 2) :
    Fin.cons (α := fun _ => (otSpec (List Bool)).Answer () s)
      (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) ans s s rfl)
      (otAnsOfList k (wrap (ts.map fun t => f t.succ)) s) =
      otAnsOfList (k + 1) (ans 1 :: wrap ((ts.map Fin.succ).map f)) s := by
  rw [List.map_map]
  exact otAnsOfList_cons_deliver k ans _ s rfl

private theorem eval_W_otAnsOfList_cons {Out : Fin 2 → Type} {k : ℕ}
    {W : List (List Bool) × List (List Bool) × ((s : Fin 2) → Out s) → ProbComp Bool}
    {cs rs : List (List Bool)}
    {output : (s : Fin 2) → (Fin (k + 1) → OTOut (List Bool) s) → Out s}
    (ans : (s : Fin 2) → (otSpec (List Bool)).Answer () s)
    (wrap : List (List Bool) → List (List Bool)) (f : Fin (k + 1) → List Bool)
    (ts : List (Fin k)) :
    ProbComp.eval (W (cs, rs, fun s => output s
      (Fin.cons (α := fun _ => (otSpec (List Bool)).Answer () s)
        (Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
          (Function.Embedding.refl (Fin 2)) ans s s rfl)
        (otAnsOfList k (wrap (ts.map fun t => f t.succ)) s)))) =
      ProbComp.eval (W (cs, rs, fun s => output s
        (otAnsOfList (k + 1) (ans 1 :: wrap ((ts.map Fin.succ).map f)) s))) :=
  congrArg (fun out => ProbComp.eval (W (cs, rs, out))) (funext fun s =>
    congrArg (output s) (otAnsOfList_cons_deliver_map_succ k ans wrap f ts s))

/-- State after delivering one `otSpec` oracle answer along `seqOTSteps`. -/
private abbrev SeqOTTailState (State : Fin 2 → Type) (s : Fin 2) : Type :=
  State s ×
    (Round.oracle (spec := otSpec (List Bool)) () (Function.Embedding.refl (Fin 2))).Received s

private theorem list_ofFn_otAnsOfList {k : ℕ} {ys : List (List Bool)} (hy : ys.length = k) :
    List.ofFn (batchOTAnswerOfRounds 1 (otAnsOfList k ys 1)) = ys := by
  change List.ofFn (fun t : Fin k => ys.getD t.val []) = ys
  exact List.ext_getElem (List.length_ofFn.trans hy.symm) fun t _ h₂ => by
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂,
      Option.getD_some]

/-- Prepending one transfer's coins and received messages to a `seqBatchOTSchedule` tail conses
the transfer's coin word and prepends its received words at party `i`. -/
private theorem subCoins_receivedWords_cons {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂}
    {Coins₂ : Fin 2 → Type} (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) (k : ℕ)
    (v : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
      PartyView (OTIn (List Bool)) Coins₂ sc₂ s.val)
    (tailCoins : Schedule.SubCoins (fun _ => Coins₂) (seqBatchOTSchedule k (List Bool)) i.val)
    (tailRecv : Schedule.Received
      (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k (List Bool))) i.val) :
    Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule (k + 1) (List Bool))
        (pushTupleRestrict (Function.Embedding.refl (Fin 2)) I (fun s => (v s).coins) i,
          tailCoins) =
      ec i.val (v ⟨i.val, mem_subCoalition.2 i.property⟩).coins ::
        Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) tailCoins ∧
    Schedule.receivedWords _ (seqBatchOTMessageEncodings e (k + 1))
        (Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I sc₂
            (fun s => (v s).received) i)
          tailRecv) =
      Schedule.receivedWords sc₂ e (v ⟨i.val, mem_subCoalition.2 i.property⟩).received ++
        Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) tailRecv :=
  ⟨by
     change _ ++ _ = _
     rw [finRange_two_filterMap_eq i.val]
     rfl,
   (Schedule.receivedWords_append _ _ _ _ _).trans
     (congrArg (· ++ _) (Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
       I i i.val rfl sc₂ e (fun s => (v s).received)))⟩

/-- Running `kernelProg (otWorld (List Bool)) (fun _ => S₂)` on `seqOTSteps k` and extracting party
`i`'s coin and received words plus all outputs equals mapping a per-transfer word sampler `simStep`
over `List.finRange k` with the ideal OT answers. -/
private theorem eval_words_kernelProg_seqOTSteps {Out : Fin 2 → Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ (OTIn (List Bool)) Coins₂ (OTOut (List Bool)) J)
    (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) :
    (k : ℕ) → {State : Fin 2 → Type} →
    (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s) →
    (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s) →
    (st : (s : Fin 2) → State s) →
    (simStep : Fin k → ProbComp (List Bool × List (List Bool))) →
    (∀ t, ProbComp.eval ((fun v => transferWords e ec i.val
          (v ⟨i.val, mem_subCoalition.2 i.property⟩)) <$>
        S₂ (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s.val (st s.val))
          (fun s => otOutputs (fun r => query t r (st r)) s.val)) =
      ProbComp.eval (simStep t)) →
    ProbComp.eval ((fun res =>
          ((Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) (res.1 i).1,
            Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) (res.1 i).2),
           res.2)) <$>
        kernelProg (fun op J q => idealJoint (otWorld (List Bool) op) J (S₂ J) q) I
          (seqOTSteps k query output) st) =
      ProbComp.eval ((fun ws =>
          ((ws.map Prod.fst, (ws.map Prod.snd).flatten),
           fun s => output s (st s) (otAnsOfList k
             ((List.finRange k).map fun t => (otOutputs (fun r => query t r (st r)) 1 : List Bool))
             s))) <$>
        (List.finRange k).mapM simStep)
  | 0, _, _, output, st, _, _ => by
    simp only [seqOTSteps, kernelProg, List.finRange_zero, List.mapM_nil, pmf_norm]
    exact congrArg PMF.pure (Prod.ext rfl (funext fun s => congrArg (output s (st s))
      (funext fun t => t.elim0)))
  | k + 1, State, query, output, st, simStep, hsim => by
    have ih := eval_words_kernelProg_seqOTSteps S₂ e ec I i k (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1)
      (fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) (otOutputs fun r => query 0 r (st r)) s))
      (fun t => simStep t.succ) (fun t => hsim t.succ)
    simp only [seqOTSteps, kernelProg, eval_idealJoint, otWorld, otFunctionality,
      Functionality.ofDeterministic, List.finRange_succ, List.mapM_cons, List.mapM_map, pmf_norm]
    rw [← (ProbComp.eval_map ..).symm.trans (hsim 0), PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    have h := congrArg (PMF.map fun p : (List (List Bool) × List (List Bool)) ×
        ((s : Fin 2) → Out s) =>
      ((ec i.val (v ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: p.1.1,
        Schedule.receivedWords sc₂ e (v ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ p.1.2),
       p.2)) ih
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] at h ⊢
    refine (congrArg (PMF.map · _) (funext fun rest => ?_)).trans
      (h.trans (congrArg (PMF.map · _) (funext fun _ =>
        Prod.ext rfl (funext fun s => congrArg (output s (st s)) ?_))))
    · have ⟨hc, hr⟩ := subCoins_receivedWords_cons e ec I i k v (rest.1 i).1 (rest.1 i).2
      exact Prod.ext (Prod.ext hc hr) rfl
    · let f : Fin (k + 1) → List Bool := fun t => otOutputs (fun r => query t r (st r)) 1
      exact (otAnsOfList_cons_deliver_map_succ k _ id f (List.finRange k) s).trans
        (congrArg (fun l => otAnsOfList (k + 1) l s) (List.map_cons (f := f) ..).symm)

/-- Evaluated payload type of a `Composition.RoundChallenge`. -/
private abbrev EvalRoundChallenge {spec₁ spec₂ : MultiOracleSpec}
    (sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂)
    (Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type) : Type :=
  Σ op : spec₁.Op, Σ J : Finset (Fin (spec₁.arity op)),
    ((s : Fin (spec₁.arity op)) → spec₁.Query op s) ×
    (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
      ((s : Fin (spec₁.arity op)) → spec₁.Answer op s) → Game)

/-- Semantic projection of a `Composition.RoundChallenge`: retains its operation, corrupted
coalition, and query tuple, and evaluates its guessing program to a distribution (`Game`). -/
private noncomputable def RoundChallenge.eval {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (c : RoundChallenge sc₂ Coins₂) : EvalRoundChallenge sc₂ Coins₂ :=
  ⟨c.op, c.coalition, c.query, fun r => ProbComp.eval (c.guess r)⟩

/-- Extensionality for evaluated `otSpec (List Bool)` `RoundChallenge` payloads across equal
coalitions and queries. -/
private theorem roundChallenge_eval_eq {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂}
    {Coins₂ : Fin 2 → Type} {J₁ J₂ : Finset (Fin 2)}
    {q₁ q₂ : (s : Fin 2) → OTIn (List Bool) s}
    {g₁ : ((s : J₁) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → Game}
    {g₂ : ((s : J₂) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
      ((s : Fin 2) → OTOut (List Bool) s) → Game}
    (hJ : J₁ = J₂) (hq : q₁ = q₂)
    (hg : ∀ r, g₁ (fun s => r.1 ⟨s.val, hJ ▸ s.property⟩, r.2) = g₂ r) :
    (⟨(), J₁, q₁, g₁⟩ : EvalRoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => sc₂) (fun _ => Coins₂)) =
      ⟨(), J₂, q₂, g₂⟩ := by
  subst hJ
  subst hq
  exact congrArg (fun g => (⟨(), J₁, q₁, g⟩ : EvalRoundChallenge (spec₁ := otSpec (List Bool))
    (fun _ => sc₂) (fun _ => Coins₂))) (funext hg)

/-- Word-level evaluation of `roundEnvProg` over `seqOTSteps k` at cutoff `j`: runs `realStep` on
the first `min j k` transfers, then pauses at transfer `j` (with guessing stage running `simStep`
on the remaining transfers) when `j < k`, or runs `W` directly when `j ≥ k`. -/
private theorem eval_words_roundEnvProg_seqOTSteps {Out : Fin 2 → Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ (OTIn (List Bool)) Coins₂ (OTOut (List Bool)) J)
    (ν : (op : (otSpec (List Bool)).Op) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → OTIn (List Bool) s) →
      ProbComp (((s : J) → PartyView (OTIn (List Bool)) Coins₂ sc₂ s) ×
        ((s : Fin 2) → OTOut (List Bool) s)))
    (e : sc₂.MessageEncodings) (ec : (s : Fin 2) → Coins₂ s ↪ List Bool)
    (I : Finset (Fin 2)) (i : I) :
    (k : ℕ) → (j : ℕ) → {State : Fin 2 → Type} →
    (query : Fin k → (s : Fin 2) → State s → OTIn (List Bool) s) →
    (output : (s : Fin 2) → State s → (Fin k → OTOut (List Bool) s) → Out s) →
    (st : (s : Fin 2) → State s) →
    (D : ((r : I) → Schedule.SubCoins (fun _ => Coins₂) (seqBatchOTSchedule k (List Bool)) r.val ×
        Schedule.Received (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k (List Bool)))
          r.val) × ((s : Fin 2) → Out s) → ProbComp Bool) →
    (W : List (List Bool) × List (List Bool) × ((s : Fin 2) → Out s) → ProbComp Bool) →
    (∀ res, ProbComp.eval (D res) = ProbComp.eval (W
      (Schedule.subCoinsWords (fun _ => ec) (seqBatchOTSchedule k (List Bool)) (res.1 i).1,
        Schedule.receivedWords _ (seqBatchOTMessageEncodings e k) (res.1 i).2, res.2))) →
    (realStep : Fin k → ProbComp ((List Bool × List (List Bool)) × List Bool)) →
    (∀ t, ProbComp.eval ((fun r => (transferWords e ec i.val
          (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩), (r.2 1 : List Bool))) <$>
        ν () (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s (st s))) =
      ProbComp.eval (realStep t)) →
    (simStep : Fin k → ProbComp (List Bool × List (List Bool))) →
    (∀ t, ProbComp.eval ((fun v => transferWords e ec i.val
          (v ⟨i.val, mem_subCoalition.2 i.property⟩)) <$>
        S₂ (subCoalition (Function.Embedding.refl (Fin 2)) I)
          (fun s => query t s.val (st s.val))
          (fun s => otOutputs (fun r => query t r (st r)) s.val)) =
      ProbComp.eval (simStep t)) →
    (ProbComp.eval (roundEnvProg (otWorld (List Bool)) (fun _ => S₂) ν I
        (seqOTSteps k query output) j st D)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (((List.finRange k).take j).mapM realStep)).bind fun pref =>
        if h : j < k then
          PMF.pure (Sum.inr ⟨(), subCoalition (Function.Embedding.refl (Fin 2)) I,
            fun s => query ⟨j, h⟩ s (st s), fun r =>
              ProbComp.eval (do
                let suff ← ((List.finRange k).drop (j + 1)).mapM simStep
                let wj := transferWords e ec i.val (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩)
                let ws := pref.map Prod.fst ++ wj :: suff
                let r1 : List Bool := r.2 1
                let tailYs : List (List Bool) :=
                  ((List.finRange k).drop (j + 1)).map fun t =>
                    otOutputs (fun s => query t s (st s)) 1
                let ys : List (List Bool) := pref.map Prod.snd ++ r1 :: tailYs
                W (ws.map Prod.fst, (ws.map Prod.snd).flatten,
                  fun s => output s (st s) (otAnsOfList k ys s)))⟩)
        else
          (ProbComp.eval (W ((pref.map Prod.fst).map Prod.fst,
            ((pref.map Prod.fst).map Prod.snd).flatten,
            fun s => output s (st s) (otAnsOfList k (pref.map Prod.snd) s)))).map Sum.inl
  | 0, _, _, _, output, st, D, W, hW, _, _, _, _ => by
    simp only [seqOTSteps, roundEnvProg, List.finRange_zero, List.take_nil, List.mapM_nil,
      Nat.not_lt_zero, ↓reduceDIte, pmf_norm, hW]
    congr 3
    exact Prod.ext rfl (Prod.ext rfl (funext fun s => congrArg _ (funext fun t => t.elim0)))
  | k + 1, 0, State, query, output, st, D, W, hW, _, _, simStep, hsim => by
    simp only [seqOTSteps, roundEnvProg, List.take_zero, List.mapM_nil, Nat.zero_lt_succ,
      ↓reduceDIte, List.finRange_succ, List.drop_succ_cons, List.drop_zero, List.mapM_map,
      List.map_nil, List.nil_append, Function.comp_def, pmf_norm, RoundChallenge.eval, Sum.map_inr]
    refine congrArg PMF.pure (congrArg Sum.inr (roundChallenge_eval_eq rfl rfl fun r => ?_))
    have hk := eval_words_kernelProg_seqOTSteps S₂ e ec I i k (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1) (fun s st a => output s st.1 (Fin.cons (st.2 s rfl) a))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) r.2 s)) (fun t => simStep t.succ) (fun t => hsim t.succ)
    have hbind := congrArg (PMF.bind · fun p => ProbComp.eval (W
      (ec i.val (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: p.1.1,
        Schedule.receivedWords sc₂ e (r.1 ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ p.1.2,
        p.2))) hk
    simp only [roundDistinguisher, List.map_cons, List.flatten_cons, transferWords,
      Function.comp_def, pmf_norm, hW] at hbind ⊢
    refine (congrArg (PMF.bind _) (funext fun res => ?_)).trans
      (hbind.trans (congrArg (PMF.bind _) (funext fun _ =>
        eval_W_otAnsOfList_cons (output := fun s => output s (st s)) r.2 id
          (fun t => otOutputs (fun r => query t r (st r)) 1) (List.finRange k))))
    have ⟨hc, hr⟩ := subCoins_receivedWords_cons e ec I i k r.1 (res.1 i).1 (res.1 i).2
    rw [hc, hr]
  | k + 1, j + 1, State, query, output, st, D, W, hW, realStep, hreal, simStep, hsim => by
    simp only [seqOTSteps, roundEnvProg, List.finRange_succ, List.take_succ_cons, ← List.map_take,
      List.mapM_cons, List.mapM_map, Function.comp_def, pmf_norm]
    rw [← (ProbComp.eval_map ..).symm.trans (hreal 0), PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r0 => ?_)
    refine (eval_words_roundEnvProg_seqOTSteps S₂ ν e ec I i k j (State := SeqOTTailState State)
      (fun t s st => query t.succ s st.1) (fun s st a => output s st.1 (Fin.cons (st.2 s rfl) a))
      (fun s => (st s, Round.deliverOracle (spec := otSpec (List Bool)) (op := ())
        (Function.Embedding.refl (Fin 2)) r0.2 s)) _
      (fun (cs, rs, out) => W (ec i.val (r0.1 ⟨i.val, mem_subCoalition.2 i.property⟩).coins :: cs,
        Schedule.receivedWords sc₂ e (r0.1 ⟨i.val, mem_subCoalition.2 i.property⟩).received ++ rs,
        out))
      (fun res => (hW _).trans (by
        have ⟨hc, hr⟩ := subCoins_receivedWords_cons e ec I i k r0.1 (res.1 i).1 (res.1 i).2
        rw [hc, hr]))
      (fun t => realStep t.succ) (fun t => hreal t.succ)
      (fun t => simStep t.succ) (fun t => hsim t.succ)).trans
      (congrArg (PMF.bind _) (funext fun pref => ?_))
    by_cases hlt : j < k
    · simp only [hlt, Nat.succ_lt_succ_iff, ↓reduceDIte, List.drop_succ_cons, ← List.map_drop,
        List.mapM_map, List.map_cons, List.cons_append, List.flatten_cons, Function.comp_def,
        transferWords, ProbComp.eval_bind]
      exact congrArg PMF.pure (congrArg Sum.inr (roundChallenge_eval_eq rfl rfl fun r =>
        congrArg (PMF.bind _) (funext fun _ =>
          eval_W_otAnsOfList_cons (output := fun s => output s (st s)) r0.2
            (fun l => pref.map Prod.snd ++ List.cons (α := List Bool) (r.2 1) l)
            (fun t => otOutputs (fun s => query t s (st s)) 1) ((List.finRange k).drop (j + 1)))))
    · simp only [hlt, Nat.succ_lt_succ_iff, ↓reduceDIte, List.map_cons, List.flatten_cons,
        transferWords]
      exact congrArg (PMF.map Sum.inl)
        (eval_W_otAnsOfList_cons (output := fun s => output s (st s)) r0.2
          (fun _ => pref.map Prod.snd) (fun _ => []) [])

/-! ### Paused transfer state and word-level step program -/

/-- Saved state between the choosing and guessing stages of `drawnTransferStepRoundEnv`. -/
private structure KDFDDHTransferState where
  envState : List Bool
  evaluatorInput : List Bool
  msgFn : List Bool
  msgLabels : List (List Bool)
  msgDecInfo : List Bool
  earlierCoins : List (List Bool)
  earlierReceived : List (List Bool)
  earlierOutputs : List (List Bool)
  laterItems : List (Bool × List Bool)

private dec_structure encKDFDDHTransferState kdfDDHTransferStateDecoder :
    KDFDDHTransferState where
  envState : Decoder.bits,
  evaluatorInput : Decoder.bits,
  msgFn : Decoder.bits,
  msgLabels : (Decoder.list Decoder.bits),
  msgDecInfo : Decoder.bits,
  earlierCoins : (Decoder.list Decoder.bits),
  earlierReceived : (Decoder.list Decoder.bits),
  earlierOutputs : (Decoder.list Decoder.bits),
  laterItems : (Decoder.list (Decoder.pair Decoder.bool Decoder.bits))

/-- Format a corrupted receiver's `MaskedOTDDHProbReceiverViewWords` into `(coinsWord, recvWords)`
matching `transferWords (otMsgEnc F d) (otCoinsEnc F d) 1`. -/
private noncomputable def drawnChallengeTransferWords (w : MaskedOTDDHProbReceiverViewWords) :
    List Bool × List (List Bool) :=
  (encProd encBits (encList encBits) ([], [w.padView.coinBits]),
    [w.padView.firstMessage,
      encProd (encProd encBits encBits) (encProd encBits encBits)
        ((w.padView.ephemeral₀, w.padView.body₀), (w.padView.ephemeral₁, w.padView.body₁)),
      encProd encBits encBits (w.masked₀, w.masked₁)])

private theorem drawnChallengeTransferWords_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (v : PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) 1) :
    drawnChallengeTransferWords (F.maskedOTDDHProbReceiverViewWords encBits d v) =
      transferWords (otMsgEnc F d) (otCoinsEnc F d) 1
        (maskedOTComposedReceiverViewCast (C₂ := List Bool × List Bool) v) := by
  refine Prod.ext ?_ rfl
  change _ = encProd encBits (encList encBits) ([], _ ++ [])
  rw [finRange_two_filterMap_eq 1]
  rfl

/-- Assemble the 5-tuple input to the factored `Z.guess` program `W` from the evaluator's message,
transfer coin/received words, and decoded output word. -/
private noncomputable def drawnPlainGuessInput (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (envState x₁ msgFn : List Bool) (msgLabels : List (List Bool)) (msgDecInfo : List Bool)
    (coinsWords recvWords : List (List Bool)) (out : List Bool) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  (n, d, envState,
    encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
      encPlainViewWords ⟨x₁,
        encProd encBits (encList encBits)
          ([], [encProd encBits (encList encBits) ([], coinsWords)]),
        encMessage ⟨msgFn, msgLabels, msgDecInfo⟩ :: recvWords⟩,
    encPi encBits fun _ : Fin 2 => out)

@[local fun_prop]
private theorem drawnPlainGuessInput_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {F : PrimeOrderGroupFamily}
    {n : γ → ℕ} {d : γ → F.Desc} {envState x₁ msgFn : γ → List Bool}
    {msgLabels : γ → List (List Bool)} {msgDecInfo : γ → List Bool}
    {coinsWords recvWords : γ → List (List Bool)} {out : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (henv : ComputableInPolyTime envState enc encBits)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) (hfn : ComputableInPolyTime msgFn enc encBits)
    (hlabels : ComputableInPolyTime msgLabels enc (encList encBits))
    (hdec : ComputableInPolyTime msgDecInfo enc encBits)
    (hcoins : ComputableInPolyTime coinsWords enc (encList encBits))
    (hrecv : ComputableInPolyTime recvWords enc (encList encBits))
    (hout : ComputableInPolyTime out enc encBits) :
    ComputableInPolyTime (fun a => drawnPlainGuessInput F (n a) (d a) (envState a) (x₁ a) (msgFn a)
      (msgLabels a) (msgDecInfo a) (coinsWords a) (recvWords a) (out a))
      enc (encGuessInputFields F.ddhOTEncoding) := by
  have := @encMessage_mk_polyTime
  have := @encPlainViewWords_mk_polyTime
  have _ : ComputableInPolyTime (fun a => encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
      encPlainViewWords ⟨x₁ a,
        encProd encBits (encList encBits)
          ([], [encProd encBits (encList encBits) ([], coinsWords a)]),
        encMessage ⟨msgFn a, msgLabels a, msgDecInfo a⟩ :: recvWords a⟩) enc encBits :=
    (ComputableInPolyTime.pi fun _ => by realize_ppt).encoding_comp
  have _ : ComputableInPolyTime (fun a => encPi encBits fun _ : Fin 2 => out a) enc encBits :=
    (ComputableInPolyTime.pi fun _ : Fin 2 => hout).encoding_comp
  realize_ppt [drawnPlainGuessInput]

/-- Garbler labels and per-transfer offer pairs built from `g` and both parties' input bits. -/
private def drawnTransferOffers (g : Scheme.Garbled) (N glen k : ℕ) (x₀ x₁ : List Bool) :
    List (List Bool) × List ((List Bool × List Bool) × Bool) :=
  ((List.range glen).map fun i => projectiveToken g.encInfo N i (x₀.getD i false),
   (List.range k).map fun t =>
     ((projectiveToken g.encInfo N (glen + t) false,
       projectiveToken g.encInfo N (glen + t) true), x₁.getD t false))

/-- `drawnTransferOffers` on `List.ofFn` inputs yields `(garblerMessage ...).labels` and the
indexed `garblerOffer` pairs. -/
private theorem drawnTransferOffers_ofFn (n : ℕ) (c : Params Gs) (x₀ : BitString c.garblerLen)
    (x₁ : BitString c.evaluatorLen) (gCoins : List Bool) :
    drawnTransferOffers (Gs.gb n c.fn gCoins) (Gs.inLen c.fn) c.garblerLen c.evaluatorLen
      (List.ofFn x₀) (List.ofFn x₁) =
      ((garblerMessage Gs n c x₀ gCoins).labels,
        (List.finRange c.evaluatorLen).map fun t =>
          ((garblerOffer Gs n c gCoins t false, garblerOffer Gs n c gCoins t true), x₁ t)) := by
  refine Prod.ext (List.ext_getElem (by simp [drawnTransferOffers, garblerMessage]) fun i h₁ _ => by
      have hi : i < c.garblerLen := by simpa [drawnTransferOffers] using h₁
      simp [drawnTransferOffers, garblerMessage, List.getD_eq_getElem?_getD, hi])
    (List.ext_getElem (by simp [drawnTransferOffers]) fun t h₁ _ => by
      have ht : t < c.evaluatorLen := by simpa [drawnTransferOffers] using h₁
      simp [drawnTransferOffers, garblerOffer, List.getD_eq_getElem?_getD, ht])

/-- Assemble the paused `MaskedOTChallengeChoice` at index `idx` from earlier transfer results. -/
private noncomputable def drawnTransferPause (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (offers : List ((List Bool × List Bool) × Bool))
    (pref : List ((List Bool × List (List Bool)) × List Bool)) (idx : ℕ) :
    MaskedOTChallengeChoice :=
  let ((m₀, m₁), σ) := offers.getD idx (([], []), false)
  let laterItems := (offers.drop (idx + 1)).map fun ((a₀, a₁), b) =>
    (b, if b then a₁ else a₀)
  let st : KDFDDHTransferState :=
    ⟨envState, x₁, g.fn, msgLabels, g.decInfo, (pref.map Prod.fst).map Prod.fst,
      ((pref.map Prod.fst).map Prod.snd).flatten, pref.map Prod.snd, laterItems⟩
  ⟨false, true, m₀, m₁, σ, encKDFDDHTransferState st⟩

/-- Assemble the final `W` input when `idx ≥ (c n).evaluatorLen` (no challenged transfer). -/
private noncomputable def drawnTransferFinish (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (pref : List ((List Bool × List (List Bool)) × List Bool)) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  let y := (Gs.decode g.decInfo (Gs.evalGarbled g.fn
    (msgLabels ++ pref.map Prod.snd).flatten)).getD []
  drawnPlainGuessInput F n d envState x₁ g.fn msgLabels g.decInfo
    ((pref.map Prod.fst).map Prod.fst) (((pref.map Prod.fst).map Prod.snd).flatten) y

private theorem drawnTransferPause_coalition (envState x₁ : List Bool) (g : Scheme.Garbled)
    (msgLabels : List (List Bool)) (offers : List ((List Bool × List Bool) × Bool))
    (pref : List ((List Bool × List (List Bool)) × List Bool)) (idx : ℕ) :
    (drawnTransferPause envState x₁ g msgLabels offers pref idx).coalition = {1} :=
  (MaskedOTChallengeChoice.coalition_eq_receiver_iff _).mpr ⟨rfl, rfl⟩

/-- `drawnTransferPause` queries the `idx`-th `(offer, choiceBit)` entry of `offers`. -/
private theorem drawnTransferPause_query {envState x₁ : List Bool} {g : Scheme.Garbled}
    {msgLabels : List (List Bool)} {k : ℕ} {f : Fin k → (List Bool × List Bool) × Bool}
    {pref : List ((List Bool × List (List Bool)) × List Bool)} {idx : ℕ} (hidx : idx < k) :
    (drawnTransferPause envState x₁ g msgLabels ((List.finRange k).map f) pref idx).query =
      Fin.cases (motive := fun s => OTIn (List Bool) s) (f ⟨idx, hidx⟩).1
        (fun _ => (f ⟨idx, hidx⟩).2) := by
  have hlen : idx < ((List.finRange k).map f).length := by simpa using hidx
  funext s
  fin_cases s <;>
    simp only [drawnTransferPause, MaskedOTChallengeChoice.query, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, List.getElem_finRange] <;>
    rfl

/-- Draw a fair `width`-bit index and cap it at `k` so the result is polynomial-time in unary. -/
private noncomputable def sampleCappedIndex (k width : ℕ) : ProbComp ℕ :=
  min k <$> ProbComp.sampleBinaryNat width

private theorem isPPTOn_sampleCappedIndex :
    IsPPTOn (encProd encUnary encUnary) encUnary (fun p : ℕ × ℕ => sampleCappedIndex p.1 p.2) :=
  (isPPTOn_sampleBinaryNat.preprocess (by polytime)).map_with (by polytime)

namespace DrawnTransfer.Internal

/-- Environment-independent choosing-stage prefix for `kdfDDHDrawnTransferEnv`: returns
`.inl fin` when `idx ≥ (c n).evaluatorLen` and `.inr ch` when a transfer round is paused. -/
noncomputable def drawnTransferChallengeStep (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (L : ℕ → ℕ) (n : ℕ) (d : F.Desc) (inp : Fin 2 → List Bool) (envState : List Bool) :
    ProbComp ((ℕ × F.Desc × List Bool × List Bool × List Bool) ⊕ MaskedOTChallengeChoice) := do
  let idx ← sampleCappedIndex (c n).evaluatorLen (L n)
  let gCoins ← BitString.sampleList (Gs.coins n (c n).fn)
  let g := Gs.gb n (c n).fn gCoins
  let (msgLabels, offers) :=
    drawnTransferOffers g (Gs.inLen (c n).fn) (c n).garblerLen (c n).evaluatorLen (inp 0) (inp 1)
  let pref ← (offers.take idx).mapM (realTransferWords F H n d)
  if idx < (c n).evaluatorLen then
    return Sum.inr (drawnTransferPause envState (inp 1) g msgLabels offers pref idx)
  else
    return Sum.inl (drawnTransferFinish Gs F n d envState (inp 1) g msgLabels pref)

/-- Any paused challenge produced by `drawnTransferChallengeStep` corrupts only `{1}`. -/
theorem mem_support_drawnTransferChallengeStep_inr {Gs : Scheme Fn} {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs} {L : ℕ → ℕ} {n : ℕ} {d : F.Desc}
    {inp : Fin 2 → List Bool} {envState : List Bool} {ch : MaskedOTChallengeChoice}
    (hmem : Sum.inr ch ∈
      (ProbComp.eval (drawnTransferChallengeStep Gs F H c L n d inp envState)).support) :
    ch.corruptSender = false ∧ ch.corruptReceiver = true := by
  simp only [drawnTransferChallengeStep, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨idx, _, gCoins, _, pref, _, hres⟩
  by_cases hlt : idx < (c n).evaluatorLen
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    obtain rfl := Sum.inr.inj hres.symm
    exact ⟨rfl, rfl⟩
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hres

/-- Uniform strict-PPT certificate for `drawnTransferChallengeStep`. -/
theorem isPPTOn_drawnTransferChallengeStep {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {L : ℕ → ℕ} (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPTOn
      (encProd (encProd encUnary F.encDesc) (encProd (encPi (Index := Fin 2) encBits) encBits))
      (encSum (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encMaskedOTChallengeChoice)
      (fun p => drawnTransferChallengeStep Gs F H c L p.1.1 p.1.2 p.2.1 p.2.2) := by
  change IsPPTOn _ (encSum (encGuessInputFields F.ddhOTEncoding) encMaskedOTChallengeChoice) _
  have _ := isPPTOn_sampleCappedIndex
  have _ : IsPPTOn
      (encProd
        (encProd (encProd (encProd (encProd (encProd encUnary F.encDesc)
          (encProd (encPi (Index := Fin 2) encBits) encBits)) encUnary) encBits) Scheme.encGarbled)
        (encProd (encProd encBits encBits) encBool))
      (encProd encTransferWords encBits)
      (fun p => realTransferWords F H p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.2) :=
    (isPPTOn_realTransferWords F hH).preprocess
      ((((((ComputableInPolyTime.fst _ _).comp (.fst _ _)).comp (.fst _ _)).comp (.fst _ _)).comp
        (.fst _ _)).prod (.snd _ _))
  have _ := encParams_evaluatorLen_polyTime hc hinLen
  have _ : ComputableInPolyTime
      (fun p : (Scheme.Garbled × ℕ × ℕ × ℕ) × List Bool × List Bool =>
        drawnTransferOffers p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd (encProd Scheme.encGarbled (encProd encUnary (encProd encUnary encUnary)))
        (encProd encBits encBits))
      (encProd (encList encBits) (encList (encProd (encProd encBits encBits) encBool))) := by
    have _ : ComputableInPolyTime (fun ((encInfo, N), i, b) => projectiveToken encInfo N i b)
        (encProd (encProd encBits encUnary) (encProd encUnary encBool)) encBits := by
      polytime [projectiveToken]
    realize_ppt [drawnTransferOffers]
  have := @encParams_fn_polyTime
  have := @encParams_garblerLen_polyTime
  have := @encKDFDDHTransferState_mk_polyTime
  have := @encMaskedOTChallengeChoice_mk_polyTime
  realize_ppt [drawnTransferChallengeStep, drawnTransferPause, drawnTransferFinish]

/-- Post-challenge suffix simulator finishing a paused `drawnTransferChallengeStep` into `W`'s
5-tuple input. -/
noncomputable def finishPausedDrawnTransfer (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (stWord : List Bool) (rvw : MaskedOTDDHProbReceiverViewWords) (midOut : List Bool) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) := do
  let st := kdfDDHTransferStateDecoder.decode stWord
  let suff ← st.laterItems.mapM (evaluatorTransferWords F H msgLen n d)
  let w := drawnChallengeTransferWords rvw
  let allCoins := st.earlierCoins ++ w.1 :: suff.map Prod.fst
  let allReceived := st.earlierReceived ++ w.2 ++ (suff.map Prod.snd).flatten
  let allOutputs := st.earlierOutputs ++ midOut :: st.laterItems.map Prod.snd
  let out := (Gs.decode st.msgDecInfo (Gs.evalGarbled st.msgFn
    (st.msgLabels ++ allOutputs).flatten)).getD []
  return drawnPlainGuessInput F n d st.envState st.evaluatorInput st.msgFn st.msgLabels
    st.msgDecInfo allCoins allReceived out

/-- Uniform strict-PPT certificate for `finishPausedDrawnTransfer`. -/
theorem isPPTOn_finishPausedDrawnTransfer {γ : Type} {enc : γ ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {n : γ → ℕ} {d : γ → F.Desc} {stWord : γ → List Bool}
    {rvw : γ → MaskedOTDDHProbReceiverViewWords} {midOut : γ → List Bool}
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hst : ComputableInPolyTime stWord enc encBits)
    (hrvw : ComputableInPolyTime rvw enc encMaskedOTDDHProbReceiverViewWords)
    (hmid : ComputableInPolyTime midOut enc encBits) : IsPPTOn enc
      (encGuessInputFields F.ddhOTEncoding)
      (fun a => finishPausedDrawnTransfer Gs F H msgLen (n a) (d a) (stWord a) (rvw a)
        (midOut a)) := by
  have _ : ComputableInPolyTime drawnChallengeTransferWords encMaskedOTDDHProbReceiverViewWords
      encTransferWords := by
    realize_ppt [drawnChallengeTransferWords]
  have _ : IsPPTOn (encProd (encProd enc encKDFDDHTransferState) (encProd encBool encBits))
      encTransferWords (fun p => evaluatorTransferWords F H msgLen (n p.1.1) (d p.1.1) p.2) :=
    (isPPTOn_evaluatorTransferWords F hH hmsgLen).preprocess
      ((((hn.comp (.fst _ _)).prod (hd.comp (.fst _ _))).comp (.fst _ _)).prod (.snd _ _))
  realize_ppt [finishPausedDrawnTransfer]

/-- Factored `F.MaskedOTDDHProbRoundEnv` over `drawnTransferChallengeStep` and
`finishPausedDrawnTransfer`. -/
@[expose] noncomputable def drawnTransferStepRoundEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool)) (L : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) :
    F.MaskedOTDDHProbRoundEnv where
  choose n d := do
    let c₁ ← C (n, d)
    let step ← drawnTransferChallengeStep Gs F H c L n d c₁.1 c₁.2
    match step with
    | .inl fin => Sum.inl <$> W fin
    | .inr ch => return Sum.inr ch
  guess n d stWord r :=
    finishPausedDrawnTransfer Gs F H msgLen n d stWord
      (F.maskedOTDDHProbReceiverViewWords encBits d (r.1 ⟨1, Finset.mem_singleton_self 1⟩))
      (r.2 1) >>= W

end DrawnTransfer.Internal

/-! ### Semantic equivalence and KDF/DDH distinguisher PPT certificates -/

open scoped Cslib.Crypto.PrimeOrderGroupFamily in
/-- `drawnTransferStepRoundEnv` is uniform strict PPT (`MaskedOTDDHProbRoundEnv.IsPPT`). -/
private theorem isPPT_drawnTransferStepRoundEnv {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs} {C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool)}
    {L : ℕ → ℕ} {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hC : IsPPTOn (encProd encUnary F.encDesc) (encProd (encPi encBits) encBits) C)
    (hW : IsPPTOn (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) encBool W) :
    (DrawnTransfer.Internal.drawnTransferStepRoundEnv F H msgLen c C L W).IsPPT where
  choose := by
    have _ := DrawnTransfer.Internal.isPPTOn_drawnTransferChallengeStep hc hinLen hcoins hgb
      hevalGarbled hdecode hH hL
    realize_ppt [DrawnTransfer.Internal.drawnTransferStepRoundEnv]
  guess := by
    have hrvw : ComputableInPolyTime
        (fun y : F.MaskedOTDDHProbGuessInput (List Bool) =>
          F.maskedOTDDHProbReceiverViewWords encBits y.desc y.view)
        (F.encMaskedOTDDHProbGuessInput encBits) encMaskedOTDDHProbReceiverViewWords :=
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_view_polyTime F encBits .id').of_enc_eq
        fun _ => rfl
    have hfin := DrawnTransfer.Internal.isPPTOn_finishPausedDrawnTransfer (Gs := Gs)
      hevalGarbled hdecode hH hmsgLen
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_secParam_polyTime F encBits .id')
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_desc_polyTime F encBits .id')
      (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_state_polyTime F encBits .id')
      hrvw (PrimeOrderGroupFamily.encMaskedOTDDHProbGuessInput_output_polyTime F encBits .id')
    exact (hfin.bind_pair (hW.preprocess (.snd _ _))).congr fun y => by
      simp only [DrawnTransfer.Internal.drawnTransferStepRoundEnv, pmf_norm]
      rfl

/-- Evaluated-challenge action of `PrimeOrderGroupFamily.castMaskedOTDDHProbRoundEnv`. -/
private noncomputable def evalCastChallenge (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Bool ⊕ EvalRoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool))) →
    Bool ⊕ EvalRoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
  | .inl b => .inl b
  | .inr ⟨op, J, q, g⟩ =>
    if h : J = {1} then
      .inr ⟨op, {1}, q, fun p => g (fun s =>
        have hs : s.val = 1 := Finset.mem_singleton.mp (h ▸ s.property)
        hs.symm ▸ maskedOTComposedReceiverViewCast (hs ▸ p.1 ⟨s.val, h ▸ s.property⟩), p.2)⟩
    else .inl false

private theorem evalCastChallenge_inr_of_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    {op : (otSpec (List Bool)).Op} {J : Finset (Fin 2)} (h : J = {1}) (q g) :
    evalCastChallenge F d (.inr ⟨op, J, q, g⟩) =
      .inr ⟨op, {1}, q, fun p => g (fun s =>
        have hs : s.val = 1 := Finset.mem_singleton.mp (h ▸ s.property)
        hs.symm ▸ maskedOTComposedReceiverViewCast (hs ▸ p.1 ⟨s.val, h ▸ s.property⟩), p.2)⟩ :=
  dite_eq_left h

private theorem eval_castMaskedOTDDHProbRoundEnv_eq_map (F : PrimeOrderGroupFamily)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge
      (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) (d : F.Desc) :
    (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv E n d)).map
        (Sum.map id RoundChallenge.eval) =
      ((ProbComp.eval (E n d)).map (Sum.map id RoundChallenge.eval)).map
        (evalCastChallenge F d) := by
  rw [PrimeOrderGroupFamily.castMaskedOTDDHProbRoundEnv, ProbComp.eval_map, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun z => ?_)
  rcases z with b | c'
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr, Sum.map_inr, RoundChallenge.eval,
      evalCastChallenge]
    split_ifs <;> rfl

open DrawnTransfer.Internal in
/-- Semantic equivalence of `F.castMaskedOTDDHProbRoundEnv (Yao.kdfDDHDrawnTransferEnv ...)` and
`(drawnTransferStepRoundEnv ...).toRoundEnv` under `Sum.map id RoundChallenge.eval` at `(n, d)`
whenever `C (n, d)` matches the encoded law of `kdfDDHChooseTotal`. -/
private theorem eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    {setup : ℕ → PMF F.Desc}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}) (L : ℕ → ℕ)
    (C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool))
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) =
        W (x.secParam, x.desc, x.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) (n : ℕ) (d : F.Desc)
    (hCeq : ProbComp.eval (C (n, d)) =
      ProbComp.eval ((fun ch => ((fun i : Fin 2 =>
        (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
        ch.state)) <$> kdfDDHChooseTotal F H c Z n d)) :
    (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv
        (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) n d)).map
        (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval ((drawnTransferStepRoundEnv F H msgLen c C L W).toRoundEnv n d)).map
        (Sum.map id RoundChallenge.eval) := by
  rw [eval_castMaskedOTDDHProbRoundEnv_eq_map]
  simp only [kdfDDHDrawnTransferEnv,
    composeSeqBatchOTRoundEnvProg, composeRoundEnvProg, drawnTransferStepRoundEnv,
    drawnTransferChallengeStep, finishPausedDrawnTransfer, sampleCappedIndex, drawnTransferFinish,
    PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.toRoundEnv, pmf_norm]
  let repIn (ch : InputChoice (kdfDDHProbFamily Gs F H c) n d) : Fin 2 → List Bool :=
    Fin.cases (motive := fun _ => List Bool)
      (List.ofFn (ch.inputs 0)) (fun _ => List.ofFn (ch.inputs 1))
  have hC' : ProbComp.eval (C (n, d)) = (ProbComp.eval (kdfDDHChooseTotal F H c Z n d)).map
      (fun ch => (repIn ch, ch.state)) := by
    rw [hCeq, ProbComp.eval_map]
    exact congrArg (PMF.map · _) (funext fun ch =>
      Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl)
  rw [hC', PMF.bind_map]
  simp only [Function.comp_def]
  rw [eval_pi_two_pure_snd _ (BitString.sampleList (Gs.coins n (c n).fn)) (fun _ => ())]
  simp only [protocol, seqBatchOT, roundEnvProg, Sum.elim_inr, ProbComp.eval_pi_pure, pmf_norm]
  pmf_swap with ch j gCoins
  let msg := garblerMessage Gs n (c n) (ch.inputs 0) gCoins
  let o := garblerOffer Gs n (c n) gCoins
  let st := fun s => transferQuery Gs n (c n) s
    ((ch.inputs s, Fin.cons (α := Coins) gCoins (fun _ => ()) s), Round.deliverMessage msg s)
  have hsub := (subCoalition_refl _).trans (subCoalition_refl ({1} : Finset (Fin 2)))
  have hbit t : (if ch.inputs 1 t then garblerOffer Gs n (c n) gCoins t true else
    garblerOffer Gs n (c n) gCoins t false) = o t (ch.inputs 1 t) := by cases ch.inputs 1 t <;> rfl
  have hq t : otOutputs (fun s => batchOTQueryAt t s (st s)) 1 = o t (ch.inputs 1 t) := hbit t
  rw [show repIn ch 0 = List.ofFn _ from rfl, show repIn ch 1 = List.ofFn _ from rfl,
    drawnTransferOffers_ofFn n (c n) (ch.inputs 0) (ch.inputs 1) gCoins]
  refine (PMF.map_comp (Sum.map id RoundChallenge.eval) _ (evalCastChallenge F d)).symm.trans
    ((congrArg (PMF.map (evalCastChallenge F d))
      (eval_words_roundEnvProg_seqOTSteps _ _ (otMsgEnc F d) (otCoinsEnc F d) _
        ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ (c n).evaluatorLen j _ _ (st ·, ()) _
        (fun (cs, rs, out) => W (drawnPlainGuessInput F n d ch.state (List.ofFn (ch.inputs 1))
          msg.fn msg.labels msg.decInfo cs rs (evaluatorOutput Gs msg (out 1))))
        (fun res => by
          simp only [roundDistinguisher, kernelProg, drawnPlainGuessInput, pmf_norm,
            hWeq ⟨n, d, ch.state, _, _⟩, PartyEncoding.encCoalition_singleton,
            PartyEncoding.encAll, encDPi_apply]
          refine congrArg (fun p => ProbComp.eval (W (n, d, ch.state, p))) (Prod.ext
            (congrArg (encPi encBits) (funext fun _ => by
              rw [encView_kdfDDHProbEncoding_singleton]
              simp only [show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true,
                List.singleton_append, List.append_nil, Round.deliverMessage_apply]
              rfl)) (congrArg (encPi encBits) (funext fun i => by fin_cases i <;> rfl))))
        _ (fun _ => eval_transferWords_real_maskedOT_evaluator F H n d hsub _)
        (fun t => evaluatorTransferWords F H msgLen n d (ch.inputs 1 t, o t (ch.inputs 1 t)))
        (fun t => (eval_transferWords_maskedOT_evaluator F H msgLen n d (Sm n d) (S₂ n d) (hSm n d)
          (hS₂ n d) hsub _ _).trans (hq t ▸ rfl)))).trans ?_)
  rw [PMF.map_bind]
  rw [← List.map_take, Nat.min_comm, ← List.take_take,
    List.take_of_length_le List.length_finRange.le, List.mapM_map]
  refine PMF.bind_congr_on_support _ _ _ fun pref hpref => ?_
  have hprefLen := ((ProbComp.mem_support_mapM_iff ..).mp hpref).length_eq.symm
  by_cases hlt : j < (c n).evaluatorLen
  · simp only [hlt, Nat.min_eq_left hlt.le, ↓reduceDIte, ↓reduceIte, pmf_norm,
      RoundChallenge.eval, Sum.map_inr]
    rw [evalCastChallenge_inr_of_eq F d hsub]
    refine congrArg (fun x => PMF.pure (Sum.inr x)) (roundChallenge_eval_eq
      (drawnTransferPause_coalition ..).symm ((drawnTransferPause_query hlt).trans
      (funext fun s => by fin_cases s <;> rfl)).symm fun r => ?_)
    rw [dite_eq_left (drawnTransferPause_coalition ..)]
    simp only [drawnTransferPause, kdfDDHTransferStateDecoder.decode_enc, ← List.map_drop,
      List.map_map, List.mapM_map, Function.comp_def, hbit, hq, drawnChallengeTransferWords_eq,
      evaluatorOutput, pmf_norm, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, List.append_assoc, msg, garblerMessage]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [list_ofFn_otAnsOfList, List.flatten_append]
    refine ((List.length_append ..).trans (congrArg₂ (· + ·) ((List.length_map ..).trans hprefLen)
      ((List.length_cons ..).trans (congrArg (· + 1) (List.length_map ..))))).trans ?_
    simpa [hlt.le, Nat.add_assoc, Nat.add_comm 1] using Nat.add_sub_of_le hlt
  · simp only [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt), lt_irrefl, ↓reduceDIte, ↓reduceIte,
      pmf_norm, Sum.map_inl, id_eq, evalCastChallenge, evaluatorOutput, msg, garblerMessage]
    rw [list_ofFn_otAnsOfList (by simp [hprefLen, Nat.le_of_not_lt hlt])]

/-- A mixture over `Bool ⊕ RoundChallenge sc₂ Coins₂` depends on its source only through
`Sum.map id RoundChallenge.eval` whenever its continuation depends on a challenge's `guess` stage
only through `ProbComp.eval ∘ guess`. -/
private theorem bind_evalChallenge_congr {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {e₁ e₂ : ProbComp (Bool ⊕ RoundChallenge sc₂ Coins₂)}
    {Φ : Bool ⊕ RoundChallenge sc₂ Coins₂ → Game}
    (he : (ProbComp.eval e₁).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval e₂).map (Sum.map id RoundChallenge.eval))
    (hΦ : ∀ (op : spec₁.Op) (J : Finset (Fin (spec₁.arity op)))
      (q : (s : Fin (spec₁.arity op)) → spec₁.Query op s)
      (g₁ g₂ : ((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s) → ProbComp Bool),
      (∀ r, ProbComp.eval (g₁ r) = ProbComp.eval (g₂ r)) →
      Φ (Sum.inr ⟨op, J, q, g₁⟩) = Φ (Sum.inr ⟨op, J, q, g₂⟩)) :
    (ProbComp.eval e₁).bind Φ = (ProbComp.eval e₂).bind Φ := by
  classical
  let f := Sum.map (id : Bool → Bool) (RoundChallenge.eval (sc₂ := sc₂) (Coins₂ := Coins₂))
  let Ψ : Bool ⊕ EvalRoundChallenge sc₂ Coins₂ → Game :=
    Function.extend f Φ (fun _ => PMF.pure false)
  have hΨ (x : Bool ⊕ RoundChallenge sc₂ Coins₂) : Ψ (f x) = Φ x := by
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    have hspec := Classical.choose_spec hx
    dsimp only [Ψ]
    rw [Function.extend_def, dite_eq_left hx]
    generalize Classical.choose hx = y at hspec ⊢
    rcases y with b₁ | ⟨op₁, J₁, q₁, g₁⟩ <;> rcases x with b₂ | ⟨op₂, J₂, q₂, g₂⟩ <;>
      simp only [f, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hspec
    · exact congrArg (Φ ∘ Sum.inl) hspec
    · obtain ⟨rfl, hspec⟩ := Sigma.mk.inj_iff.mp hspec
      obtain ⟨rfl, hspec⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hspec)
      obtain ⟨rfl, hg⟩ := Prod.mk.inj (eq_of_heq hspec)
      exact hΦ op₁ J₁ q₁ g₁ g₂ (congrFun hg)
  calc (ProbComp.eval e₁).bind Φ
      = ((ProbComp.eval e₁).map f).bind Ψ := by simp only [PMF.bind_map, Function.comp_def, hΨ]
    _ = ((ProbComp.eval e₂).map f).bind Ψ := congrArg (·.bind Ψ) he
    _ = (ProbComp.eval e₂).bind Φ := by simp only [PMF.bind_map, Function.comp_def, hΨ]

section DistinguisherCongr

variable (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
  (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
  (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
  {E₁ E₂ : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
    (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool)))
    (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))))}

/-- `roundEnvToKDFDistinguisher (padHidingEnv ... E)` depends on `E` only through
`(ProbComp.eval (E n d)).map (Sum.map id RoundChallenge.eval)`. -/
private theorem eval_roundEnvToKDFDistinguisher_padHidingEnv_congr (k : F.KDFInput)
    (hE : (ProbComp.eval (E₁ k.secParam k.groupParameters)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (E₂ k.secParam k.groupParameters)).map (Sum.map id RoundChallenge.eval)) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E₁)
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) =
      ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E₂)
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) := by
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
    PrimeOrderGroupFamily.padHidingEnv, pmf_norm]
  refine bind_evalChallenge_congr hE fun _ J q g₁ g₂ hg => ?_
  dsimp only [Function.comp_apply, Sum.map_inr]
  by_cases hJ : J = {1}
  · subst hJ
    simp only [↓reduceDIte, maskedOTPadTest, composeDistinguisher, pmf_norm, hg]
  · simp only [hJ, ↓reduceDIte]

/-- `roundEnvToDDHDistinguisher (padTransferEnv ... E)` depends on `E` only through
`(ProbComp.eval (E n d)).map (Sum.map id RoundChallenge.eval)`. -/
private theorem eval_roundEnvToDDHDistinguisher_padTransferEnv_congr (x : F.DDHInput)
    (hE : (ProbComp.eval (E₁ x.secParam x.groupParameters)).map (Sum.map id RoundChallenge.eval) =
      (ProbComp.eval (E₂ x.secParam x.groupParameters)).map (Sum.map id RoundChallenge.eval)) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E₁)
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E₂)
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher,
    PrimeOrderGroupFamily.padTransferEnv, pmf_norm]
  refine bind_evalChallenge_congr hE fun _ J q g₁ g₂ hg => ?_
  simp only [Sum.elim_inr, composeRoundEnvProg, maskedOT, maskedOTWith, roundEnvProg, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun rCoins => ?_)
  by_cases hJ : subCoalition (Function.Embedding.refl (Fin 2)) J = {1}
  · simp only [hJ, ↓reduceDIte, PrimeOrderGroupFamily.ddhOTProbReduction,
      ddhOTReductionWithCoinsOf, roundDistinguisher, kernelProg, pmf_norm, hg]
  · simp only [hJ, ↓reduceDIte]

end DistinguisherCongr

section DistinguisherPPT

variable {encFn : Fn ↪ List Bool}
  {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
  {c : ℕ → Params Gs}
  {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
    (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
    MaskedOTBitCoins (OTOut (List Bool)) J}
  {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
  {setup : ℕ → PMF F.Desc}
  {Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}} {L : ℕ → ℕ}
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
  (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
  (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
  (hL : ComputableInPolyTime L encUnary encUnary)
  (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
    (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
  (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
  (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c))

include hc hinLen hcoins hgb hevalGarbled hdecode hH hmsgLen hL hSm hS₂ hZ

private theorem exists_drawnTransferStepRoundEnv :
    ∃ (C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool))
      (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool),
      (DrawnTransfer.Internal.drawnTransferStepRoundEnv F H msgLen c C L W).IsPPT ∧
      ∀ n d,
        (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv
            (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) n d)).map
            (Sum.map id RoundChallenge.eval) =
          (ProbComp.eval
            ((DrawnTransfer.Internal.drawnTransferStepRoundEnv F H msgLen c C L W).toRoundEnv
              n d)).map (Sum.map id RoundChallenge.eval) := by
  let E := kdfDDHProbEncoding Gs F H c
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply E)
  obtain ⟨C₀, hC₀, hC₀eq⟩ := DrawnTransfer.Internal.exists_raw_factor_kdfDDHChooseTotal hZ
  let eIn := encProd (encProd encUnary F.encDesc) (encProd (encPi (Index := Fin 2) encBits) encBits)
  have hofFn {len : ((ℕ × F.Desc) × ((Fin 2 → List Bool) × List Bool)) → ℕ}
      {w : ((ℕ × F.Desc) × ((Fin 2 → List Bool) × List Bool)) → List Bool}
      (hlen : ComputableInPolyTime len eIn encUnary)
      (hw : ComputableInPolyTime w eIn encBits) :
      ComputableInPolyTime (fun q => List.ofFn (Cslib.BitString.ofList (len q) (w q)))
        eIn encBits :=
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw
      ((ComputableInPolyTime.bitsReplicate false).comp hlen)) hlen).of_enc_eq
      fun q => congrArg encBits (Cslib.BitString.ofFn_ofList_eq_take (len q) (w q))
  have hn : ComputableInPolyTime
      (fun q : (ℕ × F.Desc) × ((Fin 2 → List Bool) × List Bool) => q.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have htbl : ComputableInPolyTime
      (fun q : (ℕ × F.Desc) × ((Fin 2 → List Bool) × List Bool) => q.2.1)
      eIn (encPi (Index := Fin 2) encBits) :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hnorm : ComputableInPolyTime
      (fun q : (ℕ × F.Desc) × ((Fin 2 → List Bool) × List Bool) =>
        (Fin.cases (motive := fun _ => List Bool)
          (List.ofFn (Cslib.BitString.ofList (c q.1.1).garblerLen (q.2.1 0)))
          (fun _ => List.ofFn (Cslib.BitString.ofList (c q.1.1).evaluatorLen (q.2.1 1))),
         q.2.2))
      eIn (encProd (encPi (Index := Fin 2) encBits) encBits) := by
    refine (ComputableInPolyTime.pi fun i : Fin 2 => ?_).prod
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
    fin_cases i
    · exact hofFn (encParams_garblerLen_polyTime (hc.comp hn))
        ((ComputableInPolyTime.pi_apply encBits 0).comp htbl)
    · exact hofFn ((encParams_evaluatorLen_polyTime hc hinLen).comp hn)
        ((ComputableInPolyTime.pi_apply encBits 1).comp htbl)
  refine ⟨fun p => do
      let cw ← C₀ p
      pure (Fin.cases (motive := fun _ => List Bool)
        (List.ofFn (Cslib.BitString.ofList (c p.1).garblerLen (cw.1 0)))
        (fun _ => List.ofFn (Cslib.BitString.ofList (c p.1).evaluatorLen (cw.1 1))), cw.2),
    W, isPPT_drawnTransferStepRoundEnv hc hinLen hcoins hgb hevalGarbled hdecode hH hmsgLen hL
      (hC₀.map_pair hnorm) hW,
    fun n d => eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L _ W hWeq hSm hS₂
      n d ((congrArg ProbComp.eval (bind_pure_comp _ (C₀ (n, d)))).trans (hC₀eq n d).symm)⟩

/-- **Uniform strict-PPT certificate for the KDF distinguisher of `Yao.kdfDDHDrawnTransferEnv`:**
reuses `F.isPPT_padHidingEnv` (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`) via
`DrawnTransfer.Internal.drawnTransferStepRoundEnv`. -/
theorem isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv :
    (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))).IsPPT := by
  obtain ⟨C, W, hR, heq⟩ := exists_drawnTransferStepRoundEnv hc hinLen hcoins hgb hevalGarbled
    hdecode hH hmsgLen hL hSm hS₂ hZ
  have hS₂_ppt : SimulatorFamily.IsPPT (P := F.ddhOTProbFamily) F.ddhOTEncoding
      (fun n d => S₂ n d {1}) := by
    have hS : (fun n d => S₂ n d {1}) = F.ddhOTReceiverSimProb :=
      funext fun n => funext fun d => hS₂ n d
    rw [hS]
    exact F.isPPT_ddhOTReceiverSimProb
  refine (F.isPPT_padHidingEnv hH F.kdfPadsProb S₂ hS₂_ppt hR).congr fun k => ?_
  exact (eval_roundEnvToKDFDistinguisher_padHidingEnv_congr F H F.kdfPadsProb S₂ k
    (heq k.secParam k.groupParameters)).symm

/-- **Uniform strict-PPT certificate for the DDH distinguisher of `Yao.kdfDDHDrawnTransferEnv`:**
reuses `F.isPPT_padTransferEnv` (`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`) via
`DrawnTransfer.Internal.drawnTransferStepRoundEnv`. -/
theorem isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv :
    (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))).IsPPT := by
  obtain ⟨C, W, hR, heq⟩ := exists_drawnTransferStepRoundEnv hc hinLen hcoins hgb hevalGarbled
    hdecode hH hmsgLen hL hSm hS₂ hZ
  have hsamp := F.isPPTOn_kdfPadsProb (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  refine (F.isPPT_padTransferEnv hH hsamp S₂ hR).congr fun x => ?_
  exact (eval_roundEnvToDDHDistinguisher_padTransferEnv_congr F H F.kdfPadsProb S₂ x
    (heq x.secParam x.groupParameters)).symm

end DistinguisherPPT

namespace DrawnTransfer.Internal

section

variable {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
  {c : ℕ → Params Gs} {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
    (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
    MaskedOTBitCoins (OTOut (List Bool)) J}
  {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
  {setup : ℕ → PMF F.Desc}
  {Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}} {L : ℕ → ℕ}
  {C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool)}
  (hCeq : ∀ n d (hd : d ∈ (setup n).support), ProbComp.eval (C (n, d)) =
    ProbComp.eval ((fun ch => ((fun i : Fin 2 =>
      (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
      ch.state)) <$> Z.choose n d hd))
  {W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
  (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
    Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
      (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
      (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
  (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
    (F.kdfPadBitsProb n d) (BitString.sampleList (msgLen n)))
  (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)

include hCeq hWeq hSm hS₂

/-- Replace `F.castMaskedOTDDHProbRoundEnv (Yao.kdfDDHDrawnTransferEnv ...)` inside
`F.roundEnvToKDFDistinguisher (F.padHidingEnv ...)` with
`(drawnTransferStepRoundEnv ... C L W).toRoundEnv` on supported group descriptions. -/
theorem eval_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv_eq_step (k : F.KDFInput)
    (hk : k.groupParameters ∈ (setup k.secParam).support) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
      k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) =
      ProbComp.eval (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂
        ((drawnTransferStepRoundEnv F H msgLen c C L W).toRoundEnv))
        k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) :=
  eval_roundEnvToKDFDistinguisher_padHidingEnv_congr F H F.kdfPadsProb S₂ k
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L C W hWeq hSm hS₂
      k.secParam k.groupParameters (by
        rw [kdfDDHChooseTotal_of_mem F H c Z hk]
        exact hCeq k.secParam k.groupParameters hk))

/-- Replace `F.castMaskedOTDDHProbRoundEnv (Yao.kdfDDHDrawnTransferEnv ...)` inside
`F.roundEnvToDDHDistinguisher (F.padTransferEnv ...)` with
`(drawnTransferStepRoundEnv ... C L W).toRoundEnv` on supported group descriptions. -/
theorem eval_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv_eq_step (x : F.DDHInput)
    (hx : x.groupParameters ∈ (setup x.secParam).support) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂
        (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))
      x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) =
      ProbComp.eval (F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂
        ((drawnTransferStepRoundEnv F H msgLen c C L W).toRoundEnv))
        x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) :=
  eval_roundEnvToDDHDistinguisher_padTransferEnv_congr F H F.kdfPadsProb S₂ x
    (eval_kdfDDHDrawnTransferEnv_eq_toRoundEnv F H msgLen c Sm S₂ Z L C W hWeq hSm hS₂
      x.secParam x.groupParameters (by
        rw [kdfDDHChooseTotal_of_mem F H c Z hx]
        exact hCeq x.secParam x.groupParameters hx))

end

end DrawnTransfer.Internal

end Cslib.Crypto.Protocols.MPC.Yao
