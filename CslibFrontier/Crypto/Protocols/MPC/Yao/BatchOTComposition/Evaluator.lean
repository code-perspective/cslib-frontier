/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Modular hybrid-OT Yao composition steps for empty, evaluator, and full coalitions

Every security theorem in this module is a modular step towards Theorem 7 of [LindellPinkas2009]
(ePrint 2004/175, §4.2, p. 15) and Theorem 14 of [BellareHoangRogaway2012] (ePrint 2012/265, §7.1,
p. 35) for `composedOneSidedFamily G c msgLen OT` and `composedFamily G c msgLen OT` (#6045, #5293),
complementing `{0}` in `CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition`. Each theorem is
parameterized by a fixed-length batched-OT protocol family `OT` (adapted to Yao's `List Bool`
transfer round via `Yao.liftFixedLenBatchOT`) and its oracle world `W₂`, and assumes
`ProtocolFamily.SemiHonestSecure` of `batchOTFamily c msgLen OT` against the **fixed-length string
batched-OT functionality** `batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))`
matching `Scheme.HasTokenLength n (c n).fn (msgLen n)`.

**Scope and deviations from the cited theorems.**
* Fixed-length `BitString (msgLen n)` batched OT is satisfiable in `noOracleWorld` (the plain model)
  jointly at `{0}` and `{1}`; concrete plain-model DDH instantiation is proved separately in
  `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/`.
* Projective encoding uses the fixed-width word layout `G.encode = projectiveEncode` rather than
  arbitrary per-coordinate token widths, with token length `msgLen n` (`Scheme.HasTokenLength`).
* The evaluator's input bits are transferred via one batched `batchOTSpec` call rather than
  separate per-bit 1-out-of-2 OT calls.
* The circuit schedule `c : ℕ → Params G` and token length `msgLen : ℕ → ℕ` are deterministic and
  polynomial-time; the security notion is stand-alone static-coalition uniform strict-PPT
  `ProtocolFamily.SemiHonestSecure` (non-uniform adversaries and UC composition are out of scope).
* `∅` and `Finset.univ` theorems allow arbitrary `setup : ℕ → PMF Desc`, while `{1}` and
  all-coalition theorems require a uniform strict-PPT sampler `samp : ℕ → ProbComp Desc`.
* `Scheme.PrvSimSecureUniversal` (`∃ S ∀ B`) is novel to this library
  (`manual/programs-crypto-and-probability/assumptions.md`); the `Scheme.PrvSimSecure` (`∀ B ∃ S`)
  theorems yield a simulator depending on `Z`, still assuming `∃ S_OT ∀ Z`
  `ProtocolFamily.SemiHonestSecure` of `batchOTFamily c msgLen OT`.

The two-stage reductions share `Yao.ComposedReductionState` and `Yao.encComposedReductionState`
from `CslibFrontier.Crypto.Protocols.MPC.Yao.Security` (also used by `Yao.PlainDDHOT`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEvaluatorSim`: composed `{1}` simulators.
* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEvaluatorToPrvSim`: two-stage `prv.sim` reductions.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_univ`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_univ`:
  modular `∅` and `Finset.univ` composition steps over fixed-length `BitString (msgLen n)`
  batched OT.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedOneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedEvaluatorToPrvSim`: uniform strict-PPT certificates.
* `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_composedEvaluatorToPrvSim`: exact
  two-world (`b : Bool`) game equalities for `0 < n` under `Scheme.HasTokenLength`.
* `Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure`,
  `Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure`:
  modular all-coalition composition steps (in namespace `Cslib.Crypto.Garbling`) under
  `Scheme.PrvSimSecureUniversal`, `Scheme.HasTokenLength`, and fixed-length `BitString (msgLen n)`
  batched OT.
* `Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator`,
  `Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator`:
  modular `∀ Z ∃ S` evaluator composition steps (in namespace `Cslib.Crypto.Garbling`) under
  `Scheme.PrvSimSecure`, `Scheme.HasTokenLength`, and fixed-length `BitString (msgLen n)`
  batched OT.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
  (ePrint 2012/265, §7.1, p. 35).
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Garbling
  _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open ComputableInPolyTime (dpi)
open Finset (mem_singleton mem_singleton_self mem_univ)

variable {Fn Λ : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

attribute [local fun_prop] Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime encParams_fn_polyTime encParams_garblerLen_polyTime
  encPrvView_fn_polyTime encPrvView_input_polyTime encPrvView_decInfo_polyTime
  encBatchOTSenderView_coins_polyTime encBatchOTSenderView_received_polyTime
  encBatchOTReceiverView_coins_polyTime encBatchOTReceiverView_received_polyTime
  encComposedOneSidedGarblerView_mk_polyTime encComposedGarblerView_mk_polyTime
  encComposedEvaluatorView_mk_polyTime encQuery_mk_polyTime garblerMsgAndOffers_polyTime
  garblerMsgAndFixedOffers_polyTime
  encComposedReductionState_desc_polyTime encComposedReductionState_envState_polyTime
  encComposedReductionState_evaluatorInput_polyTime encComposedReductionState_output_polyTime
  encComposedReductionState_mk_polyTime

private abbrev BS (c : Params G) : MultiOracleSpec := batchOTSpec c.evaluatorLen (List Bool)
private abbrev BSF (c : Params G) (L : ℕ) : MultiOracleSpec :=
  batchOTSpec c.evaluatorLen (BitString L)
private abbrev BF (c : Params G) (L : ℕ) := batchOTFunctionality c.evaluatorLen (BitString L)
private abbrev BW (c : Params G) := batchOTWorld c.evaluatorLen (List Bool)
private abbrev BRecv (s : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)) :=
  PartyEncoding Desc 2 fun n d i => (s n d).Received i

private abbrev U2 := ↥(Finset.univ : Finset (Fin 2))
private abbrev S1 := ↥({1} : Finset (Fin 2))
private abbrev s1 : S1 := ⟨1, mem_singleton_self 1⟩
private abbrev u0 : U2 := ⟨0, mem_univ 0⟩
private abbrev u1 : U2 := ⟨1, mem_univ 1⟩
private abbrev m1 (s : S1) := (mem_singleton.mp s.property).symm
private abbrev refl2 : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
private abbrev subI {I : Finset (Fin 2)} (s : subCoalition refl2 I) : I :=
  ⟨s.val, mem_subCoalition.mp s.property⟩

private abbrev OTQ (c : Params G) (s : Fin 2) := (BS c).Query () s
private abbrev OTA (c : Params G) (s : Fin 2) := (BS c).Answer () s
private abbrev OTQF (c : Params G) (L : ℕ) (s : Fin 2) := (BSF c L).Query () s
private abbrev OTAF (c : Params G) (L : ℕ) (s : Fin 2) := (BSF c L).Answer () s
private abbrev MsgR (c : Params G) := Round.message (spec := BS c) (0 : Fin 2) (1 : Fin 2) Message
private abbrev OTR (c : Params G) := Round.oracle (spec := BS c) () refl2

private abbrev vTail (b : Bool) (c : Params G) : Schedule 2 (BS c) :=
  b.casesOn [] [Round.message 1 0 (List Bool)]

private abbrev vSc (b : Bool) (c : Params G) : Schedule 2 (BS c) := MsgR c :: OTR c :: vTail b c

private noncomputable abbrev vTailSteps (b : Bool) (c : Params G) :
    Steps (fun i => ((Input c i × Coins i) × (MsgR c).Received i) × (OTR c).Received i)
      (fun _ => List Bool) (vTail b c) :=
  b.casesOn (.done (oneSidedFinalOutput G c))
    (.message (fun (((_, msg), ot) : AfterTransfer c 1) => evaluatorOutput G (msg rfl) (ot 1 rfl))
      (.done (finalOutput G c)))

private noncomputable abbrev vProt (b : Bool) (n : ℕ) (c : Params G) :
    Protocol 2 (BS c) (vSc b c) (Input c) Coins (fun _ => List Bool) :=
  b.casesOn (oneSidedProtocol G n c) (protocol G n c)

private abbrev vOuts (b : Bool) (y : List Bool) : Fin 2 → List Bool :=
  b.casesOn (oneSidedOutputs y) fun _ => y

private abbrev vFunc (b : Bool) (c : Params G) :
    Functionality 2 (Input c) (fun _ => List Bool) :=
  b.casesOn (oneSidedFunctionality G c) (functionality G c)

private abbrev vGRep (b : Bool) : Type :=
  b.casesOn ComposedOneSidedGarblerView ComposedGarblerView

private abbrev vGEnc (b : Bool) : vGRep b ↪ List Bool :=
  b.casesOn encComposedOneSidedGarblerView encComposedGarblerView

private abbrev vVRep (b : Bool) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (vGRep b) (fun _ => ComposedEvaluatorView) i

section SubTypes

variable {sp : MultiOracleSpec}

private abbrev OTView (c : Params G) (L : ℕ) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type)
    (s : Fin 2) :=
  PartyView ((BSF c L).Query ()) C₂ sc s

private abbrev OTViewL (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type) (s : Fin 2) :=
  PartyView ((BS c).Query ()) C₂ sc s

private abbrev OTSim (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type) :=
  (_ : Unit) → (J : Finset (Fin 2)) →
    CoalitionSimulator sc ((BS c).Query ()) C₂ ((BS c).Answer ()) J

private abbrev CompView (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type)
    (sc₁ : Schedule 2 (BS c)) (I : Finset (Fin 2)) :=
  ((i : I) → PartyView (Input c) (Schedule.ComposedCoins (fun _ : Unit => C₂) Coins sc₁)
    (Schedule.compose (fun _ : Unit => sc) sc₁) i) × ((i : Fin 2) → List Bool)

private abbrev vTailCoins (b : Bool) (c : Params G) (C₂ : Fin 2 → Type) (i : Fin 2) :
    Schedule.SubCoins (fun _ : Unit => C₂) (vTail b c) i := b.casesOn () ()

private abbrev vTailRecv (b : Bool) (c : Params G) (sc : Schedule 2 sp) (i : Fin 2)
    (r : (vTail b c).Received i) :
    Schedule.Received (Schedule.compose (fun _ : Unit => sc) (vTail b c)) i :=
  Bool.casesOn (motive := fun b => (vTail b c).Received i →
      Schedule.Received (Schedule.compose (spec₁ := BS c) (fun _ => sc) (vTail b c)) i)
    b (fun x => x) (fun x => x) r

private noncomputable abbrev vDist (b : Bool) (n : ℕ) (c : Params G) {sc : Schedule 2 sp}
    {C₂ : Fin 2 → Type} (S₂ : OTSim c sc C₂) (I : Finset (Fin 2)) (x : (i : Fin 2) → Input c i)
    (r : (i : Fin 2) → Coins i) (D : CompView c sc C₂ (vSc b c) I → ProbComp Bool) :=
  b.casesOn (motive := fun b => (CompView c sc C₂ (vSc b c) I → ProbComp Bool) → _)
    (oneSidedTransferDistinguisher n c S₂ I x r) (transferDistinguisher n c S₂ I x r) D

private abbrev pushC {c : Params G} {L : ℕ} {sc : Schedule 2 sp} {C₂ : Fin 2 → Type}
    {I : Finset (Fin 2)} (otV : (s : I) → OTView c L sc C₂ s.val) (i : I) :=
  pushTupleRestrict refl2 I (fun s => (otV (subI s)).coins) i

private abbrev pushR {c : Params G} {L : ℕ} (sc : Schedule 2 sp) {C₂ : Fin 2 → Type}
    {I : Finset (Fin 2)} (otV : (s : I) → OTView c L sc C₂ s.val) (i : I) :=
  pushScheduleReceivedRestrict refl2 I sc (fun s => (otV (subI s)).received) i

private theorem kernelRun_vProt_bind (b : Bool) (n : ℕ) (c : Params G) {sc : Schedule 2 sp}
    {C₂ : Fin 2 → Type}
    (κ : Unit → (J : Finset (Fin 2)) → ((s : Fin 2) → OTQ c s) →
      PMF (((s : J) → OTViewL c sc C₂ s.val) × ((s : Fin 2) → OTA c s)))
    (S₂ : OTSim c sc C₂) (I : Finset (Fin 2)) {x r}
    (D : CompView c sc C₂ (vSc b c) I → ProbComp Bool) :
    (kernelRun κ I (vProt b n c).steps (fun i => (x i, r i))).bind (fun res =>
        (D (fun i : I => ⟨x i.val, (r i.val, (res.fst i).fst), (res.fst i).snd⟩, res.snd)).eval) =
      (κ () (subCoalition refl2 I) (transferQueries n c x r)).bind fun otRes =>
        (vDist b n c S₂ I x r D otRes).eval := by
  cases b
  · simp only [vProt, vDist, oneSidedProtocol, kernelRun, oneSidedTransferDistinguisher,
      roundDistinguisher, kernelProg, pure_bind, pmf_norm]
    rfl
  · simp only [vProt, vDist, protocol, kernelRun, transferDistinguisher, roundDistinguisher,
      kernelProg, pure_bind, pmf_norm]
    rfl

end SubTypes

private theorem fin2_univ_forall {P : U2 → Prop} (h0 : P u0) (h1 : P u1) (s : U2) : P s :=
  (Fin.forall_fin_two.mpr ⟨fun _ => h0, fun _ => h1⟩ : ∀ j h, P ⟨j, h⟩) s.val s.property

private theorem fin2_s1_forall {P : S1 → Prop} (h1 : P s1) (s : S1) : P s :=
  (Subtype.ext (mem_singleton.mp s.property) : s = s1) ▸ h1

private theorem simIn_pt {P : ProtocolFamily 2} (E : P.Encoding) {I : Finset (Fin 2)} (i : I) :
    ComputableInPolyTime (fun x : SimInput P I => E.input.rep x.secParam x.desc i (x.inputs i))
      (encSimInput E) (E.input.enc i) :=
  E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime (I := I) E .id') i

private theorem simOut_pt {P : ProtocolFamily 2} (E : P.Encoding) {I : Finset (Fin 2)} (i : I) :
    ComputableInPolyTime (fun x : SimInput P I => E.output.rep x.secParam x.desc i (x.outputs i))
      (encSimInput E) (E.output.enc i) :=
  E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime (I := I) E .id') i

private theorem dpi_univ_pt {γ : Type} {enc : γ ↪ List Bool} {R : Fin 2 → Type}
    {eR : (i : Fin 2) → R i ↪ List Bool} {w₀ : γ → R 0} {w₁ : γ → R 1}
    (h0 : ComputableInPolyTime w₀ enc (eR 0)) (h1 : ComputableInPolyTime w₁ enc (eR 1)) :
    ComputableInPolyTime (fun g (i : U2) => Fin.cases (motive := R) (w₀ g)
        (Fin.cases (motive := fun k => R k.succ) (w₁ g) fun k => k.elim0) i.val)
      enc (encDPi fun i : U2 => eR i.val) :=
  dpi (enc := fun i : U2 => eR i.val) (fin2_univ_forall h0 h1)

private theorem dpi_s1_pt {γ : Type} {enc : γ ↪ List Bool} {R : Fin 2 → Type}
    {eR : (i : Fin 2) → R i ↪ List Bool} {w : γ → R 1} (h : ComputableInPolyTime w enc (eR 1)) :
    ComputableInPolyTime (fun g (i : S1) => m1 i ▸ w g) enc (encDPi fun i : S1 => eR i.val) :=
  dpi (enc := fun i : S1 => eR i.val) (fin2_s1_forall h)

private theorem vFunc_eq (b : Bool) (c : Params G) :
    vFunc b c = Functionality.ofDeterministic fun z => vOuts b (G.ev c.fn (circuitInput z)) := by
  cases b <;> rfl

/-! ### Empty and full coalitions (`∅` and `Finset.univ`) -/

private noncomputable abbrev vFullSim (b : Bool) (n : ℕ) (c : Params G) :
    CoalitionSimulator (vSc b c) (Input c) Coins (fun _ => List Bool) Finset.univ :=
  b.casesOn (oneSidedFullSim G n c) (fullSim G n c)

private theorem idealJoint_vEmpty (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G)
    (S : CoalitionSimulator (vSc b c) (Input c) Coins (fun _ => List Bool) ∅)
    (x : (i : Fin 2) → Input c i) :
    (idealJoint (vFunc b c) ∅ S x).eval = (vProt b n c).realJoint (BW c) ∅ x := by
  cases b
  · exact idealJoint_oneSided_empty hproj hcorrect hn c S x
  · exact idealJoint_empty hproj hcorrect hn c S x

private theorem idealJoint_vFull (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G) (x : (i : Fin 2) → Input c i) :
    (idealJoint (vFunc b c) Finset.univ (vFullSim b n c) x).eval =
      (vProt b n c).realJoint (BW c) Finset.univ x := by
  cases b
  · exact idealJoint_oneSidedFullSim hproj hcorrect hn c x
  · exact idealJoint_fullSim hproj hcorrect hn c x

private def evalFixedOffers (g : Scheme.Garbled) (N glen k L : ℕ) (x₁ : List Bool) :
    List (List Bool) :=
  (List.range k).map fun j =>
    List.ofFn (BitString.ofList L (projectiveToken g.encInfo N (glen + j) (x₁.getD j false)))

private theorem evalFixedOffers_eq (n : ℕ) (c : Params G) (L : ℕ) (x₁ : BitString c.evaluatorLen)
    (gC : List Bool) :
    evalFixedOffers (G.gb n c.fn gC) (G.inLen c.fn) c.garblerLen c.evaluatorLen L (List.ofFn x₁) =
      List.ofFn fun j => List.ofFn (BitString.ofList L (garblerOffer G n c gC j (x₁ j))) :=
  List.ext_getElem (by simp [evalFixedOffers]) fun j h₁ _ => by
    have hj : j < c.evaluatorLen := by simpa [evalFixedOffers] using h₁
    simp [evalFixedOffers, garblerOffer, List.getD_eq_getElem?_getD, hj]

@[local fun_prop]
private theorem evalFixedOffers_pt {γ : Type} {enc : γ ↪ List Bool} {g : γ → Scheme.Garbled}
    {N glen k L : γ → ℕ} {x₁ : γ → List Bool} (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hx₁ : ComputableInPolyTime x₁ enc encBits) :
    ComputableInPolyTime (fun a => evalFixedOffers (g a) (N a) (glen a) (k a) (L a) (x₁ a)) enc
      (encList encBits) := by
  have hfix : ComputableInPolyTime
      (fun (L, w) => List.ofFn (BitString.ofList L w)) (encProd encUnary encBits) encBits := by
    simp_rw [← BitString.listRow_zero]
    realize_ppt
  realize_ppt [evalFixedOffers, projectiveToken]

private theorem partyEnc_univ_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {T : ℕ → Desc → Fin 2 → Type} (F : PartyEncoding Desc 2 T) (nOf : γ → ℕ) (dOf : γ → Desc)
    (v : (g : γ) → (i : U2) → T (nOf g) (dOf g) i.val) {w₀ : γ → F.Rep 0} {w₁ : γ → F.Rep 1}
    (h0 : ComputableInPolyTime w₀ enc (F.enc 0)) (h1 : ComputableInPolyTime w₁ enc (F.enc 1))
    (he0 : ∀ g, F.rep (nOf g) (dOf g) 0 (v g u0) = w₀ g)
    (he1 : ∀ g, F.rep (nOf g) (dOf g) 1 (v g u1) = w₁ g) :
    ComputableInPolyTime (fun g => F.encCoalition (nOf g) (dOf g) Finset.univ (v g)) enc encBits :=
  (dpi_univ_pt (eR := F.enc) h0 h1).encoding_comp.of_enc_eq fun g => by
    change encBits (encDPi (fun i : U2 => F.enc i.val)
      fun i => F.rep (nOf g) (dOf g) i.val (v g i)) = _
    exact congrArg (fun f => encBits (encDPi (fun i : U2 => F.enc i.val) f))
      (funext (fin2_univ_forall (he0 g) (he1 g)))

private noncomputable def fullOTIn {c : Params G} (L : ℕ) (gC : List Bool) (n : ℕ)
    (x₁ : BitString c.evaluatorLen) (j : U2) : OTQF c L j.val :=
  Fin.cases (motive := OTQF c L) (fun t b => BitString.ofList L (garblerOffer G n c gC t b))
    (fun _ => x₁) j.val

private noncomputable def fullOTOut {c : Params G} (L : ℕ) (gC : List Bool) (n : ℕ)
    (x₁ : BitString c.evaluatorLen) (j : U2) : OTAF c L j.val :=
  Fin.cases (motive := OTAF c L) ()
    (fun _ k => BitString.ofList L (garblerOffer G n c gC k (x₁ k))) j.val

private def vBuild0 (b : Bool) (x₀ gC y₀ : List Bool) (otS : BatchOTSenderView) : vGRep b :=
  b.casesOn ⟨x₀, gC, otS.coins, otS.received⟩ ⟨x₀, gC, otS.coins, otS.received, y₀⟩

private def fullOffers (c : ℕ → Params G) (msgLen : ℕ → ℕ) (n : ℕ) (x₀ gC : List Bool) :=
  (garblerMsgAndFixedOffers (G.gb n (c n).fn gC) (G.inLen (c n).fn) (c n).garblerLen
    (c n).evaluatorLen (msgLen n) x₀).snd

private def fullEvalOffers (c : ℕ → Params G) (msgLen : ℕ → ℕ) (n : ℕ) (x₁ gC : List Bool) :=
  evalFixedOffers (G.gb n (c n).fn gC) (G.inLen (c n).fn) (c n).garblerLen (c n).evaluatorLen
    (msgLen n) x₁

private def fullView1 (c : ℕ → Params G) (n : ℕ) (x₀ x₁ gC : List Bool)
    (otR : BatchOTReceiverView) : ComposedEvaluatorView :=
  let g := G.gb n (c n).fn gC
  ⟨x₁, g.fn, (garblerMsgAndOffers g (G.inLen (c n).fn) (c n).garblerLen (c n).evaluatorLen x₀).fst,
    g.decInfo, otR.coins, otR.received⟩

@[local fun_prop]
private theorem vBuild0_pt {γ : Type} {enc : γ ↪ List Bool} (b : Bool)
    {x₀ gC y₀ : γ → List Bool} {otS : γ → BatchOTSenderView}
    (hx₀ : ComputableInPolyTime x₀ enc encBits) (hgC : ComputableInPolyTime gC enc encBits)
    (hy₀ : ComputableInPolyTime y₀ enc encBits)
    (hotS : ComputableInPolyTime otS enc encBatchOTSenderView) :
    ComputableInPolyTime (fun a => vBuild0 b (x₀ a) (gC a) (y₀ a) (otS a)) enc (vGEnc b) := by
  cases b <;> polytime [vBuild0]

section SharedOT

variable {encFn : Fn ↪ List Bool} (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
  {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}

private noncomputable abbrev otRRep (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : BRecv sc₂)
    (n : ℕ) (d : Desc) (v : OTView (c n) (msgLen n) (sc₂ n d) (Coins₂ n d) 1) :
    BatchOTReceiverView :=
  ⟨List.ofFn v.input, coinsOT.enc 1 (coinsOT.rep n d 1 v.coins),
    recvOT.enc 1 (recvOT.rep n d 1 v.received)⟩

private noncomputable abbrev vFam (b : Bool)
    (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((BSF (c n) (msgLen n)).Query ()) (Coins₂ n d) ((BSF (c n) (msgLen n)).Answer ())) :
    ProtocolFamily 2 :=
  composedYaoFamily c msgLen OT fun n => vProt b n (c n)

private noncomputable abbrev vEnc (b : Bool) (encDesc : Desc ↪ List Bool)
    (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : BRecv sc₂) :
    (vFam c msgLen b OT).Encoding :=
  ⟨encDesc,
    ⟨(inputEncoding G).Rep, (inputEncoding G).enc, fun n _ => (inputEncoding G).rep n (c n)⟩,
    ⟨(outputEncoding G).Rep, (outputEncoding G).enc, fun n _ => (outputEncoding G).rep n (c n)⟩,
    ⟨vVRep b, fun i => Fin.cases (motive := fun i => vVRep b i ↪ List Bool) (vGEnc b)
        (fun _ => encComposedEvaluatorView) i,
      b.casesOn (motive := fun b => ∀ n d i, PartyView (Input (c n))
          (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (vSc b (c n)))
          (Schedule.compose (fun _ => sc₂ n d) (vSc b (c n))) i ↪ vVRep b i)
        (composedOneSidedEncoding G c msgLen (OT := OT) encDesc coinsOT recvOT).view.rep
        (composedEncoding G c msgLen (OT := OT) encDesc coinsOT recvOT).view.rep⟩⟩

private noncomputable abbrev vEnv (b : Bool) {setup : ℕ → PMF Desc} (I : Finset (Fin 2))
    (Z : Environment (vFam c msgLen b OT) setup I) :
    Environment (batchOTFamily c msgLen OT) setup I :=
  b.casesOn (motive := fun b =>
      Environment (vFam c msgLen b OT) setup I → Environment (batchOTFamily c msgLen OT) setup I)
    (oneSidedTransferEnv G c msgLen OT I) (transferEnv G c msgLen OT I) Z

private theorem vEnc_view1_push (b : Bool) (n : ℕ) (d : Desc) {I : Finset (Fin 2)}
    (hi : (1 : Fin 2) ∈ I) (x₁ : BitString (c n).evaluatorLen) (msg : Message)
    (otV : (s : I) → OTView (c n) (msgLen n) (sc₂ n d) (Coins₂ n d) s.val)
    (tc : Schedule.SubCoins (fun _ => Coins₂ n d) (vTail b (c n)) 1)
    (tr : Schedule.Received (Schedule.compose (fun _ => sc₂ n d) (vTail b (c n))) 1) :
    (vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT).view.rep n d 1
        ⟨x₁, ((), (pushC otV ⟨1, hi⟩, tc)),
          ((fun _ => msg), (pushR (sc₂ n d) otV ⟨1, hi⟩).append tr)⟩ =
      ⟨List.ofFn x₁, msg.fn, msg.labels, msg.decInfo,
        coinsOT.enc 1 (coinsOT.rep n d 1 (otV ⟨1, hi⟩).coins),
        recvOT.enc 1 (recvOT.rep n d 1 (otV ⟨1, hi⟩).received)⟩ := by
  have h1 := congrArg (fun r => recvOT.enc 1 (recvOT.rep n d 1 r))
    (pullScheduleReceived_pushScheduleReceivedRestrict refl2 I (sc₂ n d)
      (fun s => (otV (subI s)).received) (s := 1) hi)
  cases b
  · change composedOneSidedEvaluatorViewWords c coinsOT recvOT n d _ = _
    simp only [composedOneSidedEvaluatorViewWords, Schedule.Received.split_append]
    exact congrArg (ComposedEvaluatorView.mk _ _ _ _ _) h1
  · change composedEvaluatorViewWords c coinsOT recvOT n d _ = _
    simp only [composedEvaluatorViewWords, Schedule.Received.split_append]
    exact congrArg (ComposedEvaluatorView.mk _ _ _ _ _) h1

private theorem eval_batchOTGame_vEnv (b : Bool) (W₂ : WorldFamily (batchOTFamily c msgLen OT))
    (setup : ℕ → PMF Desc) (I : Finset (Fin 2))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) I)
    (Z : Environment (vFam c msgLen b OT) setup I) (n : ℕ) (real : Bool) :
    (if real then (batchOTFamily c msgLen OT).realGame W₂ setup I (vEnv c msgLen b I Z) n
      else (batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m)) setup I S_OT
        (vEnv c msgLen b I Z) n) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (Z.choose n d hd).eval.bind fun ch =>
            (ProbComp.eval (OracleComp.pi (vProt b n (c n)).sampleCoins)).bind fun r =>
              let q := fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
                (transferQueries n (c n) ch.inputs r i)
              (if real then (OT n d).realJoint (W₂ n d) (subCoalition refl2 I) q
                else (idealJoint (BF (c n) (msgLen n)) (subCoalition refl2 I)
                  ((subCoalition_refl I).symm ▸ S_OT n d) q).eval).bind fun otRes =>
                (vDist b n (c n) (liftOTSim c msgLen W₂ S_OT n d) I ch.inputs r
                  (Z.guess n d ch.state)
                  (liftOTOutcome (c n).evaluatorLen (msgLen n)
                    (transferQueries n (c n) ch.inputs r) otRes)).eval
        else PMF.pure false := by
  cases b
  · exact eval_batchOTGame_oneSidedTransferEnv c msgLen OT W₂ setup I S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n real
  · exact eval_batchOTGame_transferEnv c msgLen OT W₂ setup I S_OT
      (liftOTSim c msgLen W₂ S_OT) Z n real

private theorem eval_batchOTIdealGame_vEnv_s1 (b : Bool) (setup : ℕ → PMF Desc)
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1})
    (Z : Environment (vFam c msgLen b OT) setup {1}) (n : ℕ)
    (hlabel : G.HasTokenLength n (c n).fn (msgLen n)) :
    (batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m)) setup {1} S_OT
        (vEnv c msgLen b {1} Z) n =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (Z.choose n d hd).eval.bind fun ch =>
            (BitString.uniformList (G.coins n (c n).fn)).bind fun gCoins =>
              (S_OT n d (fun s => m1 s ▸ ch.inputs 1)
                  (fun s => m1 s ▸ fun j =>
                    BitString.ofList (msgLen n)
                      (garblerOffer G n (c n) gCoins j (ch.inputs 1 j)))).eval.bind
                fun otV =>
                (Z.guess n d ch.state
                  (fun i : S1 => m1 i ▸
                    ⟨ch.inputs 1, ((), (pushC otV s1, vTailCoins b (c n) (Coins₂ n d) 1)),
                      ((fun _ => garblerMessage G n (c n) (ch.inputs 0) gCoins),
                        (pushR (sc₂ n d) otV s1).append (b.casesOn (motive := fun b =>
                          Schedule.Received
                            (Schedule.compose (fun _ : Unit => sc₂ n d) (vTail b (c n)))
                            1) () (fun h => absurd h (by decide), ())))⟩,
                    vOuts b (evaluatorOutput G (garblerMessage G n (c n) (ch.inputs 0) gCoins)
                      fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j)))).eval
        else PMF.pure false := by
  have hq x gC : Finset.restrict {1} (fun i => batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
      (transferQueries n (c n) x (coinTuple gC) i)) =
      fun s => m1 s ▸ x 1 := funext (fin2_s1_forall rfl)
  have ha x gC : Finset.restrict {1} (batchOTAnswer (fun i =>
      batchOTQueryToFixed (c n).evaluatorLen (msgLen n) i
        (transferQueries n (c n) x (coinTuple gC) i))) =
      fun s => m1 s ▸ fun j => BitString.ofList (msgLen n) (garblerOffer G n (c n) gC j (x 1 j)) :=
    funext (fin2_s1_forall rfl)
  cases b
  · rw [eval_batchOTIdealGame_oneSidedTransferEnv (hlabel := hlabel)]
    refine bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte]
    peel_binds ch gC
    rw [hq ch.inputs, ha ch.inputs]
    peel_binds otV
    exact congrArg (fun p => (Z.guess n d ch.state p).eval) (Prod.ext (funext (fin2_s1_forall rfl))
      rfl)
  · rw [eval_batchOTIdealGame_transferEnv (hlabel := hlabel)]
    refine bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte]
    peel_binds ch gC
    rw [hq ch.inputs, ha ch.inputs]
    peel_binds otV
    exact congrArg (fun p => (Z.guess n d ch.state p).eval) (Prod.ext
      (funext (fin2_s1_forall (PartyView.ext rfl rfl (Prod.ext rfl (congrArg
        (Schedule.Received.append (pushR (sc₂ n d) otV s1))
        (Prod.ext (funext fun h => absurd h (by decide)) rfl)))))) rfl)

private theorem isPPT_vEnv (b : Bool) {setup : ℕ → PMF Desc} (I : Finset (Fin 2))
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {Z : Environment (vFam c msgLen b OT) setup I}
    (hZ : Z.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT)) :
    (vEnv c msgLen b I Z).IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) := by
  cases b
  · exact isPPT_oneSidedTransferEnv heff hc hmsgLen hZ
  · exact isPPT_transferEnv heff hc hmsgLen hZ

private noncomputable def vComposedFullSim (b : Bool) (W₂ : WorldFamily (batchOTFamily c msgLen OT))
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) Finset.univ) :
    SimulatorFamily (vFam c msgLen b OT) Finset.univ :=
  fun n d => composeSim (vProt b n (c n)) (vFullSim b n (c n)) (liftOTSim c msgLen W₂ S_OT n d)

private theorem isPPT_vFullSim (b : Bool) (W₂ : WorldFamily (batchOTFamily c msgLen OT))
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) Finset.univ}
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vComposedFullSim c msgLen b W₂ S_OT).IsPPT (vEnc c msgLen b encDesc coinsOT recvOT) := by
  let E_c := vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  let SI := SimInput (vFam c msgLen b OT) Finset.univ
  let VO := (i : U2) → E_ot.view.Rep i.val
  let E_p := encProd (encSimInput (I := Finset.univ) E_c) encBits
  let inW (i : U2) (x : SI) : List Bool := E_c.input.rep x.secParam x.desc i (x.inputs i)
  let out0 (x : SI) : List Bool := E_c.output.rep x.secParam x.desc u0 (x.outputs u0)
  obtain ⟨hinLen, _, hcoins, hgb, _, _, _, _⟩ := heff
  have _ := encSimInput_secParam_polyTime (I := Finset.univ) E_c .id'
  have _ := encSimInput_desc_polyTime (I := Finset.univ) E_c .id'
  have _ : ComputableInPolyTime (inW u0) _ encBits := simIn_pt E_c u0
  have _ : ComputableInPolyTime (inW u1) _ encBits := simIn_pt E_c u1
  have _ : ComputableInPolyTime out0 _ encBits := simOut_pt E_c u0
  have hpiIn := partyEnc_univ_polyTime (enc := E_p) E_ot.input
    (fun p : SI × List Bool => p.fst.secParam) (fun p => p.fst.desc)
    (fun p => fullOTIn (msgLen p.fst.secParam) p.snd p.fst.secParam (p.fst.inputs u1))
    (w₀ := fun p : SI × List Bool => fullOffers c msgLen p.fst.secParam (inW u0 p.fst) p.snd)
    (w₁ := fun p => inW u1 p.fst)
    (by realize_ppt [fullOffers, Params.evaluatorLen] : ComputableInPolyTime _ E_p _)
    (by realize_ppt : ComputableInPolyTime _ E_p encBits)
    (fun _ => (congrArg Prod.snd (garblerMsgAndFixedOffers_ofFn _ _ _ _ _)).symm) fun _ => rfl
  have hpiOut := partyEnc_univ_polyTime (enc := E_p) E_ot.output
    (fun p : SI × List Bool => p.fst.secParam) (fun p => p.fst.desc)
    (fun p => fullOTOut (msgLen p.fst.secParam) p.snd p.fst.secParam (p.fst.inputs u1)) (.const ())
    (w₁ := fun p : SI × List Bool => fullEvalOffers c msgLen p.fst.secParam (inW u1 p.fst) p.snd)
    (by realize_ppt [fullEvalOffers, Params.evaluatorLen] : ComputableInPolyTime _ E_p _)
    (fun _ => rfl) fun _ => (evalFixedOffers_eq _ _ _ _ _).symm
  let E_v := encDPi fun i : U2 => E_ot.view.enc i.val
  have _ : ComputableInPolyTime (fun f : VO => f u0) E_v encBatchOTSenderView := by polytime
  have _ : ComputableInPolyTime (fun f : VO => f u1) E_v encBatchOTReceiverView := by polytime
  have hb0 : ComputableInPolyTime (fun q : (SI × List Bool) × VO => vBuild0 b (inW u0 q.fst.fst)
      q.fst.snd (out0 q.fst.fst) (q.snd u0)) (encProd E_p E_v) (vGEnc b) := by realize_ppt
  have hb1 : ComputableInPolyTime (fun q : (SI × List Bool) × VO => fullView1 c q.fst.fst.secParam
      (inW u0 q.fst.fst) (inW u1 q.fst.fst) q.fst.snd (q.snd u1)) (encProd E_p E_v)
      encComposedEvaluatorView := by realize_ppt [fullView1, Params.evaluatorLen]
  refine ((isPPTOn_sampleList.preprocess (prepare := fun x : SI =>
    G.coins x.secParam (c x.secParam).fn) (by realize_ppt)).bind_pair ((hS_OT.preprocess
      (encSimInput_mk_polyTime E_ot (by realize_ppt) (by realize_ppt) hpiIn hpiOut)).map_pair
      (dpi_univ_pt (eR := E_c.view.enc) hb0 hb1))).congr fun ⟨n, d, xI, yI⟩ => ?_
  have hst : (vProt b n (c n)).steps = .message (fun (x₀, r₀) => garblerMessage G n (c n) x₀ r₀)
      (.oracle (transferQuery G n (c n)) (vTailSteps b (c n))) := by cases b <;> rfl
  let vs (gC : List Bool) : (i : Fin 2) → PartyView (Input (c n)) Coins (vSc b (c n)) i :=
    b.casesOn (oneSidedViews G n (c n) (fun i => xI ⟨i, mem_univ i⟩) gC)
      (views G n (c n) (fun i => xI ⟨i, mem_univ i⟩) (yI u0) gC)
  have hfs : vFullSim b n (c n) xI yI =
      BitString.sampleList (G.coins n (c n).fn) >>= fun gC => pure (Finset.univ.restrict (vs gC)) :=
    by cases b <;> rfl
  simp only [batchOTEncoding, vComposedFullSim, composeSim, pmf_norm, hst, hfs]
  peel_binds gC
  rw [expandSimSteps, ProbComp.eval_bind, eval_expandSimSteps_batchOT c msgLen W₂ S_OT n d
    (vTailSteps b (c n)) _ _ (fullOTIn (msgLen n) gC n (xI u1)) (fullOTOut (msgLen n) gC n (xI u1))
    (by cases b <;> exact fin2_univ_forall rfl rfl) (by cases b <;> exact fin2_univ_forall rfl rfl)
    (fun i => vTailCoins b (c n) (Coins₂ n d) i.val)
    (fun i => vTailRecv b (c n) (sc₂ n d) i.val (vs gC i.val).received.snd.snd)
    (fun _ => by
      cases b <;> simp only [vTailCoins, vTailRecv, expandSimSteps, pure_bind]
      rfl), PMF.bind_map]
  simp only [pmf_norm]
  peel_binds otV
  refine congrArg PMF.pure (funext (fin2_univ_forall ?_ ?_))
  · have h0 := (congrArg (fun r => recvOT.enc 0 (recvOT.rep n d 0 r))
      (pullScheduleReceived_pushScheduleReceivedRestrict refl2 Finset.univ (sc₂ n d)
        (fun s => (otV (subI s)).received) (s := 0) (mem_univ 0))).symm
    cases b
    · change _ = composedOneSidedGarblerViewWords c coinsOT recvOT n d _
      simp only [composedOneSidedGarblerViewWords, Schedule.Received.split_append, vBuild0]
      exact congrArg (ComposedOneSidedGarblerView.mk _ _ _) h0
    · change _ = composedGarblerViewWords c coinsOT recvOT n d _
      simp only [composedGarblerViewWords, Schedule.Received.split_append, vBuild0]
      exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _) h0
  · have h1 tc tr := (vEnc_view1_push c msgLen (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
      (recvOT := recvOT) b n d (mem_univ 1) (xI u1) (garblerMessage G n (c n) (xI u0) gC) otV tc
      tr).symm
    cases b <;> exact (congrArg (ComposedEvaluatorView.mk _ _ · _ _ _)
      (congrArg Prod.fst (garblerMsgAndOffers_ofFn n (c n) (xI u0) gC))).trans (h1 _ _)

private theorem vEmptyUniv_sec (b : Bool) (heff : G.IsEfficient encFn)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) {I : Finset (Fin 2)}
    (S_of : SimulatorFamily (batchOTFamily c msgLen OT) I → SimulatorFamily (vFam c msgLen b OT) I)
    (hS_ppt : ∀ S_OT, S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT) →
      (S_of S_OT).IsPPT (vEnc c msgLen b encDesc coinsOT recvOT))
    (S₁ : (n : ℕ) → CoalitionSimulator (vSc b (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (hS₁ : ∀ {n}, 0 < n → ∀ x, (idealJoint (vFunc b (c n)) I (S₁ n) x).eval =
      (vProt b n (c n)).realJoint (BW (c n)) I x)
    (hS_c : ∀ {S_OT n d x}, (idealJoint (vFunc b (c n)) I (S_of S_OT n d) x).eval =
      (idealJoint (vFunc b (c n)) I (composeSim (vProt b n (c n)) (S₁ n)
        (liftOTSim c msgLen W₂ S_OT n d)) x).eval)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂ (fun n _ => BF (c n) (msgLen n)) setup I
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vFam c msgLen b OT).SemiHonestSecure W₂ (fun n _ => vFunc b (c n)) setup I
      (vEnc c msgLen b encDesc coinsOT recvOT) :=
  composedFamily_semiHonestSecure_of_hybrid W₂ setup encDesc coinsOT recvOT
    (fun n => vProt b n (c n)) (fun _ => by cases b <;> rfl) hlabel (fun n => vFunc b (c n)) S₁
    hS₁ (vEnc c msgLen b encDesc coinsOT recvOT) S_of hS_ppt hS_c (vEnv c msgLen b I)
    (fun _ hZ => isPPT_vEnv c msgLen b I heff hc hmsgLen hZ)
    (fun S_OT Z n d x r st => vDist b n (c n) (liftOTSim c msgLen W₂ S_OT n d) I x r
      (Z.guess n d st))
    (fun S_OT _ n _ _ _ _ κ => kernelRun_vProt_bind b n (c n) κ
      (liftOTSim c msgLen W₂ S_OT n _) I _)
    (fun S_OT Z n => eval_batchOTGame_vEnv c msgLen b W₂ setup I S_OT Z n) hOT

end SharedOT

section EmptyUnivPublic

variable {encFn : Fn ↪ List Bool} (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
  (heff : G.IsEfficient encFn) (c : ℕ → Params G)
  (hc : ComputableInPolyTime c encUnary (encParams encFn))
  (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
  (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
  (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (setup : ℕ → PMF Desc) (encDesc : Desc ↪ List Bool)
  (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)

include encFn hproj hcorrect heff c hc msgLen hmsgLen hlabel OT W₂ setup encDesc coinsOT recvOT

private theorem vEmpty_sec (b : Bool)
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup ∅
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vFam c msgLen b OT).SemiHonestSecure W₂ (fun n _ => vFunc b (c n)) setup ∅
      (vEnc c msgLen b encDesc coinsOT recvOT) :=
  vEmptyUniv_sec c msgLen b heff hc hmsgLen hlabel W₂ setup (fun _ => SimulatorFamily.empty _)
    (fun _ _ => SimulatorFamily.isPPT_empty _) (fun _ _ _ => pure fun i => isEmptyElim i)
    (fun hn => idealJoint_vEmpty b hproj hcorrect hn _ _)
    (fun {_ _ _ _} => (ProtocolFamily.idealJoint_empty_eq_map_outputs _ _ _).trans
      (ProtocolFamily.idealJoint_empty_eq_map_outputs _ _ _).symm) hOT

/-- Modular hybrid-OT composition step for `composedOneSidedFamily G c msgLen OT` against `∅`
(#6045, #5293): parameterized by a fixed-length batched-OT family `OT` and its world `W₂`, it
assumes `ProtocolFamily.SemiHonestSecure` of `batchOTFamily c msgLen OT` against fixed-length
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` matching `Scheme.HasTokenLength`.
Deviations: fixed-width `projectiveEncode`, batched (not per-bit) OT, deterministic polynomial-time
`(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and uniform strict-PPT environments. -/
theorem composedOneSidedFamily_semiHonestSecure_empty
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup ∅
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedOneSidedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) setup ∅
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vEmpty_sec hproj hcorrect heff c hc msgLen hmsgLen hlabel OT W₂ setup encDesc coinsOT recvOT
    false hOT

/-- Modular hybrid-OT composition step for two-output `composedFamily G c msgLen OT` against `∅`
(#6045, #5293): two-output twin of `composedOneSidedFamily_semiHonestSecure_empty`, parameterized
by fixed-length batched OT `OT` and `W₂` over `batchOTFunctionality (c n).evaluatorLen
(BitString (msgLen n))` matching `Scheme.HasTokenLength`. Deviations: fixed-width
`projectiveEncode`, batched OT, deterministic polynomial-time `(c, msgLen)`, arbitrary
`setup : ℕ → PMF Desc`, and uniform strict-PPT environments. -/
theorem composedFamily_semiHonestSecure_empty
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup ∅
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedFamily G c msgLen OT).SemiHonestSecure W₂ (fun n _ => functionality G (c n)) setup ∅
      (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vEmpty_sec hproj hcorrect heff c hc msgLen hmsgLen hlabel OT W₂ setup encDesc coinsOT recvOT
    true hOT

/-- Modular hybrid-OT composition step for `composedOneSidedFamily G c msgLen OT` against
`Finset.univ` (#6045, #5293): parameterized by a fixed-length batched-OT family `OT` and its world
`W₂`, it assumes `ProtocolFamily.SemiHonestSecure` of `batchOTFamily c msgLen OT` against
fixed-length `batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` matching
`Scheme.HasTokenLength`. Deviations: fixed-width `projectiveEncode`, batched (not per-bit) OT,
deterministic polynomial-time `(c, msgLen)`, arbitrary `setup : ℕ → PMF Desc`, and uniform
strict-PPT environments. -/
theorem composedOneSidedFamily_semiHonestSecure_univ
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup Finset.univ
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedOneSidedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) setup Finset.univ
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vEmptyUniv_sec c msgLen false heff hc hmsgLen hlabel W₂ setup (vComposedFullSim c msgLen false W₂)
    (fun _ => isPPT_vFullSim c msgLen false W₂ heff hc hmsgLen) (fun n => vFullSim false n (c n))
    (fun hn => idealJoint_vFull false hproj hcorrect hn _) rfl hOT

/-- Modular hybrid-OT composition step for two-output `composedFamily G c msgLen OT` against
`Finset.univ` (#6045, #5293): two-output twin of `composedOneSidedFamily_semiHonestSecure_univ`,
parameterized by fixed-length batched OT `OT` and `W₂` over `batchOTFunctionality (c n).evaluatorLen
(BitString (msgLen n))` matching `Scheme.HasTokenLength`. Deviations: fixed-width
`projectiveEncode`, batched OT, deterministic polynomial-time `(c, msgLen)`, arbitrary
`setup : ℕ → PMF Desc`, and uniform strict-PPT environments. -/
theorem composedFamily_semiHonestSecure_univ
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))) setup Finset.univ
      (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedFamily G c msgLen OT).SemiHonestSecure W₂ (fun n _ => functionality G (c n)) setup
      Finset.univ (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vEmptyUniv_sec c msgLen true heff hc hmsgLen hlabel W₂ setup (vComposedFullSim c msgLen true W₂)
    (fun _ => isPPT_vFullSim c msgLen true W₂ heff hc hmsgLen) (fun n => vFullSim true n (c n))
    (fun hn => idealJoint_vFull true hproj hcorrect hn _) rfl hOT

end EmptyUnivPublic

/-! ### Corrupted evaluator (`{1}`): simulators, reductions, and game equalities -/

private def defPrv : PrvView := ⟨[], [], []⟩

private abbrev prvRows (ck : Params G) (V : PrvView) : List (List Bool) :=
  BitString.listRows (G.inLen ck.fn) (V.input.length / G.inLen ck.fn) V.input

private noncomputable abbrev vEvalView1 (c : ℕ → Params G) (msgLen : ℕ → ℕ) (b : Bool) (k : ℕ)
    (d : Desc) (x₁ : BitString (c k).evaluatorLen) (V : PrvView)
    (otV : (s : S1) → OTView (c k) (msgLen k) (sc₂ k d) (Coins₂ k d) s.val) :
    PartyView (Input (c k)) (Schedule.ComposedCoins (fun _ => Coins₂ k d) Coins (vSc b (c k)))
      (Schedule.compose (fun _ => sc₂ k d) (vSc b (c k))) 1 :=
  ⟨x₁, ((), (pushC otV s1, vTailCoins b (c k) (Coins₂ k d) 1)),
    ((fun _ => ⟨V.fn, (prvRows (c k) V).take (c k).garblerLen, V.decInfo⟩),
      (pushR (sc₂ k d) otV s1).append (b.casesOn (motive := fun b =>
        Schedule.Received (Schedule.compose (fun _ : Unit => sc₂ k d) (vTail b (c k))) 1)
        () (fun h => absurd h (by decide), ())))⟩

section EvalSimDefs

variable (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1})

/-- Composed simulator for `{1}` in `composedOneSidedFamily G c msgLen OT`: runs `S` on the leakage
and evaluated output, splits `V.input` into `G.inLen (c n).fn` equal-width tokens, and simulates
the fixed-length batched-OT receiver view with `S_OT` on the evaluator's tokens coerced to
`BitString (msgLen n)`. -/
@[expose] noncomputable def composedOneSidedEvaluatorSim :
    SimulatorFamily (composedOneSidedFamily G c msgLen OT) {1} :=
  fun n d x y => do
    let cn := c n
    let V ← S n (y ⟨1, mem_singleton_self 1⟩) (Φ.phi cn.fn)
    let tokens := BitString.listRows (G.inLen cn.fn) (V.input.length / G.inLen cn.fn) V.input
    let x₁ := x ⟨1, mem_singleton_self 1⟩
    let otV ← S_OT n d (fun s => (mem_singleton.mp s.property).symm ▸ x₁)
      (fun s => (mem_singleton.mp s.property).symm ▸ fun j =>
        BitString.ofList (msgLen n) (tokens.getD (cn.garblerLen + j) []))
    let view1 : PartyView (Input cn)
        (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (oneSidedSchedule cn))
        (Schedule.compose (fun _ => sc₂ n d) (oneSidedSchedule cn)) 1 :=
      ⟨x₁, ((), (pushTupleRestrict (.refl _) {1}
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins)
          ⟨1, mem_singleton_self 1⟩, ())),
        ((fun _ => ⟨V.fn, tokens.take cn.garblerLen, V.decInfo⟩),
          (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ n d)
            (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
            ⟨1, mem_singleton_self 1⟩).append ())⟩
    return fun i : ({1} : Finset (Fin 2)) => (mem_singleton.mp i.property).symm ▸ view1

/-- Composed simulator for `{1}` in `composedFamily G c msgLen OT`: two-output twin of
`composedOneSidedEvaluatorSim`, appending the empty receive record for the return round. -/
@[expose] noncomputable def composedEvaluatorSim :
    SimulatorFamily (composedFamily G c msgLen OT) {1} :=
  fun n d x y => do
    let cn := c n
    let V ← S n (y ⟨1, mem_singleton_self 1⟩) (Φ.phi cn.fn)
    let tokens := BitString.listRows (G.inLen cn.fn) (V.input.length / G.inLen cn.fn) V.input
    let x₁ := x ⟨1, mem_singleton_self 1⟩
    let otV ← S_OT n d (fun s => (mem_singleton.mp s.property).symm ▸ x₁)
      (fun s => (mem_singleton.mp s.property).symm ▸ fun j =>
        BitString.ofList (msgLen n) (tokens.getD (cn.garblerLen + j) []))
    let view1 : PartyView (Input cn)
        (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (schedule cn))
        (Schedule.compose (fun _ => sc₂ n d) (schedule cn)) 1 :=
      ⟨x₁, ((), (pushTupleRestrict (.refl _) {1}
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins)
          ⟨1, mem_singleton_self 1⟩, ())),
        ((fun _ => ⟨V.fn, tokens.take cn.garblerLen, V.decInfo⟩),
          (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ n d)
            (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
            ⟨1, mem_singleton_self 1⟩).append (fun h => absurd h (by decide), ()))⟩
    return fun i : ({1} : Finset (Fin 2)) => (mem_singleton.mp i.property).symm ▸ view1

end EvalSimDefs

private noncomputable abbrev vEvalSim (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((BSF (c n) (msgLen n)).Query ()) (Coins₂ n d) ((BSF (c n) (msgLen n)).Answer ())}
    (b : Bool) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1}) :
    SimulatorFamily (vFam c msgLen b OT) {1} :=
  b.casesOn (motive := fun b => SimulatorFamily (vFam c msgLen b OT) {1})
    (composedOneSidedEvaluatorSim c msgLen Φ S S_OT) (composedEvaluatorSim c msgLen Φ S S_OT)

private theorem vEvalSim_apply (c : ℕ → Params G) (msgLen : ℕ → ℕ)
    {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
      ((BSF (c n) (msgLen n)).Query ()) (Coins₂ n d) ((BSF (c n) (msgLen n)).Answer ())}
    (b : Bool) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1}) (n : ℕ) (d : Desc)
    (x : (i : S1) → Input (c n) i.val) (y : (i : S1) → List Bool) :
    vEvalSim c msgLen b Φ S S_OT n d x y = (do
      let V ← S n (y s1) (Φ.phi (c n).fn)
      let x₁ := x s1
      let otV ← S_OT n d (fun s => m1 s ▸ x₁)
        (fun s => m1 s ▸ fun j =>
          BitString.ofList (msgLen n) ((prvRows (c n) V).getD ((c n).garblerLen + j) []))
      return fun i : S1 => m1 i ▸ vEvalView1 c msgLen b n d x₁ V otV) := by
  cases b <;> rfl

section EvalRedDefs

variable (samp : ℕ → ProbComp Desc) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1})

/-- **Reduction to garbling simulation privacy (`prv.sim`)** for `{1}` in
`composedOneSidedFamily G c msgLen OT`: `choose` draws `d ← samp k`, `ch ← Z.choose k d`, saves
`(d, ch.state, x₁, G.ev (c k).fn x)` in `ComposedReductionState Desc`, and queries `((c k).fn, x)`;
`guess` invokes `S_OT k d` on the garbled tokens coerced to `BitString (msgLen k)` and calls
`Z.guess` with `oneSidedOutputs st.output`. -/
@[expose] noncomputable def composedOneSidedEvaluatorToPrvSim
    (Z : Environment (composedOneSidedFamily G c msgLen OT) (fun n => ProbComp.eval (samp n)) {1})
    (k : ℕ) : PrvSimAdversary Fn (ComposedReductionState Desc) where
  choose _ := open scoped Classical in do
    let d ← samp k
    if hd : d ∈ (ProbComp.eval (samp k)).support then
      let ch ← Z.choose k d hd
      return (⟨(c k).fn, circuitInput ch.inputs⟩,
        ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c k).fn (circuitInput ch.inputs)⟩)
    else
      return (⟨(c k).fn, List.replicate (G.inLen (c k).fn) false⟩, ⟨d, [], [], []⟩)
  guess st V := do
    let ck := c k
    let V' := V.getD ⟨[], [], []⟩
    let tokens := BitString.listRows (G.inLen ck.fn) (V'.input.length / G.inLen ck.fn) V'.input
    let x₁ := BitString.ofList ck.evaluatorLen st.evaluatorInput
    let otV ← S_OT k st.desc (fun s => (mem_singleton.mp s.property).symm ▸ x₁) (fun s =>
      (mem_singleton.mp s.property).symm ▸ fun j =>
        BitString.ofList (msgLen k) (tokens.getD (ck.garblerLen + j) []))
    let view1 : PartyView (Input ck)
        (Schedule.ComposedCoins (fun _ => Coins₂ k st.desc) Coins (oneSidedSchedule ck))
        (Schedule.compose (fun _ => sc₂ k st.desc) (oneSidedSchedule ck)) 1 :=
      ⟨x₁, ((), (pushTupleRestrict (.refl _) {1}
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins)
          ⟨1, mem_singleton_self 1⟩, ())),
        ((fun _ => ⟨V'.fn, tokens.take ck.garblerLen, V'.decInfo⟩),
          (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ k st.desc)
            (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
            ⟨1, mem_singleton_self 1⟩).append ())⟩
    Z.guess k st.desc st.envState (fun i : ({1} : Finset (Fin 2)) =>
      (mem_singleton.mp i.property).symm ▸ view1, oneSidedOutputs st.output)

/-- **Reduction to garbling simulation privacy (`prv.sim`)** for `{1}` in
`composedFamily G c msgLen OT`: two-output twin of `composedOneSidedEvaluatorToPrvSim`. -/
@[expose] noncomputable def composedEvaluatorToPrvSim
    (Z : Environment (composedFamily G c msgLen OT) (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) :
    PrvSimAdversary Fn (ComposedReductionState Desc) where
  choose _ := open scoped Classical in do
    let d ← samp k
    if hd : d ∈ (ProbComp.eval (samp k)).support then
      let ch ← Z.choose k d hd
      return (⟨(c k).fn, circuitInput ch.inputs⟩,
        ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c k).fn (circuitInput ch.inputs)⟩)
    else
      return (⟨(c k).fn, List.replicate (G.inLen (c k).fn) false⟩, ⟨d, [], [], []⟩)
  guess st V := do
    let ck := c k
    let V' := V.getD ⟨[], [], []⟩
    let tokens := BitString.listRows (G.inLen ck.fn) (V'.input.length / G.inLen ck.fn) V'.input
    let x₁ := BitString.ofList ck.evaluatorLen st.evaluatorInput
    let otV ← S_OT k st.desc (fun s => (mem_singleton.mp s.property).symm ▸ x₁) (fun s =>
      (mem_singleton.mp s.property).symm ▸ fun j =>
        BitString.ofList (msgLen k) (tokens.getD (ck.garblerLen + j) []))
    let view1 : PartyView (Input ck)
        (Schedule.ComposedCoins (fun _ => Coins₂ k st.desc) Coins (schedule ck))
        (Schedule.compose (fun _ => sc₂ k st.desc) (schedule ck)) 1 :=
      ⟨x₁, ((), (pushTupleRestrict (.refl _) {1}
          (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).coins)
          ⟨1, mem_singleton_self 1⟩, ())),
        ((fun _ => ⟨V'.fn, tokens.take ck.garblerLen, V'.decInfo⟩),
          (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ k st.desc)
            (fun s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received)
            ⟨1, mem_singleton_self 1⟩).append (fun h => absurd h (by decide), ()))⟩
    Z.guess k st.desc st.envState (fun i : ({1} : Finset (Fin 2)) =>
      (mem_singleton.mp i.property).symm ▸ view1, fun _ => st.output)

end EvalRedDefs

private def msgLabels (N g : ℕ) (V : PrvView) : List (List Bool) :=
  (BitString.listRows N (V.input.length / N) V.input).take g

private def evalTokens (N g : ℕ) (V : PrvView) : List (List Bool) :=
  (List.range (N - g)).map fun j => (BitString.listRows N (V.input.length / N) V.input).getD (g + j)
    []

@[local fun_prop]
private theorem evalTokens_pt {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ} {V : γ → PrvView}
    (hN : ComputableInPolyTime N enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => evalTokens (N a) (g a) (V a)) enc (encList encBits) := by
  realize_ppt [evalTokens]

private theorem evalTokens_getD_eq (ck : Params G) (L : ℕ) (V : PrvView) :
    (fun j : Fin ck.evaluatorLen =>
        BitString.ofList L ((evalTokens (G.inLen ck.fn) ck.garblerLen V).getD j [])) =
      fun j : Fin ck.evaluatorLen =>
        BitString.ofList L ((prvRows ck V).getD (ck.garblerLen + j.val) []) :=
  funext fun _ => by simp [evalTokens, prvRows, List.getD_eq_getElem?_getD]

private def evalSimView (c : ℕ → Params G) (k : ℕ) (inW : List Bool) (V : PrvView)
    (otR : BatchOTReceiverView) : ComposedEvaluatorView :=
  ⟨inW, V.fn, msgLabels (G.inLen (c k).fn) (c k).garblerLen V, V.decInfo, otR.coins, otR.received⟩

private abbrev EvalOTArg (Desc : Type) := (ℕ × Desc) × (List Bool × List (List Bool))
private abbrev PrvGuessArg (Desc : Type) := ℕ × ComposedReductionState Desc × Option PrvView
private abbrev encPrvGuessArg (encDesc : Desc ↪ List Bool) :=
  encProd encUnary (encProd (encComposedReductionState encDesc) (encSilentOption encPrvView))

section EvalCore

variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
  {S : ℕ → PrvSimulator Λ} {samp : ℕ → ProbComp Desc} {c : ℕ → Params G} {msgLen : ℕ → ℕ}
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂}
  {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
  {S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1}}

private noncomputable abbrev vEvalToPrvSim (b : Bool) (samp : ℕ → ProbComp Desc)
    (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1})
    (Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1})
    (k : ℕ) : PrvSimAdversary Fn (ComposedReductionState Desc) :=
  b.casesOn (motive := fun b =>
      Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1} → _)
    (fun Z => composedOneSidedEvaluatorToPrvSim samp c msgLen S_OT Z k)
    (fun Z => composedEvaluatorToPrvSim samp c msgLen S_OT Z k) Z

open scoped Classical in
private theorem vEvalToPrvSim_choose (b : Bool) (samp : ℕ → ProbComp Desc)
    (Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) :
    (vEvalToPrvSim b samp S_OT Z k).choose () = (do
      let d ← samp k
      if hd : d ∈ (ProbComp.eval (samp k)).support then
        let ch ← Z.choose k d hd
        return (⟨(c k).fn, circuitInput ch.inputs⟩,
          ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c k).fn (circuitInput ch.inputs)⟩)
      else
        return (⟨(c k).fn, List.replicate (G.inLen (c k).fn) false⟩, ⟨d, [], [], []⟩)) := by
  cases b <;> rfl

private theorem vEvalToPrvSim_guess (b : Bool) (samp : ℕ → ProbComp Desc)
    (Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ)
    (st : ComposedReductionState Desc) (V : Option PrvView) :
    (vEvalToPrvSim b samp S_OT Z k).guess st V = (do
      let V' := V.getD defPrv
      let x₁ := BitString.ofList (c k).evaluatorLen st.evaluatorInput
      let otV ← S_OT k st.desc (fun s => m1 s ▸ x₁)
        (fun s => m1 s ▸ fun j =>
          BitString.ofList (msgLen k) ((prvRows (c k) V').getD ((c k).garblerLen + j) []))
      Z.guess k st.desc st.envState
        (fun i : S1 => m1 i ▸ vEvalView1 c msgLen b k st.desc x₁ V' otV, vOuts b st.output)) := by
  cases b <;> rfl

private theorem vEnc_vEvalView1 (b : Bool) (k : ℕ) (d : Desc)
    (x₁ : BitString (c k).evaluatorLen) (V : PrvView)
    (otV : (s : S1) → OTView (c k) (msgLen k) (sc₂ k d) (Coins₂ k d) s.val) :
    (fun i : S1 => m1 i ▸ evalSimView c k (List.ofFn x₁) V
        (otRRep c msgLen coinsOT recvOT k d (otV s1))) =
      fun i : S1 => (vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT).view.rep k d i
        (m1 i ▸ vEvalView1 c msgLen b k d x₁ V otV) :=
  funext (fin2_s1_forall (by
    dsimp only [s1, m1, evalSimView, msgLabels, otRRep, vEvalView1]
    exact (vEnc_view1_push c msgLen (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
      (recvOT := recvOT) b k d (mem_singleton_self 1) x₁
      ⟨V.fn, (prvRows (c k) V).take (c k).garblerLen, V.decInfo⟩ otV _ _).symm))

private theorem isPPTOn_evalOTView (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    IsPPTOn (encProd (encProd encUnary encDesc) (encProd encBits (encList encBits)))
      encBatchOTReceiverView fun ((n, d), (w, toks)) => do
        let otV ← S_OT n d (fun s => m1 s ▸ BitString.ofList (c n).evaluatorLen w)
          (fun s => m1 s ▸ fun j => BitString.ofList (msgLen n) (toks.getD j []))
        return otRRep c msgLen coinsOT recvOT n d (otV s1) := by
  let E_in := encProd (encProd encUnary encDesc) (encProd encBits (encList encBits))
  let E_ot := batchOTEncoding (OT := OT) c msgLen encDesc coinsOT recvOT
  have hbits : ComputableInPolyTime (fun p : EvalOTArg Desc =>
      List.ofFn (BitString.ofList (c p.fst.fst).evaluatorLen p.snd.fst)) E_in encBits := by
    simp_rw [← BitString.listRow_zero]
    realize_ppt [Params.evaluatorLen]
  have hpad : ComputableInPolyTime (fun p : EvalOTArg Desc =>
      (List.range (c p.fst.fst).evaluatorLen).map fun j =>
        List.ofFn (BitString.ofList (msgLen p.fst.fst) (p.snd.snd.getD j []))) E_in
      (encList encBits) := by
    have hfix : ComputableInPolyTime
        (fun (L, w) => List.ofFn (BitString.ofList L w)) (encProd encUnary encBits) encBits := by
      simp_rw [← BitString.listRow_zero]
      realize_ppt
    realize_ppt [Params.evaluatorLen]
  have hpiIn : ComputableInPolyTime (fun p : EvalOTArg Desc =>
      E_ot.input.encCoalition p.fst.fst p.fst.snd {1}
        (fun s => m1 s ▸ BitString.ofList (c p.fst.fst).evaluatorLen p.snd.fst)) E_in encBits :=
    (dpi_s1_pt (eR := E_ot.input.enc) hbits).encoding_comp.of_enc_eq fun p => by
      change encBits (encDPi (fun i : S1 => E_ot.input.enc i.val) fun i => E_ot.input.rep p.fst.fst
        p.fst.snd i.val (m1 i ▸ BitString.ofList (c p.fst.fst).evaluatorLen p.snd.fst)) = _
      exact congrArg (fun f => encBits (encDPi (fun i : S1 => E_ot.input.enc i.val) f))
        (funext (fin2_s1_forall rfl))
  have hpiOut : ComputableInPolyTime (fun p : EvalOTArg Desc =>
      E_ot.output.encCoalition p.fst.fst p.fst.snd {1}
        (fun s => m1 s ▸ fun j => BitString.ofList (msgLen p.fst.fst) (p.snd.snd.getD j [])))
      E_in encBits :=
    (dpi_s1_pt (eR := E_ot.output.enc) hpad).encoding_comp.of_enc_eq fun p => by
      change encBits (encDPi (fun i : S1 => E_ot.output.enc i.val) fun i => E_ot.output.rep
        p.fst.fst p.fst.snd i.val (m1 i ▸ fun j =>
          BitString.ofList (msgLen p.fst.fst) (p.snd.snd.getD j []))) = _
      exact congrArg (fun f => encBits (encDPi (fun i : S1 => E_ot.output.enc i.val) f))
        (funext (fin2_s1_forall (by
          change List.ofFn _ = _
          exact List.ext_getElem (by simp) fun _ _ _ => by simp [List.getD_eq_getElem?_getD])))
  exact ((hS_OT.preprocess (encSimInput_mk_polyTime E_ot (by polytime) (by polytime) hpiIn
    hpiOut)).map (by polytime : ComputableInPolyTime
      (fun f : (i : S1) → E_ot.view.Rep i.val => f s1) _ _)).congr fun ((n, d), (w, toks)) => by
    simp only [E_ot, batchOTEncoding, pmf_norm, ← PMF.bind_pure_comp]
    symm
    exact ProbComp.eval_bind (S_OT n d _ _) fun otV =>
      pure (otRRep c msgLen coinsOT recvOT n d (otV s1))

private theorem isPPT_vEvalSim (b : Bool) (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView (fun (k, y, φ) => S k y φ))
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vEvalSim c msgLen b Φ S S_OT).IsPPT (vEnc c msgLen b encDesc coinsOT recvOT) := by
  let E_c := vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT
  let E_x := encSimInput (I := {1}) E_c
  let SI := SimInput (vFam c msgLen b OT) {1}
  have hk := encSimInput_secParam_polyTime (I := {1}) E_c .id'
  have hd := encSimInput_desc_polyTime (I := {1}) E_c .id'
  have hin : ComputableInPolyTime (fun x : SI => E_c.input.rep x.secParam x.desc s1 (x.inputs s1))
      E_x encBits := simIn_pt E_c s1
  have hout : ComputableInPolyTime (fun x : SI => E_c.output.rep x.secParam x.desc s1
      (x.outputs s1)) E_x encBits := simOut_pt E_c s1
  have hS_step := hS.preprocess (prepare := fun x : SI =>
    (x.secParam, E_c.output.rep x.secParam x.desc s1 (x.outputs s1), Φ.phi (c x.secParam).fn))
    (by realize_ppt)
  have hOT_step := (isPPTOn_evalOTView hinLen hc hmsgLen hS_OT).preprocess
    (input := encProd E_x encPrvView)
    (prepare := fun p : SI × PrvView =>
      ((p.fst.secParam, p.fst.desc), (E_c.input.rep p.fst.secParam p.fst.desc s1 (p.fst.inputs s1),
        evalTokens (G.inLen (c p.fst.secParam).fn) (c p.fst.secParam).garblerLen p.snd)))
    (by realize_ppt)
  have hview : ComputableInPolyTime
      (fun p : (SI × PrvView) × BatchOTReceiverView =>
        evalSimView c p.fst.fst.secParam
          (E_c.input.rep p.fst.fst.secParam p.fst.fst.desc s1 (p.fst.fst.inputs s1))
          p.fst.snd p.snd)
      (encProd (encProd E_x encPrvView) encBatchOTReceiverView) encComposedEvaluatorView := by
    realize_ppt [evalSimView, msgLabels]
  refine (hS_step.bind_pair (hOT_step.map_pair
    (dpi_s1_pt (eR := E_c.view.enc) hview))).congr fun ⟨n, d, xI, yI⟩ => ?_
  simp only [E_c, vEvalSim_apply, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun V => ?_)
  rw [show BitString.ofList (c n).evaluatorLen ((inputEncoding G).rep n (c n) 1 (xI s1)) =
      xI s1 from BitString.ofList_ofFn _]
  simp only [evalTokens_getD_eq (c n) (msgLen n) V, pmf_norm]
  peel_binds otV
  exact congrArg PMF.pure (vEnc_vEvalView1 (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
    (recvOT := recvOT) b n d (xI s1) V otV)

private theorem isPPT_vEvalToPrvSim_choose (b : Bool)
    {Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1}}
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hsamp : IsPPTOn encUnary encDesc samp)
    (hZ : Z.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT)) :
    IsPPTOn (encProd encUnary encUnit)
      (encProd (encQuery Fn encFn) (encComposedReductionState encDesc))
      (fun (k, q) => (vEvalToPrvSim b samp S_OT Z k).choose q) :=
  (isPPTOn_composedReduction_choose (G := G)
    (E := vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT)
    (c := fun n _ => c n) Z.choose hev (hc.comp (.fst _ _)) hsamp hZ.choose).congr fun (k, ()) =>
    congrArg ProbComp.eval (vEvalToPrvSim_choose b samp Z k).symm

private theorem isPPT_vEvalToPrvSim_guess (b : Bool)
    {Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (hZ : Z.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT)) :
    IsPPTOn (encPrvGuessArg encDesc) encBool
      (fun (k, st, v) => (vEvalToPrvSim b samp S_OT Z k).guess st v) := by
  let E_c := vEnc c msgLen (OT := OT) b encDesc coinsOT recvOT
  let E_g := encProd (encPrvGuessArg encDesc) encBatchOTReceiverView
  have hOT_step := (isPPTOn_evalOTView hinLen hc hmsgLen hS_OT).preprocess
    (input := encPrvGuessArg encDesc)
    (prepare := fun p : PrvGuessArg Desc =>
      ((p.fst, p.snd.fst.desc), (p.snd.fst.evaluatorInput,
        evalTokens (G.inLen (c p.fst).fn) (c p.fst).garblerLen (p.snd.snd.getD defPrv))))
    (by realize_ppt)
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply (I := {1}) E_c)
  have houtW : ComputableInPolyTime (fun p : PrvGuessArg Desc × BatchOTReceiverView =>
      p.fst.snd.fst.output) E_g encBits := by realize_ppt
  have hout0 : ComputableInPolyTime (fun p : PrvGuessArg Desc × BatchOTReceiverView =>
      vOuts b p.fst.snd.fst.output 0) E_g encBits :=
    b.casesOn (motive := fun b => ComputableInPolyTime (fun p : PrvGuessArg Desc ×
      BatchOTReceiverView => vOuts b p.fst.snd.fst.output 0) _ encBits) (.const []) houtW
  have hout := (dpi (enc := E_c.output.enc) (values := fun (p : PrvGuessArg Desc ×
      BatchOTReceiverView) j => vOuts b p.fst.snd.fst.output j)
    (Fin.forall_fin_two.mpr ⟨hout0, by cases b <;> exact houtW⟩)).encoding_comp
  have hhv := (dpi_s1_pt (enc := E_g) (eR := E_c.view.enc) (w := fun p : PrvGuessArg Desc ×
      BatchOTReceiverView => evalSimView c p.fst.fst (List.ofFn (BitString.ofList
        (c p.fst.fst).evaluatorLen p.fst.snd.fst.evaluatorInput))
        (p.fst.snd.snd.getD defPrv) p.snd)
      (by
        simp_rw [← BitString.listRow_zero]
        realize_ppt [evalSimView, msgLabels, Params.evaluatorLen])).encoding_comp
  refine (hOT_step.bind_pair (hW.preprocess (input := E_g)
    (prepare := fun p : PrvGuessArg Desc × BatchOTReceiverView => (p.fst.fst, p.fst.snd.fst.desc,
      p.fst.snd.fst.envState,
      encDPi (fun i : S1 => E_c.view.enc i.val) (fun i => m1 i ▸ evalSimView c p.fst.fst
        (List.ofFn (BitString.ofList (c p.fst.fst).evaluatorLen p.fst.snd.fst.evaluatorInput))
        (p.fst.snd.snd.getD defPrv) p.snd),
      encDPi E_c.output.enc (vOuts b p.fst.snd.fst.output)))
    (by realize_ppt [encGuessInputFields]))).congr fun (k, st, V) => ?_
  dsimp only
  rw [vEvalToPrvSim_guess]
  simp only [pmf_norm, evalTokens_getD_eq (c k) (msgLen k) (V.getD defPrv)]
  peel_binds otV
  refine congrArg ProbComp.eval ?_
  rw [hWeq ⟨k, st.desc, st.envState, fun i : S1 => m1 i ▸ vEvalView1 c msgLen b k st.desc
    (BitString.ofList (c k).evaluatorLen st.evaluatorInput) (V.getD defPrv) otV, vOuts b st.output⟩]
  exact congrArg (fun f => W (k, st.desc, st.envState, encDPi (fun i : S1 => E_c.view.enc i.val) f,
    encDPi E_c.output.enc (vOuts b st.output))) (vEnc_vEvalView1 (OT := OT) (encDesc := encDesc) b
      k st.desc (BitString.ofList (c k).evaluatorLen st.evaluatorInput) (V.getD defPrv) otV)

private theorem eval_prvSimExperiment_v (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (hlabel : G.HasTokenLength n (c n).fn (msgLen n))
    (samp : ℕ → ProbComp Desc) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (Z : Environment (vFam c msgLen b OT) (fun m => ProbComp.eval (samp m)) {1}) (w : Bool) :
    (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) w).eval =
      if w then (batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m))
          (fun m => (samp m).eval) {1} S_OT (vEnv c msgLen b {1} Z) n
      else (vFam c msgLen b OT).idealGame (fun m _ => vFunc b (c m)) (fun m => (samp m).eval) {1}
          (vEvalSim c msgLen b Φ S S_OT) Z n := by
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, prvSimExperiment, vEvalToPrvSim_choose,
      ProtocolFamily.idealGame, vFunc_eq, idealJoint, Functionality.ofDeterministic, vEvalSim_apply,
      ProbComp.eval_bind, pmf_norm]
    refine bind_congr_on_support (ProbComp.eval (samp n)) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte, length_circuitInput, ↓reduceIte, pmf_norm]
    peel_binds ch
    simp only [show (Finset.restrict {1} (vOuts b (G.ev (c n).fn (circuitInput ch.inputs)))) s1 =
      G.ev (c n).fn (circuitInput ch.inputs) from by cases b <;> rfl]
    peel_binds V
    simp only [vEvalToPrvSim_guess, Option.getD_some, ProbComp.eval_bind, pmf_norm]
    rw [BitString.ofList_ofFn (ch.inputs 1)]
    rfl
  · simp only [↓reduceIte, eval_batchOTIdealGame_vEnv_s1 (hlabel := hlabel), prvSimExperiment,
      vEvalToPrvSim_choose, Scheme.prvView, Scheme.garble, pmf_norm]
    refine bind_congr_on_support (ProbComp.eval (samp n)) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte, length_circuitInput, ↓reduceIte, BitString.eval_sampleList,
      pmf_norm]
    peel_binds ch
    refine bind_congr_on_support _ _ _ fun gCoins hgCoins => ?_
    simp only [vEvalToPrvSim_guess, Option.getD_some, ProbComp.eval_bind, pmf_norm]
    rw [BitString.ofList_ofFn (ch.inputs 1)]
    let V : PrvView := ⟨(G.gb n (c n).fn gCoins).fn,
      G.encode (G.gb n (c n).fn gCoins).encInfo (circuitInput ch.inputs),
      (G.gb n (c n).fn gCoins).decInfo⟩
    have hv := congrArg PartyView.received
      (oneSidedViewOfPrvView_gb (c := c n) hproj n ch.inputs gCoins)
    have hoff : (fun j : Fin (c n).evaluatorLen => (prvRows (c n) V).getD ((c n).garblerLen + j)
        []) = fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j) :=
      congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd hv)) 1) rfl
    have hoffF : (fun j : Fin (c n).evaluatorLen => BitString.ofList (msgLen n)
        ((prvRows (c n) V).getD ((c n).garblerLen + j) [])) =
        fun j => BitString.ofList (msgLen n) (garblerOffer G n (c n) gCoins j (ch.inputs 1 j)) :=
      congrArg (fun f j => BitString.ofList (msgLen n) (f j)) hoff
    have hout : G.ev (c n).fn (circuitInput ch.inputs) =
        evaluatorOutput G (garblerMessage G n (c n) (ch.inputs 0) gCoins)
          fun j => garblerOffer G n (c n) gCoins j (ch.inputs 1 j) :=
      (runOutput_eq hproj hcorrect hn (c n) ch.inputs
        (BitString.mem_support_uniformList_iff.mp hgCoins)).symm
    change (S_OT n d (fun s => m1 s ▸ ch.inputs 1) (fun s => m1 s ▸ fun j : Fin
      (c n).evaluatorLen => BitString.ofList (msgLen n)
        ((prvRows (c n) V).getD ((c n).garblerLen + j) []))).eval.bind (fun otV =>
      (Z.guess n d ch.state (fun i : S1 => m1 i ▸ vEvalView1 c msgLen b n d (ch.inputs 1) V otV,
        vOuts b (G.ev (c n).fn (circuitInput ch.inputs)))).eval) = _
    rw [hoffF, ← hout]
    peel_binds otV
    refine congrArg (fun p => (Z.guess n d ch.state p).eval) (Prod.ext (funext (fin2_s1_forall ?_))
      rfl)
    have hmsg : (⟨V.fn, (prvRows (c n) V).take (c n).garblerLen, V.decInfo⟩ : Message) =
        garblerMessage G n (c n) (ch.inputs 0) gCoins := congrFun (congrArg Prod.fst hv) rfl
    simp only [s1, vEvalView1, hmsg]

private theorem vEval_negl (b : Bool) (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
    (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (samp : ℕ → ProbComp Desc) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ)
    (Z : Environment (vFam c msgLen b OT) (fun m => ProbComp.eval (samp m)) {1})
    (hOT : Negligible fun n => Game.advantage
      ((batchOTFamily c msgLen OT).realGame W₂ (fun m => (samp m).eval) {1}
        (vEnv c msgLen b {1} Z) n)
      ((batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m))
        (fun m => (samp m).eval) {1} S_OT (vEnv c msgLen b {1} Z) n))
    (hPrv : Negligible fun n => Experiment.advantage
      (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) false)
      (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) true)) :
    Negligible fun n => Game.advantage
      ((vFam c msgLen b OT).realGame W₂ (fun m => (samp m).eval) {1} Z n)
      ((vFam c msgLen b OT).idealGame (fun m _ => vFunc b (c m)) (fun m => (samp m).eval) {1}
        (vEvalSim c msgLen b Φ S S_OT) Z n) := by
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage ((vFam c msgLen b OT).realGame W₂ (fun m => (samp m).eval) {1} Z n)
          ((vFam c msgLen b OT).idealGame (fun m _ => vFunc b (c m)) (fun m => (samp m).eval) {1}
            (vEvalSim c msgLen b Φ S S_OT) Z n) ≤
        Game.advantage
            ((batchOTFamily c msgLen OT).realGame W₂ (fun m => (samp m).eval) {1}
              (vEnv c msgLen b {1} Z) n)
            ((batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m))
              (fun m => (samp m).eval) {1} S_OT (vEnv c msgLen b {1} Z) n) +
          Experiment.advantage
            (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) false)
            (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) true) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hreal := eval_composedYao_realGame W₂ (fun m => (samp m).eval)
      (fun m => vProt b m (c m)) Z (vEnv c msgLen b {1} Z) n
      (fun d x r st => vDist b n (c n) (liftOTSim c msgLen W₂ S_OT n d) {1} x r (Z.guess n d st))
      (fun _ _ _ _ => kernelRun_vProt_bind b n (c n) _ _ {1} _)
      (by simpa only [↓reduceIte] using
        eval_batchOTGame_vEnv c msgLen b W₂ (fun m => (samp m).eval) {1} S_OT Z n true)
    have ht := eval_prvSimExperiment_v b hproj hcorrect hn (hlabel n hn) samp Φ S (S_OT := S_OT)
      Z true
    have hf := eval_prvSimExperiment_v b hproj hcorrect hn (hlabel n hn) samp Φ S (S_OT := S_OT)
      Z false
    simp only [↓reduceIte, Bool.false_eq_true] at ht hf
    unfold Experiment.advantage
    game_trans [(batchOTFamily c msgLen OT).realGame W₂ (fun m => (samp m).eval) {1}
        (vEnv c msgLen b {1} Z) n,
      (batchOTFamily c msgLen OT).idealGame (fun m _ => BF (c m) (msgLen m))
        (fun m => (samp m).eval) {1} S_OT (vEnv c msgLen b {1} Z) n,
      (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) true).eval,
      (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) false).eval]
      using [hreal, le_rfl, ht.symm, (Game.advantage_comm _ _).le, hf]
  negligible eventually hle

/-- **The composed one-sided evaluator simulator is uniform strict PPT** for
`composedOneSidedEncoding` under polynomial-time `G.inLen`, `Φ.phi`, `c`, `msgLen` and uniform
strict-PPT `S`, `S_OT`. -/
theorem isPPT_composedOneSidedEvaluatorSim (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView (fun (k, y, φ) => S k y φ))
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedOneSidedEvaluatorSim c msgLen Φ S S_OT).IsPPT
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  isPPT_vEvalSim false hinLen hΦ hS hc hmsgLen hS_OT

/-- **The composed two-output evaluator simulator is uniform strict PPT** for `composedEncoding`
under polynomial-time `G.inLen`, `Φ.phi`, `c`, `msgLen` and uniform strict-PPT `S`, `S_OT`. -/
theorem isPPT_composedEvaluatorSim (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView (fun (k, y, φ) => S k y φ))
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedEvaluatorSim c msgLen Φ S S_OT).IsPPT
      (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  isPPT_vEvalSim true hinLen hΦ hS hc hmsgLen hS_OT

/-- **The one-sided evaluator reduction is uniform strict PPT** under polynomial-time `G.inLen`,
`G.ev`, `c`, `msgLen` and uniform strict-PPT `samp`, `S_OT`, `Z`. -/
theorem isPPT_composedOneSidedEvaluatorToPrvSim
    {Z : Environment (composedOneSidedFamily G c msgLen OT) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsamp : IsPPTOn encUnary encDesc samp)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encComposedReductionState encDesc)
      (composedOneSidedEvaluatorToPrvSim samp c msgLen S_OT Z) :=
  ⟨isPPT_vEvalToPrvSim_choose false hev hc hsamp hZ,
    isPPT_vEvalToPrvSim_guess false hinLen hc hmsgLen hS_OT hZ⟩

/-- **The two-output evaluator reduction is uniform strict PPT** under polynomial-time `G.inLen`,
`G.ev`, `c`, `msgLen` and uniform strict-PPT `samp`, `S_OT`, `Z`. -/
theorem isPPT_composedEvaluatorToPrvSim
    {Z : Environment (composedFamily G c msgLen OT) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsamp : IsPPTOn encUnary encDesc samp)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encComposedReductionState encDesc) (composedEvaluatorToPrvSim samp c msgLen S_OT Z) :=
  ⟨isPPT_vEvalToPrvSim_choose true hev hc hsamp hZ,
    isPPT_vEvalToPrvSim_guess true hinLen hc hmsgLen hS_OT hZ⟩

private theorem isPPT_vEvalSim_pub (b : Bool)
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView (fun (k, y, φ) => S k y φ))
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vEvalSim c msgLen b Φ S S_OT).IsPPT (vEnc c msgLen b encDesc coinsOT recvOT) := by
  cases b
  · exact isPPT_composedOneSidedEvaluatorSim hinLen hΦ hS hc hmsgLen hS_OT
  · exact isPPT_composedEvaluatorSim hinLen hΦ hS hc hmsgLen hS_OT

private theorem isPPT_vEvalToPrvSim_pub (b : Bool)
    {Z : Environment (vFam c msgLen b OT) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsamp : IsPPTOn encUnary encDesc samp)
    (hS_OT : S_OT.IsPPT (batchOTEncoding c msgLen encDesc coinsOT recvOT))
    (hZ : Z.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encComposedReductionState encDesc) (vEvalToPrvSim b samp S_OT Z) := by
  cases b
  · exact isPPT_composedOneSidedEvaluatorToPrvSim hinLen hev hc hmsgLen hsamp hS_OT hZ
  · exact isPPT_composedEvaluatorToPrvSim hinLen hev hc hmsgLen hsamp hS_OT hZ

end EvalCore

section EvalGameEq

variable (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n)
  (samp : ℕ → ProbComp Desc) (c : ℕ → Params G) (msgLen : ℕ → ℕ)
  (hlabel : G.HasTokenLength n (c n).fn (msgLen n))
  {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ())}
  (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
  (S_OT : SimulatorFamily (batchOTFamily c msgLen OT) {1})

include hproj hcorrect hn samp c msgLen hlabel Φ S S_OT

/-- **Exact two-world (`b : Bool`) game equality for `composedOneSidedEvaluatorToPrvSim`**
(`0 < n`, under `Scheme.HasTokenLength`): `b = true` equals the `S_OT`-simulated fixed-length
`batchOTFamily` ideal game of `oneSidedTransferEnv`, and `b = false` equals the composed ideal game
of `composedOneSidedEvaluatorSim`. -/
theorem eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim
    (Z : Environment (composedOneSidedFamily G c msgLen OT) (fun m => ProbComp.eval (samp m)) {1})
    (b : Bool) :
    ProbComp.eval (prvSimExperiment G Φ n (S n)
        (composedOneSidedEvaluatorToPrvSim samp c msgLen S_OT Z n) b) =
      if b then (batchOTFamily c msgLen OT).idealGame
          (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m)))
          (fun m => ProbComp.eval (samp m)) {1} S_OT (oneSidedTransferEnv G c msgLen OT {1} Z) n
      else (composedOneSidedFamily G c msgLen OT).idealGame
        (fun m _ => oneSidedFunctionality G (c m)) (fun m => ProbComp.eval (samp m)) {1}
        (composedOneSidedEvaluatorSim c msgLen Φ S S_OT) Z n :=
  eval_prvSimExperiment_v false hproj hcorrect hn hlabel samp Φ S Z b

/-- **Exact two-world (`b : Bool`) game equality for `composedEvaluatorToPrvSim`**: two-output twin
of `eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim`. -/
theorem eval_prvSimExperiment_composedEvaluatorToPrvSim
    (Z : Environment (composedFamily G c msgLen OT) (fun m => ProbComp.eval (samp m)) {1})
    (b : Bool) :
    ProbComp.eval (prvSimExperiment G Φ n (S n)
        (composedEvaluatorToPrvSim samp c msgLen S_OT Z n) b) =
      if b then (batchOTFamily c msgLen OT).idealGame
          (fun m _ => batchOTFunctionality (c m).evaluatorLen (BitString (msgLen m)))
          (fun m => ProbComp.eval (samp m)) {1} S_OT (transferEnv G c msgLen OT {1} Z) n
      else (composedFamily G c msgLen OT).idealGame (fun m _ => functionality G (c m))
          (fun m => ProbComp.eval (samp m)) {1} (composedEvaluatorSim c msgLen Φ S S_OT) Z n :=
  eval_prvSimExperiment_v true hproj hcorrect hn hlabel samp Φ S Z b

end EvalGameEq

end Cslib.Crypto.Protocols.MPC.Yao

/-! ### Asymptotic modular hybrid-OT composition steps -/

namespace Cslib.Crypto.Garbling

open Probability Protocols.MPC Protocols.MPC.Yao Turing.MultiTapeTM

variable {Fn Λ : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
  {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}

section GarblingUnivSec

variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
  (hG : G.PrvSimSecureUniversal Φ encFn encΛ) (heff : G.IsEfficient encFn)
  (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
  (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (c : ℕ → Params G)
  (hc : ComputableInPolyTime c encUnary (encParams encFn))
  (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
  (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
  (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (samp : ℕ → ProbComp Desc)
  (encDesc : Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc samp)
  (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)

include hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp coinsOT
  recvOT

private theorem vUniversal_sec (b : Bool) (I : Finset (Fin 2))
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
      (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (vFam c msgLen b OT).SemiHonestSecure W₂ (fun n _ => vFunc b (c n))
      (fun n => ProbComp.eval (samp n)) I (vEnc c msgLen b encDesc coinsOT recvOT) := by
  have hcases : ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by decide
  rcases hcases I with rfl | rfl | rfl | rfl
  · cases b
    · exact composedOneSidedFamily_semiHonestSecure_empty hproj hcorrect heff _ hc msgLen hmsgLen
        hlabel _ _ _ _ _ _ hOT
    · exact composedFamily_semiHonestSecure_empty hproj hcorrect heff _ hc msgLen hmsgLen hlabel _
        _ _ _ _ _ hOT
  · cases b
    · exact composedOneSidedFamily_semiHonestSecure_garbler hproj hcorrect heff _ hc msgLen hmsgLen
        hlabel _ _ _ _ _ _ hOT
    · exact composedFamily_semiHonestSecure_garbler hproj hcorrect heff _ hc msgLen hmsgLen hlabel
        _ _ _ _ _ _ hOT
  · let ⟨S, hSp, hSs⟩ := hG
    let ⟨S_OT, hOp, hOs⟩ := hOT
    exact ⟨vEvalSim c msgLen b Φ S S_OT, isPPT_vEvalSim_pub b heff.inLen hΦ hSp hc hmsgLen hOp,
      fun Z hZ => vEval_negl b hproj hcorrect hlabel W₂ samp Φ S Z
        (hOs _ (isPPT_vEnv c msgLen b {1} heff hc hmsgLen hZ))
        (hSs _ (encComposedReductionState encDesc) _
          (isPPT_vEvalToPrvSim_pub b heff.inLen heff.ev hc hmsgLen hsamp hOp hZ))⟩
  · cases b
    · exact composedOneSidedFamily_semiHonestSecure_univ hproj hcorrect heff _ hc msgLen hmsgLen
        hlabel _ _ _ _ _ _ hOT
    · exact composedFamily_semiHonestSecure_univ hproj hcorrect heff _ hc msgLen hmsgLen hlabel _
        _ _ _ _ _ hOT

/-- Modular hybrid-OT composition step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175,
§4.2, p. 15) and Theorem 14 of [BellareHoangRogaway2012] (ePrint 2012/265, §7.1, p. 35): covers
every static coalition `I` for `composedOneSidedFamily G c msgLen OT` (#6045, #5293), parameterized
by a fixed-length batched-OT family `OT` and its world `W₂`, assuming
`ProtocolFamily.SemiHonestSecure` of `batchOTFamily c msgLen OT` against fixed-length
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` matching `Scheme.HasTokenLength`.
Deviations: novel `Scheme.PrvSimSecureUniversal` (`∃ S ∀ B`), fixed-width `projectiveEncode`
layout, batched (not per-bit) OT, deterministic polynomial-time `(c, msgLen)`, uniform strict-PPT
`samp`, and stand-alone uniform strict-PPT environments. -/
theorem Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure
    (I : Finset (Fin 2))
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
      (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedOneSidedFamily G c msgLen OT).SemiHonestSecure W₂
      (fun n _ => oneSidedFunctionality G (c n)) (fun n => ProbComp.eval (samp n)) I
      (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vUniversal_sec hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp
    coinsOT recvOT false I hOT

/-- Modular hybrid-OT composition step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175,
§4.2, p. 15) and Theorem 14 of [BellareHoangRogaway2012] (ePrint 2012/265, §7.1, p. 35): two-output
twin covering every static coalition `I` for `composedFamily G c msgLen OT` (#6045, #5293),
parameterized by a fixed-length batched-OT family `OT` and its world `W₂`, assuming fixed-length
`batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n))` matching `Scheme.HasTokenLength`.
Deviations: novel `Scheme.PrvSimSecureUniversal` (`∃ S ∀ B`), fixed-width `projectiveEncode`
layout, batched (not per-bit) OT, deterministic polynomial-time `(c, msgLen)`, uniform strict-PPT
`samp`, and stand-alone uniform strict-PPT environments. -/
theorem Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure
    (I : Finset (Fin 2))
    (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
      (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
      (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c msgLen encDesc coinsOT recvOT)) :
    (composedFamily G c msgLen OT).SemiHonestSecure W₂ (fun n _ => functionality G (c n))
      (fun n => ProbComp.eval (samp n)) I (composedEncoding G c msgLen encDesc coinsOT recvOT) :=
  vUniversal_sec hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp
    coinsOT recvOT true I hOT

end GarblingUnivSec

section GarblingExistsEvalSec

variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
  (hG : G.PrvSimSecure Φ encFn encΛ) (heff : G.IsEfficient encFn)
  (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
  (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (c : ℕ → Params G)
  (hc : ComputableInPolyTime c encUnary (encParams encFn))
  (msgLen : ℕ → ℕ) (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
  (hlabel : ∀ n, 0 < n → G.HasTokenLength n (c n).fn (msgLen n))
  (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Query ()) (Coins₂ n d)
    ((batchOTSpec (c n).evaluatorLen (BitString (msgLen n))).Answer ()))
  (W₂ : WorldFamily (batchOTFamily c msgLen OT)) (samp : ℕ → ProbComp Desc)
  (encDesc : Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc samp)
  (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
  (hOT : (batchOTFamily c msgLen OT).SemiHonestSecure W₂
    (fun n _ => batchOTFunctionality (c n).evaluatorLen (BitString (msgLen n)))
    (fun n => ProbComp.eval (samp n)) {1} (batchOTEncoding c msgLen encDesc coinsOT recvOT))

include hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp coinsOT
  recvOT hOT

private theorem exists_sim_vEval (b : Bool)
    (Z : Environment (vFam c msgLen b OT) (fun m => ProbComp.eval (samp m)) {1})
    (hZ : Z.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT)) :
    ∃ S_fam : SimulatorFamily (vFam c msgLen b OT) {1},
      S_fam.IsPPT (vEnc c msgLen b encDesc coinsOT recvOT) ∧
      Negligible fun n => Game.advantage
        ((vFam c msgLen b OT).realGame W₂ (fun m => ProbComp.eval (samp m)) {1} Z n)
        ((vFam c msgLen b OT).idealGame (fun m _ => vFunc b (c m))
          (fun m => ProbComp.eval (samp m)) {1} S_fam Z n) := by
  obtain ⟨S_OT, hOp, hOs⟩ := hOT
  obtain ⟨S, hSp, hSs⟩ := hG _ (encComposedReductionState encDesc) _
    (isPPT_vEvalToPrvSim_pub b heff.inLen heff.ev hc hmsgLen hsamp hOp hZ)
  exact ⟨vEvalSim c msgLen b Φ S S_OT, isPPT_vEvalSim_pub b heff.inLen hΦ hSp hc hmsgLen hOp,
    vEval_negl b hproj hcorrect hlabel W₂ samp Φ S Z
      (hOs _ (isPPT_vEnv c msgLen b {1} heff hc hmsgLen hZ)) hSs⟩

/-- Modular hybrid-OT composition step towards Theorem 14 of [BellareHoangRogaway2012]
(ePrint 2012/265, §7.1, p. 35): standard-quantifier (`∀ Z ∃ S`) corrupted-evaluator composition for
`composedOneSidedFamily G c msgLen OT` (#6045, #5293), parameterized by a fixed-length batched-OT
family `OT` and its world `W₂`, assuming `∃ S_OT ∀ Z` `ProtocolFamily.SemiHonestSecure` of
`batchOTFamily c msgLen OT` against fixed-length `batchOTFunctionality (c n).evaluatorLen
(BitString (msgLen n))` matching `Scheme.HasTokenLength`. Deviations: `S_fam` may depend on `Z`,
fixed-width `projectiveEncode` layout, batched (not per-bit) OT, deterministic polynomial-time
`(c, msgLen)`, uniform strict-PPT `samp`, and stand-alone uniform strict-PPT environments. -/
theorem Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator
    (Z : Environment (composedOneSidedFamily G c msgLen OT) (fun m => ProbComp.eval (samp m)) {1})
    (hZ : Z.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT)) :
    ∃ S_fam : SimulatorFamily (composedOneSidedFamily G c msgLen OT) {1},
      S_fam.IsPPT (composedOneSidedEncoding G c msgLen encDesc coinsOT recvOT) ∧
      Negligible fun n => Game.advantage
        ((composedOneSidedFamily G c msgLen OT).realGame W₂ (fun m => ProbComp.eval (samp m))
          {1} Z n)
        ((composedOneSidedFamily G c msgLen OT).idealGame (fun m _ => oneSidedFunctionality G (c m))
          (fun m => ProbComp.eval (samp m)) {1} S_fam Z n) :=
  exists_sim_vEval hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp
    coinsOT recvOT hOT false Z hZ

/-- Modular hybrid-OT composition step towards Theorem 14 of [BellareHoangRogaway2012]
(ePrint 2012/265, §7.1, p. 35): standard-quantifier (`∀ Z ∃ S`) corrupted-evaluator composition for
two-output `composedFamily G c msgLen OT` (#6045, #5293), parameterized by a fixed-length
batched-OT family `OT` and its world `W₂`, assuming `∃ S_OT ∀ Z` `ProtocolFamily.SemiHonestSecure`
of `batchOTFamily c msgLen OT` against fixed-length `batchOTFunctionality (c n).evaluatorLen
(BitString (msgLen n))` matching `Scheme.HasTokenLength`. Deviations: `S_fam` may depend on `Z`,
fixed-width `projectiveEncode` layout, batched (not per-bit) OT, deterministic polynomial-time
`(c, msgLen)`, uniform strict-PPT `samp`, and stand-alone uniform strict-PPT environments. -/
theorem Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator
    (Z : Environment (composedFamily G c msgLen OT) (fun m => ProbComp.eval (samp m)) {1})
    (hZ : Z.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT)) :
    ∃ S_fam : SimulatorFamily (composedFamily G c msgLen OT) {1},
      S_fam.IsPPT (composedEncoding G c msgLen encDesc coinsOT recvOT) ∧
      Negligible fun n => Game.advantage
        ((composedFamily G c msgLen OT).realGame W₂ (fun m => ProbComp.eval (samp m)) {1} Z n)
        ((composedFamily G c msgLen OT).idealGame (fun m _ => functionality G (c m))
          (fun m => ProbComp.eval (samp m)) {1} S_fam Z n) :=
  exists_sim_vEval hG heff hproj hcorrect hΦ c hc msgLen hmsgLen hlabel OT W₂ samp encDesc hsamp
    coinsOT recvOT hOT true Z hZ

end GarblingExistsEvalSec

end Cslib.Crypto.Garbling
