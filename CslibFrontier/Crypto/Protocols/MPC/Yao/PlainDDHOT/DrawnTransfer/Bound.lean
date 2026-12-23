/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainChallenge
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Yao's protocol in the plain model: concrete drawn-transfer advantage bound

This module defines `Yao.kdfDDHDrawnTransferEnv` and proves the concrete per-parameter corrupted-
evaluator advantage bound `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul` for
the plain-model family `Yao.kdfDDHProbFamily`
(`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Games.lean`), telescoping the hybrids over the
transfers before any absolute value is taken so that the bound features one `prv.sim`, one
key-derivation, and one DDH distinguisher.

Uniform strict-PPT certificates for those reductions are proved in
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/PPT.lean`, and asymptotic security
is assembled in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferEnv`: the environment program of a transfer
  drawn with fair coins.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

variable {Fn Λ : Type} {Gs : Scheme Fn}

namespace DrawnTransfer.Internal

open Turing.MultiTapeTM

private theorem encChooseOut_kdfDDHProbEncoding (Gs : Scheme Fn) (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) :
    encProd (encDPi (kdfDDHProbEncoding Gs F H c).input.enc) encBits =
      encProd (encPi (Index := Fin 2) encBits) encBits :=
  Function.Embedding.ext fun p => by
    simp only [encProd_apply, encDPi_apply, encBits_apply]
    rfl

private theorem isPPTOn_chooseWords {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {setup : ℕ → PMF F.Desc}
    {Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}}
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    IsPPTOn (encSupportedDesc (kdfDDHProbEncoding Gs F H c) setup)
      (encProd (encPi (Index := Fin 2) encBits) encBits)
      fun p => (fun ch => ((fun i : Fin 2 =>
          (kdfDDHProbEncoding Gs F H c).input.rep p.val.1 p.val.2 i (ch.inputs i) :
            Fin 2 → List Bool),
        ch.state)) <$> Z.choose p.val.1 p.val.2 p.property :=
  hZ.choose.congr_enc id (fun _ => rfl) fun _ => by
    rw [encChooseOut_kdfDDHProbEncoding]
    rfl

/-- Off-support stage-1 fallback for `Yao.kdfDDHDrawnTransferEnv`: when `Z` is uniform strict PPT,
decodes the factored total word-level stage-1 extension into `InputChoice` via `BitString.ofList` so
that the induced KDF and DDH distinguishers have a single uniform strict-PPT realization across all
inputs; otherwise returns all-`false` inputs and empty state. Never reached under `setup n`. -/
private noncomputable def kdfDDHOffSupportChoose (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {setup : ℕ → PMF F.Desc}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}) (n : ℕ) (d : F.Desc) :
    ProbComp (InputChoice (kdfDDHProbFamily Gs F H c) n d) :=
  open scoped Classical in
  if hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c) then
    let dec := Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits
    let C := Classical.choose ((isPPTOn_chooseWords hZ).exists_factor
      (words := encProd encUnary F.encDesc) (toWords := Subtype.val) (fun _ => rfl)
      dec.computableInPolyTime dec.decode_enc)
    (fun cw =>
      ⟨Fin.cases (motive := fun i => Input (c n) i)
          (Cslib.BitString.ofList (c n).garblerLen (cw.1 0))
          (fun _ => Cslib.BitString.ofList (c n).evaluatorLen (cw.1 1)),
        cw.2⟩) <$> C (n, d)
  else
    pure ⟨Fin.cases (motive := fun i => Input (c n) i)
      (fun _ => false) (fun _ _ => false), []⟩

/-- Totalized stage-1 choice sampler for `Yao.kdfDDHDrawnTransferEnv`: runs `Z.choose n d hd` on
`hd : d ∈ (setup n).support` and `kdfDDHOffSupportChoose` off-support. -/
noncomputable def kdfDDHChooseTotal (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {setup : ℕ → PMF F.Desc}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}) (n : ℕ) (d : F.Desc) :
    ProbComp (InputChoice (kdfDDHProbFamily Gs F H c) n d) :=
  open scoped Classical in
  if hd : d ∈ (setup n).support then Z.choose n d hd
  else kdfDDHOffSupportChoose F H c Z n d

/-- On supported group descriptions, `kdfDDHChooseTotal` agrees literally with `Z.choose`. -/
theorem kdfDDHChooseTotal_of_mem (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {setup : ℕ → PMF F.Desc}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}) {n : ℕ} {d : F.Desc}
    (hd : d ∈ (setup n).support) :
    kdfDDHChooseTotal F H c Z n d = Z.choose n d hd :=
  dite_eq_left hd

/-- When `Z` is uniform strict PPT, `kdfDDHChooseTotal`'s encoded representation agrees at every
`(n, d)` with a total uniform strict-PPT word sampler `C` normalized via `BitString.ofList`. -/
theorem exists_raw_factor_kdfDDHChooseTotal {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {setup : ℕ → PMF F.Desc}
    {Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}}
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    ∃ C : ℕ × F.Desc → ProbComp ((Fin 2 → List Bool) × List Bool),
      IsPPTOn (encProd encUnary F.encDesc) (encProd (encPi encBits) encBits) C ∧
      ∀ n d,
        ProbComp.eval ((fun ch => ((fun i : Fin 2 =>
            (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i) : Fin 2 → List Bool),
            ch.state)) <$> kdfDDHChooseTotal F H c Z n d) =
          ProbComp.eval ((fun cw =>
            (Fin.cases (motive := fun _ => List Bool)
              (List.ofFn (Cslib.BitString.ofList (c n).garblerLen (cw.1 0)))
              (fun _ => List.ofFn (Cslib.BitString.ofList (c n).evaluatorLen (cw.1 1))),
             cw.2)) <$> C (n, d)) := by
  let dec := Decoder.pair (Decoder.pi (Index := Fin 2) Decoder.bits) Decoder.bits
  let hC_ex := (isPPTOn_chooseWords hZ).exists_factor (words := encProd encUnary F.encDesc)
    (toWords := Subtype.val) (fun _ => rfl) dec.computableInPolyTime dec.decode_enc
  refine ⟨Classical.choose hC_ex, (Classical.choose_spec hC_ex).1, fun n d => ?_⟩
  have hCeq := (Classical.choose_spec hC_ex).2
  by_cases hd : d ∈ (setup n).support
  · simp only [kdfDDHChooseTotal_of_mem F H c Z hd, ← hCeq ⟨(n, d), hd⟩,
      ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun ch => Prod.ext (funext fun (i : Fin 2) => ?_) rfl)
    fin_cases i
    · exact (congrArg List.ofFn (Cslib.BitString.ofList_ofFn (ch.inputs 0))).symm
    · exact (congrArg List.ofFn (Cslib.BitString.ofList_ofFn (ch.inputs 1))).symm
  · simp only [kdfDDHChooseTotal, dite_eq_right hd, kdfDDHOffSupportChoose, dite_eq_left hZ,
      ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.map · _)
      (funext fun cw => Prod.ext (funext fun (i : Fin 2) => by fin_cases i <;> rfl) rfl)

end DrawnTransfer.Internal

/-- **The environment program of a transfer drawn with fair coins**, for `Yao.kdfDDHProbFamily`
with a corrupted evaluator: at the parameter `n` it draws a transfer `j` below `2 ^ L n` with
`L n` fair coins (`ProbComp.sampleBinaryNat`), samples inputs and state via
`DrawnTransfer.Internal.kdfDDHChooseTotal` (running `Z.choose` on `(setup n).support` — matching
`Yao.kdfDDHTransferEnv` there — and falling back off-support to the factored total stage-1
extension when `Z` is PPT), and runs `composeSeqBatchOTRoundEnvProg`. A transfer
`j ≥ (c n).evaluatorLen` challenges nothing: the program then runs the whole protocol and decides.
Uniform strict-PPT certificates for its induced KDF and DDH distinguishers are proved in
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/PPT.lean`
(`isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`). -/
@[expose] noncomputable def kdfDDHDrawnTransferEnv (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    {setup : ℕ → PMF F.Desc}
    (Z : Environment (kdfDDHProbFamily Gs F H c) setup {1}) (L : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))) := do
  let j ← ProbComp.sampleBinaryNat (L n)
  let ch ← DrawnTransfer.Internal.kdfDDHChooseTotal F H c Z n d
  composeSeqBatchOTRoundEnvProg (c n).evaluatorLen (List Bool) (protocol Gs n (c n))
    noOracleWorld
    ((F.kdfMaskedOTProb H n d).compose fun _ => F.ddhOTProbProtocol n d)
    (fun J => composeSim (F.kdfMaskedOTProb H n d) (Sm n d J) (fun _ => S₂ n d))
    {1} ch.inputs (Z.guess n d ch.state) 0 j

/-- Step towards [LindellPinkas2009], Theorem 7 for a corrupted evaluator, not the cited result
(#6045): a concrete per-parameter advantage bound with one `prv.sim`, one key-derivation, and one
DDH distinguisher (paired with uniform strict-PPT certificates `isPPT_kdfDDHProbEnvToPrvSim`,
`isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`, and
`isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`, and lifted to asymptotic security
in `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`).

Let the group description `d` be drawn by the setup program `setup n`, let `Z` be an environment
against the plain-model family `Yao.kdfDDHProbFamily Gs F H c` with a corrupted evaluator, and let
`L n` fair coins index the transfers: `(c n).evaluatorLen ≤ 2 ^ L n`. At every parameter `n ≥ 1`,
when the garbling scheme `Gs` is correct with a projective encoding and tokens of length
`msgLen n` (`Gs.HasTokenLength`), every derived key `H (d, F.encode d r)` has length `msgLen n`
for every group description `d` that the setup program can draw at `n`, and the simulators at the
coalition `{1}` are `Yao.evaluatorSim Gs Φ S n (c n)` for Yao's protocol,
`maskedOTReceiverSimWith` with `F.kdfPadsOfBits`, raw fair-coin pad-exponent bit strings
`F.kdfPadBitsProb`, and a uniform `msgLen n`-bit word for the masked transfer and
`F.ddhOTReceiverSimProb n d` for the DDH transfer, the advantage of `Z` between
`ProtocolFamily.idealGame` with the composed simulator family `Yao.kdfDDHProbSim` and
`ProtocolFamily.realGame` is at most

* the `prv.sim` advantage against `S n` of the one adversary `Yao.kdfDDHProbEnvToPrvSim`, which
  runs the setup program, the choosing stage of `Z` and `composeDistinguisher`, plus
* `2 ^ L n` times the sum of the advantage between `F.kdfIdealGame` and `F.kdfRealGame` of the one
  distinguisher built from `Yao.kdfDDHDrawnTransferEnv … Z L` by `F.padHidingEnv` and
  `F.roundEnvToKDFDistinguisher`, the advantage between `F.ddhRealGame` and `F.ddhRandomGame` of
  the one distinguisher built from it by `F.padTransferEnv` and `F.roundEnvToDDHDistinguisher`, and
  `18 / 2 ^ n`: `4 / 2 ^ n` for the fair-coin exponents of the pads and `14 / 2 ^ n` for those of
  the DDH transfer.

Neither distinguisher depends on a transfer: the program `Yao.kdfDDHDrawnTransferEnv` draws the
transfer itself, and the signed differences of the hybrids over the transfers telescope before the
absolute value is taken. The factor is `2 ^ L n`, not `(c n).evaluatorLen`, because fair coins draw
an exactly uniform index only below a power of two; there is no rounding term, and for
`L n = Nat.clog 2 (c n).evaluatorLen` the factor is below `2 * (c n).evaluatorLen` when there is a
transfer. The setup law of the key-derivation and DDH games is the distribution of the setup
program. Each of the three advantages is the absolute difference of two acceptance probabilities
of one adversary, outside the expectation over the setup, the drawn transfer, the choice of the
environment, the garbler's coins and the earlier transfers. -/
theorem advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1})
    (L : ℕ → ℕ)
    {n : ℕ} (hn : 0 < n)
    (hT₁ : T₁ n {1} = evaluatorSim Gs Φ S n (c n))
    (hSm : ∀ d, Sm n d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (Cslib.BitString.sampleList (msgLen n)))
    (hS₂ : ∀ d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hH : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : Gs.HasTokenLength n (c n).fn (msgLen n))
    (hL : (c n).evaluatorLen ≤ 2 ^ L n) :
    Game.advantage
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n))
          (fun n => ProbComp.eval (setup n)) {1} (kdfDDHProbSim F H c T₁ Sm S₂ {1}) Z n)
        ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld)
          (fun n => ProbComp.eval (setup n)) {1} Z n) ≤
      Experiment.advantage
          (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) false)
          (prvSimExperiment Gs Φ n (S n) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n) true) +
        2 ^ L n *
          (Game.advantage
              (F.kdfIdealGame (fun n => ProbComp.eval (setup n)) msgLen
                (F.roundEnvToKDFDistinguisher H
                  (F.padHidingEnv H F.kdfPadsProb S₂
                    (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n)
              (F.kdfRealGame (fun n => ProbComp.eval (setup n)) H
                (F.roundEnvToKDFDistinguisher H
                  (F.padHidingEnv H F.kdfPadsProb S₂
                    (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n) +
            (Game.advantage
                (F.ddhRealGame (fun n => ProbComp.eval (setup n))
                  (F.roundEnvToDDHDistinguisher
                    (F.padTransferEnv H F.kdfPadsProb S₂
                      (F.castMaskedOTDDHProbRoundEnv (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n)
                (F.ddhRandomGame (fun n => ProbComp.eval (setup n))
                  (F.roundEnvToDDHDistinguisher
                    (F.padTransferEnv H F.kdfPadsProb S₂
                      (F.castMaskedOTDDHProbRoundEnv
                        (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L)))) n) +
              18 / 2 ^ n)) := by
  let mkMasked (d : F.Desc) :=
    maskedOTWith (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)
  let e : ProbComp (Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d) :=
    open scoped Classical in do
      let d ← setup n
      if hd : d ∈ (ProbComp.eval (setup n)).support then
        let ch ← Z.choose n d hd
        return ⟨d, ch⟩
      else
        return ⟨d, ⟨Fin.cases (motive := fun i => Input (c n) i)
          (fun _ => false) (fun _ _ => false), []⟩⟩
  let D_comp (a : Σ d : F.Desc, InputChoice (kdfDDHProbFamily Gs F H c) n d) :=
    composeDistinguisher (protocol Gs n (c n))
      (fun _ J => composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
        (seqBatchOTSim (c n).evaluatorLen (List Bool) J)
        (fun _ J => composeSim (mkMasked a.1) (Sm n a.1 J) (fun _ => S₂ n a.1)))
      {1} a.2.inputs (Z.guess n a.1 a.2.state)
  have h := (advantage_bind_compose_seqBatchOT_maskedOTWith_le_add_mul_roundGame
    ((ProbComp.eval e).map Sum.inr) (c n).evaluatorLen (fun _ => protocol Gs n (c n))
    (C := fun _ => List Bool × List Bool)
    (fun a => F.kdfMask H a.1) (fun a => F.kdfMask H a.1) (fun a => F.kdfPadsOfBits a.1)
    (fun a => F.kdfPadBitsProb n a.1) (fun _ => noOracleWorld) (fun a => F.ddhOTProbProtocol n a.1)
    (fun a => Sm n a.1) (fun a => S₂ n a.1) (fun _ => functionality Gs (c n)) (fun _ => T₁ n)
    (fun _ => {1}) (fun a => a.2.inputs) (fun a => Z.guess n a.1 a.2.state) 1
    (fun _ => le_rfl) (L n) hL)
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr, Finset.sum_range_one, hT₁] at h
  have hideal := bind_idealJoint_evaluatorSim_eq_prvSimExperiment n (c n) Φ S e
    (fun a => a.2.inputs) D_comp
  simp only [ProbComp.eval_bind] at hideal
  have hp0 := eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n false
  have hp1 := eval_prvSimExperiment_kdfDDHProbEnvToPrvSim F setup H c Φ (S n) Sm S₂ Z n true
  simp only [PrimeOrderGroupFamily.kdfMaskedOTProb] at hp0 hp1
  rw [hideal, bind_realJoint_protocol_evaluator_eq_prvSimExperiment hproj hcorrect hn (c n) Φ S e
      (fun a => a.2.inputs) D_comp, ← hp0, ← hp1] at h
  have he_bind (K : (d : F.Desc) → InputChoice (kdfDDHProbFamily Gs F H c) n d → Game) :
      ((ProbComp.eval (setup n)).bind fun d => open scoped Classical in
        if hd : d ∈ (ProbComp.eval (setup n)).support then
          (ProbComp.eval (Z.choose n d hd)).bind (K d)
        else PMF.pure false) =
      (ProbComp.eval e).bind fun a => K a.1 a.2 := by
    simp only [e, pmf_norm]
    refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte, pmf_norm]
  simp only [ProtocolFamily.idealGame, ProtocolFamily.realGame, kdfDDHProbSim, kdfDDHProbFamily,
    hT₁, Experiment.advantage, he_bind]
  simp only [PrimeOrderGroupFamily.kdfMaskedOTProb]
  have hE (d : F.Desc) {c'}
      (hc' : Sum.inr c' ∈ (ProbComp.eval (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L n d)).support) :
      c'.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c'.query 1 : List Bool).length = msgLen n := by
    simp only [kdfDDHDrawnTransferEnv, pmf_norm,
      PMF.mem_support_bind_iff, eval_composeSeqBatchOTRoundEnvProg] at hc'
    obtain ⟨_, -, ch, -, hc'⟩ := hc'
    exact coalition_length_of_mem_support_composeSeqBatchOTRoundEnv _ _ _ _ _ _ _ _ _ _ _
      (msgLen n) (fun r hr => forallChallenge_protocol_evaluator n (c n) (msgLen n) ch.inputs r
        (length_transferQueries_garbler hlabel ch.inputs r hr)) hc'
  have hA := F.advantage_bind_padHiding_le_kdf_bit (fun n => ProbComp.eval (setup n)) H msgLen n
    (Sm n) hSm S₂ hH (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) fun d _ _ hc' => hE d hc'
  have hB := F.advantage_bind_padTransfer_le_ddh_bit (fun n => ProbComp.eval (setup n)) H n
    S₂ hS₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L) fun d _ hc' => (hE d hc').1
  have hRound (Φ : (d : F.Desc) → _ → Game) :
      (ProbComp.eval (setup n)).bind (fun d =>
        (ProbComp.eval (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L n d)).bind (Φ d)) =
      (ProbComp.eval (ProbComp.sampleBinaryNat (L n))).bind (fun j =>
        (ProbComp.eval e).bind fun a =>
          (composeSeqBatchOTRoundEnv (c n).evaluatorLen (List Bool) (protocol Gs n (c n))
            noOracleWorld ((mkMasked a.1).compose fun _ => F.ddhOTProbProtocol n a.1)
            (fun J => composeSim (mkMasked a.1) (Sm n a.1 J) (fun _ => S₂ n a.1))
            {1} a.2.inputs (Z.guess n a.1 a.2.state) 0 j).bind (Φ a.1)) := by
    simp only [e, pmf_norm]
    rw [PMF.bind_comm (ProbComp.eval (ProbComp.sampleBinaryNat (L n)))]
    refine PMF.bind_congr_on_support (ProbComp.eval (setup n)) _ _ fun d hd => ?_
    simp only [mkMasked, kdfDDHDrawnTransferEnv, PrimeOrderGroupFamily.kdfMaskedOTProb,
      DrawnTransfer.Internal.kdfDDHChooseTotal_of_mem F H c Z hd, hd, ↓reduceDIte,
      eval_composeSeqBatchOTRoundEnvProg, pmf_norm]
  simp only [hRound, PrimeOrderGroupFamily.kdfMaskedOTProb] at hA hB
  refine h.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
  refine (add_le_add hA hB).trans_eq ?_
  rw [add_right_comm, add_assoc, add_assoc, ← add_div, show (14 : ℝ≥0) + 4 = 18 by norm_num]

end Cslib.Crypto.Protocols.MPC.Yao
