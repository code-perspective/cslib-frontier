/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridChallenge
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.KDF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# One masked transfer over the fair-coin DDH transfer under a sampled setup: the library games

The hybrid argument for an outer protocol over sequential masked transfers over a pad transfer
(`CslibFrontier/Crypto/Protocols/MPC/MaskedOT/Mixture.lean`) leaves, for every transfer, two
advantages of one environment that stops at a challenged masked transfer: the *pad-hiding* term,
between the ideal and the real game of `maskedOT` with the ideal pad transfer against
`composeDistinguisher`, and the *pad-transfer* term, between the ideal and the real game of the pad
transfer. This module bounds both by games of the library, for the key-derivation mask
`F.kdfMask H d` over the groups of a `PrimeOrderGroupFamily` `F`, with the sender's pads drawn
with fair-coin exponents (`F.kdfPadsProb n d`) and the pad transfer run by the fair-coin DDH
transfer `F.ddhOTProbProtocol n d`, when the group description `d` is drawn from a setup law
`setup n` and the environment is a program `E n d : ProbComp _`.

* `F.advantage_bind_kdfPadsProb_le`: the fair-coin pads are within `2 / 2 ^ n` of the exactly
  uniform pads `F.kdfPads d` against every test.
* `F.advantage_bind_padHiding_le_kdf`: the pad-hiding term is at most the advantage of the one
  distinguisher `F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)` between
  `F.kdfIdealGame` and `F.kdfRealGame` under `setup`, the games of `F.SecureKDF`, plus
  `4 / 2 ^ n` for the fair-coin exponents of the pads in the two games.
* `F.advantage_bind_padTransfer_le_ddh`: for any sampler of the pads, the pad-transfer term is at
  most the advantage of the one distinguisher
  `F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)` between `F.ddhRealGame` and
  `F.ddhRandomGame` under `setup`, the games of `F.DDH`, plus `14 / 2 ^ n`.
* `F.isPPTOn_kdfPadsProb`, `F.isPPT_padHidingEnv`, `F.isPPT_padTransferEnv`: uniform strict-PPT
  certificates for the fair-coin pad sampler and for both composed distinguishers on any uniform
  strict-PPT two-stage round environment `E : F.MaskedOTDDHProbRoundEnv`.
* `SecureKDF.negligible_bind_padHiding` and `DDH.negligible_bind_padTransfer`: asymptotic
  negligibility corollaries applying `F.SecureKDF` and `F.DDH` through those certificates.

In both bounds the absolute value of the game advantage is outside the expectation over the setup
and the environment, and the distinguisher runs the environment itself; the additive terms are
statistical.

This is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] (#6045, criterion 2), not that theorem; it is original bookkeeping and no cited
statement is claimed.

## What is not proved

* No plain-model `ProtocolFamily.SemiHonestSecure` theorem for Yao's protocol over
  `F.ddhOTProbProtocol` is proved here: wiring `Yao.kdfDDHDrawnTransferEnv` into
  `F.MaskedOTDDHProbRoundEnv.IsPPT` remains open (#6045).
* The hypotheses on the environment are about the challenges in its support: for the concrete
  bounds the corrupted slots are the receiver `{1}`, and for the pad-hiding term every
  receiver-corrupting challenge has a receiver output of length `msgLen n`.
  `Composition.ForallChallenge` supplies them for the environments of the hybrid argument.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.kdfPadBitsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kdfPadsOfBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kdfPadsProb`: raw fair-coin pad-exponent bit strings and the
  corresponding group-element pads.
* `Cslib.Crypto.PrimeOrderGroupFamily.kdfMaskedOTProb`: raw fair-coin-tape masked transfer
  retaining unreduced pad-exponent bit strings in the sender's `PartyView.coins`.
* `Cslib.Crypto.PrimeOrderGroupFamily.castMaskedOTDDHProbRoundEnv`: receiver-coalition reindexing
  from raw sender coin types to `MaskedOTCoins (F.Carrier d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.padHidingEnv`: an environment of the masked transfer over the
  DDH transfer, as an environment of `maskedOT` with the ideal pad transfer.
* `Cslib.Crypto.PrimeOrderGroupFamily.padTransferEnv`: the same environment followed by the masked
  transfer up to its pad transfer, as an environment of the DDH transfer.
* `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.toRoundEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.IsPPT`: two-stage stateful round
  environments of `maskedOT` composed over `F.ddhOTProbProtocol` and their uniform strict-PPT
  predicate.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_kdfPadsProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_kdfPadsProb`
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_padHiding_le_kdf`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_padHiding_le_kdf_bit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_padHidingEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SecureKDF.negligible_bind_padHiding`
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_padTransfer_le_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_padTransfer_le_ddh_bit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_padTransferEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_bind_padTransfer`

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Games 10.6 and 11.3, as formalized by `ddhRealGame`,
  `ddhRandomGame`, `kdfRealGame` and `kdfIdealGame`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- Raw fair-coin pad-exponent bit strings at security parameter `n` and group parameters `d`:
two independent raw fair-coin bit strings drawn by `F.sampleExpBits n d` (each of length
`n + (encNat (F.order d)).length`), retained verbatim in the sender's `PartyView.coins` of
`F.kdfMaskedOTProb`. -/
@[expose] noncomputable def kdfPadBitsProb (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let b₀ ← F.sampleExpBits n d
  let b₁ ← F.sampleExpBits n d
  return (b₀, b₁)

/-- Project raw fair-coin pad-exponent bit strings `(b₀, b₁)` to the pair of group-element pads
`((binaryValue b₀ : ZMod (F.order d)) • g, (binaryValue b₁ : ZMod (F.order d)) • g)`. -/
@[expose] def kdfPadsOfBits (d : F.Desc) : List Bool × List Bool → F.Carrier d × F.Carrier d
  | (b₀, b₁) =>
    ((Cslib.BitString.binaryValue b₀ : ZMod (F.order d)) • F.generator d,
      (Cslib.BitString.binaryValue b₁ : ZMod (F.order d)) • F.generator d)

/-- The sender's pads at group parameters `d` with fair-coin exponents: `c₀ • g` and `c₁ • g` for
the generator `g` and the residues `c₀, c₁ : ZMod (F.order d)` of two independent raw fair-coin bit
strings drawn by `F.sampleExpBits n d`. They are within `2 / 2 ^ n` of the exactly uniform pads
`F.kdfPads d` (`advantage_bind_kdfPadsProb_le`). -/
@[expose] noncomputable def kdfPadsProb (n : ℕ) (d : F.Desc) :
    ProbComp (F.Carrier d × F.Carrier d) :=
  F.kdfPadsOfBits d <$> F.kdfPadBitsProb n d

/-- The raw fair-coin-tape masked transfer for key derivation `H` at security parameter `n` and
group parameters `d`: the sender draws `F.kdfPadBitsProb n d` and retains the unreduced bit
strings `(b₀, b₁)` in `PartyView.coins`, computing `F.kdfPadsOfBits d` inside the sender's step. -/
@[expose] noncomputable def kdfMaskedOTProb (H : F.Desc × List Bool → List Bool) (n : ℕ)
    (d : F.Desc) :
    Protocol 2 (otSpec (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))
      (OTIn (List Bool)) MaskedOTBitCoins (OTOut (List Bool)) :=
  maskedOTWith (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)

/-- Reindex a receiver-corrupting (`{1}`) round environment of `maskedOTWith` over
`F.ddhOTProbProtocol` from raw sender coin type `C d` to `MaskedOTCoins (F.Carrier d)`, replacing
non-`{1}` challenges by `Sum.inl false`. Since party `1`'s outer coins are `Unit` in both types,
every receiver-corrupting game is preserved identically. -/
@[expose] noncomputable def castMaskedOTDDHProbRoundEnv {C : F.Desc → Type}
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoinsWith (C d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) :=
  (Sum.elim Sum.inl fun c =>
    if h : c.coalition = ({1} : Finset (Fin 2)) then
      Sum.inr
        { op := c.op
          coalition := {1}
          query := c.query
          guess := fun p => c.guess (fun s =>
            have hs : s.val = 1 := Finset.mem_singleton.mp (h ▸ s.property)
            hs.symm ▸ maskedOTComposedReceiverViewCast
              (hs ▸ p.1 ⟨s.val, h ▸ s.property⟩), p.2) }
    else Sum.inl false) <$> E n d

/-- Replacing the fair-coin pads `F.kdfPadsProb n d` by the exactly uniform pads `F.kdfPads d`
changes `Game.advantage` by at most `2 / 2 ^ n`: `1 / 2 ^ n` for each exponent
(`advantage_bind_sampleExpBits_le`). -/
theorem advantage_bind_kdfPadsProb_le (n : ℕ) (d : F.Desc)
    (k : F.Carrier d × F.Carrier d → Game) :
    Game.advantage ((ProbComp.eval (F.kdfPadsProb n d)).bind k)
      ((ProbComp.eval (F.kdfPads d)).bind k) ≤ 2 / 2 ^ n := by
  have h₁ := F.advantage_bind_sampleExpBits_le n d fun c₀ =>
    (ProbComp.eval (F.sampleExpBits n d)).bind fun b₁ =>
      k (c₀ • F.generator d,
        (Cslib.BitString.binaryValue b₁ : ZMod (F.order d)) • F.generator d)
  have h₂ := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun c₀ =>
    F.advantage_bind_sampleExpBits_le n d fun c₁ => k (c₀ • F.generator d, c₁ • F.generator d)
  simp only [kdfPadsProb, kdfPadBitsProb, kdfPadsOfBits, kdfPads, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
        (Game.advantage_triangle _ _ _).trans (add_le_add h₁ h₂)
    _ = 2 / 2 ^ n := by rw [← add_div, one_add_one_eq_two]

/-- **The pad-hiding environment.** An environment `E n d` that stops at a challenged masked
transfer over the DDH transfer becomes an environment of `maskedOT` with the ideal pad transfer:
the challenge keeps its corrupted slots and queries, and its guessing stage becomes
`composeDistinguisher`, which simulates the pad transfer with `S₂ n d` and runs the given guess.
The sender's pads are drawn by `samplePads n d`. -/
@[expose] noncomputable def padHidingEnv (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))) :=
  (Sum.map id fun c =>
    { op := c.op
      coalition := c.coalition
      query := c.query
      guess := composeDistinguisher (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
        (fun _ => S₂ n d) c.coalition c.query c.guess }) <$> E n d

/-- **The pad-transfer environment.** An environment `E n d` that stops at a challenged masked
transfer over the DDH transfer, followed by the masked transfer up to its pad transfer
(`composeRoundEnvProg` of `maskedOT` at hop `0`: it samples the sender's pads with
`samplePads n d`), is an environment of the DDH transfer: it stops at the challenged pad transfer,
and its guessing stage simulates the rest of the masked transfer and runs the given guess. -/
@[expose] noncomputable def padTransferEnv (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) :=
  E n d >>= Sum.elim (fun b => pure (Sum.inl b)) fun c =>
    composeRoundEnvProg (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
      (otWorld (F.Carrier d))
      (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
      (fun _ => S₂ n d) c.coalition c.query c.guess 0

/-- Step towards [LindellPinkas2009], Theorem 7, not the cited result (#6045): concrete bound at a
fixed security parameter; no efficiency hypothesis on `E` is required here (`isPPT_padHidingEnv`
and `SecureKDF.negligible_bind_padHiding` certify the distinguisher and apply `F.SecureKDF` for a
uniform strict-PPT two-stage `E : F.MaskedOTDDHProbRoundEnv`).

Let the group description `d` be drawn from `setup n` and let `E n d` be an environment program
whose challenges, at every `d` that `setup n` can draw, are masked transfers with the corrupted
slots `{1}` and a receiver's output of length `msgLen n`. When every key derived at such a `d` has
length `msgLen n`, the sender's pads are the
fair-coin pads `F.kdfPadsProb n d` and the simulator of `maskedOT` for the receiver is
`maskedOTReceiverSim` with these pads and a uniform `msgLen n`-bit word, the advantage of the
environment between the ideal and the real game of `maskedOT` with the key-derivation mask and the
ideal pad transfer, against `composeDistinguisher`, is at most the advantage of the one
distinguisher `F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)` between
`F.kdfIdealGame setup msgLen` and `F.kdfRealGame setup H`, plus `4 / 2 ^ n`: `2 / 2 ^ n` in each
of the two games for replacing the fair-coin exponents of the pads by the exactly uniform ones of
the key-derivation games. Both absolute values of the game advantages are outside the expectation
over the setup and the environment. -/
theorem advantage_bind_padHiding_le_kdf (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (ProbComp.eval (idealJoint (otFunctionality (List Bool)) c.coalition
            (Sm d c.coalition) c.query)).bind fun r =>
              ProbComp.eval (composeDistinguisher
                (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
                c.coalition c.query c.guess r)))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          ((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).realJoint
            (otWorld (F.Carrier d)) c.coalition c.query).bind fun r =>
              ProbComp.eval (composeDistinguisher
                (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
                c.coalition c.query c.guess r))) ≤
      Game.advantage
          (F.kdfIdealGame setup msgLen
            (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)) n)
          (F.kdfRealGame setup H
            (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E)) n) +
        4 / 2 ^ n := by
  have hE' : ∀ d ∈ (setup n).support, ∀ c',
      Sum.inr c' ∈ (ProbComp.eval (F.padHidingEnv H F.kdfPadsProb S₂ E n d)).support →
        c'.coalition = ({1} : Finset (Fin 2)) ∧
          (otOutputs (M := List Bool) c'.query 1 : List Bool).length = msgLen n := by
    rintro d hd c' hc'
    rw [padHidingEnv, ProbComp.eval_map, PMF.support_map] at hc'
    rcases hc' with ⟨_ | c, hz, ⟨⟩⟩
    exact hE d hd c hz
  have h := F.advantage_bind_roundGame_kdfMaskedOT_le_kdf setup H msgLen n
    (fun d => F.kdfPadsProb n d) (fun d k => F.advantage_bind_kdfPadsProb_le n d k) Sm hSm
    (F.padHidingEnv H F.kdfPadsProb S₂ E) hH hE'
  rw [← add_div, show (2 : ℝ≥0) + 2 = 4 by norm_num] at h
  refine le_of_eq_of_le ?_ h
  simp only [padHidingEnv, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg₂ Game.advantage ?_ ?_ <;>
    exact congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun z => by
      cases z <;> rfl))

/-- Step towards [LindellPinkas2009], Theorem 7, not the cited result (#6045): concrete bound at a
fixed security parameter; no efficiency hypothesis on `E` is required here (`isPPT_padTransferEnv`
and `DDH.negligible_bind_padTransfer` certify the distinguisher and apply `F.DDH` for a uniform
strict-PPT two-stage `E : F.MaskedOTDDHProbRoundEnv`).

Let the group description `d` be drawn from `setup n` and let `E n d` be an environment program
whose challenges are masked transfers with the corrupted slots `{1}`, and let the sender's pads be
drawn by any sampler `samplePads n d`. When the simulator of the DDH transfer for the receiver is
`F.ddhOTReceiverSimProb n d`, the advantage of the environment that runs `E n d` and then the
masked transfer up to its pad transfer, between the ideal and the real game of the pad transfer
run by `F.ddhOTProbProtocol n d`, is at most the advantage of the one distinguisher
`F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)` between `F.ddhRealGame` and
`F.ddhRandomGame` under `setup`, plus `14 / 2 ^ n` for the bit-string exponents. Every absolute
value is outside the expectation over the setup and the environment. -/
theorem advantage_bind_padTransfer_le_ddh (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d)) (n : ℕ)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (hE : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2))) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun op J q =>
                ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q))))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q))) ≤
      Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)) n)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E)) n) +
        14 / 2 ^ n := by
  have heval (d : F.Desc) : ProbComp.eval (F.padTransferEnv H samplePads S₂ E n d) =
      (ProbComp.eval (E n d)).bind (Sum.elim (fun b => PMF.pure (Sum.inl b)) fun c =>
        composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂ n d) c.coalition c.query c.guess 0) := by
    rw [padTransferEnv, ProbComp.eval_bind]
    refine congrArg _ (funext fun z => ?_)
    cases z with
    | inl b => exact ProbComp.eval_pure _
    | inr c =>
      exact eval_composeRoundEnvProg (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
        (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
        (fun _ J q => Protocol.eval_realJointProg _ _ J q) (fun _ => S₂ n d) c.coalition c.query
        c.guess 0
  have hsupp : ∀ d c, Sum.inr c ∈ (ProbComp.eval (F.padTransferEnv H samplePads S₂ E n d)).support →
      c.coalition = {1} := by
    rintro d c hc
    rw [heval, PMF.mem_support_bind_iff] at hc
    rcases hc with ⟨b | c₀, hz, hzc⟩
    · simp at hzc
    · rw [Sum.elim_inr] at hzc
      refine ForallChallenge.of_mem_support_composeRoundEnv
        (Q := fun _ J _ => J = ({1} : Finset (Fin 2))) _ _ _ _ _ _ _ _ _ (fun c₁ _ => ?_) hzc
      refine ⟨?_, fun _ => trivial⟩
      rw [hE d c₀ hz]
      exact Finset.ext fun _ => mem_subCoalition
  simpa only [heval, bind_elim_bind_roundGame] using
    F.advantage_bind_roundGame_ddhOTProb_le setup n (S₂ n) hS₂
      (F.padTransferEnv H samplePads S₂ E) hsupp

private theorem mem_support_castMaskedOTDDHProbRoundEnv
    {E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool))))}
    {n : ℕ} {d : F.Desc} {c'}
    (hc' : Sum.inr c' ∈ (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv E n d)).support) :
    c'.coalition = ({1} : Finset (Fin 2)) ∧
      ∃ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support ∧ c.query = c'.query := by
  rw [castMaskedOTDDHProbRoundEnv, ProbComp.eval_map, PMF.support_map] at hc'
  rcases hc' with ⟨_ | c, hz, hEq⟩
  · exact absurd hEq (by simp)
  · simp only [Sum.elim_inr] at hEq
    split at hEq
    · obtain rfl := Sum.inr.inj hEq
      exact ⟨rfl, c, hz, rfl⟩
    · exact absurd hEq (by simp)

/-- Pad-hiding reduction bound for the raw fair-coin-tape masked transfer `F.kdfMaskedOTProb`:
reduces via `F.castMaskedOTDDHProbRoundEnv` to `F.advantage_bind_padHiding_le_kdf`. -/
theorem advantage_bind_padHiding_le_kdf_bit (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      MaskedOTBitCoins (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSimWith (F.kdfMask H d) (F.kdfPadsOfBits d)
      (F.kdfPadBitsProb n d) (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (ProbComp.eval (idealJoint (otFunctionality (List Bool)) c.coalition
            (Sm d c.coalition) c.query)).bind fun r =>
              ProbComp.eval (composeDistinguisher (F.kdfMaskedOTProb H n d) (fun _ => S₂ n d)
                c.coalition c.query c.guess r)))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          ((F.kdfMaskedOTProb H n d).realJoint (otWorld (F.Carrier d)) c.coalition c.query).bind
            fun r => ProbComp.eval (composeDistinguisher (F.kdfMaskedOTProb H n d) (fun _ => S₂ n d)
              c.coalition c.query c.guess r))) ≤
      Game.advantage
          (F.kdfIdealGame setup msgLen (F.roundEnvToKDFDistinguisher H
            (F.padHidingEnv H F.kdfPadsProb S₂ (F.castMaskedOTDDHProbRoundEnv E))) n)
          (F.kdfRealGame setup H (F.roundEnvToKDFDistinguisher H
            (F.padHidingEnv H F.kdfPadsProb S₂ (F.castMaskedOTDDHProbRoundEnv E))) n) +
        4 / 2 ^ n := by
  let SmP : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J := fun d J =>
    if h : J = {1} then h ▸ maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n))
    else fun xI _ => pure fun i =>
      match i.val, xI i with
      | 0, m => maskedOTSenderView m (F.generator d, F.generator d)
      | 1, σ => maskedOTReceiverView σ (F.generator d) ([], [])
  have hE' : ∀ d ∈ (setup n).support, ∀ c',
      Sum.inr c' ∈ (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv E n d)).support →
        c'.coalition = ({1} : Finset (Fin 2)) ∧
          (otOutputs (M := List Bool) c'.query 1 : List Bool).length = msgLen n :=
    fun d hd c' hc' =>
      let ⟨hJ, c, hc, hq⟩ := F.mem_support_castMaskedOTDDHProbRoundEnv hc'
      ⟨hJ, hq ▸ (hE d hd c hc).2⟩
  have h := F.advantage_bind_padHiding_le_kdf setup H msgLen n SmP
    (fun _ => dite_eq_left rfl) S₂ hH (F.castMaskedOTDDHProbRoundEnv E) hE'
  refine le_of_eq_of_le ?_ h
  refine congrArg₂ Game.advantage ?_ ?_ <;>
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  · rw [castMaskedOTDDHProbRoundEnv, ProbComp.eval_map, PMF.bind_map]
    refine PMF.bind_congr_on_support (ProbComp.eval (E n d)) _ _ fun z hz => ?_
    rcases z with b | ⟨op, J, q, g⟩
    · rfl
    · obtain rfl : J = {1} := (hE d hd _ hz).1
      simp only [Function.comp_apply, Sum.elim_inr, ↓reduceDIte, hSm d, SmP, kdfMaskedOTProb,
        kdfPadsProb]
      exact bind_idealJoint_maskedOTWith_receiver_composeDistinguisher (F.kdfMask H d)
        (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d)
        (Cslib.BitString.sampleList (msgLen n)) (S₂ n d) q g
  · rw [castMaskedOTDDHProbRoundEnv, ProbComp.eval_map, PMF.bind_map]
    refine PMF.bind_congr_on_support (ProbComp.eval (E n d)) _ _ fun z hz => ?_
    rcases z with b | ⟨op, J, q, g⟩
    · rfl
    · obtain rfl : J = {1} := (hE d hd _ hz).1
      simp only [Function.comp_apply, Sum.elim_inr, ↓reduceDIte, kdfMaskedOTProb, kdfPadsProb]
      exact bind_realJoint_maskedOTWith_receiver_composeDistinguisher (F.kdfMask H d)
        (F.kdfMask H d) (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d) (S₂ n d) q g

/-- Pad-transfer DDH reduction bound for the raw fair-coin-tape masked transfer `F.kdfMaskedOTProb`:
reduces via `F.castMaskedOTDDHProbRoundEnv` to `F.advantage_bind_padTransfer_le_ddh`. -/
theorem advantage_bind_padTransfer_le_ddh_bit (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (n : ℕ)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        MaskedOTBitCoins (maskedOTSchedule (F.Carrier d) (List Bool)))))
    (hE : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2))) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (F.kdfMaskedOTProb H n d)
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun op J q =>
                ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q))))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (F.kdfMaskedOTProb H n d)
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q))) ≤
      Game.advantage
          (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
            (F.padTransferEnv H F.kdfPadsProb S₂ (F.castMaskedOTDDHProbRoundEnv E))) n)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
            (F.padTransferEnv H F.kdfPadsProb S₂ (F.castMaskedOTDDHProbRoundEnv E))) n) +
        14 / 2 ^ n := by
  have hE' : ∀ d c', Sum.inr c' ∈ (ProbComp.eval (F.castMaskedOTDDHProbRoundEnv E n d)).support →
      c'.coalition = ({1} : Finset (Fin 2)) := fun _ _ hc' =>
    (F.mem_support_castMaskedOTDDHProbRoundEnv hc').1
  have h := F.advantage_bind_padTransfer_le_ddh setup H F.kdfPadsProb n S₂ hS₂
    (F.castMaskedOTDDHProbRoundEnv E) hE'
  refine le_of_eq_of_le ?_ h
  refine congrArg₂ Game.advantage ?_ ?_ <;>
    refine PMF.bind_congr_on_support (setup n) _ _ fun d _ => ?_ <;>
    · rw [castMaskedOTDDHProbRoundEnv, ProbComp.eval_map, PMF.bind_map]
      refine PMF.bind_congr_on_support (ProbComp.eval (E n d)) _ _ fun z hz => ?_
      rcases z with b | ⟨op, J, q, g⟩
      · rfl
      · obtain rfl : J = {1} := hE d _ hz
        simp only [Function.comp_apply, Sum.elim_inr, ↓reduceDIte, kdfMaskedOTProb, kdfPadsProb]
        exact bind_composeRoundEnv_maskedOTWith_receiver_roundGame (F.kdfMask H d) (F.kdfMask H d)
          (F.kdfPadsOfBits d) (F.kdfPadBitsProb n d) noOracleWorld (F.ddhOTProbProtocol n d)
          (S₂ n d) q g _

/-! ### Uniform strict-PPT certificates and asymptotic bounds -/

open Turing.MultiTapeTM in
/-- Sampling the fair-coin pads `F.kdfPadsProb n d` and encoding both group elements is uniform
strict PPT whenever `n` and `d` are computable in polynomial time. -/
theorem isPPTOn_kdfPadsProb {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc (encProd encBits encBits) fun a =>
      (fun r => (F.encode (d a) r.1, F.encode (d a) r.2)) <$> F.kdfPadsProb (n a) (d a) := by
  have hprog : IsPPTOn enc (encProd encBits encBits) (fun a => do
      let b₀ ← F.sampleExpBits (n a) (d a)
      let b₁ ← F.sampleExpBits (n a) (d a)
      pure (F.encode (d a) ((BitString.binaryValue b₀ : ZMod (F.order (d a))) • F.generator (d a)),
        F.encode (d a)
          ((BitString.binaryValue b₁ : ZMod (F.order (d a))) • F.generator (d a)))) := by
    have _ := F.isPPTOn_sampleExpBits hn hd
    realize_ppt
  exact hprog.congr fun a => by
    simp only [kdfPadsProb, kdfPadBitsProb, kdfPadsOfBits, pmf_norm]

/-- A two-stage stateful round environment for `maskedOT` composed over `F.ddhOTProbProtocol` with
bit-string values: `choose n d` either decides a bit (`.inl b`) or pauses at a challenged transfer
with a saved state word (`.inr ch`), and `guess n d state r` finishes a receiver-corrupting (`{1}`)
challenge from the saved state, the corrupted receiver's composed view tuple, and both parties'
outputs. -/
structure MaskedOTDDHProbRoundEnv where
  /-- First stage: decide a bit or emit a paused challenge and saved state word. -/
  choose : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ MaskedOTChallengeChoice)
  /-- Second stage on a receiver-corrupting (`{1}`) challenge: guess a bit from the saved state,
  the corrupted receiver's composed view tuple, and both parties' outputs. -/
  guess : (n : ℕ) → (d : F.Desc) → List Bool →
    ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool))
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool))) i) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool

variable {F} in
/-- The `Composition.RoundChallenge`-valued environment induced by a two-stage
`MaskedOTDDHProbRoundEnv`. Non-receiver coalitions default to `pure false`. -/
@[expose] def MaskedOTDDHProbRoundEnv.toRoundEnv (E : F.MaskedOTDDHProbRoundEnv)
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) :=
  (Sum.map id fun ch =>
    { op := ()
      coalition := ch.coalition
      query := ch.query
      guess := fun r =>
        if h : ch.coalition = ({1} : Finset (Fin 2)) then
          E.guess n d ch.state (fun s => r.1 ⟨s.val, h.symm ▸ s.property⟩, r.2)
        else pure false }) <$> E.choose n d

variable {F} in
open Turing.MultiTapeTM in
/-- A two-stage round environment of `maskedOT` over `F.ddhOTProbProtocol` is uniform strict PPT
when its first stage is uniform strict PPT on `(1ⁿ, d)` and its receiver-challenge guessing stage
is uniform strict PPT on `encMaskedOTDDHProbGuessInput F encBits`. -/
structure MaskedOTDDHProbRoundEnv.IsPPT (E : F.MaskedOTDDHProbRoundEnv) : Prop where
  /-- The first stage is uniform strict PPT on `(1ⁿ, d)`. -/
  choose : IsPPTOn (encProd encUnary F.encDesc) (encSum encBool encMaskedOTChallengeChoice)
    fun p => E.choose p.1 p.2
  /-- The receiver-challenge guessing stage is uniform strict PPT on
  `encMaskedOTDDHProbGuessInput F encBits`. -/
  guess : IsPPTOn (encMaskedOTDDHProbGuessInput F encBits) encBool
    fun y => E.guess y.secParam y.desc y.state
      (singletonView y.view,
        Fin.cases (motive := fun i => OTOut (List Bool) i) () (fun _ => y.output))

/-- Assemble a corrupted receiver's composed view of `maskedOT` over `ddhOTProbProtocol` from its
receiver view `v₁` of `maskedOT` and its simulated receiver view `v_ddh` of `ddhOTProbProtocol`. -/
private def composeReceiverView (d : F.Desc)
    (v₁ : PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool)) 1)
    (v_ddh : PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) 1) :
    PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) 1 :=
  let (u, w, reply, _) := v_ddh.received
  let (_, msg, _) := v₁.received
  { input := v₁.input
    coins := ((), (fun s hs => (show s = 1 from hs) ▸ v_ddh.coins, ()))
    received := (u, w, reply, msg, ()) }

/-- Build a singleton-receiver `OTIn` family from a choice bit `σ`. -/
private def otInSingleton1 {M : Type} (σ : Bool) (s : ({1} : Finset (Fin 2))) : OTIn M s.val :=
  @Eq.rec (Fin 2) 1 (fun j _ => OTIn M j) σ s.val (Finset.mem_singleton.mp s.property).symm

/-- Build a singleton-receiver `OTOut` family from a receiver output `m`. -/
private def otOutSingleton1 {M : Type} (m : M) (s : ({1} : Finset (Fin 2))) : OTOut M s.val :=
  @Eq.rec (Fin 2) 1 (fun j _ => OTOut M j) m s.val (Finset.mem_singleton.mp s.property).symm

variable {F} in
/-- Filter `E.choose n d` to receiver-corrupting (`{1}`) challenges, replacing non-receiver
challenges by `Sum.inl false`. Since `E.toRoundEnv` already replaces non-`{1}` guessing stages by
`pure false`, this preserves every pad-hiding and pad-transfer game identically. -/
private def MaskedOTDDHProbRoundEnv.toReceiverRoundEnv (E : F.MaskedOTDDHProbRoundEnv)
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) :=
  (Sum.elim Sum.inl fun ch =>
    if ch.coalition = ({1} : Finset (Fin 2)) then
      Sum.inr
        { op := ()
          coalition := {1}
          query := ch.query
          guess := E.guess n d ch.state }
    else Sum.inl false) <$> E.choose n d

variable {F} in
/-- On a receiver-corrupting challenge (`ch.coalition = {1}`), the `RoundChallenge` emitted by
`E.toRoundEnv` equals the canonical `{1}` challenge with guessing stage `E.guess n d ch.state`. -/
private theorem MaskedOTDDHProbRoundEnv.roundChallenge_eq (E : F.MaskedOTDDHProbRoundEnv)
    (n : ℕ) (d : F.Desc) (ch : MaskedOTChallengeChoice)
    (hc : ch.coalition = ({1} : Finset (Fin 2))) :
    ({ op := ()
       coalition := ch.coalition
       query := ch.query
       guess := fun r =>
         if h : ch.coalition = ({1} : Finset (Fin 2)) then
           E.guess n d ch.state (fun s => r.1 ⟨s.val, h.symm ▸ s.property⟩, r.2)
         else pure false } : RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) =
    { op := ()
      coalition := {1}
      query := ch.query
      guess := E.guess n d ch.state } := by
  have hK : ∀ (K : Finset (Fin 2)) (h : K = ({1} : Finset (Fin 2))),
      ({ op := ()
         coalition := K
         query := ch.query
         guess := fun r =>
           if h' : K = ({1} : Finset (Fin 2)) then
             E.guess n d ch.state (fun s => r.1 ⟨s.val, h'.symm ▸ s.property⟩, r.2)
           else pure false } : RoundChallenge (spec₁ := otSpec (List Bool))
        (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
        (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))) =
      { op := ()
        coalition := {1}
        query := ch.query
        guess := E.guess n d ch.state } := by
    rintro K rfl
    simp only [↓reduceDIte]
  exact hK ch.coalition hc

variable {F} in
/-- Binding `E.toRoundEnv n d` into any continuation `f` that maps non-receiver (`coalition ≠ {1}`)
`pure false`-guessing challenges to `f (Sum.inl false)` equals binding `E.toReceiverRoundEnv n d`
into `f`. -/
private theorem MaskedOTDDHProbRoundEnv.eval_toRoundEnv_bind {β : Type}
    (E : F.MaskedOTDDHProbRoundEnv) (n : ℕ) (d : F.Desc)
    (f : Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (fun _ => Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool))) → PMF β)
    (hf : ∀ ch : MaskedOTChallengeChoice, ch.coalition ≠ ({1} : Finset (Fin 2)) →
      f (Sum.inr
        { op := ()
          coalition := ch.coalition
          query := ch.query
          guess := fun _ => pure false }) = f (Sum.inl false)) :
    (ProbComp.eval (E.toRoundEnv n d)).bind f =
      (ProbComp.eval (E.toReceiverRoundEnv n d)).bind f := by
  simp only [toRoundEnv, toReceiverRoundEnv, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => rfl
  | inr ch =>
    dsimp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    by_cases hc : ch.coalition = ({1} : Finset (Fin 2))
    · rw [E.roundChallenge_eq n d ch hc]
      simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      simpa only [hc, ↓reduceDIte] using hf ch hc

/-- The two-stage `MaskedOTRoundEnv` obtained from `E : F.MaskedOTDDHProbRoundEnv` by expanding
each receiver-corrupting challenge with the pad-transfer simulator `S₂_recv`. -/
private noncomputable def padHidingRoundEnv
    (S₂_recv : SimulatorFamily F.ddhOTProbFamily {1})
    (E : F.MaskedOTDDHProbRoundEnv) : F.MaskedOTRoundEnv where
  choose := E.choose
  guess n d st r := do
    let v₁ := r.1 ⟨1, Finset.mem_singleton_self 1⟩
    let v_sub ← S₂_recv n d
      (otInSingleton1 v₁.input)
      (otOutSingleton1 (v₁.received.1 1 rfl))
    E.guess n d st
      (singletonView (F.composeReceiverView d v₁ (v_sub ⟨1, Finset.mem_singleton_self 1⟩)), r.2)

open Turing.MultiTapeTM in
/-- `padHidingRoundEnv` is uniform strict PPT whenever `S₂_recv` and `E` are. -/
private theorem isPPT_padHidingRoundEnv
    {S₂_recv : SimulatorFamily F.ddhOTProbFamily {1}}
    (hS₂ : S₂_recv.IsPPT F.ddhOTEncoding)
    {E : F.MaskedOTDDHProbRoundEnv} (hE : E.IsPPT) :
    (F.padHidingRoundEnv S₂_recv E).IsPPT where
  choose := hE.choose
  guess := by
    obtain ⟨W, hW, hWeq⟩ :=
      hE.guess.exists_bool_factor (encMaskedOTDDHProbGuessInput_apply F encBits)
    let encG := F.encMaskedOTReceiverGuessInput
    let encV := encDPi fun i : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc i
    have hvw := (encMaskedOTReceiverGuessInput_views_polyTime F .id').of_enc_eq
      (encD := encMaskedOTReceiverViewWords)
      (g := fun y : F.MaskedOTReceiverGuessInput =>
        F.maskedOTReceiverViewWords y.desc (y.views ⟨1, Finset.mem_singleton_self 1⟩)) fun _ => rfl
    let toSimInput (y : F.MaskedOTReceiverGuessInput) : SimInput F.ddhOTProbFamily {1} :=
      ⟨y.secParam, y.desc, otInSingleton1 (y.views ⟨1, Finset.mem_singleton_self 1⟩).input,
        otOutSingleton1 ((y.views ⟨1, Finset.mem_singleton_self 1⟩).received.1 1 rfl)⟩
    have hsim := hS₂.preprocess <| encSimInput_mk_polyTime F.ddhOTEncoding
      (encMaskedOTReceiverGuessInput_secParam_polyTime F .id')
      (encMaskedOTReceiverGuessInput_desc_polyTime F .id')
      (((ComputableInPolyTime.pi fun _ : ({1} : Finset (Fin 2)) =>
          (encMaskedOTReceiverViewWords_choiceBit_polyTime hvw).encoding_comp).encoding_comp)
        |>.of_enc_eq fun y =>
          F.ddhOTEncoding.input.encCoalition_singleton y.secParam y.desc 1 (toSimInput y).inputs)
      (((ComputableInPolyTime.pi fun _ : ({1} : Finset (Fin 2)) =>
          encMaskedOTReceiverViewWords_pad_polyTime hvw).encoding_comp).of_enc_eq fun y =>
        F.ddhOTEncoding.output.encCoalition_singleton y.secParam y.desc 1 (toSimInput y).outputs)
    have _ : ComputableInPolyTime (fun p : F.MaskedOTReceiverGuessInput ×
          ((i : ({1} : Finset (Fin 2))) → DDHOTViewWords i) =>
          (p.2 ⟨1, Finset.mem_singleton_self 1⟩ : DDHOTReceiverViewWords))
        (encProd encG encV) encDDHOTReceiverViewWords :=
      (ComputableInPolyTime.dpi_apply (fun i : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc i)
        ⟨1, Finset.mem_singleton_self 1⟩).comp (ComputableInPolyTime.snd encG encV)
    have _ := hvw.comp (ComputableInPolyTime.fst encG encV)
    have _ := ((encMaskedOTReceiverGuessInput_outputs_polyTime F .id').comp
      (ComputableInPolyTime.fst encG encV)).of_enc_eq (encD := encBits)
      (g := fun p : F.MaskedOTReceiverGuessInput ×
        ((i : ({1} : Finset (Fin 2))) → DDHOTViewWords i) => p.1.outputs 1) fun _ => rfl
    have hcont : IsPPTOn (encProd encG encV) encBool (fun p =>
        let vw := F.maskedOTReceiverViewWords p.1.desc (p.1.views ⟨1, Finset.mem_singleton_self 1⟩)
        let pv : DDHOTReceiverViewWords := p.2 ⟨1, Finset.mem_singleton_self 1⟩
        W (p.1.secParam, p.1.desc, p.1.state, encMaskedOTDDHProbReceiverViewWords
          ⟨⟨vw.choiceBit, pv.coinBits, pv.firstMessage, pv.ephemeral₀, pv.body₀, pv.ephemeral₁,
            pv.body₁⟩, vw.message₀, vw.message₁⟩, p.1.outputs 1)) :=
      hW.preprocess (by realize_ppt)
    refine (hsim.bind_pair hcont).congr fun y => ?_
    simp only [padHidingRoundEnv, toSimInput, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    have heq := hWeq ⟨y.secParam, y.desc, y.state,
      F.composeReceiverView y.desc (y.views ⟨1, Finset.mem_singleton_self 1⟩)
        (v_sub ⟨1, Finset.mem_singleton_self 1⟩), y.outputs 1⟩
    rw [show Fin.cases (motive := fun i => OTOut (List Bool) i) () (fun _ => y.outputs 1) =
        y.outputs from funext fun i => by fin_cases i <;> rfl] at heq
    exact congrArg ProbComp.eval heq.symm

/-- `roundEnvToKDFDistinguisher` on `padHidingEnv` is invariant under replacing `E.toRoundEnv` by
`E.toReceiverRoundEnv`. -/
private theorem eval_roundEnvToKDFDistinguisher_padHidingEnv_eq
    (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : F.MaskedOTDDHProbRoundEnv) (k : F.KDFInput) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H samplePads S₂ E.toRoundEnv) k.secParam k.groupParameters
      k.leftPublic k.rightPublic k.key) =
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H samplePads S₂ E.toReceiverRoundEnv) k.secParam k.groupParameters
      k.leftPublic k.rightPublic k.key) := by
  simp only [roundEnvToKDFDistinguisher, padHidingEnv, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map]
  exact E.eval_toRoundEnv_bind k.secParam k.groupParameters _ fun ch hc => by
    simp only [Function.comp_apply, Sum.map_inr, Sum.map_inl, hc, ↓reduceDIte, id]

open Turing.MultiTapeTM in
/-- **Uniform strict-PPT certificate for `padHidingEnv`:** when the key-derivation function `H` is
polynomial time, the receiver branch of `S₂` is a uniform strict-PPT simulator for
`F.ddhOTEncoding` (for example `F.ddhOTReceiverSimProb`), and `E : F.MaskedOTDDHProbRoundEnv` is
uniform strict PPT, the key-derivation distinguisher
`F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E.toRoundEnv)` is uniform strict
PPT (`KDFDistinguisher.IsPPT`). No hypothesis is required on `samplePads` or on `S₂` at coalitions
other than `{1}`. -/
theorem isPPT_padHidingEnv {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : SimulatorFamily.IsPPT (P := F.ddhOTProbFamily) F.ddhOTEncoding
      (fun n d => S₂ n d {1}))
    {E : F.MaskedOTDDHProbRoundEnv} (hE : E.IsPPT) :
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H samplePads S₂ E.toRoundEnv)).IsPPT := by
  refine (F.isPPT_roundEnvToKDFDistinguisher hH
    (F.isPPT_padHidingRoundEnv hS₂ hE)).congr fun k => ?_
  rw [F.eval_roundEnvToKDFDistinguisher_padHidingEnv_eq H samplePads S₂ E k]
  simp only [roundEnvToKDFDistinguisher, padHidingEnv, MaskedOTRoundEnv.toRoundEnv,
    MaskedOTDDHProbRoundEnv.toReceiverRoundEnv, padHidingRoundEnv, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => rfl
  | inr ch =>
    dsimp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    by_cases hc : ch.coalition = ({1} : Finset (Fin 2))
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Sum.map_inr, maskedOTPadTest, composeDistinguisher,
        maskedOT, maskedOTWith, expandSimSteps, pmf_norm]
      have hsub : ({1} : Finset (Fin 2)) =
          subCoalition (Function.Embedding.refl (Fin 2)) ({1} : Finset (Fin 2)) :=
        (Finset.ext fun _ => mem_subCoalition).symm
      have hbind {J₁ J₂ : Finset (Fin 2)} (hJ : J₁ = J₂) {q₁ o₁ q₂ o₂}
          {f₁ : _ → PMF Bool} {f₂ : _ → PMF Bool}
          (hq : ∀ s : J₁, q₁ s = q₂ ⟨s.val, hJ ▸ s.property⟩)
          (ho : ∀ s : J₁, o₁ s = o₂ ⟨s.val, hJ ▸ s.property⟩)
          (hf : ∀ v, f₁ v = f₂ fun s => v ⟨s.val, hJ.symm ▸ s.property⟩) :
          (ProbComp.eval (S₂ k.secParam k.groupParameters J₁ q₁ o₁)).bind f₁ =
            (ProbComp.eval (S₂ k.secParam k.groupParameters J₂ q₂ o₂)).bind f₂ := by
        subst hJ
        rw [show q₁ = q₂ from funext hq, show o₁ = o₂ from funext ho, show f₁ = f₂ from funext hf]
      refine hbind hsub
        (fun ⟨s, hs⟩ => by
          obtain rfl := Finset.mem_singleton.mp hs
          rfl)
        (fun ⟨s, hs⟩ => by
          obtain rfl := Finset.mem_singleton.mp hs
          rfl)
        (fun v_sub => congrArg (fun x => ProbComp.eval
          (E.guess k.secParam k.groupParameters ch.state (x, otOutputs ch.query)))
          (funext fun ⟨i, hi⟩ => ?_))
      obtain rfl := Finset.mem_singleton.mp hi
      exact PartyView.ext rfl
        (Prod.ext rfl (Prod.ext (funext fun t => funext fun ht => by
          obtain rfl : t = 1 := ht
          rfl) rfl))
        (Prod.ext (Round.received_message_ext fun _ => rfl)
          (Prod.ext (Round.received_message_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _)
            (Prod.ext (Round.received_message_ext fun _ => rfl)
              (Prod.ext (Round.received_message_ext fun _ => rfl) rfl))))
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Sum.map_inl, id]

open Turing.MultiTapeTM in
/-- Under `F.SecureKDF setup H msgLen`, for a polynomial-time key-derivation function `H`, a uniform
strict-PPT pad-transfer receiver simulator `S₂ · · {1}` (such as `F.ddhOTReceiverSimProb`), and a
uniform strict-PPT two-stage round environment `E : F.MaskedOTDDHProbRoundEnv` whose
receiver-corrupting (`{1}`) challenges have receiver outputs of length `msgLen n`, the fair-coin
pad-hiding advantage is negligible. Step toward [LindellPinkas2009], Theorem 7 (#6045), not the
cited result. -/
theorem SecureKDF.negligible_bind_padHiding {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hKDF : F.SecureKDF setup H msgLen)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList (msgLen n)))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : SimulatorFamily.IsPPT (P := F.ddhOTProbFamily) F.ddhOTEncoding
      (fun n d => S₂ n d {1}))
    (hH_len : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    {E : F.MaskedOTDDHProbRoundEnv} (hE_ppt : E.IsPPT)
    (hE_supp : ∀ n, ∀ d ∈ (setup n).support, ∀ ch,
      Sum.inr ch ∈ (ProbComp.eval (E.choose n d)).support →
      ch.coalition = ({1} : Finset (Fin 2)) →
      (if ch.choiceBit then ch.message₁ else ch.message₀).length = msgLen n) :
    Negligible fun n =>
      Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
          (ProbComp.eval (idealJoint (otFunctionality (List Bool)) c.coalition
            (Sm n d c.coalition) c.query)).bind fun r =>
              ProbComp.eval (composeDistinguisher
                (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
                c.coalition c.query c.guess r)))
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
          ((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).realJoint
            (otWorld (F.Carrier d)) c.coalition c.query).bind fun r =>
              ProbComp.eval (composeDistinguisher
                (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
                c.coalition c.query c.guess r))) := by
  have hkdf := hKDF
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E.toReceiverRoundEnv))
    ((F.isPPT_padHidingEnv hH_pt F.kdfPadsProb S₂ hS₂ hE_ppt).congr
      (F.eval_roundEnvToKDFDistinguisher_padHidingEnv_eq H F.kdfPadsProb S₂ E))
  have hcomp (n : ℕ) (d : F.Desc)
      (W : (J : Finset (Fin 2)) → ((i : Fin 2) → OTIn (List Bool) i) →
        PMF (((i : J) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
          ((i : Fin 2) → OTOut (List Bool) i))) :
      (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
        (W c.coalition c.query).bind fun r =>
          ProbComp.eval (composeDistinguisher
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
            c.coalition c.query c.guess r)) =
      (ProbComp.eval (E.toReceiverRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
        (W c.coalition c.query).bind fun r =>
          ProbComp.eval (composeDistinguisher
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)) (fun _ => S₂ n d)
            c.coalition c.query c.guess r)) :=
    E.eval_toRoundEnv_bind n d _ fun _ _ => by
      simp only [Sum.elim_inr, Sum.elim_inl, composeDistinguisher, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_const]
  have hle (n : ℕ) :=
    (congrArg₂ Game.advantage
        (congrArg (PMF.bind (setup n)) (funext fun d => hcomp n d fun J q =>
          ProbComp.eval (idealJoint (otFunctionality (List Bool)) J (Sm n d J) q)))
        (congrArg (PMF.bind (setup n)) (funext fun d => hcomp n d fun J q =>
          (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).realJoint
            (otWorld (F.Carrier d)) J q))).trans_le <|
      (F.advantage_bind_padHiding_le_kdf setup H msgLen n (Sm n) (hSm n) S₂
        (hH_len n) E.toReceiverRoundEnv fun d hd c hc => by
          rw [MaskedOTDDHProbRoundEnv.toReceiverRoundEnv, ProbComp.eval_map, PMF.support_map] at hc
          rcases hc with ⟨_ | ch, hch, hEq⟩
          · exact absurd hEq (by simp)
          · simp only [Sum.elim_inr] at hEq
            split at hEq
            · rename_i hcoal
              obtain rfl := Sum.inr.inj hEq
              exact ⟨rfl, hE_supp n d hd ch hch hcoal⟩
            · exact absurd hEq (by simp)).trans_eq (by rw [Game.advantage_comm])
  negligible using hle

/-- `roundEnvToDDHDistinguisher` on `padTransferEnv` is invariant under replacing `E.toRoundEnv`
by `E.toReceiverRoundEnv`. -/
private theorem eval_roundEnvToDDHDistinguisher_padTransferEnv_eq
    (H : F.Desc × List Bool → List Bool)
    (samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (E : F.MaskedOTDDHProbRoundEnv) (x : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H samplePads S₂ E.toRoundEnv) x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) =
    ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H samplePads S₂ E.toReceiverRoundEnv) x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared) := by
  have hsub : ∀ K : Finset (Fin 2), subCoalition (Function.Embedding.refl (Fin 2)) K = K :=
    fun _ => Finset.ext fun _ => mem_subCoalition
  simp only [roundEnvToDDHDistinguisher, padTransferEnv, ProbComp.eval_bind, PMF.bind_bind]
  exact E.eval_toRoundEnv_bind x.secParam x.groupParameters _ fun ch hc => by
    simp only [Sum.elim_inr, Sum.elim_inl, composeRoundEnvProg, maskedOT, maskedOTWith,
      roundEnvProg, hsub, hc, ↓reduceDIte, pmf_norm, PMF.bind_const]

open Turing.MultiTapeTM in
/-- **Uniform strict-PPT certificate for `padTransferEnv`:** when the key-derivation function `H` is
polynomial time, the pad sampler `samplePads` is uniform strict PPT (for example `F.kdfPadsProb`
via `F.isPPTOn_kdfPadsProb`), and `E : F.MaskedOTDDHProbRoundEnv` is uniform strict PPT, the DDH
distinguisher `F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E.toRoundEnv)` is
uniform strict PPT (`DDHDistinguisher.IsPPT`). No hypothesis is required on `S₂`, because
`maskedOT` has no oracle round after the pad transfer so `S₂` is never invoked. -/
theorem isPPT_padTransferEnv {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d)}
    (hsamp : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      fun p => (fun r => (F.encode p.2 r.1, F.encode p.2 r.2)) <$> samplePads p.1 p.2)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    {E : F.MaskedOTDDHProbRoundEnv} (hE : E.IsPPT) :
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E.toRoundEnv)).IsPPT := by
  let encP := encProd F.encDDHInput encMaskedOTChallengeChoice
  let γ := Σ p : F.DDHInput × MaskedOTChallengeChoice,
    F.Carrier p.1.groupParameters × F.Carrier p.1.groupParameters
  let toWord : γ → (F.DDHInput × MaskedOTChallengeChoice) × (List Bool × List Bool) :=
    fun ⟨⟨x, ch⟩, r, s⟩ => ((x, ch), F.encode x.groupParameters r, F.encode x.groupParameters s)
  let encγ : γ ↪ List Bool :=
    { toFun a := encProd encP (encProd encBits encBits) (toWord a)
      inj' := fun ⟨⟨x₁, ch₁⟩, r₁, s₁⟩ ⟨⟨x₂, ch₂⟩, r₂, s₂⟩ h => by
        rcases Prod.mk.inj ((encProd encP (encProd encBits encBits)).injective h) with ⟨hp, hr⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hr with ⟨hr₁, hr₂⟩
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (F.encode_injective _ hr₁)
          (F.encode_injective _ hr₂))) }
  have hto := (ComputableInPolyTime.id' (encIn := encγ)).of_enc_eq
    (g := toWord) (encD := encProd encP (encProd encBits encBits)) fun _ => rfl
  have hch := hto.fst'.snd'
  have hmask : ComputableInPolyTime
      (fun p : F.MaskedOTPadInput (List Bool) => F.kdfMask H p.desc p.pad p.msg)
      (encMaskedOTPadInput F encBits) encBits := by
    realize_ppt [kdfMask]
  have hdist := F.isPPTOn_maskedOTToDDHProbDistinguisher (enc := encγ) (encM := encBits)
    (mask := F.kdfMask H) (unmask := F.kdfMask H) (x := fun ⟨⟨x, _⟩, _⟩ => x)
    (fun ⟨⟨x, _⟩, _⟩ => S₂ x.secParam x.groupParameters)
    (inputs := fun ⟨⟨_, ch⟩, _⟩ => ch.query)
    (coins := fun ⟨⟨x, _⟩, pads⟩ =>
      Fin.cons (α := MaskedOTCoins (F.Carrier x.groupParameters)) pads fun _ => ())
    (state := fun ⟨⟨_, ch⟩, _⟩ => ch.state)
    hto.fst'.fst' (encMaskedOTChallengeChoice_message₀_polyTime hch)
    (encMaskedOTChallengeChoice_message₁_polyTime hch)
    (encMaskedOTChallengeChoice_choiceBit_polyTime hch)
    hto.snd'.fst' hto.snd'.snd' (encMaskedOTChallengeChoice_state_polyTime hch)
    hmask hmask hE.guess
  obtain ⟨W, hW, hWeq⟩ := hdist.exists_bool_factor (words := encProd encP (encProd encBits encBits))
    (toWords := toWord) fun _ => rfl
  have hchoose := hE.choose.preprocess
    (prepare := fun x : F.DDHInput => (x.secParam, x.groupParameters)) (by realize_ppt)
  have hpads := hsamp.preprocess (input := encP)
    (prepare := fun p : F.DDHInput × MaskedOTChallengeChoice =>
      (p.1.secParam, p.1.groupParameters)) (by realize_ppt)
  have hflag : ComputableInPolyTime (fun p : F.DDHInput × MaskedOTChallengeChoice =>
      decide ((if p.2.corruptSender then false else p.2.corruptReceiver) = true)) encP encBool := by
    realize_ppt
  refine (hchoose.bind_pair (IsPPTOn.sumElimSnd
    (ComputableInPolyTime.snd F.encDDHInput encBool).isPPTOn
    (IsPPTOn.ite hflag (hpads.bind_pair hW)
      (ComputableInPolyTime.const false).isPPTOn))).congr fun x => ?_
  rw [F.eval_roundEnvToDDHDistinguisher_padTransferEnv_eq H samplePads S₂ E x]
  simp only [roundEnvToDDHDistinguisher, padTransferEnv, MaskedOTDDHProbRoundEnv.toReceiverRoundEnv,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => simp only [Sum.elim_inl, pmf_norm]
  | inr ch =>
    by_cases hc : ch.coalition = ({1} : Finset (Fin 2))
    · obtain ⟨hcs, hcr⟩ := ch.coalition_eq_receiver_iff.mp hc
      have hsub : subCoalition (Function.Embedding.refl (Fin 2)) ({1} : Finset (Fin 2)) = {1} :=
        Finset.ext fun _ => mem_subCoalition
      simp only [Sum.elim_inr, hc, ↓reduceIte, hcs, hcr, Bool.false_eq_true,
        composeRoundEnvProg, maskedOT, maskedOTWith, roundEnvProg, hsub, ↓reduceDIte, pmf_norm]
      have hpi : ProbComp.eval (OracleComp.pi (Fin.cases
          (motive := fun i => ProbComp (MaskedOTCoins (F.Carrier x.groupParameters) i))
          (samplePads x.secParam x.groupParameters) (fun _ => pure ()))) =
          (ProbComp.eval (samplePads x.secParam x.groupParameters)).bind fun pads =>
            PMF.pure (Fin.cons (α := MaskedOTCoins (F.Carrier x.groupParameters))
              pads (fun _ => ())) := by
        rw [OracleComp.pi_succ, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun pads => (ProbComp.eval_map _ _).trans <|
          (congrArg (PMF.map (Fin.cons pads)) (ProbComp.eval_pi_pure
            (α := fun i : Fin 1 => MaskedOTCoins (F.Carrier x.groupParameters) i.succ) _)).trans
            (PMF.pure_map (f := Fin.cons pads) _))
      rw [hpi, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun pads => ?_)
      rw [PMF.pure_bind, ← hWeq ⟨(x, ch), pads⟩]
      dsimp only [maskedOTToDDHProbDistinguisher, maskedOTTransferDistinguisher]
      refine congrArg ProbComp.eval (congrArg (fun g => F.ddhOTProbReduction _ _ _ g _ _ _)
        (funext fun r => congrArg (fun g => roundDistinguisher _ _ _ _ _ g _)
          (funext fun res => congrArg (E.guess x.secParam x.groupParameters ch.state)
            (Prod.ext (funext fun ⟨i, hi⟩ => by
                obtain rfl := Finset.mem_singleton.mp hi
                rfl)
              (funext fun i => by fin_cases i <;> rfl)))))
    · have hflag_false : (if ch.corruptSender then false else ch.corruptReceiver) = false :=
        Bool.eq_false_iff.mpr fun h => hc (ch.coalition_eq_receiver_iff.mpr (by
          cases hcs : ch.corruptSender <;> simp_all))
      simp only [Sum.elim_inr, hc, ↓reduceIte, hflag_false, Bool.false_eq_true, Sum.elim_inl,
        pmf_norm]

open Turing.MultiTapeTM in
/-- Under `F.DDH setup`, for a polynomial-time key-derivation function `H`, a uniform strict-PPT
pad sampler `samplePads` (such as `F.kdfPadsProb` via `F.isPPTOn_kdfPadsProb`), and any uniform
strict-PPT two-stage round environment `E : F.MaskedOTDDHProbRoundEnv`, the pad-transfer advantage
is negligible when `S₂ n d {1} = F.ddhOTReceiverSimProb n d`. Step toward [LindellPinkas2009],
Theorem 7 (#6045), not the cited result. -/
theorem DDH.negligible_bind_padTransfer {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {samplePads : (n : ℕ) → (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d)}
    (hsamp : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      fun p => (fun r => (F.encode p.2 r.1, F.encode p.2 r.2)) <$> samplePads p.1 p.2)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    {E : F.MaskedOTDDHProbRoundEnv} (hE_ppt : E.IsPPT) :
    Negligible fun n =>
      Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun op J q =>
                ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (S₂ n d J) q))))
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
          (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
            (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
            (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind
              (roundGame fun _ J q => (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q))) := by
  have hB := hDDH
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H samplePads S₂ E.toReceiverRoundEnv))
    ((F.isPPT_padTransferEnv hH hsamp S₂ hE_ppt).congr
      (F.eval_roundEnvToDDHDistinguisher_padTransferEnv_eq H samplePads S₂ E))
  have hround : ∀ (n : ℕ) (d : F.Desc)
      (W : (op : Unit) → (J : Finset (Fin 2)) →
        ((i : Fin 2) → OTIn (F.Carrier d) i) →
        PMF (((i : J) → PartyView (OTIn (F.Carrier d))
            (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i) ×
          ((i : Fin 2) → OTOut (F.Carrier d) i))),
      (ProbComp.eval (E.toRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
        (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind (roundGame W)) =
      (ProbComp.eval (E.toReceiverRoundEnv n d)).bind (Sum.elim PMF.pure fun c =>
        (composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads n d))
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂ n d) c.coalition c.query c.guess 0).bind (roundGame W)) := fun n d W =>
    E.eval_toRoundEnv_bind n d _ fun _ _ => by
      simp only [Sum.elim_inr, Sum.elim_inl, composeRoundEnv, maskedOT, maskedOTWith, roundEnv,
        roundGame, roundDistinguisher, kernelProg, pmf_norm, PMF.bind_const]
  simp only [hround]
  negligible using fun n => F.advantage_bind_padTransfer_le_ddh setup H samplePads n S₂ (hS₂ n)
    E.toReceiverRoundEnv fun d c hc => by
      rw [MaskedOTDDHProbRoundEnv.toReceiverRoundEnv, ProbComp.eval_map, PMF.support_map] at hc
      rcases hc with ⟨_ | ch, _, hEq⟩
      · exact absurd hEq (by simp)
      · simp only [Sum.elim_inr] at hEq
        split at hEq
        · obtain rfl := Sum.inr.inj hEq
          rfl
        · exact absurd hEq (by simp)

open Turing.MultiTapeTM in
/-- Non-vacuity witness for `MaskedOTDDHProbRoundEnv.IsPPT`, `isPPT_padHidingEnv`,
`isPPT_padTransferEnv`, `SecureKDF.negligible_bind_padHiding`, and
`DDH.negligible_bind_padTransfer` using an input-reading environment across security parameters
`n` and group parameters `d`. -/
private example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hKDF : F.SecureKDF setup (fun p => List.replicate 1 (p.2.headD false)) (fun _ => 1))
    (hDDH : F.DDH setup)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim
      (F.kdfMask (fun p => List.replicate 1 (p.2.headD false)) d) (F.kdfPadsProb n d)
      (Cslib.BitString.sampleList 1))
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    let H : F.Desc × List Bool → List Bool := fun p => [p.2.headD false]
    let E : F.MaskedOTDDHProbRoundEnv :=
      { choose := fun n d =>
          let b := (F.encDesc d).headD false
          pure (.inr ⟨false, true, [b], [!b], decide (n % 2 = 1), [b]⟩)
        guess := fun _ _ st r =>
          let out : List Bool := r.2 1
          pure (out == st) }
    E.IsPPT ∧
    (F.roundEnvToKDFDistinguisher H (F.padHidingEnv H F.kdfPadsProb S₂ E.toRoundEnv)).IsPPT ∧
    (F.roundEnvToDDHDistinguisher (F.padTransferEnv H F.kdfPadsProb S₂ E.toRoundEnv)).IsPPT := by
  let H : F.Desc × List Bool → List Bool := fun p => [p.2.headD false]
  let E : F.MaskedOTDDHProbRoundEnv :=
    { choose := fun n d =>
        let b := (F.encDesc d).headD false
        pure (.inr ⟨false, true, [b], [!b], decide (n % 2 = 1), [b]⟩)
      guess := fun _ _ st r =>
        let out : List Bool := r.2 1
        pure (out == st) }
  have hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits := by
    realize_ppt [H]
  have hE : E.IsPPT :=
    { choose := by realize_ppt [E]
      guess := by
        have h1 : ComputableInPolyTime
            (fun y : F.MaskedOTDDHProbGuessInput (List Bool) => y.output == y.state)
            (encMaskedOTDDHProbGuessInput F encBits) encBool := by
          realize_ppt
        exact h1.isPPTOn }
  have hS₂_ppt : SimulatorFamily.IsPPT (P := F.ddhOTProbFamily) F.ddhOTEncoding
      (fun n d => S₂ n d {1}) := by
    have heq : (fun n d => S₂ n d {1}) = F.ddhOTReceiverSimProb :=
      funext fun n => funext fun d => hS₂ n d
    rw [heq]
    exact F.isPPT_ddhOTReceiverSimProb
  have hsamp := F.isPPTOn_kdfPadsProb (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := SecureKDF.negligible_bind_padHiding hKDF hH Sm hSm S₂ hS₂_ppt
    (fun _ _ _ _ => rfl) hE (fun n d _ ch hch _ => by
      rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hch
      obtain rfl := Sum.inr.inj hch
      cases decide (n % 2 = 1) <;> rfl)
  have _ := DDH.negligible_bind_padTransfer hDDH hH hsamp S₂ hS₂ hE
  exact ⟨hE, F.isPPT_padHidingEnv hH F.kdfPadsProb S₂ hS₂_ppt hE,
    F.isPPT_padTransferEnv hH hsamp S₂ hE⟩

end Cslib.Crypto.PrimeOrderGroupFamily
