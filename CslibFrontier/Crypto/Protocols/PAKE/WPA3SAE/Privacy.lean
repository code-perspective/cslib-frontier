/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.SAEPKSecurity
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Privacy and Client/Network Unlinkability Analysis of WPA3 SAE, SAEv2/SAEv3, SAE-PK, and SAE-PK+

Formalizes the passive privacy and unlinkability analysis of WPA3 SAE, `SAEv2`, `SAEv3`, SAE-PK,
and `SAE-PK+` motivated by Chen–Pan–Sanina (EUROCRYPT 2026 / IACR ePrint 2026/348, abstract
verified):

1. **Sharpness without MAC randomization (`not_unlinkable_without_mac_randomization`):** If a
   client reuses a fixed hardware MAC address drawn uniformly from a finite `Mac` space across two
   sessions, the 0-query passive distinguisher `macEqualityDistinguisher` separates same-client
   sessions from two independent clients with **exact advantage `1 - 1 / |Mac|`** across every SAE
   and SAE-PK variant.
2. **Unconditional commit-layer unlinkability under MAC randomization
   (`sae_commit_unlinkable_of_mac_randomization`,
   `sae_commit_unit_unlinkable_of_mac_randomization`,
   `sae_commit_rfc_unlinkable_of_mac_randomization`):** With fresh randomized MACs per session,
   prime-order full Dragonfly commits have **zero** statistical distance across arbitrary distinct
   networks/passwords, relaxed `(ZMod q)ˣ` unit-scalar commits stay within `8 / q`, and exact
   RFC 7664 §3.3 commits (`5 ≤ q`) stay within `24 / q`.
3. **Single-session (all variants) and two-session shared-ROM (`.saev2` / `.saev3`) payload-only
   unlinkability under MAC randomization (`sae_macRand_unlink_single_le`,
   `sae_crossNetwork_unlinkability_le`, `sae_twoSession_sharedRO_unlinkability_le`):** Across all
   variants including standard `.sae` (carrying a `1 / q ^ 2` per-session term for the `.sae`
   confirm-input self-collision when `msgA = msgB ∧ scA = scB`), single-session passive payloads
   `SAEMacRandView` are computationally indistinguishable from a profile-independent uniform ideal
   game under DDH + MAC randomization. In `.saev2` and `.saev3` (where STA and AP confirm inputs
   are unconditionally distinct via `saeConfirmInputs_ne_of_ne_sae`), this extends to **two honest
   sessions executed sequentially against a single shared lazy random oracle** (with zero cache
   shadowing), carrying the expected DDH advantages of the approximate-PPT reductions (strict
   fixed-parameter `IsPPTOn` certificate `isPPTOn_saeTailDdhDistinguisher`) plus the explicit
   cross-session RO-collision loss `2 / q ^ 2 + 1 / 2 ^ bKck` directly in the bound.
4. **SAE-PK vs `SAE-PK+` single-session payload-only privacy separation
   (`saepk_plaintext_kAp_breaks_ap_unlinkability`, `saepkPlus_macRand_unlinkability_le`,
   `saepkPlus_crossNetwork_unlinkability_le`):** Standard SAE-PK transmits `K_AP` in plaintext,
   enabling exact advantage-`1` AP/network linkability even under MAC randomization, whereas
   hardened `SAE-PK+` (single-session payload-only, analyzed in the fixed-length deterministic
   RO-pad model `mkBundle msgA msgB + H_wrap(KEK, inB)`, across all variants including `.sae`)
   hides `K_AP`, `M`, password, and client identity inside `SAEPKPlusMacRandView` under MAC
   randomization.

## Model Scope

* The passive views `SAEMacRandView` and `SAEPKPlusMacRandView` are **payload-only**: they expose
  the randomized client MAC and the handshake commit/confirm/ciphertext payload while omitting
  plaintext 802.11 frame-header and negotiation fields: `apMac`/BSSID, beacon `ssid`, send-confirm
  counters `scA`/`scB`, `passwordId` (Password Identifier element), `mode` (H&P vs H2E commit
  status code), and `variant` signaling. Cross-network / AP unlinkability therefore holds at the
  payload level (and assumes identical or out-of-scope plaintext headers/negotiation fields).
* The `SAE-PK+` passive unlinkability theorems (`saepkPlus_macRand_unlinkability_le`,
  `saepkPlus_crossNetwork_unlinkability_le`) are **single-session** bounds in the fixed-length
  deterministic RO-pad model (`mkBundle msgA msgB + H_wrap(KEK, inB)`) from `SAEPKSecurity.lean`,
  rather than `Protocol.lean`'s `saePkPlusApConfirm` / `SAEPKWrap` (`AES-SIV`) over probabilistic
  signatures. Multi-session shared-ROM unlinkability (`sae_twoSession_sharedRO_unlinkability_le`)
  is proved for `.saev2` / `.saev3` SAE.
* Passive unlinkability reductions assume unconstrained `commitFull` sampling (`ZMod q × ZMod q`,
  within `4 / q` per session of the relaxed `(ZMod q)ˣ` unit-scalar law and `12 / q` per session
  of exact RFC 7664 §3.3 sampling for `5 ≤ q`) and an injective KDF group-element encoding
  `encG : G ↪ List Bool`. All DDH reductions sample scalars with fair-coin
  `ProbComp.sampleModNat sampleWidth q` so strict `IsPPTOn` holds unconditionally for every prime
  group order `q`, carrying an explicit `4 * (q / 2 ^ sampleWidth)` (`8 * (q / 2 ^ sampleWidth)` for
  two-profile/two-session bounds) approximate-sampling term.

## References

* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.ROBitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Network Profiles and Fixed-MAC Linkability Separation -/

/-- Wi-Fi network / client session profile for WPA3 SAE privacy experiments. -/
structure SAENetworkProfile where
  /-- Network SSID bytes. -/
  ssid : List Byte
  /-- Pre-shared password bytes. -/
  password : List Byte
  /-- Optional password identifier bytes. -/
  passwordId : List Byte
  /-- Access point MAC address (BSSID). -/
  apMac : List Byte
  /-- Protocol variant (`.sae`, `.saev2`, or `.saev3`). -/
  variant : SAEVariant
  /-- PWE derivation mode (`.huntingAndPecking` or `.hashToElement`). -/
  mode : PWEMode
  /-- STA send-confirm counter. -/
  scA : ℕ
  /-- AP send-confirm counter. -/
  scB : ℕ
  deriving DecidableEq

/-- Build the STA `SAESessionCtx` for `prof` using client MAC bytes `staMac`. -/
def SAENetworkProfile.toCtx (prof : SAENetworkProfile) (staMac : List Byte) : SAESessionCtx :=
  ⟨prof.ssid, prof.password, prof.passwordId, staMac, prof.apMac, .sta⟩

/-- Derive the session PWE for `prof` and client MAC bytes `staMac`. -/
def SAENetworkProfile.pweForMac {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (prof : SAENetworkProfile) (p : DragonflyParams q G) (staMac : List Byte) : G :=
  derivePWE p prof.mode prof.ssid prof.password prof.passwordId staMac prof.apMac

section FixedMacSeparation

/-- Two-session same-client game **without** MAC randomization: draws ONE hardware MAC
`mac ← U(Mac)` and runs both sessions under the same `mac`. -/
noncomputable def fixedMacSameClientGame {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    (run₁ run₂ : Mac → PMF τ) (D : (Mac × τ) → (Mac × τ) → Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (run₁ mac).bind fun t₁ =>
      (run₂ mac).bind fun t₂ =>
        PMF.pure (D (mac, t₁) (mac, t₂))

/-- Two-session two-independent-clients game **without** MAC randomization: draws two independent
MACs `mac₁, mac₂ ← U(Mac)` and runs session 1 under `mac₁` and session 2 under `mac₂`. -/
noncomputable def fixedMacTwoClientsGame {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    (run₁ run₂ : Mac → PMF τ) (D : (Mac × τ) → (Mac × τ) → Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac₁ =>
    (PMF.uniformOfFintype Mac).bind fun mac₂ =>
      (run₁ mac₁).bind fun t₁ =>
        (run₂ mac₂).bind fun t₂ =>
          PMF.pure (D (mac₁, t₁) (mac₂, t₂))

/-- 0-query passive distinguisher checking whether two observed sessions share the same client MAC.
-/
def macEqualityDistinguisher {Mac τ : Type} [DecidableEq Mac] (v₁ v₂ : Mac × τ) : Bool :=
  decide (v₁.1 = v₂.1)

/-- **Sharpness Without MAC Randomization:** for ANY per-session transcript distributions
`(run₁, run₂)` (covering `.sae`, `.saev2`, `.saev3`, SAE-PK, and `SAE-PK+`), reusing a fixed client
MAC drawn uniformly from `Mac` allows the 0-query distinguisher `macEqualityDistinguisher` to
separate same-client sessions from two independent clients with **exact advantage
`1 - 1 / |Mac|`**. -/
theorem not_unlinkable_without_mac_randomization {Mac τ : Type} [Fintype Mac] [Nonempty Mac]
    [DecidableEq Mac] (run₁ run₂ : Mac → PMF τ) :
    Game.advantage (fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher)
        (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) =
      1 - (Fintype.card Mac : ℝ≥0)⁻¹ := by
  have hsame : fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher = PMF.pure true := by
    simp only [fixedMacSameClientGame, macEqualityDistinguisher, decide_true, PMF.bind_const]
  have htwo_eq : fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher =
      (PMF.uniformOfFintype Mac).bind fun m₁ =>
        (PMF.uniformOfFintype Mac).map fun m₂ => decide (m₂ = m₁) := by
    simp only [fixedMacTwoClientsGame, macEqualityDistinguisher, PMF.map, Function.comp_def]
    refine congrArg _ (funext fun m₁ => congrArg _ (funext fun m₂ => ?_))
    have hconst : ∀ (t₁ t₂ : τ),
        PMF.pure (decide ((m₁, t₁).1 = (m₂, t₂).1)) = PMF.pure (decide (m₂ = m₁)) := fun _ _ => by
      simp [eq_comm]
    simp only [hconst, PMF.bind_const]
  have htwo_true : (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) true =
      (Fintype.card Mac : ℝ≥0∞)⁻¹ := by
    rw [htwo_eq, PMF.bind_apply]
    simp only [PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, tsum_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  have hp1 : Game.succProbability (fixedMacSameClientGame run₁ run₂ macEqualityDistinguisher) =
      1 := by
    simp [hsame, Game.succProbability]
  have hp2 : Game.succProbability (fixedMacTwoClientsGame run₁ run₂ macEqualityDistinguisher) =
      (Fintype.card Mac : ℝ≥0)⁻¹ := by
    apply ENNReal.coe_injective
    rw [Game.coe_succProbability_ennreal, htwo_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  have hle : (Fintype.card Mac : ℝ≥0)⁻¹ ≤ 1 := by
    have hcard : (1 : ℝ≥0) ≤ (Fintype.card Mac : ℝ≥0) := by
      exact_mod_cast Fintype.card_pos (α := Mac)
    exact inv_le_one_of_one_le₀ hcard
  apply NNReal.eq
  rw [Game.coe_advantage, hp1, hp2, NNReal.coe_sub hle, NNReal.coe_one]
  exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))

end FixedMacSeparation

/-! ### Section 2: Unconditional Commit-Layer Unlinkability Under MAC Randomization -/

section CommitUnlinkability

/-- Single-session MAC-randomized full Dragonfly commit distribution `(mac, msgA, msgB)`. -/
noncomputable def macRandCommitFullLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] (q : ℕ)
    [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (pweOf : Mac → G) :
    PMF (Mac × CommitMsg q G × CommitMsg q G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (passiveCommitFullLaw q (pweOf mac)).map fun msgs => (mac, msgs)

/-- Single-session MAC-randomized relaxed `(ZMod q)ˣ` unit-scalar Dragonfly commit distribution
(omitting the RFC 7664 §3.3 exclusions `rand, mask, rand + mask ≠ 1`; see `macRandCommitRfcLaw`
for exact RFC 7664 §3.3 sampling). -/
noncomputable def macRandCommitUnitLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] (q : ℕ)
    [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (pweOf : Mac → G) :
    PMF (Mac × CommitMsg q G × CommitMsg q G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (passiveCommitUnitLaw q (pweOf mac)).map fun msgs => (mac, msgs)

/-- Single-session MAC-randomized exact RFC 7664 §3.3 Dragonfly commit distribution (`5 ≤ q`). -/
noncomputable def macRandCommitRfcLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] (q : ℕ)
    [NeZero q] (hq : 5 ≤ q) {G : Type} [AddCommGroup G] [Module (ZMod q) G] (pweOf : Mac → G) :
    PMF (Mac × CommitMsg q G × CommitMsg q G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
    (passiveCommitRfcLaw q hq (pweOf mac)).map fun msgs => (mac, msgs)

/-- **Unconditional Full-Commit Unlinkability Under MAC Randomization:** for any two networks or
client profiles with nonzero PWE maps `pweOf₁, pweOf₂ : Mac → G`, fresh MAC randomization yields
identically distributed `(mac, msgA, msgB)` commit views (`0` statistical distance). -/
theorem sae_commit_unlinkable_of_mac_randomization (q : ℕ) [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (hcard : Fintype.card G = q) {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (pweOf₁ pweOf₂ : Mac → G) (h₁ : ∀ m, pweOf₁ m ≠ 0) (h₂ : ∀ m, pweOf₂ m ≠ 0) :
    macRandCommitFullLaw q pweOf₁ = macRandCommitFullLaw q pweOf₂ := by
  simp only [macRandCommitFullLaw]
  refine congrArg _ (funext fun mac => ?_)
  rw [passiveCommitFullLaw_eq_of_ne_zero q hcard (h₁ mac) (h₂ mac)]

/-- **Relaxed Unit-Scalar Commit Unlinkability Under MAC Randomization:** under the relaxed
`(ZMod q)ˣ` unit-scalar model, MAC-randomized commit views across arbitrary nonzero PWE maps stay
within `8 / q`. -/
theorem sae_commit_unit_unlinkable_of_mac_randomization (q : ℕ) [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (hcard : Fintype.card G = q) {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (pweOf₁ pweOf₂ : Mac → G) (h₁ : ∀ m, pweOf₁ m ≠ 0) (h₂ : ∀ m, pweOf₂ m ≠ 0) :
    CloseTo (macRandCommitUnitLaw q pweOf₁) (macRandCommitUnitLaw q pweOf₂)
      (8 * (q : ℝ≥0∞)⁻¹) := by
  simp only [macRandCommitUnitLaw]
  refine CloseTo.bind_right (PMF.uniformOfFintype Mac) fun mac _ => ?_
  exact (closeTo_passiveCommitUnitLaw_of_ne_zero q hcard (h₁ mac) (h₂ mac)).map
    (fun msgs => (mac, msgs))

/-- **Exact RFC 7664 §3.3 Commit Unlinkability Under MAC Randomization (`5 ≤ q`):** under exact
RFC 7664 §3.3 secret sampling (`rand, mask, rand + mask ∉ {0, 1}`), MAC-randomized commit views
across arbitrary nonzero PWE maps stay within `24 / q`. -/
theorem sae_commit_rfc_unlinkable_of_mac_randomization (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q)
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
    (hcard : Fintype.card G = q) {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (pweOf₁ pweOf₂ : Mac → G) (h₁ : ∀ m, pweOf₁ m ≠ 0) (h₂ : ∀ m, pweOf₂ m ≠ 0) :
    CloseTo (macRandCommitRfcLaw q hq pweOf₁) (macRandCommitRfcLaw q hq pweOf₂)
      (((24 : ℝ≥0) / (q : ℝ≥0) : ℝ≥0)) := by
  simp only [macRandCommitRfcLaw]
  refine CloseTo.bind_right (PMF.uniformOfFintype Mac) fun mac _ => ?_
  exact (closeTo_passiveCommitRfcLaw_of_ne_zero q hq hcard (h₁ mac) (h₂ mac)).map
    (fun msgs => (mac, msgs))

end CommitUnlinkability

/-! ### Section 3: Single-Session and Two-Session Shared-ROM Unlinkability -/

section SharedROMUnlinkability

variable {q bKck bConfirm w : ℕ} [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

omit [NeZero q] in
/-- In `.saev2` and `.saev3`, the STA and AP Confirm inputs are unconditionally distinct for every
pair of commits and counters (because `ctxSTA.role = .sta ≠ .ap = ctxSTA.peerCtx.role`). -/
theorem saeConfirmInputs_ne_of_ne_sae (p : DragonflyParams q G) {variant : SAEVariant}
    (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (msgA msgB : CommitMsg q G) :
    bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA) ≠
      bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB) := by
  intro hbits
  have hbytes : saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA =
      saeConfirmInput p variant ctxSTA scA msgA msgB :=
    Option.some.inj (by
      simpa only [bitsToBytesBE?_bytesToBitsBE] using congrArg bitsToBytesBE? hbits)
  cases variant with
  | sae => exact hv rfl
  | saev2 =>
    have hl := CPace.lvCat_injective hbytes
    simp only [List.cons.injEq, and_true] at hl
    exact SAERole.dual_ne_self ctxSTA.role (SAERole.toBytes_injective hl.2.2.2.2.2.2.2)
  | saev3 =>
    have hl := CPace.lvCat_injective hbytes
    simp only [List.cons.injEq, and_true] at hl
    exact SAERole.dual_ne_self ctxSTA.role (SAERole.toBytes_injective hl.2.2.2.2.2.2.2.1)

/-- Whenever `msgA ≠ msgB`, the STA and AP Confirm inputs are distinct across ALL SAE variants
(including standard `.sae`, where `msgA` and `msgB` appear in opposite positions). -/
theorem saeConfirmInputs_ne_of_ne_commit (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) {msgA msgB : CommitMsg q G} (hne : msgA ≠ msgB) :
    bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA) ≠
      bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB) := by
  cases variant with
  | sae =>
    intro hbits
    have hbytes : saeConfirmInput p .sae ctxSTA.peerCtx scB msgB msgA =
        saeConfirmInput p .sae ctxSTA scA msgA msgB :=
      Option.some.inj (by
        simpa only [bitsToBytesBE?_bytesToBitsBE] using congrArg bitsToBytesBE? hbits)
    have hl := CPace.lvCat_injective hbytes
    simp only [List.cons.injEq, and_true] at hl
    cases msgA; cases msgB
    exact hne (congrArg₂ CommitMsg.mk (encodeScalar_injective hl.2.1).symm
      (encode_injective p hl.2.2.1).symm)
  | saev2 => exact saeConfirmInputs_ne_of_ne_sae p (by decide) ctxSTA scA scB msgA msgB
  | saev3 => exact saeConfirmInputs_ne_of_ne_sae p (by decide) ctxSTA scA scB msgA msgB

/-- Observed passive payload-only SAE session view under MAC randomization: `(staMac, transcript)`.
Omits plaintext 802.11 frame-header and negotiation fields: `apMac`/BSSID, beacon `ssid`,
send-confirm counters `scA`/`scB`, `passwordId`, `mode` (H&P vs H2E commit status code), and
`variant` signaling. -/
structure SAEMacRandView (Mac : Type) (q bConfirm : ℕ) (G : Type) where
  /-- Freshly randomized client MAC address. -/
  staMac : Mac
  /-- Passive SAE commit and confirm transcript. -/
  transcript : WPA3SAETranscript q bConfirm G
  deriving DecidableEq

/-- Completely profile-independent uniform passive SAE transcript distribution (used as the common
ideal world for single-session and two-session unlinkability): uniform commits, uniform confirm
tags, and an empty RO cache. -/
noncomputable def saeUniformTranscriptIdealGame [Fintype G]
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let cA ← sampleBits bConfirm
  let cB ← sampleBits bConfirm
  let out ← ((A ⟨msgA, msgB, cA, cB⟩).runState (roHandler w)).run []
  return out.1

private noncomputable def saeRawIdealGame [Fintype G]
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
    (ProbOracleComp.runWith (roDistHandler w)
      (A ⟨msgA, msgB, BitString.ofList bConfirm rawCA, BitString.ofList bConfirm rawCB⟩) []).map
      Prod.fst

omit [Module (ZMod q) G] in
private theorem advantage_uniform_commits_of_ne [Fintype G]
    (hcard : Fintype.card G = q) (f g : CommitMsg q G → CommitMsg q G → Game)
    (h : ∀ msgA msgB, msgA ≠ msgB → f msgA msgB = g msgA msgB) :
    Game.advantage
        ((PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
          (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB => f msgA msgB)
        ((PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
          (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB => g msgA msgB) ≤
      1 / (q ^ 2 : ℝ≥0) := by
  classical
  have hcardC : Fintype.card (CommitMsg q G) = q ^ 2 := by
    rw [Fintype.card_congr CommitMsg.equivProd, Fintype.card_prod, ZMod.card, hcard, sq]
  rw [← Game.closeTo_iff_advantage_le]
  refine CloseTo.bind_right (PMF.uniformOfFintype (CommitMsg q G)) fun msgA _ => ?_
  have htsum : (∑' msgB : CommitMsg q G, (PMF.uniformOfFintype (CommitMsg q G)) msgB *
      if msgB = msgA then (1 : ℝ≥0∞) else 0) = ((1 / (q ^ 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [tsum_eq_single msgA (fun b hb => by simp [hb])]
    simp only [↓reduceIte, mul_one, PMF.uniformOfFintype_apply, hcardC, one_div,
      ENNReal.coe_inv (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q))), ENNReal.coe_pow,
      ENNReal.coe_natCast, Nat.cast_pow]
  rw [← htsum]
  refine CloseTo.bind_right_tsum (PMF.uniformOfFintype (CommitMsg q G)) fun msgB _ => ?_
  by_cases heq : msgB = msgA
  · simp only [heq, ↓reduceIte]
    exact Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)
  · simp only [heq, ↓reduceIte, h msgA msgB (Ne.symm heq), CloseTo.refl]

private theorem advantage_saePassiveTranscriptIdeal_raw_le [Fintype G]
    (hcard : Fintype.card G = q) (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (saePassiveTranscriptIdealGame (w := w) p variant ctxSTA scA scB A))
        (saeRawIdealGame (w := w) A) ≤
      1 / (q ^ 2 : ℝ≥0) := by
  simp only [saePassiveTranscriptIdealGame, saeRawIdealGame, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map,
    Function.comp_def]
  exact advantage_uniform_commits_of_ne hcard _ _ fun msgA msgB hne => by
    simp only [saeConfirmTags, saeConfirmInputs_ne_of_ne_commit p variant ctxSTA scA scB hne,
      ↓reduceIte]

omit [NeZero q] in
private theorem bind_saeConfirmTags_eq_uniform {α : Type*} (p : DragonflyParams q G)
    {variant : SAEVariant} (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (hbConf : bConfirm ≤ w) (msgA msgB : CommitMsg q G)
    (f : BitString bConfirm → BitString bConfirm → PMF α) :
    ((BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
        let tags := saeConfirmTags bConfirm
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB
        f tags.1 tags.2) =
    ((PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
      (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB => f cA cB) := by
  have hne := saeConfirmInputs_ne_of_ne_sae p hv ctxSTA scA scB msgA msgB
  simp only [saeConfirmTags, hne, ↓reduceIte, ← map_ofList_uniformList hbConf, pmf_norm, PMF.map,
    Function.comp_def]

omit [Module (ZMod q) G] in
private theorem saeRawIdealGame_eq_uniform [Fintype G] (hbConf : bConfirm ≤ w)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    saeRawIdealGame (w := w) A =
      ProbComp.eval (saeUniformTranscriptIdealGame (w := w) A) := by
  simp only [saeRawIdealGame, saeUniformTranscriptIdealGame, ProbOracleComp.eval_runState,
    eval_roHandler, ProbComp.eval_uniform, eval_sampleBits, ← map_ofList_uniformList hbConf,
    pmf_norm, PMF.map, Function.comp_def]

private theorem avg_le_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ≥0)
    (hf : ∀ a, f a ≤ 1) : (Fintype.card α : ℝ≥0)⁻¹ * ∑ a : α, f a ≤ 1 := by
  have hcardNe : (Fintype.card α : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ a : α, f a ≤ (Fintype.card α : ℝ≥0) := by
    calc ∑ a : α, f a ≤ ∑ _a : α, (1 : ℝ≥0) := Finset.sum_le_sum fun a _ => hf a
      _ = (Fintype.card α : ℝ≥0) := by simp
  calc (Fintype.card α : ℝ≥0)⁻¹ * ∑ a : α, f a
      ≤ (Fintype.card α : ℝ≥0)⁻¹ * (Fintype.card α : ℝ≥0) :=
        mul_le_mul_of_nonneg_left hsum zero_le
    _ = 1 := inv_mul_cancel₀ hcardNe

private theorem advantage_bind_le_tsum_add {α : Type} (μ : PMF α) (f g : α → Game)
    (err : α → ℝ≥0) (c : ℝ≥0) (herr : ∀ a, err a ≤ 1)
    (h : ∀ a ∈ μ.support, Game.advantage (f a) (g a) ≤ err a + c) :
    Game.advantage (μ.bind f) (μ.bind g) ≤ (∑' a, (μ a).toNNReal * err a) + c := by
  have hsum : Summable (fun a => (μ a).toNNReal * err a) :=
    NNReal.summable_coe.mp <|
      (NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top
        (by rw [PMF.tsum_coe μ]; exact ENNReal.one_ne_top))).of_nonneg_of_le
      (fun _ => NNReal.coe_nonneg _)
      (fun a => by exact_mod_cast (mul_le_of_le_one_right zero_le (herr a)))
  refine ENNReal.coe_le_coe.mp ?_
  have hlin := Game.coe_advantage_bind_le_affine_tsum μ f g (err := fun a => (err a : ℝ≥0∞))
    (b := (c : ℝ≥0∞)) (c := 1) fun a ha => by
      rw [one_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
      exact (h a ha).trans_eq (add_comm _ _)
  refine hlin.trans_eq ?_
  rw [one_mul, ENNReal.coe_add, add_comm, ENNReal.coe_tsum hsum]
  exact congrArg (· + (c : ℝ≥0∞)) (tsum_congr fun a => by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (PMF.apply_ne_top μ a)])

/-- Single-session MAC-randomized passive SAE game for profile `prof`. -/
noncomputable def saeMacRandRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let mac ← ProbComp.uniform Mac
  saePassiveTranscriptRealGame (bKck := bKck) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac))
    (fun tr => A ⟨mac, tr⟩)

/-- Profile-independent ideal single-session MAC-randomized game: uniform `mac`, uniform commits,
uniform confirm tags, empty RO cache. -/
noncomputable def saeMacRandIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool) : Experiment := do
  let mac ← ProbComp.uniform Mac
  saeUniformTranscriptIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)

private theorem advantage_bind_uniform_le_avg_add {α : Type} [Fintype α] [Nonempty α]
    (g₁ g₂ : α → Game) (f : α → ℝ≥0) (c : ℝ≥0)
    (h : ∀ a, Game.advantage (g₁ a) (g₂ a) ≤ f a + c) :
    Game.advantage ((PMF.uniformOfFintype α).bind g₁) ((PMF.uniformOfFintype α).bind g₂) ≤
      (Fintype.card α : ℝ≥0)⁻¹ * ∑ a : α, f a + c := by
  rw [← Game.closeTo_iff_advantage_le, ← PMF.tsum_uniformOfFintype_add f c]
  refine CloseTo.bind_right_tsum (PMF.uniformOfFintype α) fun a _ => ?_
  exact Game.closeTo_iff_advantage_le.mpr (h a)

private theorem sae_macRand_unlink_raw_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (ProbComp.eval (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof A))
        ((PMF.uniformOfFintype Mac).bind fun mac =>
          saeRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + 1 / (q ^ 2 : ℝ≥0) := by
  simp only [saeMacRandRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (advantage_bind_uniform_le_avg_add _ _ _
    (4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) + (qMax : ℝ≥0) / (q : ℝ≥0) +
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + 1 / (q ^ 2 : ℝ≥0)) fun mac => ?_).trans_eq (by ring)
  have hadv := sae_passive_transcript_adv_le (bKck := bKck) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard sampleWidth (hpwe mac) hbKck
    (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
  have hraw := advantage_saePassiveTranscriptIdeal_raw_le (w := w) hcard p prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (fun tr => A ⟨mac, tr⟩)
  simp only [Experiment.advantage] at hadv
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hadv hraw).trans_eq (by ring))

/-- **Single-Session MAC-Randomized Payload-Only Unlinkability (All Variants: `.sae`, `.saev2`,
`.saev3`):** for any profile `prof` with nonzero derived PWEs, a `qMax`-query passive ROM adversary
observing `SAEMacRandView` (randomized client MAC and passive transcript payload, omitting
plaintext 802.11 fields `apMac`/BSSID, beacon `ssid`, `scA`/`scB`, `passwordId`, `mode`, and
`variant`) distinguishes `saeMacRandRealGame prof` from the profile-independent
`saeMacRandIdealGame` with advantage at most the `Mac`-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + 1 / q ^ 2` (the `1 / q ^ 2` term bounds
the `.sae` confirm-input self-collision `msgA = msgB`). -/
theorem sae_macRand_unlink_single_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof A)
        (saeMacRandIdealGame (w := w) A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + 1 / (q ^ 2 : ℝ≥0) := by
  have hideal : ProbComp.eval (saeMacRandIdealGame (w := w) A) =
      (PMF.uniformOfFintype Mac).bind fun mac =>
        saeRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩) := by
    simp only [saeMacRandIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      saeRawIdealGame_eq_uniform hbConf]
  simpa only [Experiment.advantage, hideal] using
    sae_macRand_unlink_raw_le (bKck := bKck) (w := w) p encG macBytes hcard sampleWidth prof hpwe
      hbKck A hQ

/-- **Single-Session Cross-Network Payload-Only Unlinkability (All Variants, MAC Randomization):**
distinguishing any two profiles `prof₁` and `prof₂` from the payload-only view `SAEMacRandView`
(omitting plaintext 802.11 fields `apMac`/BSSID, beacon `ssid`, `scA`/`scB`, `passwordId`, `mode`,
and `variant`) under MAC randomization has advantage at most the sum of their `Mac`-averaged
approximate-PPT DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck) + 2 / q ^ 2`. -/
theorem sae_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ A)
        (saeMacRandRealGame (bKck := bKck) (w := w) p encG macBytes prof₂ A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
            (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
              (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB sampleWidth
              (prof₁.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
            (saeTranscriptDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
              (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB sampleWidth
              (prof₂.pweForMac p (macBytes mac)) (fun tr => A ⟨mac, tr⟩)) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 / (q ^ 2 : ℝ≥0) := by
  have hb₁ := sae_macRand_unlink_raw_le (bKck := bKck) (w := w) p encG macBytes hcard
    sampleWidth prof₁ hpwe₁ hbKck A hQ
  have hb₂ := sae_macRand_unlink_raw_le (bKck := bKck) (w := w) p encG macBytes hcard
    sampleWidth prof₂ hpwe₂ hbKck A hQ
  simp only [Experiment.advantage]
  game_trans [(PMF.uniformOfFintype Mac).bind fun mac =>
    saeRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)] using [hb₁, hb₂]

/-! #### Two-Session Shared-ROM Unlinkability -/

/-- Approximate-PPT DDH distinguisher for one SAE session embedded against an arbitrary background
RO cache `tail` (enabling compositional multi-session hybrid proofs over a shared lazy ROM),
sampling scalar masks via fair-coin `ProbComp.sampleModNat sampleWidth q`. -/
noncomputable def saeTailDdhDistinguisher (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB sampleWidth : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaANat ← ProbComp.sampleModNat sampleWidth q
  let scaBNat ← ProbComp.sampleModNat sampleWidth q
  let scaA : ZMod q := (scaANat : ZMod q)
  let scaB : ZMod q := (scaBNat : ZMod q)
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saeConfirmCache kck inA inB rawCA rawCB ++ tail)
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run initCache
  return out.1

private noncomputable def saeTailDdhDistinguisherExact (p : DragonflyParams q G)
    (encG : G ↪ List Bool) (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (u v z : G) : ProbComp Bool := do
  let scaA ← ProbComp.uniform (ZMod q)
  let scaB ← ProbComp.uniform (ZMod q)
  let msgA : CommitMsg q G := ⟨scaA, u - scaA • pwe⟩
  let msgB : CommitMsg q G := ⟨scaB, v - scaB • pwe⟩
  let rawKdf ← BitString.sampleList w
  let rawCA ← BitString.sampleList w
  let rawCB ← BitString.sampleList w
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG z kdfCtx, rawKdf) ::
    (saeConfirmCache kck inA inB rawCA rawCB ++ tail)
  let out ← ((A ⟨msgA, msgB, tags.1, tags.2⟩).runState (roHandler w)).run initCache
  return out.1

attribute [local fun_prop] isPPTOn_sampleModNat

/-- Fixed-parameter strict-PPT (`IsPPTOn`) certificate for `saeTailDdhDistinguisher` on encoded
DDH triples `(u, v, z) : G × G × G` using fair-coin `ProbComp.sampleModNat sampleWidth q`. -/
theorem isPPTOn_saeTailDdhDistinguisher (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (encZ : ZMod q ↪ List Bool)
    (sampleWidth : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (hsubSmul : ComputableInPolyTime (fun x : G × ZMod q => x.1 - x.2 • pwe)
      (encProd encG encZ) encG)
    (hkdfCtx : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeKdfContext p variant ctxSTA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinA : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA scA m.1 m.2))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    (hinB : ComputableInPolyTime
      (fun m : CommitMsg q G × CommitMsg q G =>
        bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB m.2 m.1))
      (encProd (encCommitMsg encZ encG) (encCommitMsg encZ encG)) encBits)
    {A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encWPA3SAETranscript encZ encG) encBool A) :
    IsPPTOn (encProd encG (encProd encG encG)) encBool
      (fun t => saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
        sampleWidth pwe tail A t.1 t.2.1 t.2.2) := by
  have hrun : IsPPTOn
      (encProd (encWPA3SAETranscript encZ encG) (encMemoCache encBits encBits)) encBool
      (fun x => Prod.fst <$> ((A x.1).runState (roHandler w)).run x.2) :=
    (isPPTOn_runState_roHandler w hA (by fun_prop) (by fun_prop)).map (by fun_prop)
  have hprep : IsPPTOn (encProd encG (encProd encG encG))
      (encProd (encWPA3SAETranscript encZ encG) (encMemoCache encBits encBits))
      (fun t => do
        let scaANat ← ProbComp.sampleModNat sampleWidth q
        let scaBNat ← ProbComp.sampleModNat sampleWidth q
        let scaA : ZMod q := (scaANat : ZMod q)
        let scaB : ZMod q := (scaBNat : ZMod q)
        let rawKdf ← BitString.sampleList w
        let rawCA ← BitString.sampleList w
        let rawCB ← BitString.sampleList w
        let msgA : CommitMsg q G := ⟨scaA, t.1 - scaA • pwe⟩
        let msgB : CommitMsg q G := ⟨scaB, t.2.1 - scaB • pwe⟩
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
        let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
        return (⟨msgA, msgB, tags.1, tags.2⟩,
          (saeKdfQueryKey encG t.2.2 kdfCtx, rawKdf) ::
            (saeConfirmCache kck inA inB rawCA rawCB ++ tail))) := by
    realize_ppt [saeKdfQueryKey, tagSaeKdf, encMemoCache]
  exact (hprep.bind hrun).congr fun t => by
    simp only [saeTailDdhDistinguisher, pmf_norm, PMF.map, Function.comp_def]

/-- Single SAE session executed on top of an arbitrary background RO cache `tail`. -/
noncomputable def saeSessionWithTailGame (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  let initCache := (saeKdfQueryKey encG kElem kdfCtx, rawKdf) ::
    (saeConfirmCache kck inA inB rawCA rawCB ++ tail)
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩) initCache).map
    Prod.fst

/-- Profile-independent uniform SAE session on top of an arbitrary background RO cache `tail`. -/
noncomputable def saeUniformWithTailGame [Fintype G] (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB =>
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) tail).map Prod.fst

private noncomputable def saeTailRun (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (rawCA rawCB : List Bool)
    (cache : List (List Bool × List Bool)) : Game :=
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
  (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩) cache).map Prod.fst

private noncomputable def saeTailMidGame (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) : Game :=
  withPubShares pwe fun msgA msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (PMF.uniformOfFintype (BitString bKck)).bind fun kck =>
    saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
      (saeConfirmCache kck (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
        (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)) rawCA rawCB ++
          tail)

private noncomputable def saeTailDdhInner (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (msgA msgB : CommitMsg q G) (z : G) : Game :=
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
    saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB
      ((saeKdfQueryKey encG z (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
        (saeConfirmCache (BitString.ofList bKck rawKdf)
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
          (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
          rawCA rawCB ++ tail))

private theorem eval_ddhReal_saeTailExact (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    ProbComp.eval (ddhRealExperiment q pwe
      (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail
        A)) =
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A := by
  simp only [ddhRealExperiment, saeTailDdhDistinguisherExact, saeSessionWithTailGame,
    deriveSharedGroup_commitFull, ProbOracleComp.eval_runState, eval_roHandler,
    BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
  exact (bind_commitFull_eq_bind_publicShare pwe fun rA msgA rB msgB =>
    saeTailDdhInner (bKck := bKck) (w := w) p encG variant ctxSTA scA scB tail A msgA msgB
      ((rA * rB) • pwe)).symm

private theorem advantage_saeTailDdhDistinguisher_exact_le (p : DragonflyParams q G)
    (encG : G ↪ List Bool) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (scA scB sampleWidth : ℕ) (pwe : G) (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) (u v z : G) :
    Game.advantage
        (ProbComp.eval (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB sampleWidth pwe tail A u v z))
        (ProbComp.eval (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA
          scA scB pwe tail A u v z)) ≤
      2 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) := by
  simp only [saeTailDdhDistinguisher, saeTailDdhDistinguisherExact, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, pmf_norm]
  exact Game.advantage_sampleModNat_pair_zmod_le sampleWidth fun scaA scaB =>
    saeTailDdhInner (bKck := bKck) (w := w) p encG variant ctxSTA scA scB tail A
      ⟨scaA, u - scaA • pwe⟩ ⟨scaB, v - scaB • pwe⟩ z

private theorem saeTail_hop_drop_kdf [Fact q.Prime]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (ProbComp.eval (ddhRandomExperiment q pwe
          (saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe
            tail A)))
        (saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A) ≤
      (qMax : ℝ≥0) / (q : ℝ≥0) := by
  let auxDist : PMF (List Bool × List Bool) :=
    (BitString.uniformList w).bind fun rawCA =>
    (BitString.uniformList w).map fun rawCB => (rawCA, rawCB)
  let mkProg (msgA msgB : CommitMsg q G) (_ : List Bool) (aux : List Bool × List Bool) :
      FunctionOracleComp Unit Bool :=
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB aux.1 aux.2
    A ⟨msgA, msgB, tags.1, tags.2⟩
  let mkTail (msgA msgB : CommitMsg q G) (rawKdf : List Bool) (aux : List Bool × List Bool) :
      List (List Bool × List Bool) :=
    saeConfirmCache (BitString.ofList bKck rawKdf)
      (bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB))
      (bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA))
      aux.1 aux.2 ++ tail
  convert saeDdhRandom_drop_kdf_with_tail (w := w) p encG variant ctxSTA hpwe auxDist mkProg mkTail
    (fun _ _ _ _ => hQ _) using 2
  · simp only [ddhRandomExperiment, saeTailDdhDistinguisherExact, auxDist, mkProg, mkTail,
      ProbOracleComp.eval_runState, eval_roHandler, BitString.eval_sampleList,
      ProbComp.eval_uniform, pmf_norm, PMF.map, Function.comp_def]
  · simp only [saeTailMidGame, withPubShares, auxDist, saeTailRun, mkProg, mkTail, pmf_norm,
      PMF.map, Function.comp_def]
    refine congrArg _ (funext fun rA => congrArg _ (funext fun rB =>
      congrArg _ (funext fun scaA => congrArg _ (funext fun scaB => ?_))))
    rw [← map_ofList_uniformList hbKck]
    simp only [pmf_norm, PMF.map, Function.comp_def]
    pmf_swap

private theorem sae_session_drop_with_tail [Fact q.Prime] [Fintype G]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) {variant : SAEVariant} (hv : variant ≠ .sae)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) (hcard : Fintype.card G = q) (sampleWidth : ℕ)
    {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (tail : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A)
        (saeUniformWithTailGame (w := w) tail A) ≤
      ddhAdvantage q pwe
          (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
            sampleWidth pwe tail A) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
  let D := saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG variant ctxSTA scA scB
    sampleWidth pwe tail A
  let D₀ := saeTailDdhDistinguisherExact (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe
    tail A
  let mid := saeTailMidGame (bKck := bKck) (w := w) p variant ctxSTA scA scB pwe tail A
  have hddh : Game.advantage
      (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe tail A)
      (ProbComp.eval (ddhRandomExperiment q pwe D₀)) ≤
      ddhAdvantage q pwe D + 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) :=
    (advantage_ddhReal_ddhRandomExact_le pwe _ D D₀ _
      (eval_ddhReal_saeTailExact p encG variant ctxSTA scA scB pwe tail A)
      (advantage_saeTailDdhDistinguisher_exact_le p encG variant ctxSTA scA scB sampleWidth pwe tail
        A)).trans_eq (by ring)
  have hhop1 := saeTail_hop_drop_kdf (bKck := bKck) (w := w) p encG variant ctxSTA scA scB hpwe
    hbKck tail A hQ
  have hhop2 : Game.advantage mid (saeUniformWithTailGame (w := w) tail A) ≤
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) := by
    have hunif : saeUniformWithTailGame (w := w) tail A =
        withPubShares pwe fun msgA msgB =>
        (BitString.uniformList w).bind fun rawCA =>
        (BitString.uniformList w).bind fun rawCB =>
          saeTailRun (w := w) p variant ctxSTA scA scB A msgA msgB rawCA rawCB tail := by
      dsimp only [saeUniformWithTailGame]
      rw [withPubShares_eq_uniform_commits hcard hpwe]
      refine congrArg (withPubShares pwe) (funext fun msgA => funext fun msgB => ?_)
      exact (bind_saeConfirmTags_eq_uniform p hv ctxSTA scA scB hbConf msgA msgB (fun cA cB =>
        (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, cA, cB⟩) tail).map Prod.fst)).symm
    rw [hunif, ← Game.closeTo_iff_advantage_le, coe_nat_div_pow_eq_mul_inv]
    dsimp only [mid, saeTailMidGame, withPubShares, saeTailRun]
    peel_binds rA rB scaA scaB rawCA rawCB
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      closeTo_drop_cache_entries (α := BitString bKck) w
        (fun kck => saeConfirmCache kck _ _ rawCA rawCB)
        (saeConfirmCache_subsingleton _ _ rawCA rawCB) tail _ (hQ _)
  game_trans [ProbComp.eval (ddhRandomExperiment q pwe D₀), mid] using [hddh, hhop1, hhop2]

/-- Profile-independent uniform single-session MAC-randomized passive SAE view law. -/
noncomputable def saeUniformMacRandViewLaw {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G] :
    PMF (SAEMacRandView Mac q bConfirm G) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB =>
    PMF.pure ⟨mac, ⟨msgA, msgB, cA, cB⟩⟩

/-- Honest passive SAE session oracle computation executing its three lazy-ROM queries
(`H_kdf`, `H_cn` for STA, `H_cn` for AP) sequentially against the shared random oracle. -/
def saeHonestSessionOracleComp (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (rA mA rB mB : ZMod q) : FunctionOracleComp Unit (WPA3SAETranscript q bConfirm G) := do
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  let rawKdf ← ProbOracleComp.query ((), saeKdfQueryKey encG kElem kdfCtx)
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  let rawCA ← ProbOracleComp.query ((), saeConfirmQueryKey kck inA)
  let rawCB ← ProbOracleComp.query ((), saeConfirmQueryKey kck inB)
  return ⟨msgA, msgB, BitString.ofList bConfirm rawCA, BitString.ofList bConfirm rawCB⟩

/-- Execute one MAC-randomized honest passive SAE session for `prof` against an existing shared
lazy-RO cache `cache`, returning `(view, updatedCache)` with zero shadowing of prior entries. -/
noncomputable def saeHonestSessionRun {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile) (cache : List (List Bool × List Bool)) :
    PMF (SAEMacRandView Mac q bConfirm G × List (List Bool × List Bool)) :=
  (PMF.uniformOfFintype Mac).bind fun mac =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
  (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
  (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
    let ctx := prof.toCtx (macBytes mac)
    let pwe := prof.pweForMac p (macBytes mac)
    (ProbOracleComp.runWith (roDistHandler w)
      (saeHonestSessionOracleComp (bKck := bKck) (bConfirm := bConfirm) p encG prof.variant ctx
        prof.scA prof.scB pwe rA mA rB mB) cache).map fun (tr, cache') => (⟨mac, tr⟩, cache')

/-- **Two-Session Shared-ROM Real Unlinkability Game (MAC Randomization):** runs two honest passive
SAE sessions (`prof₂`, then `prof₁`) with freshly randomized client MACs `mac₂, mac₁ ← U(Mac)`
sequentially against **one single shared lazy random oracle** `roDistHandler w` initialized at `[]`
(so any colliding KDF or Confirm query between Session 1 and Session 2 reuses the cached RO output
rather than shadowing it), and then runs `A v₁ v₂` against the resulting shared RO cache. -/
noncomputable def saeTwoSessionRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof₁ prof₂ : SAENetworkProfile)
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool) : Game :=
  (saeHonestSessionRun (bKck := bKck) (bConfirm := bConfirm) (w := w) p encG macBytes prof₂
    []).bind fun (v₂, cache₂) =>
    (saeHonestSessionRun (bKck := bKck) (bConfirm := bConfirm) (w := w) p encG macBytes prof₁
      cache₂).bind fun (v₁, cache₁₂) =>
        (ProbOracleComp.runWith (roDistHandler w) (A v₁ v₂) cache₁₂).map Prod.fst

/-- Completely profile-independent two-session ideal unlinkability game: fresh uniform MACs,
uniform commits and confirm tags for both sessions, and an empty shared RO cache. -/
noncomputable def saeTwoSessionIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype Mac).bind fun mac₁ =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA₁ =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB₁ =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cA₁ =>
  (PMF.uniformOfFintype (BitString bConfirm)).bind fun cB₁ =>
  (PMF.uniformOfFintype Mac).bind fun mac₂ =>
    saeUniformWithTailGame (w := w) []
      (fun tr₂ => A ⟨mac₁, ⟨msgA₁, msgB₁, cA₁, cB₁⟩⟩ ⟨mac₂, tr₂⟩)

omit [AddCommGroup G] in
private theorem lookup_saeSession_comm (encG : G ↪ List Bool) (kElem : G) (kdfCtx : List Bool)
    (kck : BitString bKck) (inA inB rawKdf rawCA rawCB : List Bool)
    (tail : List (List Bool × List Bool)) (x : List Bool) :
    (((saeConfirmQueryKey kck inB, rawCB) :: (saeConfirmQueryKey kck inA, rawCA) ::
        (saeKdfQueryKey encG kElem kdfCtx, rawKdf) :: tail).lookup x) =
      (((saeKdfQueryKey encG kElem kdfCtx, rawKdf) :: (saeConfirmQueryKey kck inB, rawCB) ::
        (saeConfirmQueryKey kck inA, rawCA) :: tail).lookup x) := by
  simp only [List.lookup_cons]
  have hneB : (saeConfirmQueryKey kck inB == saeKdfQueryKey encG kElem kdfCtx) = false :=
    beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inB).symm
  have hneA : (saeConfirmQueryKey kck inA == saeKdfQueryKey encG kElem kdfCtx) = false :=
    beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inA).symm
  by_cases hxB : x = saeConfirmQueryKey kck inB
  · subst hxB; simp [hneB]
  · have hxb : (x == saeConfirmQueryKey kck inB) = false := beq_eq_false_iff_ne.mpr hxB
    by_cases hxA : x = saeConfirmQueryKey kck inA
    · subst hxA; simp [hxb, hneA]
    · have hxa : (x == saeConfirmQueryKey kck inA) = false := beq_eq_false_iff_ne.mpr hxA
      simp [hxb, hxa]

private theorem tsum_uniformOfFintype_ite_eq_le {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) (y : β) :
    (∑' x : α, (PMF.uniformOfFintype α) x * if f x = y then (1 : ℝ≥0∞) else 0) ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ x₀ : α, f x₀ = y
  · rcases h with ⟨x₀, rfl⟩
    rw [tsum_eq_single x₀]
    · simp [PMF.uniformOfFintype_apply]
    · intro x hx
      simp [hf.ne hx]
  · push Not at h
    simp [h]

private theorem prob_saeKdf_collision_le [Fact q.Prime] [DecidableEq G]
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    {pwe : G} (hpwe : pwe ≠ 0) (kElem₂ : G) (kdfCtx₂ : List Bool) :
    (∑' rA : ZMod q, (PMF.uniformOfFintype (ZMod q)) rA *
      ∑' rB : ZMod q, (PMF.uniformOfFintype (ZMod q)) rB *
        ∑' mB : ZMod q, (PMF.uniformOfFintype (ZMod q)) mB *
          ∑' mA : ZMod q, (PMF.uniformOfFintype (ZMod q)) mA *
            if deriveSharedGroup pwe rA (commitFull pwe rB mB) = kElem₂ ∧
                bytesToBitsBE (saeKdfContext p variant ctx (commitFull pwe rA mA)
                  (commitFull pwe rB mB)) = kdfCtx₂
            then (1 : ℝ≥0∞) else 0) ≤
      ((2 / (q ^ 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmB (rA rB : ZMod q) :
      (∑' mB : ZMod q, (PMF.uniformOfFintype (ZMod q)) mB *
        ∑' mA : ZMod q, (PMF.uniformOfFintype (ZMod q)) mA *
          if deriveSharedGroup pwe rA (commitFull pwe rB mB) = kElem₂ ∧
              bytesToBitsBE (saeKdfContext p variant ctx (commitFull pwe rA mA)
                (commitFull pwe rB mB)) = kdfCtx₂
          then (1 : ℝ≥0∞) else 0) ≤
      (if (rA * rB) • pwe = kElem₂ then (1 : ℝ≥0∞) else 0) * (q : ℝ≥0∞)⁻¹ := by
    refine (tsum_le_tsum fun mB => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    rw [deriveSharedGroup_commitFull]
    by_cases hk : (rA * rB) • pwe = kElem₂
    · simp only [hk, true_and, ↓reduceIte, one_mul]
      simpa only [ZMod.card] using tsum_uniformOfFintype_ite_eq_le _
        (saeKdfContext_commitFull_mA_injective p variant ctx pwe rA rB mB) kdfCtx₂
    · simp [hk]
  have hrB (rA : ZMod q) :
      (∑' rB : ZMod q, (PMF.uniformOfFintype (ZMod q)) rB *
        ∑' mB : ZMod q, (PMF.uniformOfFintype (ZMod q)) mB *
          ∑' mA : ZMod q, (PMF.uniformOfFintype (ZMod q)) mA *
            if deriveSharedGroup pwe rA (commitFull pwe rB mB) = kElem₂ ∧
                bytesToBitsBE (saeKdfContext p variant ctx (commitFull pwe rA mA)
                  (commitFull pwe rB mB)) = kdfCtx₂
            then (1 : ℝ≥0∞) else 0) ≤
      ((if rA = 0 then (1 : ℝ≥0∞) else 0) + (q : ℝ≥0∞)⁻¹) * (q : ℝ≥0∞)⁻¹ := by
    refine (tsum_le_tsum fun rB => mul_le_mul_of_nonneg_left (hmB rA rB) zero_le).trans ?_
    simp only [← mul_assoc, ENNReal.tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    by_cases hr0 : rA = 0
    · simp only [hr0, ↓reduceIte]
      exact ((tsum_le_tsum fun rB => mul_le_of_le_one_right zero_le
        (by split_ifs <;> simp)).trans_eq (PMF.tsum_coe _)).trans le_self_add
    · simp only [hr0, ↓reduceIte, zero_add]
      have hinj : Function.Injective (fun rB : ZMod q => (rA * rB) • pwe) := fun _ _ h =>
        mul_left_cancel₀ hr0 (smul_left_injective (ZMod q) hpwe h)
      simpa only [ZMod.card] using tsum_uniformOfFintype_ite_eq_le _ hinj kElem₂
  refine (tsum_le_tsum fun rA => mul_le_mul_of_nonneg_left (hrB rA) zero_le).trans ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right, mul_add]
  rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hr0 : (∑' rA : ZMod q, (PMF.uniformOfFintype (ZMod q)) rA *
      if rA = 0 then (1 : ℝ≥0∞) else 0) ≤ (q : ℝ≥0∞)⁻¹ := by
    simpa only [ZMod.card] using
      tsum_uniformOfFintype_ite_eq_le (fun rA : ZMod q => rA) Function.injective_id (0 : ZMod q)
  refine (mul_le_mul_of_nonneg_right (add_le_add hr0 le_rfl) zero_le).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv (pow_ne_zero 2 hq0), ENNReal.coe_pow,
    ENNReal.coe_natCast, ENNReal.coe_ofNat, sq,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
      (Or.inl (ENNReal.natCast_ne_top q)), ← two_mul, mul_assoc]

private theorem saeHonestSessionRun_empty_eq {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile) (hv : prof.variant ≠ .sae) :
    saeHonestSessionRun (bKck := bKck) (bConfirm := bConfirm) (w := w) p encG macBytes prof [] =
      (PMF.uniformOfFintype Mac).bind fun mac =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
      (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
      (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
      (BitString.uniformList w).bind fun rawKdf =>
      (BitString.uniformList w).bind fun rawCA =>
      (BitString.uniformList w).bind fun rawCB =>
        let ctx := prof.toCtx (macBytes mac)
        let pwe := prof.pweForMac p (macBytes mac)
        let msgA := commitFull pwe rA mA
        let msgB := commitFull pwe rB mB
        let kElem := deriveSharedGroup pwe rA msgB
        let kck : BitString bKck := BitString.ofList bKck rawKdf
        let kdfCtx := bytesToBitsBE (saeKdfContext p prof.variant ctx msgA msgB)
        let inA := bytesToBitsBE (saeConfirmInput p prof.variant ctx prof.scA msgA msgB)
        let inB := bytesToBitsBE (saeConfirmInput p prof.variant ctx.peerCtx prof.scB msgB msgA)
        PMF.pure (⟨mac, ⟨msgA, msgB, BitString.ofList bConfirm rawCA,
          BitString.ofList bConfirm rawCB⟩⟩,
          [(saeConfirmQueryKey kck inB, rawCB), (saeConfirmQueryKey kck inA, rawCA),
           (saeKdfQueryKey encG kElem kdfCtx, rawKdf)]) := by
  dsimp only [saeHonestSessionRun]
  refine congrArg _ (funext fun mac => congrArg _ (funext fun rA =>
    congrArg _ (funext fun mA => congrArg _ (funext fun rB => congrArg _ (funext fun mB => ?_)))))
  let ctx := prof.toCtx (macBytes mac)
  let pwe := prof.pweForMac p (macBytes mac)
  let msgA := commitFull pwe rA mA
  let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kdfCtx := bytesToBitsBE (saeKdfContext p prof.variant ctx msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p prof.variant ctx prof.scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p prof.variant ctx.peerCtx prof.scB msgB msgA)
  simp only [saeHonestSessionOracleComp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  dsimp only [roDistHandler]
  rw [Cslib.memoize_of_none _ _ _ rfl]
  simp only [pmf_norm, PMF.map, Function.comp_def]
  refine congrArg _ (funext fun rawKdf => ?_)
  let kck : BitString bKck := BitString.ofList bKck rawKdf
  have hneAK : (saeConfirmQueryKey kck inA == saeKdfQueryKey encG kElem kdfCtx) = false :=
    beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inA).symm
  have hlkA : ([(saeKdfQueryKey encG kElem kdfCtx, rawKdf)]).lookup
      (saeConfirmQueryKey kck inA) = none := by
    simp [List.lookup_cons, hneAK]
  rw [Cslib.memoize_of_none _ _ _ hlkA]
  simp only [pmf_norm]
  refine congrArg _ (funext fun rawCA => ?_)
  have hneIn := saeConfirmInputs_ne_of_ne_sae p hv ctx prof.scA prof.scB msgA msgB
  have hneBA : (saeConfirmQueryKey kck inB == saeConfirmQueryKey kck inA) = false :=
    beq_eq_false_iff_ne.mpr fun h => hneIn (saeConfirmQueryKey_inj h).2
  have hneBK : (saeConfirmQueryKey kck inB == saeKdfQueryKey encG kElem kdfCtx) = false :=
    beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inB).symm
  have hlkB : ([(saeConfirmQueryKey kck inA, rawCA),
      (saeKdfQueryKey encG kElem kdfCtx, rawKdf)]).lookup
      (saeConfirmQueryKey kck inB) = none := by
    simp [List.lookup_cons, hneBA, hneBK]
  rw [Cslib.memoize_of_none _ _ _ hlkB]
  simp only [pmf_norm]
  rfl

omit [NeZero q] in
/-- **Pointwise Shared-RO KDF-Miss Decoupling:** for fixed commits `(rA, mA, rB, mB)` whose KDF
query misses `cache₂` (and whose confirm entries in `cache₂` all share a single key `kck₂`),
running `saeHonestSessionOracleComp` on `cache₂` differs from drawing `(rawKdf, rawCA, rawCB)`
fresh and prepending onto `cache₂` by at most `1 / 2 ^ bKck`. -/
theorem sae_honestSession_of_kdf_miss_le (p : DragonflyParams q G) (encG : G ↪ List Bool)
    {variant : SAEVariant} (hv : variant ≠ .sae) (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (pwe : G) (hbKck : bKck ≤ w) (cache₂ : List (List Bool × List Bool)) (kck₂ : BitString bKck)
    (hConf : ∀ kck inp, cache₂.lookup (saeConfirmQueryKey kck inp) ≠ none → kck = kck₂)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) (rA mA rB mB : ZMod q)
    (hlkKdf : cache₂.lookup (saeKdfQueryKey encG (deriveSharedGroup pwe rA (commitFull pwe rB mB))
      (bytesToBitsBE (saeKdfContext p variant ctxSTA (commitFull pwe rA mA)
        (commitFull pwe rB mB)))) = none) :
    CloseTo
      ((ProbOracleComp.runWith (roDistHandler w)
        (saeHonestSessionOracleComp (bKck := bKck) (bConfirm := bConfirm) p encG variant ctxSTA scA
          scB pwe rA mA rB mB) cache₂).bind fun (tr, cache₁₂) =>
        (ProbOracleComp.runWith (roDistHandler w) (A tr) cache₁₂).map Prod.fst)
      ((BitString.uniformList w).bind fun rawKdf =>
       (BitString.uniformList w).bind fun rawCA =>
       (BitString.uniformList w).bind fun rawCB =>
         let msgA := commitFull pwe rA mA; let msgB := commitFull pwe rB mB
         let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
         let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
         let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
         (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩)
           ((saeKdfQueryKey encG (deriveSharedGroup pwe rA msgB)
               (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
             (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB ++ cache₂))).map
           Prod.fst)
      (2 ^ bKck : ℝ≥0∞)⁻¹ := by
  let msgA := commitFull pwe rA mA; let msgB := commitFull pwe rB mB
  let kElem := deriveSharedGroup pwe rA msgB
  let kdfCtx := bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)
  let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
  let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
  simp only [saeHonestSessionOracleComp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  dsimp only [roDistHandler, StateT.run]
  rw [Cslib.memoize_of_none _ _ _ hlkKdf]
  simp only [pmf_norm]
  have hsumKck : (∑' rawKdf, (BitString.uniformList w) rawKdf *
      if BitString.ofList bKck rawKdf = kck₂ then (1 : ℝ≥0∞) else 0) = (2 ^ bKck : ℝ≥0∞)⁻¹ := by
    have hmap := congrArg (fun d : PMF (BitString bKck) => d kck₂) (map_ofList_uniformList hbKck)
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] at hmap
    rw [← hmap]
    exact tsum_congr fun rawKdf => by
      by_cases h : BitString.ofList bKck rawKdf = kck₂
      · simp [h]
      · simp [h, Ne.symm h]
  rw [← hsumKck]
  refine CloseTo.bind_right_tsum (BitString.uniformList w) fun rawKdf _ => ?_
  by_cases hkck : BitString.ofList bKck rawKdf = kck₂
  · simp only [hkck, ↓reduceIte]
    exact Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)
  · simp only [hkck, ↓reduceIte]
    let kck : BitString bKck := BitString.ofList bKck rawKdf
    have hneIn := saeConfirmInputs_ne_of_ne_sae p hv ctxSTA scA scB msgA msgB
    have hlkA : cache₂.lookup (saeConfirmQueryKey kck inA) = none := by
      by_contra hne; exact hkck (hConf _ _ hne)
    have hlkB : cache₂.lookup (saeConfirmQueryKey kck inB) = none := by
      by_contra hne; exact hkck (hConf _ _ hne)
    have hlk1 : (((saeKdfQueryKey encG kElem kdfCtx, rawKdf) :: cache₂).lookup
        (saeConfirmQueryKey kck inA)) = none := by
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr
        (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inA).symm, hlkA]
    rw [Cslib.memoize_of_none _ _ _ hlk1]
    simp only [pmf_norm]
    refine CloseTo.bind_right (BitString.uniformList w) fun rawCA _ => ?_
    have hlk2 : (((saeConfirmQueryKey kck inA, rawCA) ::
        (saeKdfQueryKey encG kElem kdfCtx, rawKdf) :: cache₂).lookup
        (saeConfirmQueryKey kck inB)) = none := by
      have hneBA : saeConfirmQueryKey kck inB ≠ saeConfirmQueryKey kck inA :=
        fun h => hneIn (saeConfirmQueryKey_inj h).2
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hneBA,
        beq_eq_false_iff_ne.mpr
          (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem kdfCtx kck inB).symm, hlkB]
    rw [Cslib.memoize_of_none _ _ _ hlk2]
    simp only [pmf_norm]
    refine CloseTo.bind_right (BitString.uniformList w) fun rawCB _ => ?_
    dsimp only [saeConfirmTags, saeConfirmCache]
    rw [ite_eq_right (fun h => absurd h hneIn), ite_eq_right (fun h => absurd h hneIn)]
    simp only [List.cons_append, List.nil_append]
    rw [ROBitString.runWith_roDistHandler_lookup_congr w _
      (lookup_saeSession_comm encG kElem kdfCtx kck inA inB rawKdf rawCA rawCB cache₂)]
    exact CloseTo.refl _

private noncomputable def saeHonestRealBody (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (cache₂ : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (rA mA rB mB : ZMod q) : Game :=
  (ProbOracleComp.runWith (roDistHandler w)
    (saeHonestSessionOracleComp (bKck := bKck) (bConfirm := bConfirm) p encG variant ctxSTA scA scB
      pwe rA mA rB mB) cache₂).bind fun (tr, cache₁₂) =>
    (ProbOracleComp.runWith (roDistHandler w) (A tr) cache₁₂).map Prod.fst

private noncomputable def saeHonestPrepBody (p : DragonflyParams q G) (encG : G ↪ List Bool)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx) (scA scB : ℕ) (pwe : G)
    (cache₂ : List (List Bool × List Bool))
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    (rA mA rB mB : ZMod q) : Game :=
  (BitString.uniformList w).bind fun rawKdf =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
    let msgA := commitFull pwe rA mA; let msgB := commitFull pwe rB mB
    let inA := bytesToBitsBE (saeConfirmInput p variant ctxSTA scA msgA msgB)
    let inB := bytesToBitsBE (saeConfirmInput p variant ctxSTA.peerCtx scB msgB msgA)
    let tags := saeConfirmTags bConfirm inA inB rawCA rawCB
    (ProbOracleComp.runWith (roDistHandler w) (A ⟨msgA, msgB, tags.1, tags.2⟩)
      ((saeKdfQueryKey encG (deriveSharedGroup pwe rA msgB)
          (bytesToBitsBE (saeKdfContext p variant ctxSTA msgA msgB)), rawKdf) ::
        (saeConfirmCache (BitString.ofList bKck rawKdf) inA inB rawCA rawCB ++ cache₂))).map
      Prod.fst

/-- **Shared-RO Single-Session Decoupling Bound:** executing an honest passive `.saev2`/`.saev3`
session sequentially against a prior session's lazy-RO cache `cache₂` (containing at most one KDF
entry `(kElem₂, kdfCtx₂)` and confirm entries under a single `kck₂`) differs from sampling fresh
RO entries and prepending them onto `cache₂` (`saeSessionWithTailGame`) by at most
`2 / q ^ 2 + 1 / 2 ^ bKck`. -/
theorem sae_honestSession_vs_prepended_le [Fact q.Prime]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) {variant : SAEVariant} (hv : variant ≠ .sae)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ) {pwe : G} (hpwe : pwe ≠ 0) (hbKck : bKck ≤ w)
    (cache₂ : List (List Bool × List Bool))
    (kElem₂ : G) (kdfCtx₂ : List Bool) (kck₂ : BitString bKck)
    (hKdf : ∀ k c, cache₂.lookup (saeKdfQueryKey encG k c) ≠ none → k = kElem₂ ∧ c = kdfCtx₂)
    (hConf : ∀ kck inp, cache₂.lookup (saeConfirmQueryKey kck inp) ≠ none → kck = kck₂)
    (A : WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool) :
    Game.advantage
        ((PMF.uniformOfFintype (ZMod q)).bind fun rA =>
         (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
         (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
         (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
           (ProbOracleComp.runWith (roDistHandler w)
             (saeHonestSessionOracleComp (bKck := bKck) (bConfirm := bConfirm) p encG variant ctxSTA
               scA scB pwe rA mA rB mB) cache₂).bind fun (tr, cache₁₂) =>
             (ProbOracleComp.runWith (roDistHandler w) (A tr) cache₁₂).map Prod.fst)
        (saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe cache₂
          A) ≤
      2 / (q ^ 2 : ℝ≥0) + 1 / (2 ^ bKck : ℝ≥0) := by
  let _ : DecidableEq G := Classical.decEq G
  let R := saeHonestRealBody (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe cache₂ A
  let P := saeHonestPrepBody (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe cache₂ A
  have hswapL :
      ((PMF.uniformOfFintype (ZMod q)).bind fun rA => (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
       (PMF.uniformOfFintype (ZMod q)).bind fun rB => (PMF.uniformOfFintype (ZMod q)).bind fun mB =>
         R rA mA rB mB) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun rA => (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
       (PMF.uniformOfFintype (ZMod q)).bind fun mB => (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
         R rA mA rB mB) := by pmf_swap
  have hswapR :
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG variant ctxSTA scA scB pwe cache₂ A =
      ((PMF.uniformOfFintype (ZMod q)).bind fun rA => (PMF.uniformOfFintype (ZMod q)).bind fun rB =>
       (PMF.uniformOfFintype (ZMod q)).bind fun mB => (PMF.uniformOfFintype (ZMod q)).bind fun mA =>
         P rA mA rB mB) := by
    dsimp only [saeSessionWithTailGame, P, saeHonestPrepBody]; pmf_swap
  have hpt (rA mA rB mB : ZMod q) : CloseTo (R rA mA rB mB) (P rA mA rB mB)
      ((if deriveSharedGroup pwe rA (commitFull pwe rB mB) = kElem₂ ∧
          bytesToBitsBE (saeKdfContext p variant ctxSTA (commitFull pwe rA mA)
            (commitFull pwe rB mB)) = kdfCtx₂
        then (1 : ℝ≥0∞) else 0) + (2 ^ bKck : ℝ≥0∞)⁻¹) := by
    by_cases hbad : deriveSharedGroup pwe rA (commitFull pwe rB mB) = kElem₂ ∧
        bytesToBitsBE (saeKdfContext p variant ctxSTA (commitFull pwe rA mA)
          (commitFull pwe rB mB)) = kdfCtx₂
    · simp only [hbad]
      exact (Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)).mono le_self_add
    · simp only [hbad, ↓reduceIte, zero_add]
      exact sae_honestSession_of_kdf_miss_le p encG hv ctxSTA scA scB pwe hbKck cache₂ kck₂ hConf
        A rA mA rB mB (by by_contra hne; exact hbad (hKdf _ _ hne))
  rw [← Game.closeTo_iff_advantage_le, hswapR]
  have hmid := CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod q)) fun rA _ =>
    CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod q)) fun rB _ =>
    CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod q)) fun mB _ =>
    CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod q)) fun mA _ => hpt rA mA rB mB
  rw [← hswapL] at hmid
  refine hmid.mono ?_
  have hadd (g : ZMod q → ℝ≥0∞) (c : ℝ≥0∞) :
      (∑' x : ZMod q, (PMF.uniformOfFintype (ZMod q)) x * (g x + c)) =
        (∑' x : ZMod q, (PMF.uniformOfFintype (ZMod q)) x * g x) + c := by
    simp_rw [mul_add]
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hadd]
  rw [ENNReal.coe_add, one_div, ENNReal.coe_inv (pow_ne_zero bKck two_ne_zero),
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact add_le_add (prob_saeKdf_collision_le p variant ctxSTA hpwe kElem₂ kdfCtx₂) le_rfl

private theorem sae_session_drop_mac_avg [Fact q.Prime] [Fintype G]
    {Mac α : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hv : prof.variant ≠ .sae) (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w) (μ : PMF α)
    (tailOf : α → List (List Bool × List Bool))
    (Aof : α → Mac → WPA3SAETranscript q bConfirm G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ a mac tr, (Aof a mac tr).IsQueryBounded qMax) :
    Game.advantage
        (μ.bind fun a => (PMF.uniformOfFintype Mac).bind fun mac =>
          saeSessionWithTailGame (bKck := bKck) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac))
            (tailOf a) (Aof a mac))
        (μ.bind fun a => (PMF.uniformOfFintype Mac).bind fun mac =>
          saeUniformWithTailGame (w := w) (tailOf a) (Aof a mac)) ≤
      (∑' a, (μ a).toNNReal * ((Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
            (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof.variant
              (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
              (prof.pweForMac p (macBytes mac)) (tailOf a) (Aof a mac)))) +
        (4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
          (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) := by
  let c : ℝ≥0 := 4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
    (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)
  refine advantage_bind_le_tsum_add μ _ _ _ c
    (fun _ => avg_le_one _ fun _ => Game.advantage_le_one _ _) fun a _ => ?_
  rw [← Game.closeTo_iff_advantage_le, ← PMF.tsum_uniformOfFintype_add _ c]
  refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Mac) fun mac _ => ?_
  rw [Game.closeTo_iff_advantage_le]
  simpa only [c, add_assoc] using
    sae_session_drop_with_tail (bKck := bKck) (w := w) p encG hv (prof.toCtx (macBytes mac))
      prof.scA prof.scB hcard sampleWidth (hpwe mac) hbKck hbConf (tailOf a) (Aof a mac)
      (hQ a mac)

omit [AddCommGroup G] in
private theorem lookup_three_sae_cache_spec (encG : G ↪ List Bool) (kElem₂ : G)
    (kdfCtx₂ : List Bool) (kck₂ : BitString bKck) (inA₂ inB₂ rawKdf₂ rawCA₂ rawCB₂ : List Bool) :
    let c := [(saeConfirmQueryKey kck₂ inB₂, rawCB₂), (saeConfirmQueryKey kck₂ inA₂, rawCA₂),
      (saeKdfQueryKey encG kElem₂ kdfCtx₂, rawKdf₂)]
    (∀ k ctx, c.lookup (saeKdfQueryKey encG k ctx) ≠ none → k = kElem₂ ∧ ctx = kdfCtx₂) ∧
    (∀ kck inp, c.lookup (saeConfirmQueryKey kck inp) ≠ none → kck = kck₂) := by
  refine ⟨fun k ctx hne => ?_, fun kck inp hne => ?_⟩
  · simp only [List.lookup_cons, List.lookup_nil,
      beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG k ctx kck₂ inB₂),
      beq_eq_false_iff_ne.mpr (saeKdfQueryKey_ne_saeConfirmQueryKey encG k ctx kck₂ inA₂)] at hne
    by_cases h : saeKdfQueryKey encG k ctx = saeKdfQueryKey encG kElem₂ kdfCtx₂
    · exact saeKdfQueryKey_inj encG h
    · rw [beq_eq_false_iff_ne.mpr h] at hne; exact absurd rfl hne
  · simp only [List.lookup_cons, List.lookup_nil, beq_eq_false_iff_ne.mpr
      (saeKdfQueryKey_ne_saeConfirmQueryKey encG kElem₂ kdfCtx₂ kck inp).symm] at hne
    by_cases h1 : saeConfirmQueryKey kck inp = saeConfirmQueryKey kck₂ inB₂
    · exact (saeConfirmQueryKey_inj h1).1
    · rw [beq_eq_false_iff_ne.mpr h1] at hne
      by_cases h2 : saeConfirmQueryKey kck inp = saeConfirmQueryKey kck₂ inA₂
      · exact (saeConfirmQueryKey_inj h2).1
      · rw [beq_eq_false_iff_ne.mpr h2] at hne; exact absurd rfl hne

/-- **Two-Session Shared-ROM Payload-Only Unlinkability (`SAEv2` / `SAEv3`):** against any
`qMax`-query passive adversary observing `SAEMacRandView` (omitting plaintext 802.11 fields
`apMac`/BSSID, beacon `ssid`, `scA`/`scB`, `passwordId`, `mode`, and `variant`) with access to
**one single shared lazy random oracle** across two honest MAC-randomized `.saev2`/`.saev3`
sessions `(prof₂, prof₁)` (zero cache shadowing), distinguishing `saeTwoSessionRealGame` from the
profile-independent `saeTwoSessionIdealGame` has advantage at most the sum of the two expected
approximate-PPT `saeTailDdhDistinguisher` DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q) + 2 * (qMax / 2 ^ bKck) + 2 / q ^ 2 + 1 / 2 ^ bKck`. -/
theorem sae_twoSession_sharedRO_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hv₁ : prof₁.variant ≠ .sae) (hv₂ : prof₂.variant ≠ .sae)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKck : bKck ≤ w) (hbConf : bConfirm ≤ w)
    (A : SAEMacRandView Mac q bConfirm G → SAEMacRandView Mac q bConfirm G →
      FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v₁ v₂, (A v₁ v₂).IsQueryBounded qMax) :
    Game.advantage
        (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A)
        (saeTwoSessionIdealGame (w := w) A) ≤
      (∑' p₂, (saeHonestSessionRun (bKck := bKck) (bConfirm := bConfirm) (w := w) p encG macBytes
            prof₂ [] p₂).toNNReal *
          ((Fintype.card Mac : ℝ≥0)⁻¹ *
            ∑ mac₁ : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac₁))
              (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₁.variant
                (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB sampleWidth
                (prof₁.pweForMac p (macBytes mac₁)) p₂.2 (fun tr₁ => A ⟨mac₁, tr₁⟩ p₂.1)))) +
        (∑' v₁, (saeUniformMacRandViewLaw (Mac := Mac) (q := q) (bConfirm := bConfirm)
            (G := G) v₁).toNNReal *
          ((Fintype.card Mac : ℝ≥0)⁻¹ *
            ∑ mac₂ : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac₂))
              (saeTailDdhDistinguisher (bKck := bKck) (w := w) p encG prof₂.variant
                (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB sampleWidth
                (prof₂.pweForMac p (macBytes mac₂)) [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)))) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 / (q ^ 2 : ℝ≥0) + 1 / (2 ^ bKck : ℝ≥0) := by
  let μ₁ := saeUniformMacRandViewLaw (Mac := Mac) (q := q) (bConfirm := bConfirm) (G := G)
  let μ₂ := saeHonestSessionRun (bKck := bKck) (bConfirm := bConfirm) (w := w) p encG macBytes
    prof₂ []
  let prepGame : Game :=
    μ₂.bind fun p₂ => (PMF.uniformOfFintype Mac).bind fun mac₁ =>
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG prof₁.variant
        (prof₁.toCtx (macBytes mac₁)) prof₁.scA prof₁.scB (prof₁.pweForMac p (macBytes mac₁))
        p₂.2 (fun tr₁ => A ⟨mac₁, tr₁⟩ p₂.1)
  let mid : Game :=
    μ₁.bind fun v₁ => (PMF.uniformOfFintype Mac).bind fun mac₂ =>
      saeSessionWithTailGame (bKck := bKck) (w := w) p encG prof₂.variant
        (prof₂.toCtx (macBytes mac₂)) prof₂.scA prof₂.scB (prof₂.pweForMac p (macBytes mac₂)) []
        (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩)
  have h0 : Game.advantage
      (saeTwoSessionRealGame (bKck := bKck) (w := w) p encG macBytes prof₁ prof₂ A) prepGame ≤
      2 / (q ^ 2 : ℝ≥0) + 1 / (2 ^ bKck : ℝ≥0) := by
    rw [← Game.closeTo_iff_advantage_le]
    dsimp only [saeTwoSessionRealGame, prepGame, μ₂]
    refine CloseTo.bind_right _ fun ⟨v₂, cache₂⟩ hsupp => ?_
    rw [saeHonestSessionRun_empty_eq p encG macBytes prof₂ hv₂] at hsupp
    supp_cases hsupp with ⟨mac₂, rA₂, mA₂, rB₂, mB₂, rawKdf₂, _, rawCA₂, _, rawCB₂, _, rfl, rfl⟩
    dsimp only [saeHonestSessionRun]
    simp only [PMF.bind_bind, pmf_norm, PMF.map, Function.comp_def]
    peel_binds mac₁
    exact Game.closeTo_iff_advantage_le.mpr
      (sae_honestSession_vs_prepended_le p encG hv₁ (prof₁.toCtx (macBytes mac₁)) prof₁.scA
        prof₁.scB (hpwe₁ mac₁) hbKck _ _ _ _
        (lookup_three_sae_cache_spec (bKck := bKck) encG _ _ _ _ _ rawKdf₂ rawCA₂ rawCB₂).1
        (lookup_three_sae_cache_spec (bKck := bKck) encG _ _ _ _ _ rawKdf₂ rawCA₂ rawCB₂).2
        (fun tr₁ => A ⟨mac₁, tr₁⟩ _))
  have hmid_eq : mid =
      μ₂.bind fun p₂ => (PMF.uniformOfFintype Mac).bind fun mac₁ =>
        saeUniformWithTailGame (w := w) p₂.2 (fun tr₁ => A ⟨mac₁, tr₁⟩ p₂.1) := by
    have hcomm := PMF.bind_comm μ₁ μ₂ fun v₁ p₂ =>
      (ProbOracleComp.runWith (roDistHandler w) (A v₁ p₂.1) p₂.2).map Prod.fst
    refine (Eq.trans ?_ hcomm).trans (by
      simp only [μ₁, saeUniformMacRandViewLaw, saeUniformWithTailGame, pmf_norm])
    dsimp only [mid, μ₂]
    rw [saeHonestSessionRun_empty_eq p encG macBytes prof₂ hv₂]
    refine congrArg _ (funext fun v₁ => ?_)
    simp only [saeSessionWithTailGame, saeConfirmTags, saeConfirmCache, List.append_nil, pmf_norm]
    repeat (refine congrArg _ (funext fun _ => ?_))
    simp only [saeConfirmInputs_ne_of_ne_sae p hv₂, ↓reduceIte]
    exact (ROBitString.runWith_roDistHandler_lookup_congr w _
      (lookup_saeSession_comm encG _ _ _ _ _ _ _ _ [])).symm
  have h1 := sae_session_drop_mac_avg (bKck := bKck) (w := w) p encG macBytes hcard sampleWidth
    prof₁ hv₁ hpwe₁ hbKck hbConf μ₂ Prod.snd (fun p₂ mac₁ tr₁ => A ⟨mac₁, tr₁⟩ p₂.1)
    (fun _ _ _ => hQ _ _)
  rw [← hmid_eq] at h1
  have h2 := sae_session_drop_mac_avg (bKck := bKck) (w := w) p encG macBytes hcard sampleWidth
    prof₂ hv₂ hpwe₂ hbKck hbConf μ₁ (fun _ => []) (fun v₁ mac₂ tr₂ => A v₁ ⟨mac₂, tr₂⟩)
    (fun _ _ _ => hQ _ _)
  have hideal : saeTwoSessionIdealGame (w := w) A =
      μ₁.bind fun v₁ => (PMF.uniformOfFintype Mac).bind fun mac₂ =>
        saeUniformWithTailGame (w := w) [] (fun tr₂ => A v₁ ⟨mac₂, tr₂⟩) := by
    simp only [saeTwoSessionIdealGame, μ₁, saeUniformMacRandViewLaw, pmf_norm]
  rw [← hideal] at h2
  game_trans [prepGame, mid] using [h0, h1, h2]

end SharedROMUnlinkability

/-! ### Section 4: SAE-PK Plaintext-`K_AP` Attack vs `SAE-PK+` Payload Unlinkability -/

section SAEPKPrivacySeparation

variable {q bKck bPmk bKek bConfirm bBundle w : ℕ} [NeZero q]
  {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- 0-query passive distinguisher against standard SAE-PK checking whether `payload.kAp` matches a
target AP public key `targetKAp`. -/
def saePkApKeyDistinguisher (targetKAp : List Byte)
    (payload : SAEPKConfirmPayload bConfirm) : Bool :=
  decide (payload.kAp = targetKAp)

omit [NeZero q] in
/-- **Standard SAE-PK Breaks AP/Network Unlinkability (Exact Advantage `1`):** because standard
SAE-PK transmits `kAp` in plaintext in `SAEPKConfirmPayload`, for ANY two APs with distinct public
keys `kAp₁ ≠ kAp₂` (even with freshly randomized client MACs and arbitrary modifiers/secrets), the
0-query distinguisher `saePkApKeyDistinguisher kAp₁` separates their confirm payloads with **exact
advantage `1`**. -/
theorem saepk_plaintext_kAp_breaks_ap_unlinkability (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant₁ variant₂ : SAEVariant) (ctxAP₁ ctxAP₂ : SAESessionCtx)
    (kck₁ kck₂ : BitString bKck) (kek₁ kek₂ : BitString bKek) (sc₁ sc₂ : ℕ)
    (apMsg₁ staMsg₁ apMsg₂ staMsg₂ : CommitMsg q G)
    (mod₁ mod₂ kAp₁ kAp₂ : List Byte) (sk₁ sk₂ : List Bool) (hne : kAp₁ ≠ kAp₂) :
    Game.advantage
        ((ProbComp.eval (saePkApConfirm p ks cfg variant₁ ctxAP₁ kck₁ kek₁ sc₁ apMsg₁ staMsg₁
          mod₁ kAp₁ sk₁)).map (saePkApKeyDistinguisher kAp₁))
        ((ProbComp.eval (saePkApConfirm p ks cfg variant₂ ctxAP₂ kck₂ kek₂ sc₂ apMsg₂ staMsg₂
          mod₂ kAp₂ sk₂)).map (saePkApKeyDistinguisher kAp₁)) = 1 := by
  have h1 : (ProbComp.eval (saePkApConfirm p ks cfg variant₁ ctxAP₁ kck₁ kek₁ sc₁ apMsg₁ staMsg₁
      mod₁ kAp₁ sk₁)).map (saePkApKeyDistinguisher kAp₁) = PMF.pure true := by
    simp only [saePkApConfirm, saePkApKeyDistinguisher, pmf_norm, PMF.map, Function.comp_def,
      decide_true, PMF.bind_const]
  have h2 : (ProbComp.eval (saePkApConfirm p ks cfg variant₂ ctxAP₂ kck₂ kek₂ sc₂ apMsg₂ staMsg₂
      mod₂ kAp₂ sk₂)).map (saePkApKeyDistinguisher kAp₁) = PMF.pure false := by
    simp only [saePkApConfirm, saePkApKeyDistinguisher, pmf_norm, PMF.map, Function.comp_def,
      hne.symm, decide_false, PMF.bind_const]
  rw [h1, h2]
  apply NNReal.eq
  simp [Game.succProbability]

/-- Observed passive payload-only `SAE-PK+` session view under MAC randomization:
`(staMac, transcript)`. Omits plaintext 802.11 frame-header and negotiation fields: `apMac`/BSSID,
beacon `ssid`, send-confirm counters `scA`/`scB`, `passwordId`, `mode` (H&P vs H2E commit status
code), and `variant` signaling. -/
structure SAEPKPlusMacRandView (Mac : Type) (q bConfirm bBundle : ℕ) (G : Type) where
  /-- Freshly randomized client MAC address. -/
  staMac : Mac
  /-- Passive `SAE-PK+` transcript including the `KEK`-wrapped bundle ciphertext. -/
  transcript : SAEPKPlusPassiveView q bConfirm bBundle G
  deriving DecidableEq

/-- Completely profile- and AP-key-independent uniform `SAE-PK+` passive ideal game. -/
noncomputable def saePkPlusUniformIdealGame [Fintype G]
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let msgA ← ProbComp.uniform (CommitMsg q G)
  let msgB ← ProbComp.uniform (CommitMsg q G)
  let cA ← sampleBits bConfirm
  let cB ← sampleBits bConfirm
  let ct ← sampleBits bBundle
  let out ← ((A ⟨⟨msgA, msgB, cA, cB⟩, ct⟩).runState (roHandler w)).run []
  return out.1

private noncomputable def saePkPlusRawIdealGame [Fintype G]
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) : Game :=
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgA =>
  (PMF.uniformOfFintype (CommitMsg q G)).bind fun msgB =>
  (BitString.uniformList w).bind fun rawCA =>
  (BitString.uniformList w).bind fun rawCB =>
  (PMF.uniformOfFintype (BitString bBundle)).bind fun ct =>
    (ProbOracleComp.runWith (roDistHandler w)
      (A ⟨⟨msgA, msgB, BitString.ofList bConfirm rawCA, BitString.ofList bConfirm rawCB⟩, ct⟩)
      []).map Prod.fst

private theorem advantage_saePkPlusIdeal_raw_le [Fintype G]
    (hcard : Fintype.card G = q) (p : DragonflyParams q G) (variant : SAEVariant)
    (ctxSTA : SAESessionCtx) (scA scB : ℕ)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (saePkPlusPassiveIdealGame (w := w) p variant ctxSTA scA scB A))
        (saePkPlusRawIdealGame (w := w) A) ≤
      1 / (q ^ 2 : ℝ≥0) := by
  simp only [saePkPlusPassiveIdealGame, saePkPlusRawIdealGame, ProbOracleComp.eval_runState,
    eval_roHandler, BitString.eval_sampleList, ProbComp.eval_uniform, eval_sampleBits, pmf_norm,
    PMF.map, Function.comp_def]
  exact advantage_uniform_commits_of_ne hcard _ _ fun msgA msgB hne => by
    simp only [saeConfirmTags, saeConfirmInputs_ne_of_ne_commit p variant ctxSTA scA scB hne,
      ↓reduceIte]

omit [Module (ZMod q) G] in
private theorem saePkPlusRawIdealGame_eq_uniform [Fintype G] (hbConf : bConfirm ≤ w)
    (A : SAEPKPlusPassiveView q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    saePkPlusRawIdealGame (w := w) A =
      ProbComp.eval (saePkPlusUniformIdealGame (w := w) A) := by
  simp only [saePkPlusRawIdealGame, saePkPlusUniformIdealGame, ProbOracleComp.eval_runState,
    eval_roHandler, ProbComp.eval_uniform, eval_sampleBits, ← map_ofList_uniformList hbConf,
    pmf_norm, PMF.map, Function.comp_def]

/-- Single-session MAC-randomized passive `SAE-PK+` game for profile `prof` and bundle builder
`mkBundle`. -/
noncomputable def saePkPlusMacRandRealGame {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (prof : SAENetworkProfile)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let mac ← ProbComp.uniform Mac
  saePkPlusPassiveRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (prof.pweForMac p (macBytes mac)) (mkBundle mac)
    (fun tr => A ⟨mac, tr⟩)

/-- Profile- and AP-key-independent ideal MAC-randomized `SAE-PK+` game. -/
noncomputable def saePkPlusMacRandIdealGame {Mac : Type} [Fintype Mac] [Nonempty Mac] [Fintype G]
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool) :
    Experiment := do
  let mac ← ProbComp.uniform Mac
  saePkPlusUniformIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)

private theorem saepkPlus_macRand_unlink_raw_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Game.advantage
        (ProbComp.eval (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG
          macBytes prof mkBundle A))
        ((PMF.uniformOfFintype Mac).bind fun mac =>
          saePkPlusRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (mkBundle mac) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) + 1 / (q ^ 2 : ℝ≥0) := by
  simp only [saePkPlusMacRandRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (advantage_bind_uniform_le_avg_add _ _ _
    (4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) + (qMax : ℝ≥0) / (q : ℝ≥0) +
      (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) +
      1 / (q ^ 2 : ℝ≥0)) fun mac => ?_).trans_eq (by ring)
  have hadv := saepkPlus_passive_transcript_adv_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    prof.variant (prof.toCtx (macBytes mac)) prof.scA prof.scB hcard sampleWidth (hpwe mac) hbKdf
    hbBundle (mkBundle mac) (fun tr => A ⟨mac, tr⟩) (fun tr => hQ ⟨mac, tr⟩)
  have hraw := advantage_saePkPlusIdeal_raw_le (w := w) hcard p prof.variant
    (prof.toCtx (macBytes mac)) prof.scA prof.scB (fun tr => A ⟨mac, tr⟩)
  simp only [Experiment.advantage] at hadv
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hadv hraw).trans_eq (by ring))

/-- **Single-Session Payload-Only Unlinkability of Hardened `SAE-PK+` (All Variants, RO-Pad
Model):** single-session payload-only bound in the fixed-length deterministic RO-pad model
(`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than `Protocol.lean`'s `saePkPlusApConfirm` /
`SAEPKWrap` (`AES-SIV`) over probabilistic signatures), covering all variants including `.sae`.
Unlike standard SAE-PK (broken with advantage `1` via
`saepk_plaintext_kAp_breaks_ap_unlinkability`), encrypting the bundle under `KEK` hides `K_AP`,
`M`, password, and client identity inside `SAEPKPlusMacRandView` (omitting plaintext 802.11 fields
`apMac`/BSSID, beacon `ssid`, `scA`/`scB`, `passwordId`, `mode`, and `variant`) under MAC
randomization, with advantage at most the `Mac`-averaged approximate-PPT DDH advantage plus
`4 * (q / 2 ^ sampleWidth) + qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek + 1 / q ^ 2`. -/
theorem saepkPlus_macRand_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof : SAENetworkProfile)
    (hpwe : ∀ mac : Mac, prof.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbConf : bConfirm ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof
          mkBundle A)
        (saePkPlusMacRandIdealGame (w := w) A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
        ∑ mac : Mac, ddhAdvantage q (prof.pweForMac p (macBytes mac))
          (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof.variant
            (prof.toCtx (macBytes mac)) prof.scA prof.scB sampleWidth
            (prof.pweForMac p (macBytes mac)) (mkBundle mac) (fun tr => A ⟨mac, tr⟩)) +
        4 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        (qMax : ℝ≥0) / (q : ℝ≥0) + (qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0) +
        (qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0) + 1 / (q ^ 2 : ℝ≥0) := by
  have hideal : ProbComp.eval (saePkPlusMacRandIdealGame (w := w) A) =
      (PMF.uniformOfFintype Mac).bind fun mac =>
        saePkPlusRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩) := by
    simp only [saePkPlusMacRandIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      saePkPlusRawIdealGame_eq_uniform hbConf]
  simpa only [Experiment.advantage, hideal] using
    saepkPlus_macRand_unlink_raw_le (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes hcard
      sampleWidth prof hpwe hbKdf hbBundle mkBundle A hQ

/-- **Single-Session Cross-Network Payload-Only Unlinkability of Hardened `SAE-PK+` (All Variants,
RO-Pad Model):** single-session payload-only bound in the fixed-length deterministic RO-pad model
(`mkBundle msgA msgB + H_wrap(KEK, inB)`, rather than `Protocol.lean`'s `saePkPlusApConfirm` /
`SAEPKWrap` (`AES-SIV`) over probabilistic signatures), covering all variants including `.sae`.
Distinguishing any two `SAE-PK+` networks `(prof₁, mkBundle₁)` and `(prof₂, mkBundle₂)` (even with
distinct AP public keys `kAp₁ ≠ kAp₂`) from `SAEPKPlusMacRandView` (omitting plaintext 802.11
fields `apMac`/BSSID, beacon `ssid`, `scA`/`scB`, `passwordId`, `mode`, and `variant`) has
advantage at most the sum of their `Mac`-averaged approximate-PPT DDH advantages plus
`8 * (q / 2 ^ sampleWidth) + 2 * (qMax / q + qMax / 2 ^ bKck + qMax / 2 ^ bKek) + 2 / q ^ 2`. -/
theorem saepkPlus_crossNetwork_unlinkability_le [Fact q.Prime] [Fintype G]
    {Mac : Type} [Fintype Mac] [Nonempty Mac]
    (p : DragonflyParams q G) (encG : G ↪ List Bool) (macBytes : Mac → List Byte)
    (hcard : Fintype.card G = q) (sampleWidth : ℕ) (prof₁ prof₂ : SAENetworkProfile)
    (hpwe₁ : ∀ mac : Mac, prof₁.pweForMac p (macBytes mac) ≠ 0)
    (hpwe₂ : ∀ mac : Mac, prof₂.pweForMac p (macBytes mac) ≠ 0)
    (hbKdf : bKck + bKek ≤ w) (hbBundle : bBundle ≤ w)
    (mkBundle₁ mkBundle₂ : Mac → CommitMsg q G → CommitMsg q G → BitString bBundle)
    (A : SAEPKPlusMacRandView Mac q bConfirm bBundle G → FunctionOracleComp Unit Bool)
    {qMax : ℕ} (hQ : ∀ v, (A v).IsQueryBounded qMax) :
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₁
          mkBundle₁ A)
        (saePkPlusMacRandRealGame (bKck := bKck) (bKek := bKek) (w := w) p encG macBytes prof₂
          mkBundle₂ A) ≤
      (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₁.pweForMac p (macBytes mac))
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₁.variant
              (prof₁.toCtx (macBytes mac)) prof₁.scA prof₁.scB sampleWidth
              (prof₁.pweForMac p (macBytes mac)) (mkBundle₁ mac) (fun tr => A ⟨mac, tr⟩)) +
        (Fintype.card Mac : ℝ≥0)⁻¹ *
          ∑ mac : Mac, ddhAdvantage q (prof₂.pweForMac p (macBytes mac))
            (saePkPlusDdhDistinguisher (bKck := bKck) (bKek := bKek) (w := w) p encG prof₂.variant
              (prof₂.toCtx (macBytes mac)) prof₂.scA prof₂.scB sampleWidth
              (prof₂.pweForMac p (macBytes mac)) (mkBundle₂ mac) (fun tr => A ⟨mac, tr⟩)) +
        8 * ((q : ℝ≥0) / (2 ^ sampleWidth : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (q : ℝ≥0)) + 2 * ((qMax : ℝ≥0) / (2 ^ bKck : ℝ≥0)) +
        2 * ((qMax : ℝ≥0) / (2 ^ bKek : ℝ≥0)) + 2 / (q ^ 2 : ℝ≥0) := by
  have hb₁ := saepkPlus_macRand_unlink_raw_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard sampleWidth prof₁ hpwe₁ hbKdf hbBundle mkBundle₁ A hQ
  have hb₂ := saepkPlus_macRand_unlink_raw_le (bKck := bKck) (bKek := bKek) (w := w) p encG
    macBytes hcard sampleWidth prof₂ hpwe₂ hbKdf hbBundle mkBundle₂ A hQ
  simp only [Experiment.advantage]
  game_trans [(PMF.uniformOfFintype Mac).bind fun mac =>
    saePkPlusRawIdealGame (w := w) (fun tr => A ⟨mac, tr⟩)] using [hb₁, hb₂]

end SAEPKPrivacySeparation

/-! ### Section 5: Concrete Privacy Non-Vacuity Witnesses (`ZMod 7`, `Fin 4`, `qMax = 1`) -/

section Witnesses

open Cslib.Crypto.Protocols.PAKE.CPace

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def privEncZ7 (x : ZMod 7) : List Byte :=
  [⟨x.val, by have := x.val_lt; omega⟩]

private def privDecZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private theorem privDecZ7_enc (x : ZMod 7) : privDecZ7 (privEncZ7 x) = some x := by
  simp [privEncZ7, privDecZ7, x.val_lt]

private def privParamsZ7 : DragonflyParams 7 (ZMod 7) where
  encode := privEncZ7
  encodeShared := privEncZ7
  decode := privDecZ7
  decode_encode := privDecZ7_enc
  hashPWE _ _ := 1
  hashToPT _ _ _ := 1
  deriveMacScalar _ := 1

private def privEncZ7Bits : ZMod 7 ↪ List Bool where
  toFun x := bytesToBitsBE (privEncZ7 x)
  inj' x y h := by
    have h1 := congrArg bitsToBytesBE? h
    simp only [bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] at h1
    exact Option.some.inj (by rw [← privDecZ7_enc x, ← privDecZ7_enc y, h1])

private def privKeySchedule : SAEKeySchedule 4 4 4 4 where
  kdfSAE shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4))
  kdfSAEPK shared ctx :=
    let b := bytesToBitsBE (shared ++ ctx)
    (BitString.ofList 4 b, BitString.ofList 4 (b.drop 4), BitString.ofList 4 (b.drop 8))
  confirmMac kck inp :=
    BitString.ofList 4 (List.ofFn kck ++ bytesToBitsBE inp)

private def privTrivialSig : WordSignatureScheme where
  keyGen _ := pure (bytesToBitsBE [0xaa], [true])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const (bytesToBitsBE [0xaa], [true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign _ _ _ _ msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def privPkConfig : SAEPKConfig 4 where
  sec := 1
  fpBits := 8
  fpHash _ := List.replicate 16 false
  sigScheme := privTrivialSig
  modWrap := ⟨fun _ m => m, fun _ c => some c, fun _ _ => rfl⟩
  bundleWrap :=
    { wrap := fun _ b => lvCat [b.modifier, b.kAp, b.keyAuth.map fun x => if x then 1 else 0]
      unwrap := fun _ c => do
        let (m, r1) ← parsePrependLen c
        let (k, r2) ← parsePrependLen r1
        let (sigB, _) ← parsePrependLen r2
        some ⟨m, k, sigB.map fun x => x != 0⟩
      unwrap_wrap := fun _ b => by
        have hdec : (b.keyAuth.map fun x => if x then (1 : Byte) else 0).map (fun x => x != 0) =
            b.keyAuth := by
          rw [List.map_map]
          have hfn : ((fun x : Byte => x != 0) ∘ fun x : Bool => if x then (1 : Byte) else 0) =
              id := by funext x; cases x <;> decide
          simp [hfn]
        have hlast : parsePrependLen (prependLen (b.keyAuth.map fun x => if x then 1 else 0)) =
            some (b.keyAuth.map (fun x => if x then 1 else 0), []) := by
          simpa only [List.append_nil] using
            parsePrependLen_append (b.keyAuth.map fun x => if x then 1 else 0) []
        simp only [lvCat_cons, lvCat_nil, List.append_nil, Option.bind_eq_bind,
          parsePrependLen_append, Option.bind_some, hlast, hdec] }

private def privMacSta : List Byte := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06]
private def privMacAp : List Byte := [0x10, 0x20, 0x30, 0x40, 0x50, 0x60]

private def privMacBytes (i : Fin 4) : List Byte :=
  [⟨i.val, by omega⟩, 0x02, 0x03, 0x04, 0x05, 0x06]

private def privProf₁ : SAENetworkProfile :=
  ⟨asciiBytes "CafeWiFi", asciiBytes "pass-one", [], privMacAp, .saev3, .hashToElement, 1, 1⟩

private def privProf₂ : SAENetworkProfile :=
  ⟨asciiBytes "HomeWiFi", asciiBytes "pass-two", [], privMacSta, .saev2, .huntingAndPecking, 1, 1⟩

private def privProfSae : SAENetworkProfile :=
  ⟨asciiBytes "LegacyWiFi", asciiBytes "pass-sae", [], privMacAp, .sae, .hashToElement, 1, 1⟩

private theorem privProf₁_pwe_ne_zero (m : Fin 4) :
    privProf₁.pweForMac privParamsZ7 (privMacBytes m) ≠ 0 := by
  fin_cases m <;> decide

private theorem privProf₂_pwe_ne_zero (m : Fin 4) :
    privProf₂.pweForMac privParamsZ7 (privMacBytes m) ≠ 0 := by
  fin_cases m <;> decide

private theorem privProfSae_pwe_ne_zero (m : Fin 4) :
    privProfSae.pweForMac privParamsZ7 (privMacBytes m) ≠ 0 := by
  fin_cases m <;> decide

/-- Non-vacuous fixed-MAC sharpness, commit-layer unlinkability, and single/two-session shared-ROM
unlinkability witnesses on `ZMod 7`, `Fin 4`, `sampleWidth = 8`, `qMax = 1` (< 1 explicit bound),
including standard `.sae`. -/
private example :
    let A1 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let A2 : SAEMacRandView (Fin 4) 7 4 (ZMod 7) → SAEMacRandView (Fin 4) 7 4 (ZMod 7) →
        FunctionOracleComp Unit Bool :=
      fun _ _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    Game.advantage
        (fixedMacSameClientGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher)
        (fixedMacTwoClientsGame (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ())
          macEqualityDistinguisher) =
      1 - (Fintype.card (Fin 4) : ℝ≥0)⁻¹ ∧
    macRandCommitFullLaw 7 (fun m : Fin 4 => privProf₁.pweForMac privParamsZ7 (privMacBytes m)) =
      macRandCommitFullLaw 7
        (fun m : Fin 4 => privProf₂.pweForMac privParamsZ7 (privMacBytes m)) ∧
    Experiment.advantage
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes
          privProfSae A1)
        (saeMacRandRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes privProf₂
          A1) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 / (7 ^ 2 : ℝ≥0) ∧
    Game.advantage
        (saeTwoSessionRealGame (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits privMacBytes
          privProf₁ privProf₂ A2)
        (saeTwoSessionIdealGame (w := 8) A2) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 / (7 ^ 2 : ℝ≥0) + 1 / (2 ^ 4 : ℝ≥0) ∧
    (8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 / (7 ^ 2 : ℝ≥0) + 1 / (2 ^ 4 : ℝ≥0) < 1) := by
  intro A1 A2
  have hQ1 : ∀ v, (A1 v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hQ2 : ∀ v₁ v₂, (A2 v₁ v₂).IsQueryBounded 1 := fun _ _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hddh1 (prof : SAENetworkProfile) (m : Fin 4) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saeTranscriptDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits prof.variant
          (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) (fun tr => A1 ⟨m, tr⟩)) = 0 := by
    simp only [A1, ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTranscriptDdhDistinguisher, saeDdhDistinguisher, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      eval_roHandler, pmf_norm, PMF.bind_const, Game.advantage_self]
  have hddh2 (prof : SAENetworkProfile) (m : Fin 4) (tail : List (List Bool × List Bool)) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saeTailDdhDistinguisher (bKck := 4) (bConfirm := 4) (w := 8) privParamsZ7 privEncZ7Bits
          prof.variant (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) tail
          (fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false)) = 0 := by
    simp only [ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saeTailDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hcross := sae_crossNetwork_unlinkability_le (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits
    privMacBytes (ZMod.card 7) 8 privProfSae privProf₂ privProfSae_pwe_ne_zero privProf₂_pwe_ne_zero
    (by decide) A1 hQ1
  simp only [hddh1, Finset.sum_const_zero, mul_zero, zero_add] at hcross
  have htwo := sae_twoSession_sharedRO_unlinkability_le (bKck := 4) (w := 8) privParamsZ7
    privEncZ7Bits privMacBytes (ZMod.card 7) 8 privProf₁ privProf₂ (by decide) (by decide)
    privProf₁_pwe_ne_zero privProf₂_pwe_ne_zero (by decide) (by decide) A2 hQ2
  simp only [A2, hddh2, Finset.sum_const_zero, mul_zero, tsum_zero, zero_add] at htwo
  exact ⟨
    not_unlinkable_without_mac_randomization (fun _ : Fin 4 => PMF.pure ()) (fun _ => PMF.pure ()),
    sae_commit_unlinkable_of_mac_randomization 7 (ZMod.card 7) _ _ privProf₁_pwe_ne_zero
      privProf₂_pwe_ne_zero,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hcross,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using htwo,
    by norm_num⟩

/-- Non-vacuous SAE-PK vs `SAE-PK+` AP-unlinkability separation witness on `ZMod 7`, `Fin 4`,
`sampleWidth = 8`, `qMax = 1` (< 1 explicit bound for `SAE-PK+` including `.sae`, exact `1` break
for SAE-PK). -/
private example :
    let ctxSta : SAESessionCtx :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [], privMacSta, privMacAp, .sta⟩
    let secA : CommitSecrets 7 := ⟨⟨2, 4, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩⟩
    let secB : CommitSecrets 7 := ⟨⟨5, 3, by decide, by decide⟩, ⟨4, 2, by decide, by decide⟩⟩
    let APk : SAEPKPlusMacRandView (Fin 4) 7 4 4 (ZMod 7) → FunctionOracleComp Unit Bool :=
      fun _ => ProbOracleComp.query ((), []) >>= fun _ => pure false
    let mkB₁ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => false
    let mkB₂ : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4 :=
      fun _ _ _ => fun _ => true
    let msgA := commit (1 : ZMod 7) secA
    let msgB := commit (1 : ZMod 7) secB
    let kck : BitString 4 := fun _ => false
    let kek : BitString 4 := fun _ => true
    Game.advantage
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x42] [0xaa] [true])).map
          (saePkApKeyDistinguisher [0xaa]))
        ((ProbComp.eval (saePkApConfirm privParamsZ7 privKeySchedule privPkConfig .saev3
          ctxSta.peerCtx kck kek 1 msgB msgA [0x43] [0xbb] [true])).map
          (saePkApKeyDistinguisher [0xaa])) = 1 ∧
    Experiment.advantage
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          privMacBytes privProfSae mkB₁ APk)
        (saePkPlusMacRandRealGame (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          privMacBytes privProf₂ mkB₂ APk) ≤
      8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) +
        2 / (7 ^ 2 : ℝ≥0) ∧
    (8 * ((7 : ℝ≥0) / (2 ^ 8 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (7 : ℝ≥0)) +
        2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) + 2 * ((1 : ℝ≥0) / (2 ^ 4 : ℝ≥0)) +
        2 / (7 ^ 2 : ℝ≥0) < 1) := by
  intro ctxSta secA secB APk mkB₁ mkB₂ msgA msgB kck kek
  have hQPk : ∀ v, (APk v).IsQueryBounded 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) ((), [])).bind fun _ => .pure false 0
  have hddhPk (prof : SAENetworkProfile)
      (mkB : Fin 4 → CommitMsg 7 (ZMod 7) → CommitMsg 7 (ZMod 7) → BitString 4) (m : Fin 4) :
      ddhAdvantage 7 (prof.pweForMac privParamsZ7 (privMacBytes m))
        (saePkPlusDdhDistinguisher (bKck := 4) (bKek := 4) (w := 8) privParamsZ7 privEncZ7Bits
          prof.variant (prof.toCtx (privMacBytes m)) prof.scA prof.scB 8
          (prof.pweForMac privParamsZ7 (privMacBytes m)) (mkB m) (fun tr => APk ⟨m, tr⟩)) = 0 := by
    simp only [APk, ddhAdvantage, Experiment.advantage, ddhRealExperiment, ddhRandomExperiment,
      saePkPlusDdhDistinguisher, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, eval_roHandler, pmf_norm,
      PMF.bind_const, Game.advantage_self]
  have hpk := saepkPlus_crossNetwork_unlinkability_le (bKck := 4) (bKek := 4) (w := 8) privParamsZ7
    privEncZ7Bits privMacBytes (ZMod.card 7) 8 privProfSae privProf₂ privProfSae_pwe_ne_zero
    privProf₂_pwe_ne_zero (by decide) (by decide) mkB₁ mkB₂ APk hQPk
  simp only [hddhPk, Finset.sum_const_zero, mul_zero, zero_add] at hpk
  exact ⟨
    saepk_plaintext_kAp_breaks_ap_unlinkability privParamsZ7 privKeySchedule privPkConfig .saev3
      .saev3 ctxSta.peerCtx ctxSta.peerCtx kck kck kek kek 1 1 msgB msgA msgB msgA
      [0x42] [0x43] [0xaa] [0xbb] [true] [true] (by decide),
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hpk,
    by norm_num⟩

/-- Boundary and negative witnesses for `.sae` confirm-input self-collision and omitted plaintext
802.11 negotiation fields: when `msgA = msgB ∧ scA = scB` in `.sae`, `saeConfirmTags` produces
identical tags `cA = cB` even on distinct digests; and exposing plaintext `mode` separates
`privProf₁` from `privProf₂` with exact advantage `1`. -/
private example :
    let msg : CommitMsg 7 (ZMod 7) := ⟨2, 3⟩
    let ctx := privProfSae.toCtx privMacSta
    let inA := bytesToBitsBE (saeConfirmInput privParamsZ7 .sae ctx 1 msg msg)
    let inB := bytesToBitsBE (saeConfirmInput privParamsZ7 .sae ctx.peerCtx 1 msg msg)
    let tags := saeConfirmTags 4 inA inB [false, false, false, false] [true, true, true, true]
    tags.1 = tags.2 ∧
    Game.advantage (PMF.pure (decide (privProf₁.mode = .hashToElement)))
      (PMF.pure (decide (privProf₂.mode = .hashToElement))) = 1 := by
  refine ⟨by decide, ?_⟩
  apply NNReal.eq
  simp [privProf₁, privProf₂, Game.succProbability]

/-- Checked concrete `IsPPTOn` witness on odd prime `ZMod 7` (`sampleWidth = 8`), proving
non-vacuity of `isPPTOn_saeTailDdhDistinguisher`. -/
private example :
    let ctxSta : SAESessionCtx :=
      ⟨asciiBytes "CafeWiFi", asciiBytes "wifi-pass", [],
        [0x01, 0x02, 0x03, 0x04, 0x05, 0x06], [0x10, 0x20, 0x30, 0x40, 0x50, 0x60], .sta⟩
    let A0 : WPA3SAETranscript 7 4 (ZMod 7) → FunctionOracleComp Unit Bool := fun _ => pure false
    IsPPTOn (encProd privEncZ7Bits (encProd privEncZ7Bits privEncZ7Bits)) encBool
      (fun t => saeTailDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits .saev3
        ctxSta 1 1 8 (1 : ZMod 7) [] A0 t.1 t.2.1 t.2.2) := by
  intro ctxSta A0
  exact isPPTOn_saeTailDdhDistinguisher (bKck := 4) (w := 8) privParamsZ7 privEncZ7Bits .saev3
    ctxSta 1 1 privEncZ7Bits 8 (1 : ZMod 7) []
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.const false).isOraclePPTOn

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
