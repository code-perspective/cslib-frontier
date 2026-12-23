/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout
import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm
import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.UovRlc
import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.VoleMoleCircuits
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhat.Scheme
import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUFPolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.OMUFPolyTime

/-!
# Public-API Regression & Witness Suite for `vole-mole-rs` Sync (`653e0e88`)

Exercises every surface updated or added in the `vole-mole-rs` (`653e0e88`) formalization through
ordinary public imports (no `import all`), checking:

1. `VoleMoleLayout`: exact `19`-tag `DST` table injectivity, `264`-byte `chal2Transcript`
   injectivity, VOLEitH Fiat–Shamir tag injectivity, and exact `VOLE-ACT` / `VOLE-IHAT` / `PoMFRIT`
   witness and proof sizes.
2. `Circuits.Keccak800Mitm`: unified `Kp800Mode` (`small` deg `32` & `fast` deg `9`) honest-witness
   meet and output evaluation.
3. `Circuits.UovRlc`: `GF(256) ↪ GF(2^128)` ring-homomorphism preservation (`EMBED_BASIS`).
4. `Circuits.VoleMoleCircuits`: exact ripple-carry `64`-bit balance equivalence and degree-`9`
   `16`-bit range-check acceptance and rejection.
5. `VoleAct.Scheme`, `VoleIhat.Scheme`, `MintPresent.IHAT.OMUFPolyTime`, and
   `PoMFRIT.{Scheme,OMUF,OMUFPolyTime}`: concrete scheme APIs, context-free `Com(r)` proof-free
   `VOLE-IHAT` OMUF, online-ROM `PoMFRIT` tight `1×` OMUF reduction, and uniform strict oracle-PPT
   certification (`isOraclePPT_pomfritToOneMoreWord`,
   `negligible_pomfritOmufWordGame_of_assumptions`).
-/

namespace CslibFrontierTests.Crypto.VoleMoleRsSync

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open scoped NNReal
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleAct
open Cslib.Crypto.AnonymousToken.VoleIhat
open Cslib.Crypto.AnonymousToken.PoMFRIT

/-- Kernel-checked `19`-tag DST values, uniqueness, framing injectivity, `264`-byte `chal2`
injectivity, and wire constants. -/
example :
    allVoleMoleDsts.length = 19 ∧
    allVoleMoleDsts.Nodup ∧
    Function.Injective (Function.uncurry dstHashFrame) ∧
    Function.Injective VoleithTranscriptTag.toByte ∧
    actTagValidSet.card = 2 ^ 705 ∧
    ihatTagValidSet.card = 2 ^ 640 ∧
    pomfritSigBytes = 5611 :=
  ⟨by decide, allVoleMoleDsts_nodup, dstHashFrame_injective,
    VoleithTranscriptTag.toByte_injective, card_actTagValidSet, card_ihatTagValidSet,
    pomfritSigBytes_eq⟩

/-- Public `264`-byte `chal2Transcript` injectivity check. -/
example (ch₁ ch₂ : FixedBytes 136) (hu₁ hu₂ hv₁ hv₂ : FixedBytes 64)
    (m₁ m₂ b₁ b₂ : Option (FixedBytes 32)) (c₁ c₂ : List Byte)
    (h : chal2Transcript ch₁ hu₁ hv₁ m₁ b₁ c₁ = chal2Transcript ch₂ hu₂ hv₂ m₂ b₂ c₂) :
    ch₁ = ch₂ ∧ hu₁ = hu₂ ∧ hv₁ = hv₂ ∧ m₁ = m₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  chal2Transcript_injective h

/-- Unified `Kp800Mode` (`Small` deg `32` & `Fast` deg `9`) honest-witness evaluation check. -/
example (mode : Kp800Mode) (rc : Fin 12 → Fin 32 → Bool) (s0 : KState (ZMod 2)) :
    kp800MitmMeet rc mode s0 (kp800MitmHonest rc mode s0) ∧
      kp800MitmOut rc mode (kp800MitmHonest rc mode s0) = keccakP800 rc s0 :=
  ⟨(kp800MitmMeet_iff rc mode s0 _).mpr rfl, kp800MitmOut_honest rc mode s0⟩

/-- Concrete `EMBED_BASIS` ring-homomorphism check (`embedF256` preserves `1`, `+`, `*`). -/
example (a b : Cslib.Crypto.UOV.F256) :
    embedF256 (a * b + 1) = embedF256 a * embedF256 b + 1 := by
  simp only [map_add, map_mul, map_one]

/-- Concrete ripple-carry balance witness (`10 + 5 = 8 + 7` fits in `u64`). -/
example :
    let t := fixedBytesToBits (natToFixedBytesLE 8 10)
    let x := fixedBytesToBits (natToFixedBytesLE 8 5)
    let tn := fixedBytesToBits (natToFixedBytesLE 8 8)
    let d := fixedBytesToBits (natToFixedBytesLE 8 7)
    rippleBalanceConstraints t x tn d (rippleCarries t x) (rippleCarries tn d) := by
  intro t x tn d
  refine (rippleBalanceConstraints_iff t x tn d _ _).mpr ⟨?_, rfl, rfl⟩
  have h10 : bitsToNat 64 t = 10 :=
    bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8) (by decide)
  have h5 : bitsToNat 64 x = 5 :=
    bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8) (by decide)
  have h8 : bitsToNat 64 tn = 8 :=
    bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8) (by decide)
  have h7 : bitsToNat 64 d = 7 :=
    bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8) (by decide)
  omega

/-- Concrete `16`-bit degree-`9` range-check acceptance (`3 < 7`) and rejection (`7 < 7` false). -/
example :
    (let c := fixedBytesToBits (natToFixedBytesLE 2 3)
     let m := u16ToBitString 7
     rangeCheck16Deg9 c m (encodeEqHi c m)) ∧
    ¬ (∃ eqByte, rangeCheck16Deg9 (fixedBytesToBits (natToFixedBytesLE 2 7))
        (u16ToBitString 7) eqByte) := by
  refine ⟨?_, ?_⟩
  · intro c m
    refine (rangeCheck16Deg9_iff c m _).mpr ⟨?_, rfl⟩
    have hc : bitsToNat 16 c = 3 :=
      bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 2) (by decide)
    have hm : (BitString.equivFin 16 m : ℕ) = 7 := by
      simp only [m, u16ToBitString, Equiv.apply_symm_apply]; decide
    omega
  · rintro ⟨eqByte, h⟩
    have hlt := ((rangeCheck16Deg9_iff _ _ eqByte).mp h).1
    have hc : bitsToNat 16 (fixedBytesToBits (natToFixedBytesLE 2 7)) = 7 :=
      bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 2) (by decide)
    have hm : (BitString.equivFin 16 (u16ToBitString 7) : ℕ) = 7 := by
      simp only [u16ToBitString, Equiv.apply_symm_apply]; decide
    omega

/-- Public API check: `VOLE-ACT` spend correctness, `VOLE-IHAT` context-free `Com(r)` OMUF, and
proof-free asymptotic `IHAT-OMUF`. -/
example {PK SK Sig SpendProof RedeemProof : Type} [DecidableEq PK] [Inhabited Sig]
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hSpRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true (kp800ActDeriveNf π)
        (voleActBlindCom π) (kp800ActTag π) sig stmt wit)
    (hSig : sig.Correct) (hSpComp : spendSys.Complete)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive π)
        (voleIhatBlindCom π) (kp800IhatTag π) sig stmt wit)
    (N : ℕ)
    (redExtract : VoleIhatRedeemStmt PK → RedeemProof → Option (VoleIhatRedeemWit Sig))
    (A : IHAT.OmufAdversary (ihatTypes (voleIhatCarriers PK SK Sig RedeemProof)) N) :
    (voleActScheme π sig spendSys hSpRel).Correct ∧
    (voleIhatScheme π sig redeemSys hRedRel).NullifierDeterministic ∧
    Experiment.succProbability
        (IHAT.omufExperiment (voleIhatScheme π sig redeemSys hRedRel) N A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (sig.eufCmaExperiment
          (ihatOmufSingleKeyForger (voleIhatConfig π sig redeemSys hRedRel) N redExtract A)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment (voleIhatConfig π sig redeemSys hRedRel)
          (ihatOmufTagCollider (voleIhatConfig π sig redeemSys hRedRel) N redExtract A)) +
      Experiment.succProbability
        ((kp800IhatNfKeyBlindCom π).toCommitmentScheme.bindingExperiment
          (ihatOmufNfKeyBinder (voleIhatConfig π sig redeemSys hRedRel) N
            (fun _ _ => none) redExtract A)) +
      Experiment.succProbability
        (multiExtractFailExperiment redeemSys redExtract
          (ihatOmufRedeemExtractAdv (voleIhatConfig π sig redeemSys hRedRel) N A)) :=
  ⟨voleActScheme_correct π sig hSig spendSys hSpComp hSpRel,
    voleIhatScheme_nullifierDeterministic π sig redeemSys hRedRel,
    voleIhatScheme_omuf_le π sig redeemSys hRedRel N redExtract A⟩

/-- Public API check: proof-free context-free `Com(r)` asymptotic word-level `IHAT-OMUF`. -/
example (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    (hpf : cfg.proofFreeIssue = true)
    (nfKeyCom : Unlinkability.WordOpeningCommitment)
    (hkey : nfKeyCom.keyGen = cfg.com.keyGen)
    (hfac : ∀ n ck k ctx r, cfg.com.eval n ck (encIhatComMsg ⟨k, ctx⟩) r = nfKeyCom.eval n ck k r)
    {numKeys : ℕ → ℕ}
    (hnumKeys : Turing.MultiTapeTM.ComputableInPolyTime numKeys
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hEUF : cfg.sig.EUFCMA)
    (hTag : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => Cslib.Probability.IsPPTOn
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)))
    (hBind : nfKeyCom.toCommitmentScheme.Binding nfKeyCom.keyDist)
    (hRedExt : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatRedeemMultiExtractWordGame cfg ext.redExtract B n))
      (fun _ _ => PMF.pure false)
      (fun B => Cslib.Probability.IsPPTOn
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encProd encIhatRedeemStmt Turing.MultiTapeTM.encBits))
        (fun p => B p.1 p.2)))
    (A : WordIhatOmufAdversary) (hA : Cslib.Probability.IsOraclePPT encIhatOmufOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) :=
  negligible_ihatOmufWordGame_proofFree_of_assumptions cfg ext hpf nfKeyCom hkey hfac
    hnumKeys hEUF hTag hBind hRedExt A hA

/-- Public API check: `PoMFRIT` online-ROM PPT certificate (`isOraclePPT_pomfritToOneMoreWord`)
and asymptotic tight `1×` OMUF headline (`negligible_pomfritOmufWordGame_of_assumptions`). -/
example (cfg : WordPomfritConfig) (ext : WordPomfritExtractors) (qH budget : ℕ → ℕ)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary)
    (hOneMore : WordOneMoreUnforgeable cfg.sig (fun n => qH n + budget n + 1)
      (cfg.uniformTargetWords (fun n => qH n + budget n + 1)) budget)
    (hExt : Game.Indistinguishable
      (fun B n => (pomfritExtractFailWordGame cfg ext B n).eval)
      (fun _ _ => PMF.pure false)
      (fun B => Cslib.Probability.IsOraclePPT
        (Turing.MultiTapeTM.encList encWordPomfritClaim) B))
    (hBind : Game.Indistinguishable
      (fun B n => (pomfritPrefixBindFailWordGame cfg ext B n).eval)
      (fun _ _ => PMF.pure false)
      (fun B => Cslib.Probability.IsOraclePPT
        (Turing.MultiTapeTM.encList encWordPomfritClaim) B))
    (A : WordPomfritOmufAdversary)
    (hA : Cslib.Probability.IsOraclePPT (Turing.MultiTapeTM.encList encWordPomfritClaim) A)
    (hRO : ∀ n pk sk, (pk, sk) ∈ (cfg.sig.keyGen n).eval.support →
      Cslib.OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery (List Bool) (List Bool) (List Bool)
          (Fin (cfg.targetBits n) → ZMod 2) =>
          match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0))
        (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n pk) (qH n)) :
    Cslib.Probability.IsOraclePPT Turing.MultiTapeTM.encBits
      (pomfritToOneMoreWord cfg ext sigBound A) ∧
    Negligible fun n => Experiment.succProbability (pomfritOmufWordGame cfg budget A n) :=
  ⟨isOraclePPT_pomfritToOneMoreWord cfg ext hsigBound hA,
    negligible_pomfritOmufWordGame_of_assumptions cfg ext qH budget hOneMore hExt hBind A hA hRO⟩

end CslibFrontierTests.Crypto.VoleMoleRsSync
