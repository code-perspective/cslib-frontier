/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Probabilistic.Sampling.BitString
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.OMUF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.RandomTargetPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-Time Tight `1×` ROM OMUF Reduction for PoMFRIT

Provides a uniform strict oracle-PPT word-level realization `pomfritToOneMoreWord`, exact `PMF`
law equality against `pomfritToOneMore`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/PoMFRIT/OMUF.lean`), and an asymptotic
`Negligible` headline theorem proving PoMFRIT ROM One-More Unforgeability under the existing
`AnonymousToken.WordOneMoreUnforgeable` assumption
(`CslibFrontier/Crypto/Protocols/AnonymousToken/RandomTargetPolyTime.lean`) together with
universally-quantified online ROM straight-line extraction and prefix-binding premises.

## Modeling design

* **Separated scheme config vs. online ROM extractors:** `WordPomfritConfig` contains only the
  scheme's public algorithms (`sig`, `voleOutBits`, `targetBits`, `proofDigest`, `verify`, `hRef`).
  The online ROM extractors (`prefixOfDigest`, `proofExtract`) live in a separate
  `WordPomfritExtractors` structure and inspect the adversary's internal VOLEitH random-oracle
  (`H_vole`) query transcript `voleTbl : List (List Bool × List Bool)`.
* **Three-channel word adversary:** `WordPomfritOmufAdversary` queries channel `(false, _)` for
  the internal VOLEitH RO `H_vole` (returning uniform `cfg.voleOutBits n`-bit strings), channel
  `(true, false)` for the message-hash RO `H(d, msg)` (returning uniform `cfg.targetBits n`-bit
  strings), and channel `(true, true)` for blind signing `Sign(t)` (normalizing `t` via
  `padTruncBits (cfg.targetBits n)`; note that `vole-mole-rs/src/blind_sign/issue.rs` rejects
  wrong-length requests with `Error::InvalidRequest`).
* **Verifier-only `toDelayedCP`:** `WordPomfritConfig.toDelayedCP n` supplies the exact
  `(proofDigest, verify)` surface consumed by the OMUF games (prover completeness and blindness
  live in `CslibFrontier/Crypto/Protocols/AnonymousToken/PoMFRIT/Scheme.lean`).
* **Target-count schedule:** as in `RandomTargetPolyTime`, `WordOneMoreUnforgeable` models PPT
  hardness when `qH n + budget n + 1` is polynomially bounded in `n`.

## Main definitions

* `WordPomfritClaim`, `encWordPomfritClaim`, `WordPomfritOmufAdversary`: word-level PoMFRIT OMUF
  claim record, framing encoding, and three-channel adversary.
* `WordPomfritConfig`, `WordPomfritExtractors`: separated uniform polynomial-time word-level
  PoMFRIT scheme configuration and online ROM extractors.
* `pomfritOmufWordGame`, `pomfritExtractFailWordGame`, `pomfritPrefixBindFailWordGame`:
  word-level ROM OMUF, online extraction-failure, and online prefix-binding-failure games.
* `pomfritToOneMoreWord`: certified uniform strict oracle-PPT tight `1×` reduction to
  `oneMoreWordGame`.

## Main results

* `isOraclePPT_pomfritToOneMoreWord`: uniform strict `IsOraclePPT encBits` certificate for
  `pomfritToOneMoreWord`.
* `eval_oneMoreWordGame_pomfritToOneMoreWord_eq`: exact `PMF` law equality between
  `oneMoreWordGame` on `pomfritToOneMoreWord` and `Signature.oneMoreExperiment` on
  `pomfritToOneMore`.
* `succProbability_pomfritOmufWordGame_le`: concrete per-`n` tight `1×` word-level OMUF bound.
* `negligible_pomfritOmufWordGame_of_assumptions`: asymptotic `Negligible` PoMFRIT OMUF theorem
  from `WordOneMoreUnforgeable` and universally-quantified online ROM extraction and prefix-binding
  premises.

## References

* [C. Baum et al., *PoMFRIT: Post-Quantum Blind Signatures from VOLEitH*][PoMFRIT2026],
  Definition 3.1, Algorithm 2, and Theorem 4.2.
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/blind_sign/{mod,issue,verify}.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.PoMFRIT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken (WordClaim encWordClaim encWordClaimList wordClaimListDecoder
  WordTargetsInput encWordTargetsInput wordTargetsInputDecoder WordOneMoreAdversary
  oneMoreWordGame WordOneMoreUnforgeable wordClaimListDecoder_encWordClaimList_map)
open scoped ENNReal NNReal

/-! ### 1. Fixed-width bit-string / `Fin k → ZMod 2` XOR bridge -/

/-- Convert a `k`-bit `ZMod 2` vector into a length-`k` `List Bool`. -/
@[expose] def targetVecToBits {k : ℕ} (v : Fin k → ZMod 2) : List Bool :=
  List.ofFn fun i => decide (v i = 1)

/-- Convert a `List Bool` into a `k`-bit `ZMod 2` vector (zero-padding or truncating to `k`). -/
@[expose] def bitsToTargetVec (k : ℕ) (w : List Bool) : Fin k → ZMod 2 :=
  fun i => if w.getD i.val false then 1 else 0

/-- Pad on the right with `false` and truncate to exact length `k`. -/
@[expose] def padTruncBits (k : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate k false).take k

/-- Bitwise XOR of two bit lists padded/truncated to exact length `k`. -/
@[expose] def xorBitsK (k : ℕ) (a b : List Bool) : List Bool :=
  (padTruncBits k a).zipWith xor (padTruncBits k b)

@[simp] theorem length_targetVecToBits {k : ℕ} (v : Fin k → ZMod 2) :
    (targetVecToBits v).length = k := by
  simp only [targetVecToBits, List.length_ofFn]

@[simp] theorem length_padTruncBits (k : ℕ) (w : List Bool) :
    (padTruncBits k w).length = k := by
  simp only [padTruncBits, List.length_take, List.length_append, List.length_replicate,
    Nat.min_eq_left (Nat.le_add_left k w.length)]

@[simp] theorem length_xorBitsK (k : ℕ) (a b : List Bool) :
    (xorBitsK k a b).length = k := by
  simp only [xorBitsK, List.length_zipWith, length_padTruncBits, min_self]

theorem targetVecToBits_bitsToTargetVec (k : ℕ) (w : List Bool) :
    targetVecToBits (bitsToTargetVec k w) = padTruncBits k w := by
  refine List.ext_getElem (by simp only [length_targetVecToBits, length_padTruncBits])
    fun i hi _ => ?_
  have hik : i < k := by simpa only [length_targetVecToBits] using hi
  simp only [targetVecToBits, bitsToTargetVec, padTruncBits, List.getElem_ofFn, List.getElem_take,
    List.getD_eq_getElem?_getD]
  by_cases hlt : i < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
    cases w[i] <;> decide
  · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge, Option.getD_none, List.getElem_append_right hge,
      List.getElem_replicate]
    decide

@[simp] theorem bitsToTargetVec_targetVecToBits {k : ℕ} (v : Fin k → ZMod 2) :
    bitsToTargetVec k (targetVecToBits v) = v := by
  funext i
  simp only [bitsToTargetVec, targetVecToBits, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  have hv : ∀ z : ZMod 2, (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by decide
  exact hv (v i)

theorem padTruncBits_of_length_eq {k : ℕ} {w : List Bool} (hw : w.length = k) :
    padTruncBits k w = w := by
  simp only [padTruncBits, ← hw, List.take_left]

@[simp] theorem padTruncBits_targetVecToBits {k : ℕ} (v : Fin k → ZMod 2) :
    padTruncBits k (targetVecToBits v) = targetVecToBits v :=
  padTruncBits_of_length_eq (length_targetVecToBits v)

@[simp] theorem targetVecToBits_zero (k : ℕ) :
    targetVecToBits (0 : Fin k → ZMod 2) = List.replicate k false := by
  refine List.ext_getElem (by simp only [length_targetVecToBits, List.length_replicate])
    fun i hi _ => ?_
  simp only [targetVecToBits, List.getElem_ofFn, List.getElem_replicate, Pi.zero_apply]
  exact (by decide : decide ((0 : ZMod 2) = 1) = false)

@[simp] theorem bitsToTargetVec_nil (k : ℕ) :
    bitsToTargetVec k [] = 0 := by
  funext i
  simp only [bitsToTargetVec, List.getD_nil, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]

theorem xorBitsK_eq_targetVecToBits_sub (k : ℕ) (a b : List Bool) :
    xorBitsK k a b = targetVecToBits (bitsToTargetVec k a - bitsToTargetVec k b) := by
  refine List.ext_getElem (by simp only [length_xorBitsK, length_targetVecToBits])
    fun i hi _ => ?_
  have hik : i < k := by simpa only [length_xorBitsK] using hi
  simp only [xorBitsK, List.getElem_zipWith, ← targetVecToBits_bitsToTargetVec,
    targetVecToBits, List.getElem_ofFn, Pi.sub_apply]
  have hxor : ∀ x y : ZMod 2,
      (decide (x = 1) ^^ decide (y = 1)) = decide (x - y = 1) := by decide
  exact hxor _ _

private theorem computableInPolyTime_padTruncBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => padTruncBits p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits)
  realize_ppt [padTruncBits]

private theorem computableInPolyTime_xorBitsK :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => xorBitsK p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  have hleft : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => padTruncBits p.1 p.2.1)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    computableInPolyTime_padTruncBits.comp
      ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).fst'))
  have hright : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => padTruncBits p.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    computableInPolyTime_padTruncBits.comp
      ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).snd'))
  exact ComputableInPolyTime.bitsZipWithInput xor hleft hright

/-! ### 2. Word-level PoMFRIT claims, adversary, config, extractors, and games -/

/-- Word-level PoMFRIT output claim `(msg, proof, refresher)`. -/
structure WordPomfritClaim where
  /-- Claimed message word. -/
  msg : List Bool
  /-- Serialized delayed-binding VOLEitH proof word. -/
  proof : List Bool
  /-- Serialized `32`-byte refresher word `rand`. -/
  refresher : List Bool
  deriving DecidableEq

/-- Canonical framing encoding of `WordPomfritClaim`. -/
enc_structure encWordPomfritClaim : WordPomfritClaim where
  msg : encBits, proof : encBits, refresher : encBits

attribute [fun_prop] encWordPomfritClaim_msg_polyTime encWordPomfritClaim_proof_polyTime
  encWordPomfritClaim_refresher_polyTime encWordPomfritClaim_mk_polyTime

/-- Three-channel word-level PoMFRIT ROM OMUF adversary:
* channel `(false, _)`: internal VOLEitH RO query `H_vole(qv)`, reply `List Bool` of length
  `cfg.voleOutBits n`,
* channel `(true, false)`: message-hash RO query `encProd encBits encBits (digest, msg)`, reply
  `List Bool` of length `cfg.targetBits n`,
* channel `(true, true)`: blind-signing query `target : List Bool`, reply `List Bool`. -/
abbrev WordPomfritOmufAdversary :=
  ℕ → List Bool → FunctionOracleComp (Bool × Bool) (List WordPomfritClaim)

/-- Uniform polynomial-time word-level PoMFRIT scheme configuration over a `WordSignatureScheme`
(containing only the scheme's public algorithms, with no extractors baked in). -/
structure WordPomfritConfig where
  /-- Underlying word-level signature scheme (e.g., UOV). -/
  sig : WordSignatureScheme
  /-- Output bit-length schedule of the internal VOLEitH random oracle `H_vole` (e.g., `256`). -/
  voleOutBits : ℕ → ℕ
  /-- `voleOutBits` is unary polynomial-time computable. -/
  voleOutBits_poly : ComputableInPolyTime voleOutBits encUnary encUnary
  /-- Target bit-length schedule (e.g., `360` for `OV(256, 119, 45)`). -/
  targetBits : ℕ → ℕ
  /-- `targetBits` is unary polynomial-time computable. -/
  targetBits_poly : ComputableInPolyTime targetBits encUnary encUnary
  /-- Fallible digest reconstruction `(n, binder, proof) ↦ Option digest`
  (`vole_reconstruct` + `PendingVerification::vole_gen_digest`). -/
  proofDigest : ℕ → List Bool → List Bool → Option (List Bool)
  /-- `proofDigest` is polynomial-time computable. -/
  proofDigest_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => proofDigest p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encBits) (encSilentOption encBits)
  /-- Deterministic delayed-binding verifier `(n, pk, h, binder, refresher, proof) ↦ Bool`. -/
  verify : ℕ → List Bool → List Bool → List Bool → List Bool → List Bool → Bool
  /-- `verify` is polynomial-time computable. -/
  verify_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) =>
        verify p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd (encProd encUnary encBits)
        (encProd (encProd encBits encBits) (encProd encBits encBits))) encBool
  /-- Deterministic refresher commitment `rand ↦ rand_com`. -/
  hRef : ℕ → List Bool → List Bool
  /-- `hRef` is polynomial-time computable. -/
  hRef_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => hRef p.1 p.2)
      (encProd encUnary encBits) encBits

/-- Separate polynomial-time **online ROM** extractors for PoMFRIT (`PoMFRIT2026`, Theorem 4.2):
both extractors receive the adversary's internal VOLEitH RO query transcript
`voleTbl : List (List Bool × List Bool)` (snapshot at `H`-query time for `prefixOfDigest`, final
transcript for `proofExtract`). -/
structure WordPomfritExtractors where
  /-- Online ROM prefix extractor `(n, voleTbl, digest) ↦ Option r`. -/
  prefixOfDigest : ℕ → List (List Bool × List Bool) → List Bool → Option (List Bool)
  /-- `prefixOfDigest` is polynomial-time computable. -/
  prefixOfDigest_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × List Bool)) × List Bool =>
        prefixOfDigest p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList (encProd encBits encBits))) encBits)
      (encSilentOption encBits)
  /-- Online ROM straight-line proof extractor
  `(n, voleTbl, pk, h, binder, refresher, proof) ↦ Option (r, s)`. -/
  proofExtract :
    ℕ → List (List Bool × List Bool) →
    List Bool → List Bool → List Bool → List Bool → List Bool → Option (List Bool × List Bool)
  /-- `proofExtract` is polynomial-time computable. -/
  proofExtract_poly :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × List Bool)) ×
          (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
        proofExtract p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd encUnary (encList (encProd encBits encBits)))
        (encProd (encProd encBits encBits) (encProd encBits (encProd encBits encBits))))
      (encSilentOption (encProd encBits encBits))

/-- Verifier-only typed `DelayedCP` interface induced by `cfg` at security parameter `n` on target
space `Fin (cfg.targetBits n) → ZMod 2` (for OMUF games, which consume only `proofDigest` and
`verify`). -/
@[expose] def WordPomfritConfig.toDelayedCP (cfg : WordPomfritConfig) (n : ℕ) :
    DelayedCP (List Bool) (Fin (cfg.targetBits n) → ZMod 2) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) where
  State := Unit
  commitPrefix := fun _ _ => pure ((), [])
  proveFinish := fun _ _ _ _ _ => pure []
  proofDigest := cfg.proofDigest n
  verify := fun p binder ref pf =>
    cfg.verify n p.1 (targetVecToBits p.2) binder ref pf
  simJoint := fun _ _ _ => pure ([], fun _ => pure [])

/-- Typed `Signature.Scheme` induced by `cfg.sig` on `Fin (cfg.targetBits n) → ZMod 2` via
`targetVecToBits`. -/
@[expose] def WordPomfritConfig.toTypedSig (cfg : WordPomfritConfig) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (Fin (cfg.targetBits n) → ZMod 2) (List Bool) where
  keyGen := cfg.sig.keyGen n
  sign := fun sk y => cfg.sig.sign sk (targetVecToBits y)
  verify := fun pk y s => cfg.sig.verify pk (targetVecToBits y) s

/-- Convert a typed `H_vole` transcript `List (List Bool × BitString vBits)` to raw bit-list pairs
for `WordPomfritExtractors`. -/
@[expose] def voleTblToWords {vBits : ℕ} (voleTbl : List (List Bool × BitString vBits)) :
    List (List Bool × List Bool) :=
  voleTbl.map fun e => (e.1, encBitString vBits e.2)

/-- Typed online prefix extractor on `Fin (cfg.targetBits n) → ZMod 2`. -/
@[expose] def WordPomfritExtractors.toTypedPrefix (ext : WordPomfritExtractors)
    (vBits tBits n : ℕ) :
    List (List Bool × BitString vBits) → List Bool → Option (Fin tBits → ZMod 2) :=
  fun voleTbl d => (ext.prefixOfDigest n (voleTblToWords voleTbl) d).map (bitsToTargetVec tBits)

/-- Typed online straight-line proof extractor outputting `(r : Fin tBits → ZMod 2, s)`. -/
@[expose] def WordPomfritExtractors.toTypedExtract (ext : WordPomfritExtractors)
    (vBits tBits n : ℕ) :
    List (List Bool × BitString vBits) →
    List Bool × (Fin tBits → ZMod 2) → List Bool → List Bool → List Bool →
      Option ((Fin tBits → ZMod 2) × List Bool) :=
  fun voleTbl p binder ref pf =>
    (ext.proofExtract n (voleTblToWords voleTbl) p.1 (targetVecToBits p.2) binder ref pf).map
      fun rs => (bitsToTargetVec tBits rs.1, rs.2)

/-- Uniform `N n`-tuple of `cfg.targetBits n`-bit target words for `oneMoreWordGame`. -/
@[expose] noncomputable def WordPomfritConfig.uniformTargetWords (cfg : WordPomfritConfig)
    (N : ℕ → ℕ) (n : ℕ) (_ : List Bool) : ProbComp (Fin (N n) → List Bool) :=
  (fun ys i => targetVecToBits (ys i)) <$>
    ProbComp.uniform (Fin (N n) → Fin (cfg.targetBits n) → ZMod 2)

/-- Lift a three-channel word-level PoMFRIT OMUF adversary `A` to a typed `PomfritOmufAdversary`
over `VoleQ = List Bool`, `VoleR = BitString vBits`, and `Target = Fin tBits → ZMod 2`. -/
@[expose] def WordPomfritOmufAdversary.toTyped (vBits tBits : ℕ) (A : WordPomfritOmufAdversary)
    (n : ℕ) :
    PomfritOmufAdversary (List Bool) (List Bool) (BitString vBits) (List Bool) (List Bool)
      (Fin tBits → ZMod 2) (List Bool) (List Bool) (List Bool) := fun pk =>
  (fun cs => cs.map fun c => (c.msg, ⟨c.proof, c.refresher⟩)) <$>
    ProbOracleComp.simulate
      (fun ⟨⟨b1, b2⟩, payload⟩ =>
        if !b1 then
          encBitString vBits <$> ProbOracleComp.query (Sum.inl payload)
        else if !b2 then
          let key := (Decoder.pair Decoder.bits Decoder.bits).decode payload
          targetVecToBits <$> ProbOracleComp.query (Sum.inr (Sum.inl key))
        else
          ProbOracleComp.query (Sum.inr (Sum.inr (bitsToTargetVec tBits payload))))
      (A n pk)

/-- Word-level PoMFRIT ROM One-More Unforgeability game at security parameter `n` (independent of
any extractor). -/
@[expose] noncomputable def pomfritOmufWordGame (cfg : WordPomfritConfig)
    (budget : ℕ → ℕ) (A : WordPomfritOmufAdversary) (n : ℕ) : Experiment :=
  pomfritOmufExperiment (cfg.toDelayedCP n) (cfg.toTypedSig n) (cfg.hRef n) (budget n)
    (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n)

/-- Word-level online ROM extraction-failure game at security parameter `n`. -/
@[expose] noncomputable def pomfritExtractFailWordGame (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (A : WordPomfritOmufAdversary) (n : ℕ) : Experiment :=
  pomfritExtractFailExperiment (cfg.toDelayedCP n) (cfg.toTypedSig n) (cfg.hRef n)
    (ext.toTypedExtract (cfg.voleOutBits n) (cfg.targetBits n) n)
    (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n)

/-- Word-level online ROM prefix-binding-failure game at security parameter `n`. -/
@[expose] noncomputable def pomfritPrefixBindFailWordGame (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (A : WordPomfritOmufAdversary) (n : ℕ) : Experiment :=
  pomfritPrefixBindFailExperiment (cfg.toDelayedCP n) (cfg.toTypedSig n) (cfg.hRef n)
    (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
    (ext.toTypedExtract (cfg.voleOutBits n) (cfg.targetBits n) n)
    (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n)

/-! ### 3. Certified word-level reduction `pomfritToOneMoreWord` -/

private abbrev WordVoleLog := List (List Bool × List Bool)
private abbrev WordProgROEntry := (List Bool × List Bool) × ℕ × List Bool
private abbrev WordProgROState := WordVoleLog × List WordProgROEntry × ℕ

private abbrev encWordVoleLog : WordVoleLog ↪ List Bool :=
  encList (encProd encBits encBits)

private abbrev encWordProgROEntry : WordProgROEntry ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encUnary encBits)

private abbrev encWordProgROState : WordProgROState ↪ List Bool :=
  encProd encWordVoleLog (encProd (encList encWordProgROEntry) encUnary)

/-- Word-level deterministic programmed `H` step mirroring `progROStep` via `xorBitsK`, reading
`st.1` (`voleTbl`) for the online prefix extractor `ext.prefixOfDigest`. -/
private def progROStepWord (cfg : WordPomfritConfig) (ext : WordPomfritExtractors) (n : ℕ)
    (ys : List (List Bool)) (key : List Bool × List Bool) (st : WordProgROState) :
    List Bool × WordProgROState :=
  match st.2.1.lookup key with
  | some (_, h) => (h, st)
  | none =>
    if st.2.2 < ys.length then
      let r := (ext.prefixOfDigest n st.1 key.1).getD []
      let h := xorBitsK (cfg.targetBits n) (ys.getD st.2.2 []) r
      (h, (st.1, (key, st.2.2, h) :: st.2.1, st.2.2 + 1))
    else
      (List.replicate (cfg.targetBits n) false, st)

/-- Single oracle-simulation step for `pomfritToOneMoreWord`: lazily simulates `H_vole`
(`(false, _)`), answers `H` (`(true, false)`) via `progROStepWord`, and forwards blind-signing
queries (`(true, true)`, normalized via `padTruncBits`) to the external signing oracle with
replies truncated to `sigBound n (targetBits n)`. -/
private noncomputable def pomfritSimStepWord (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (sigBound : ℕ → ℕ → ℕ)
    (caller : ℕ × WordTargetsInput) (req : (Bool × Bool) × List Bool) (st : WordProgROState) :
    FunctionOracleComp Unit (List Bool × WordProgROState) :=
  if !req.1.1 then
    match st.1.lookup req.2 with
    | some rv => pure (rv, st)
    | none => do
      let rv ← ProbOracleComp.sample
        (encBitString (cfg.voleOutBits caller.1) <$>
          ProbComp.uniform (BitString (cfg.voleOutBits caller.1)))
      pure (rv, ((req.2, rv) :: st.1, st.2.1, st.2.2))
  else if !req.1.2 then
    let key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
    pure (progROStepWord cfg ext caller.1 caller.2.targets key st)
  else do
    let t := padTruncBits (cfg.targetBits caller.1) req.2
    let s ← List.take (sigBound caller.1 (cfg.targetBits caller.1)) <$>
      ProbOracleComp.query ((), t)
    pure (s, st)

/-- Phase 1 of `pomfritToOneMoreWord`: simulate `A n inp.pk` through `pomfritSimStepWord`. -/
private noncomputable def runPomfritSimPhase (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (sigBound : ℕ → ℕ → ℕ)
    (A : WordPomfritOmufAdversary) (caller : ℕ × WordTargetsInput) :
    FunctionOracleComp Unit (List WordPomfritClaim × WordProgROState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (pomfritSimStepWord cfg ext sigBound caller))
    (A caller.1 caller.2.pk)).run ([], [], 0)

/-- Phase 2 of `pomfritToOneMoreWord`: deterministically populate RO entries for all output
claims whose `proofDigest` returns `some d` (leaving `st.1` unchanged). -/
private def verifyClaimsProgStateWord (cfg : WordPomfritConfig) (ext : WordPomfritExtractors)
    (n : ℕ) (ys : List (List Bool)) (claims : List WordPomfritClaim) (st : WordProgROState) :
    WordProgROState :=
  claims.foldl
    (fun acc c =>
      match cfg.proofDigest n (cfg.hRef n c.refresher) c.proof with
      | none => acc
      | some d => (progROStepWord cfg ext n ys (d, c.msg) acc).2)
    st

/-- Phase 3 of `pomfritToOneMoreWord`: look up each claim's programmed slot and extract
`WordClaim` pairs `(slot, s)` via `ext.proofExtract` using the observed `H_vole` transcript `st'.1`.
-/
private def extractPomfritClaimsWord (cfg : WordPomfritConfig) (ext : WordPomfritExtractors)
    (n : ℕ) (pk : List Bool) (st' : WordProgROState) (claims : List WordPomfritClaim) :
    List WordClaim :=
  claims.filterMap fun c =>
    match cfg.proofDigest n (cfg.hRef n c.refresher) c.proof with
    | none => none
    | some d =>
      match st'.2.1.lookup (d, c.msg) with
      | none => none
      | some (slot, h) =>
        match ext.proofExtract n st'.1 pk h (cfg.hRef n c.refresher) c.refresher c.proof with
        | none => none
        | some (_, s) => some ⟨slot, s⟩

/-- **Certified uniform strict oracle-PPT tight `1×` reduction** from PoMFRIT ROM OMUF to
`oneMoreWordGame`: lazily simulates `H_vole` (logging `voleTbl`), programs `H` with XOR-shifted
targets drawn from `inp.targets` using `ext.prefixOfDigest`, forwards blind-signing queries to
`oneMoreWordGame`'s signing oracle, populates RO entries for output claims, extracts `WordClaim`s
via `ext.proofExtract`, and encodes them with `encWordClaimList`. -/
noncomputable def pomfritToOneMoreWord (cfg : WordPomfritConfig) (ext : WordPomfritExtractors)
    (sigBound : ℕ → ℕ → ℕ) (A : WordPomfritOmufAdversary) : WordOneMoreAdversary :=
  fun n rawInp => do
    let inp := wordTargetsInputDecoder.decode rawInp
    let (claims, st) ← runPomfritSimPhase cfg ext sigBound A (n, inp)
    let st' := verifyClaimsProgStateWord cfg ext n inp.targets claims st
    return encWordClaimList (extractPomfritClaimsWord cfg ext n inp.pk st' claims)

/-! ### 4. Uniform strict oracle-PPT certificate for `pomfritToOneMoreWord` -/

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} {l : List (α × β)}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp only [List.lookup_nil, reduceCtorEq] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup_cons] at h
    cases hbeq : (a == k) with
    | true =>
      simp only [hbeq] at h
      cases Option.some.inj h
      rw [beq_iff_eq.mp hbeq]
      exact List.mem_cons_self
    | false =>
      simp only [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem length_le_length_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hcons :
        (encList enc (a :: tl)).length = 2 * (enc a).length + 1 + (encList enc tl).length := by
      simp [Cslib.Encoding.length_encList]
    simp only [List.length_cons]
    omega

private theorem length_enc_mem_le_encList {α : Type} (enc : α ↪ List Bool) {a : α} {l : List α}
    (h : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons hd tl ih =>
    have hcons : (encList enc (hd :: tl)).length =
        2 * (enc hd).length + 1 + (encList enc tl).length := by
      simp [Cslib.Encoding.length_encList]
    rcases List.mem_cons.mp h with rfl | htl
    · omega
    · exact (ih htl).trans (by omega)

private theorem computableInPolyTime_progROStepWord (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (List Bool × List Bool) × WordProgROState =>
        progROStepWord cfg ext p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList encBits))
        (encProd (encProd encBits encBits) encWordProgROState))
      (encProd encBits encWordProgROState) := by
  have _ := cfg.targetBits_poly
  have _ := ext.prefixOfDigest_poly
  have _ := computableInPolyTime_xorBitsK
  have _ : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => List.replicate (cfg.targetBits p.1) false)
      (encProd encUnary (encList encBits)) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (cfg.targetBits_poly.comp (ComputableInPolyTime.fst _ _))
  realize_ppt [progROStepWord]

private theorem isOraclePPTOn_pomfritSimStepWord (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encWordTargetsInput) (encProd encBool encBool)
        encWordProgROState)
      (encProd encBits encWordProgROState)
      (fun p => pomfritSimStepWord cfg ext sigBound p.1 p.2.1 p.2.2) := by
  have _ := cfg.voleOutBits_poly
  have _ := cfg.targetBits_poly
  have _ := computableInPolyTime_padTruncBits
  have _ := computableInPolyTime_progROStepWord cfg ext
  have _ := hsigBound
  have _ : IsPPTOn
      (encHandlerCall (encProd encUnary encWordTargetsInput) (encProd encBool encBool)
        encWordProgROState)
      encBits
      (fun p => encBitString (cfg.voleOutBits p.1.1) <$>
        ProbComp.uniform (BitString (cfg.voleOutBits p.1.1))) :=
    (cfg.voleOutBits_poly.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).uniformBitString
  realize_ppt [pomfritSimStepWord]

private theorem exists_pairBits_decode_bound :
    ∃ c d : ℕ, ∀ w : List Bool,
      let key := (Decoder.pair Decoder.bits Decoder.bits).decode w
      (encProd encBits encBits key).length ≤ c * (w.length + 1) ^ d := by
  obtain ⟨c, d, h⟩ :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  exact ⟨c, d, fun w => by simpa only [encBits_apply] using h w⟩

private theorem isOraclePPTOn_runPomfritSimPhase (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : WordPomfritOmufAdversary}
    (hA : IsOraclePPT (encList encWordPomfritClaim) A) :
    IsOraclePPTOn (encProd encUnary encWordTargetsInput)
      (encProd (encList encWordPomfritClaim) encWordProgROState)
      (runPomfritSimPhase cfg ext sigBound A) := by
  obtain ⟨ck, dk, hkey⟩ := exists_pairBits_decode_bound
  obtain ⟨cv, dv, hvb⟩ := cfg.voleOutBits_poly.polyBounded_length.exists_le
  obtain ⟨ct, dt, htb⟩ := cfg.targetBits_poly.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsb⟩ := hsigBound.polyBounded_length.exists_le
  have hvb' : ∀ n, cfg.voleOutBits n ≤ cv * (n + 1) ^ dv := fun n => by
    have := hvb n
    simpa only [encUnary_apply, List.length_replicate] using this
  have htb' : ∀ n, cfg.targetBits n ≤ ct * (n + 1) ^ dt := fun n => by
    have := htb n
    simpa only [encUnary_apply, List.length_replicate] using this
  have hsb' : ∀ n m, sigBound n m ≤ cs * (2 * n + m + 2) ^ ds := fun n m => by
    have h := hsb (n, m)
    simp only [encUnary_apply, List.length_replicate] at h
    have hlen : (encProd encUnary encUnary (n, m)).length + 1 ≤ 2 * n + m + 2 := by
      enc_len
    exact h.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hlen ds))
  let encCaller : ℕ × WordTargetsInput ↪ List Bool := encProd encUnary encWordTargetsInput
  let resources : (ℕ × WordTargetsInput) → List Bool → ℕ := fun caller w =>
    16 * (w.length + 1) +
    16 * (cv * (caller.1 + 1) ^ dv) +
    16 * (ck * (w.length + 1) ^ dk) +
    16 * (ct * (caller.1 + 1) ^ dt) +
    16 * (cs * (2 * caller.1 + ct * (caller.1 + 1) ^ dt + 2) ^ ds) +
    16 * caller.2.targets.length + 64
  have hresComp : ComputableInPolyTime
      (fun p : (ℕ × WordTargetsInput) × List Bool => resources p.1 p.2)
      (encProd encCaller encBits) encUnary := by
    dsimp only [resources, encCaller]
    realize_ppt
  let inv : (ℕ × WordTargetsInput) → WordProgROState → Prop := fun caller st =>
    st.2.2 ≤ caller.2.targets.length ∧
    (∀ e ∈ st.1, e.2.length ≤ cfg.voleOutBits caller.1) ∧
    (∀ e ∈ st.2.1, e.2.2.length ≤ cfg.targetBits caller.1)
  have hbounds : ∀ (caller : ℕ × WordTargetsInput) (req : (Bool × Bool) × List Bool)
      (st : WordProgROState), inv caller st →
      ∀ res ∈ OracleComp.support (pomfritSimStepWord cfg ext sigBound caller req st),
        inv caller res.2 ∧
        res.1.length ≤ resources caller req.2 ∧
        (encWordProgROState res.2).length ≤
          (encWordProgROState st).length + resources caller req.2 := by
    intro caller req st hinv res hres
    dsimp only [pomfritSimStepWord] at hres
    split_ifs at hres with hch1 hch2
    · cases hlook : st.1.lookup req.2 with
      | some rv =>
        rw [hlook] at hres
        supp_cases hres with ⟨rfl⟩
        have hmem := lookup_mem hlook
        have hrvLe : rv.length ≤ cfg.voleOutBits caller.1 := hinv.2.1 _ hmem
        have hvLe := hvb' caller.1
        refine ⟨hinv, ?_, Nat.le_add_right _ _⟩
        dsimp only [resources]; omega
      | none =>
        rw [hlook] at hres
        supp_cases hres with ⟨rv, hrv, rfl⟩
        change rv ∈ OracleComp.support _ at hrv
        rw [ProbOracleComp.support_sample] at hrv
        supp_cases hrv with ⟨b, _, rfl⟩
        have hlenRv : (encBitString (cfg.voleOutBits caller.1) b).length =
            cfg.voleOutBits caller.1 := by
          simp only [encBitString_apply, List.length_ofFn]
        have hinv' : inv caller
            ((req.2, encBitString (cfg.voleOutBits caller.1) b) :: st.1, st.2.1, st.2.2) := by
          refine ⟨hinv.1, fun e he => ?_, hinv.2.2⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact hlenRv.le
          · exact hinv.2.1 e he'
        have hvLe := hvb' caller.1
        have hgrow : (encWordProgROState
            ((req.2, encBitString (cfg.voleOutBits caller.1) b) :: st.1, st.2.1, st.2.2)).length ≤
            (encWordProgROState st).length +
              8 * req.2.length + 4 * cfg.voleOutBits caller.1 + 16 := by
          dsimp only [encWordProgROState, encWordVoleLog]
          enc_len
        refine ⟨hinv', ?_, ?_⟩
        · dsimp only [resources]; omega
        · dsimp only [resources]; omega
    · supp_cases hres with ⟨rfl⟩
      dsimp only [progROStepWord]
      set key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
      cases hlook : st.2.1.lookup key with
      | some val =>
        rcases val with ⟨slot, hval⟩
        have hmem := lookup_mem hlook
        have hvalLe : hval.length ≤ cfg.targetBits caller.1 := hinv.2.2 _ hmem
        have htLe := htb' caller.1
        refine ⟨hinv, ?_, Nat.le_add_right _ _⟩
        dsimp only [resources]; omega
      | none =>
        split_ifs with hlt
        · have hlenH : (xorBitsK (cfg.targetBits caller.1)
              (caller.2.targets.getD st.2.2 [])
              ((ext.prefixOfDigest caller.1 st.1 key.1).getD [])).length =
              cfg.targetBits caller.1 := length_xorBitsK _ _ _
          have hinv' : inv caller
              (st.1, ((key, st.2.2, xorBitsK (cfg.targetBits caller.1)
                (caller.2.targets.getD st.2.2 [])
                ((ext.prefixOfDigest caller.1 st.1 key.1).getD [])) :: st.2.1), st.2.2 + 1) := by
            refine ⟨by dsimp only; omega, hinv.2.1, fun e he => ?_⟩
            rcases List.mem_cons.mp he with rfl | he'
            · exact hlenH.le
            · exact hinv.2.2 e he'
          have hkLe : (encProd encBits encBits key).length ≤ ck * (req.2.length + 1) ^ dk :=
            hkey req.2
          have htLe := htb' caller.1
          have hgrow : (encWordProgROState
              (st.1, ((key, st.2.2, xorBitsK (cfg.targetBits caller.1)
                (caller.2.targets.getD st.2.2 [])
                ((ext.prefixOfDigest caller.1 st.1 key.1).getD [])) :: st.2.1),
                st.2.2 + 1)).length ≤
              (encWordProgROState st).length +
                8 * (encProd encBits encBits key).length + 8 * st.2.2 +
                4 * cfg.targetBits caller.1 + 24 := by
            dsimp only [encWordProgROState, encWordProgROEntry]
            enc_len
          refine ⟨hinv', ?_, ?_⟩
          · dsimp only [resources]; omega
          · dsimp only [resources]; omega
        · have htLe := htb' caller.1
          refine ⟨hinv, ?_, Nat.le_add_right _ _⟩
          simp only [List.length_replicate]
          dsimp only [resources]; omega
    · supp_cases hres with ⟨s, htake, rfl⟩
      rcases htake with ⟨s0, _, rfl⟩
      refine ⟨hinv, ?_, Nat.le_add_right _ _⟩
      have h1 : (List.take (sigBound caller.1 (cfg.targetBits caller.1)) s0).length ≤
          sigBound caller.1 (cfg.targetBits caller.1) := List.length_take_le _ _
      have h2 := hsb' caller.1 (cfg.targetBits caller.1)
      have h3 : 2 * caller.1 + cfg.targetBits caller.1 + 2 ≤
          2 * caller.1 + ct * (caller.1 + 1) ^ dt + 2 := by
        have := htb' caller.1; omega
      have h4 := h2.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left h3 ds))
      dsimp only [resources]; omega
  exact (hA.run_interpret_preprocess_open
    (input := encCaller)
    (operationEncoding := encProd encBool encBool)
    (stateEncoding := encWordProgROState)
    (handler := pomfritSimStepWord cfg ext sigBound)
    (prepare := fun caller => (caller.1, caller.2.pk))
    (initial := fun _ => ([], [], 0))
    (resources := resources)
    (by dsimp only [encCaller]; realize_ppt)
    (isOraclePPTOn_pomfritSimStepWord cfg ext hsigBound)
    (by dsimp only [encCaller]; realize_ppt)
    inv
    (fun _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩)
    hresComp hbounds).of_eq fun _ => rfl

private theorem computableInPolyTime_verifyClaimsProgStateWord (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState =>
        verifyClaimsProgStateWord cfg ext p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList encBits))
        (encProd (encList encWordPomfritClaim) encWordProgROState))
      encWordProgROState := by
  obtain ⟨cr, dr, href⟩ := cfg.hRef_poly.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdig⟩ := cfg.proofDigest_poly.polyBounded_length.exists_le
  obtain ⟨ct, dt, htb⟩ := cfg.targetBits_poly.polyBounded_length.exists_le
  have htb' : ∀ n, cfg.targetBits n ≤ ct * (n + 1) ^ dt := fun n => by
    have := htb n
    simpa only [encUnary_apply, List.length_replicate] using this
  let encIn :
      ((ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState) ↪ List Bool :=
    encProd (encProd encUnary (encList encBits))
      (encProd (encList encWordPomfritClaim) encWordProgROState)
  let digArgBound :
      (ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState → ℕ := fun x =>
    4 * (encIn x).length + 4 * (cr * ((encIn x).length + 1) ^ dr) + 8
  let elemBound :
      (ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState → ℕ := fun x =>
    4 * (cd * (digArgBound x + 1) ^ dd) + 4 * (encIn x).length +
    4 * (ct * (x.1.1 + 1) ^ dt) + 16
  let size :
      (ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState → ℕ := fun x =>
    2 * (encIn x).length +
    4 * ((3 * (encIn x).length) * (2 * elemBound x + 1)) +
    4 * (2 * (encIn x).length) + 16
  let inv :
      ((ℕ × List (List Bool)) × List WordPomfritClaim × WordProgROState) →
      WordProgROState → Prop := fun x acc =>
    acc.1 = x.2.2.1 ∧
    acc.2.1.length + x.2.2.2.2 ≤ x.2.2.2.1.length + acc.2.2 ∧
    acc.2.2 ≤ max x.2.2.2.2 x.1.2.length ∧
    ∀ e ∈ acc.2.1, (encWordProgROEntry e).length ≤ elemBound x
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × WordProgROState) × WordPomfritClaim =>
        match cfg.proofDigest p.1.1.1 (cfg.hRef p.1.1.1 p.2.refresher) p.2.proof with
        | none => p.1.2
        | some d => (progROStepWord cfg ext p.1.1.1 p.1.1.2 (d, p.2.msg) p.1.2).2)
      (encProd (encProd (encProd encUnary (encList encBits)) encWordProgROState)
        encWordPomfritClaim)
      encWordProgROState := by
    have _ := cfg.hRef_poly
    have _ := cfg.proofDigest_poly
    have _ := computableInPolyTime_progROStepWord cfg ext
    realize_ppt
  refine ComputableInPolyTime.foldlWith_inv (encIn := encIn)
    (par := fun x => x.1) (list := fun x => x.2.1) (init := fun x => x.2.2)
    (step := fun par acc c =>
      match cfg.proofDigest par.1 (cfg.hRef par.1 c.refresher) c.proof with
      | none => acc
      | some d => (progROStepWord cfg ext par.1 par.2 (d, c.msg) acc).2)
    (by dsimp only [encIn]; realize_ppt)
    (by dsimp only [encIn]; realize_ppt)
    (by dsimp only [encIn]; realize_ppt)
    hstep inv ?_ ?_ (size := size) ?_ ?_
  · intro x
    refine ⟨rfl, le_rfl, le_max_left _ _, fun e he => ?_⟩
    have h1 : (encWordProgROEntry e).length ≤ (encList encWordProgROEntry x.2.2.2.1).length :=
      length_enc_mem_le_encList encWordProgROEntry he
    have h2 : (encList encWordProgROEntry x.2.2.2.1).length ≤ (encIn x).length := by
      dsimp only [encIn, encWordProgROState]; enc_len
    dsimp only [elemBound]
    omega
  · intro x acc c hc hacc
    cases hpd : cfg.proofDigest x.1.1 (cfg.hRef x.1.1 c.refresher) c.proof with
    | none => exact hacc
    | some d =>
      dsimp only [progROStepWord]
      cases hl : acc.2.1.lookup (d, c.msg) with
      | some _ => simpa only [hl] using hacc
      | none =>
        split_ifs with hlt
        · have hcMem :
              (encWordPomfritClaim c).length ≤ (encList encWordPomfritClaim x.2.1).length :=
            length_enc_mem_le_encList encWordPomfritClaim hc
          have hrefLe : (cfg.hRef x.1.1 c.refresher).length ≤ cr * ((encIn x).length + 1) ^ dr := by
            have hr := href (x.1.1, c.refresher)
            simp only [encBits_apply] at hr
            have h1 : (encProd encUnary encBits (x.1.1, c.refresher)).length ≤
                2 * x.1.1 + c.refresher.length + 1 := by enc_len
            have h2 : c.refresher.length ≤ (encWordPomfritClaim c).length := by
              enc_len [encWordPomfritClaim_apply]
            have h3 : 2 * x.1.1 + (encList encWordPomfritClaim x.2.1).length + 1 ≤
                (encIn x).length := by
              dsimp only [encIn]; enc_len
            exact hr.trans (Nat.mul_le_mul_left cr
              (Nat.pow_le_pow_left (by omega) dr))
          have hdigLe : d.length ≤ cd * (digArgBound x + 1) ^ dd := by
            have hd := hdig ((x.1.1, cfg.hRef x.1.1 c.refresher), c.proof)
            rw [hpd] at hd
            have hsome : d.length ≤ (encSilentOption encBits (some d)).length := by
              simp [encSilentOption]
            have harg1 : (encProd (encProd encUnary encBits) encBits
                ((x.1.1, cfg.hRef x.1.1 c.refresher), c.proof)).length ≤
                4 * x.1.1 + 2 * (cfg.hRef x.1.1 c.refresher).length + c.proof.length + 4 := by
              enc_len
            have hproofLe : c.proof.length ≤ (encWordPomfritClaim c).length := by
              enc_len [encWordPomfritClaim_apply]
            have hnx : 4 * x.1.1 + (encList encWordPomfritClaim x.2.1).length ≤
                4 * (encIn x).length := by
              dsimp only [encIn]; enc_len
            have hargLe : (encProd (encProd encUnary encBits) encBits
                ((x.1.1, cfg.hRef x.1.1 c.refresher), c.proof)).length ≤ digArgBound x := by
              dsimp only [digArgBound]; omega
            exact hsome.trans (hd.trans (Nat.mul_le_mul_left cd
              (Nat.pow_le_pow_left (Nat.add_le_add_right hargLe 1) dd)))
          have hmsgLe : c.msg.length ≤ (encIn x).length := by
            have h1 : c.msg.length ≤ (encWordPomfritClaim c).length := by
              enc_len [encWordPomfritClaim_apply]
            have h2 : (encList encWordPomfritClaim x.2.1).length ≤ (encIn x).length := by
              dsimp only [encIn]; enc_len
            omega
          have hslotLe : acc.2.2 ≤ (encIn x).length := by
            have hys1 : x.1.2.length ≤ (encList encBits x.1.2).length :=
              length_le_length_encList encBits x.1.2
            have hys2 : (encList encBits x.1.2).length ≤ (encIn x).length := by
              dsimp only [encIn]; enc_len
            omega
          have htLe := htb' x.1.1
          have hnewLe : (encWordProgROEntry ((d, c.msg), acc.2.2,
              xorBitsK (cfg.targetBits x.1.1) (x.1.2.getD acc.2.2 [])
                ((ext.prefixOfDigest x.1.1 acc.1 d).getD []))).length ≤ elemBound x := by
            have hlenH : (xorBitsK (cfg.targetBits x.1.1) (x.1.2.getD acc.2.2 [])
                ((ext.prefixOfDigest x.1.1 acc.1 d).getD [])).length =
                cfg.targetBits x.1.1 := length_xorBitsK _ _ _
            have he : (encWordProgROEntry ((d, c.msg), acc.2.2,
                xorBitsK (cfg.targetBits x.1.1) (x.1.2.getD acc.2.2 [])
                  ((ext.prefixOfDigest x.1.1 acc.1 d).getD []))).length ≤
                4 * d.length + 2 * c.msg.length + 2 * acc.2.2 + cfg.targetBits x.1.1 + 12 := by
              dsimp only [encWordProgROEntry]; enc_len
            dsimp only [elemBound]
            omega
          refine ⟨hacc.1, by dsimp only; simp only [List.length_cons]; omega, by dsimp only; omega,
            fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact hnewLe
          · exact hacc.2.2.2 e he'
        · exact hacc
  · dsimp only [size, elemBound, digArgBound, encIn]
    growth_poly
  · intro x acc hacc
    have hvoleLe : (encWordVoleLog acc.1).length ≤ (encIn x).length := by
      rw [hacc.1]
      dsimp only [encIn, encWordProgROState]; enc_len
    have hst1a : x.2.2.2.1.length ≤ (encList encWordProgROEntry x.2.2.2.1).length :=
      length_le_length_encList encWordProgROEntry x.2.2.2.1
    have hst1b : (encList encWordProgROEntry x.2.2.2.1).length ≤ (encIn x).length := by
      dsimp only [encIn, encWordProgROState]; enc_len
    have hys1 : x.1.2.length ≤ (encList encBits x.1.2).length :=
      length_le_length_encList encBits x.1.2
    have hys2 : (encList encBits x.1.2).length ≤ (encIn x).length := by
      dsimp only [encIn]; enc_len
    have hst2Le : x.2.2.2.2 ≤ (encIn x).length := by
      dsimp only [encIn, encWordProgROState]; enc_len
    have hacc2Le : acc.2.2 ≤ 2 * (encIn x).length := by omega
    have hacc1Le : acc.2.1.length ≤ 3 * (encIn x).length := by omega
    have hlistLe : (encList encWordProgROEntry acc.2.1).length ≤
        (3 * (encIn x).length) * (2 * elemBound x + 1) :=
      length_encList_le_mul encWordProgROEntry hacc1Le hacc.2.2.2
    have htot : (encWordProgROState acc).length ≤
        2 * (encWordVoleLog acc.1).length +
        2 * (encList encWordProgROEntry acc.2.1).length + acc.2.2 + 4 := by
      dsimp only [encWordProgROState]; enc_len
    dsimp only [size]
    omega

private theorem filterMap_eq_map_filter {α β : Type} (f : α → Option β) (d : β) (l : List α) :
    l.filterMap f = ((l.map f).filter Option.isSome).map fun o => o.getD d := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    cases f a with
    | none => simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using ih
    | some b =>
      simp only [Option.isSome_some, ↓reduceIte, List.map_cons, Option.getD_some]
      exact congrArg (b :: ·) ih

private theorem computableInPolyTime_extractPomfritClaimsWord (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordProgROState × List WordPomfritClaim =>
        extractPomfritClaimsWord cfg ext p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits)
        (encProd encWordProgROState (encList encWordPomfritClaim)))
      (encList encWordClaim) := by
  have _ := cfg.proofDigest_poly
  have _ := cfg.hRef_poly
  have _ := ext.proofExtract_poly
  have _ : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × WordProgROState) × WordPomfritClaim =>
        match cfg.proofDigest p.1.1.1 (cfg.hRef p.1.1.1 p.2.refresher) p.2.proof with
        | none => (none : Option WordClaim)
        | some d =>
          match p.1.2.2.1.lookup (d, p.2.msg) with
          | none => none
          | some (slot, h) =>
            match ext.proofExtract p.1.1.1 p.1.2.1 p.1.1.2 h
                (cfg.hRef p.1.1.1 p.2.refresher) p.2.refresher p.2.proof with
            | none => none
            | some (_, s) => some ⟨slot, s⟩)
      (encProd (encProd (encProd encUnary encBits) encWordProgROState) encWordPomfritClaim)
      (encSilentOption encWordClaim) := by
    realize_ppt
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × WordProgROState × List WordPomfritClaim =>
        ((p.2.2.map fun c =>
          match cfg.proofDigest p.1.1 (cfg.hRef p.1.1 c.refresher) c.proof with
          | none => (none : Option WordClaim)
          | some d =>
            match p.2.1.2.1.lookup (d, c.msg) with
            | none => none
            | some (slot, h) =>
              match ext.proofExtract p.1.1 p.2.1.1 p.1.2 h
                  (cfg.hRef p.1.1 c.refresher) c.refresher c.proof with
              | none => none
              | some (_, s) => some ⟨slot, s⟩).filter Option.isSome).map
          fun o => o.getD ⟨0, []⟩)
      (encProd (encProd encUnary encBits)
        (encProd encWordProgROState (encList encWordPomfritClaim)))
      (encList encWordClaim) := by
    realize_ppt
  have heq :
      (fun p : (ℕ × List Bool) × WordProgROState × List WordPomfritClaim =>
        ((p.2.2.map fun c =>
          match cfg.proofDigest p.1.1 (cfg.hRef p.1.1 c.refresher) c.proof with
          | none => (none : Option WordClaim)
          | some d =>
            match p.2.1.2.1.lookup (d, c.msg) with
            | none => none
            | some (slot, h) =>
              match ext.proofExtract p.1.1 p.2.1.1 p.1.2 h
                  (cfg.hRef p.1.1 c.refresher) c.refresher c.proof with
              | none => none
              | some (_, s) => some ⟨slot, s⟩).filter Option.isSome).map
          fun o => o.getD ⟨0, []⟩) =
      (fun p : (ℕ × List Bool) × WordProgROState × List WordPomfritClaim =>
        extractPomfritClaimsWord cfg ext p.1.1 p.1.2 p.2.1 p.2.2) :=
    funext fun p => (filterMap_eq_map_filter _ (⟨0, []⟩ : WordClaim) p.2.2).symm
  rwa [heq] at hmap

/-- **`pomfritToOneMoreWord` is uniform strict oracle-PPT** (`IsOraclePPT encBits`) whenever
`sigBound` is unary polynomial-time computable and `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_pomfritToOneMoreWord (cfg : WordPomfritConfig) (ext : WordPomfritExtractors)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : WordPomfritOmufAdversary}
    (hA : IsOraclePPT (encList encWordPomfritClaim) A) :
    IsOraclePPT encBits (pomfritToOneMoreWord cfg ext sigBound A) := by
  have _ := isOraclePPTOn_runPomfritSimPhase cfg ext hsigBound hA
  have _ := computableInPolyTime_verifyClaimsProgStateWord cfg ext
  have _ := computableInPolyTime_extractPomfritClaimsWord cfg ext
  realize_ppt [pomfritToOneMoreWord]

/-! ### 5. Exact `PMF` law equality against `pomfritToOneMore` and asymptotic headline -/

private def toWordProgROEntry {k N : ℕ}
    (e : (List Bool × List Bool) × Fin N × (Fin k → ZMod 2)) : WordProgROEntry :=
  (e.1, e.2.1.val, targetVecToBits e.2.2)

private def toWordProgROState {vBits tBits N : ℕ}
    (st : ProgROState (List Bool) (BitString vBits) (List Bool × List Bool)
      (Fin tBits → ZMod 2) N) : WordProgROState :=
  (voleTblToWords st.voleTbl, st.entries.map toWordProgROEntry, st.nextSlot)

private theorem lookup_voleTblToWords {vBits : ℕ} (qv : List Bool)
    (voleTbl : List (List Bool × BitString vBits)) :
    (voleTblToWords voleTbl).lookup qv = (voleTbl.lookup qv).map (encBitString vBits) := by
  induction voleTbl with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨q', rv⟩
    simp only [voleTblToWords, List.map_cons, List.lookup_cons]
    by_cases heq : qv = q'
    · subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · have h1 : (qv == q') = false := beq_false_of_ne heq
      simp only [h1]
      exact ih

private theorem lookup_map_toWordProgROEntry {k N : ℕ}
    (key : List Bool × List Bool)
    (entries : List ((List Bool × List Bool) × Fin N × (Fin k → ZMod 2))) :
    (entries.map toWordProgROEntry).lookup key =
      (progLookup key entries).map fun p => (p.1.val, targetVecToBits p.2) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨k', slot, h⟩
    simp only [List.map_cons, toWordProgROEntry, progLookup, List.lookup_cons]
    by_cases heq : key = k'
    · subst heq
      simp only [beq_self_eq_true, Option.map_some]
    · have hne : @BEq.beq _ instBEqOfDecidableEq key k' = false :=
        @beq_false_of_ne _ instBEqOfDecidableEq _ _ _ heq
      simp only [beq_false_of_ne heq, hne, ih, progLookup]

private theorem progROStepWord_toWordProgROState (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (n : ℕ) {N : ℕ}
    (ys : Fin N → Fin (cfg.targetBits n) → ZMod 2)
    (key : List Bool × List Bool)
    (st : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
      (Fin (cfg.targetBits n) → ZMod 2) N) :
    progROStepWord cfg ext n (List.ofFn fun i => targetVecToBits (ys i)) key
        (toWordProgROState st) =
      let res := progROStep ys (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n) key st
      (targetVecToBits res.1, toWordProgROState res.2) := by
  simp only [progROStepWord, progROStep, toWordProgROState, lookup_map_toWordProgROEntry,
    List.length_ofFn]
  cases hl : progLookup key st.entries with
  | some p => rfl
  | none =>
    simp only [Option.map_none]
    by_cases hlt : st.nextSlot < N
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      have hgetD : (List.ofFn fun i => targetVecToBits (ys i)).getD st.nextSlot [] =
          targetVecToBits (ys ⟨st.nextSlot, hlt⟩) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
          Option.getD_some]
      have hr : bitsToTargetVec (cfg.targetBits n)
            ((ext.prefixOfDigest n (voleTblToWords st.voleTbl) key.1).getD []) =
          (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n st.voleTbl key.1).getD 0 := by
        dsimp only [WordPomfritExtractors.toTypedPrefix]
        cases ext.prefixOfDigest n (voleTblToWords st.voleTbl) key.1 with
        | none => simp only [Option.getD_none, Option.map_none, bitsToTargetVec_nil]
        | some w => simp only [Option.getD_some, Option.map_some]
      have hh : xorBitsK (cfg.targetBits n) (targetVecToBits (ys ⟨st.nextSlot, hlt⟩))
            ((ext.prefixOfDigest n (voleTblToWords st.voleTbl) key.1).getD []) =
          targetVecToBits (ys ⟨st.nextSlot, hlt⟩ -
            (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n st.voleTbl key.1).getD 0) :=
        by rw [xorBitsK_eq_targetVecToBits_sub, bitsToTargetVec_targetVecToBits, hr]
      simp only [hgetD, hh, List.map_cons, toWordProgROEntry]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, targetVecToBits_zero]

private theorem verifyClaimsProgStateWord_toWordProgROState (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (n : ℕ) {N : ℕ}
    (ys : Fin N → Fin (cfg.targetBits n) → ZMod 2)
    (pk : List Bool) (claims : List WordPomfritClaim)
    (st : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
      (Fin (cfg.targetBits n) → ZMod 2) N) :
    verifyClaimsProgStateWord cfg ext n (List.ofFn fun i => targetVecToBits (ys i)) claims
        (toWordProgROState st) =
      toWordProgROState
        (verifyClaimsProg (cfg.toDelayedCP n) (cfg.hRef n) pk ys
          (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
          (claims.map fun c => (c.msg, ⟨c.proof, c.refresher⟩)) st).2 := by
  induction claims generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [verifyClaimsProgStateWord, List.foldl_cons, List.map_cons, verifyClaimsProg,
      WordPomfritConfig.toDelayedCP]
    cases hpd : cfg.proofDigest n (cfg.hRef n c.refresher) c.proof with
    | none => exact ih st
    | some d =>
      dsimp only
      rw [progROStepWord_toWordProgROState]
      exact ih (progROStep ys (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
        (d, c.msg) st).2

private theorem filterMap_eq_map_filterMap {α β γ : Type}
    (f : α → Option γ) (g : α → Option β) (h : β → γ)
    (hfg : ∀ x, f x = (g x).map h) (l : List α) :
    l.filterMap f = (l.filterMap g).map h := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, hfg a]
    cases g a with
    | none => simpa only [Option.map_none] using ih
    | some b =>
      simp only [Option.map_some, List.map_cons]
      exact congrArg (h b :: ·) ih

private theorem extractPomfritClaimsWord_toWordProgROState (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (n : ℕ) {N : ℕ} (pk : List Bool)
    (st' : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
      (Fin (cfg.targetBits n) → ZMod 2) N)
    (claims : List WordPomfritClaim) :
    extractPomfritClaimsWord cfg ext n pk (toWordProgROState st') claims =
      (extractPomfritClaims (cfg.toDelayedCP n) (cfg.hRef n)
        (ext.toTypedExtract (cfg.voleOutBits n) (cfg.targetBits n) n) pk st'
        (claims.map fun c => (c.msg, ⟨c.proof, c.refresher⟩))).map
        fun pc => (⟨pc.index.val, pc.preimage⟩ : WordClaim) := by
  simp only [extractPomfritClaimsWord, extractPomfritClaims, List.filterMap_map,
    Function.comp_def]
  refine filterMap_eq_map_filterMap _ _ _ (fun c => ?_) claims
  dsimp only [toWordProgROState, WordPomfritConfig.toDelayedCP,
    WordPomfritExtractors.toTypedExtract]
  cases hpd : cfg.proofDigest n (cfg.hRef n c.refresher) c.proof with
  | none => rfl
  | some d =>
    dsimp only
    rw [lookup_map_toWordProgROEntry]
    cases progLookup (d, c.msg) st'.entries with
    | none => rfl
    | some sh =>
      rcases sh with ⟨slot, h⟩
      simp only [Option.map_some]
      cases ext.proofExtract n (voleTblToWords st'.voleTbl) pk (targetVecToBits h)
          (cfg.hRef n c.refresher) c.refresher c.proof with
      | none => rfl
      | some rs => rfl

/-- **Exact `PMF` law equality linking `pomfritToOneMoreWord` to `pomfritToOneMore`:**
for every `cfg : WordPomfritConfig`, `ext : WordPomfritExtractors`, `qH budget : ℕ → ℕ`, length
bound `sigBound` bounding `cfg.sig.sign` output lengths on supported keys, word adversary `A`, and
security parameter `n`, `oneMoreWordGame` played by `pomfritToOneMoreWord cfg ext sigBound A` has
the exact `PMF` law of `Signature.oneMoreExperiment` played by `pomfritToOneMore` at
`cfg.toTypedSig n` and `A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n`. -/
theorem eval_oneMoreWordGame_pomfritToOneMoreWord_eq (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (qH budget : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (cfg.sig.keyGen n).eval.support →
      ∀ msg, msg.length = cfg.targetBits n →
      ∀ s ∈ (cfg.sig.sign sk msg).eval.support, s.length ≤ sigBound n (cfg.targetBits n))
    (A : WordPomfritOmufAdversary) :
    ProbComp.eval
        (oneMoreWordGame cfg.sig (fun m => qH m + budget m + 1)
          (cfg.uniformTargetWords (fun m => qH m + budget m + 1)) budget
          (pomfritToOneMoreWord cfg ext sigBound A) n) =
      ProbComp.eval
        (Signature.oneMoreExperiment (cfg.toTypedSig n)
          (fun _ => ProbComp.uniform (Fin (qH n + budget n + 1) → Fin (cfg.targetBits n) → ZMod 2))
          (budget n)
          (pomfritToOneMore (cfg.toDelayedCP n) (cfg.hRef n)
            (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
            (ext.toTypedExtract (cfg.voleOutBits n) (cfg.targetBits n) n)
            (qH n) (budget n) (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n))) := by
  let N := qH n + budget n + 1
  simp only [oneMoreWordGame, Signature.oneMoreExperiment, WordSignatureScheme.toScheme_keyGen,
    WordSignatureScheme.toScheme_sign, WordPomfritConfig.toTypedSig,
    WordPomfritConfig.uniformTargetWords, ProbComp.eval_uniform, pmf_norm, PMF.bind_map,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkp => ?_
  refine congrArg (PMF.uniformOfFintype (Fin N → Fin (cfg.targetBits n) → ZMod 2)).bind
    (funext fun ys => ?_)
  let ysW : Fin N → List Bool := fun i => targetVecToBits (ys i)
  simp only [WordOneMoreAdversary.toTyped, pomfritToOneMoreWord, pomfritToOneMore,
    WordPomfritOmufAdversary.toTyped, wordTargetsInputDecoder.decode_enc,
    ProbOracleComp.runLog, ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulateState, runPomfritSimPhase,
    ProbOracleComp.runWith_run_interpret, pmf_norm, PMF.map_bind, PMF.bind_map,
    Prod.map_apply, id_eq, Function.comp_def]
  let logMap : List ((Fin (cfg.targetBits n) → ZMod 2) × List Bool) →
      List (List Bool × List Bool) :=
    List.map fun p => (targetVecToBits p.1, p.2)
  let stMap : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
        (Fin (cfg.targetBits n) → ZMod 2) N ×
      List ((Fin (cfg.targetBits n) → ZMod 2) × List Bool) →
      WordProgROState × List (List Bool × List Bool) :=
    fun p => (toWordProgROState p.1, logMap p.2)
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun (req : (Bool × Bool) × List Bool)
        (st : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
          (Fin (cfg.targetBits n) → ZMod 2) N ×
          List ((Fin (cfg.targetBits n) → ZMod 2) × List Bool)) =>
      if !req.1.1 then
        match st.1.voleTbl.lookup req.2 with
        | some rv => PMF.pure (encBitString (cfg.voleOutBits n) rv, st.1, st.2)
        | none =>
          (ProbComp.uniform (BitString (cfg.voleOutBits n))).eval.map fun rv =>
            (encBitString (cfg.voleOutBits n) rv,
              ⟨(req.2, rv) :: st.1.voleTbl, st.1.entries, st.1.nextSlot⟩, st.2)
      else if !req.1.2 then
        let key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
        let res := progROStep ys (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
          key st.1
        PMF.pure (targetVecToBits res.1, res.2, st.2)
      else
        let t := bitsToTargetVec (cfg.targetBits n) req.2
        (cfg.sig.sign sk (targetVecToBits t)).eval.map fun s => (s, st.1, st.2 ++ [(t, s)]))
    (oracle' := fun (req : (Bool × Bool) × List Bool)
        (st : WordProgROState × List (List Bool × List Bool)) =>
      if !req.1.1 then
        match st.1.1.lookup req.2 with
        | some rv => PMF.pure (rv, st.1, st.2)
        | none =>
          (encBitString (cfg.voleOutBits n) <$>
            ProbComp.uniform (BitString (cfg.voleOutBits n))).eval.map fun rv =>
            (rv, ((req.2, rv) :: st.1.1, st.1.2.1, st.1.2.2), st.2)
      else if !req.1.2 then
        let key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
        let res := progROStepWord cfg ext n (List.ofFn ysW) key st.1
        PMF.pure (res.1, res.2, st.2)
      else
        let t := padTruncBits (cfg.targetBits n) req.2
        (cfg.sig.sign sk t).eval.map fun s =>
          (List.take (sigBound n (cfg.targetBits n)) s, st.1, st.2 ++ [(t, s)]))
    stMap
    (fun req ⟨stRO, sl⟩ => by
      by_cases hch1 : (!req.1.1) = true
      · simp only [hch1, ↓reduceIte, stMap, toWordProgROState, lookup_voleTblToWords]
        cases stRO.voleTbl.lookup req.2 with
        | some rv =>
          simp only [Option.map_some, PMF.pure_map]
        | none =>
          simp only [Option.map_none, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
            voleTblToWords, List.map_cons]
      · by_cases hch2 : (!req.1.2) = true
        · simp only [hch1, hch2, Bool.false_eq_true, ↓reduceIte, stMap, PMF.pure_map]
          have hstep := progROStepWord_toWordProgROState cfg ext n ys
            ((Decoder.pair Decoder.bits Decoder.bits).decode req.2) stRO
          simpa only [ysW] using congrArg (fun p => PMF.pure (p.1, p.2, logMap sl)) hstep.symm
        · simp only [hch1, hch2, Bool.false_eq_true, ↓reduceIte, stMap, PMF.map, PMF.bind_bind,
            PMF.pure_bind, Function.comp_def, targetVecToBits_bitsToTargetVec]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
          have hlen : s.length ≤ sigBound n (cfg.targetBits n) :=
            hsigLen pk sk hkp _ (length_padTruncBits _ _) s hs
          simp only [List.take_of_length_le hlen, logMap, List.map_append, List.map_cons,
            List.map_nil, targetVecToBits_bitsToTargetVec])
    (A n pk) (⟨[], [], 0⟩, [])
  have hL :
      ProbOracleComp.runWith
        (fun q (state : WordProgROState × List (List Bool × List Bool)) =>
          (ProbOracleComp.runWith
            (fun q =>
              ProbOracleComp.runWith
                (fun q state => PMF.map (fun r => (r, state ++ [(q, r)])) (cfg.sig.sign sk q).eval)
                (ProbOracleComp.query q.2))
            (StateT.run (pomfritSimStepWord cfg ext sigBound
              (n, { pk := pk, targets := List.ofFn fun i => targetVecToBits (ys i) }) q) state.1)
            state.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
        (A n pk) (([], [], 0), []) =
      ProbOracleComp.runWith
        (fun (req : (Bool × Bool) × List Bool)
            (st : WordProgROState × List (List Bool × List Bool)) =>
          if !req.1.1 then
            match st.1.1.lookup req.2 with
            | some rv => PMF.pure (rv, st.1, st.2)
            | none =>
              (encBitString (cfg.voleOutBits n) <$>
                ProbComp.uniform (BitString (cfg.voleOutBits n))).eval.map fun rv =>
                (rv, ((req.2, rv) :: st.1.1, st.1.2.1, st.1.2.2), st.2)
          else if !req.1.2 then
            let key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
            let res := progROStepWord cfg ext n (List.ofFn ysW) key st.1
            PMF.pure (res.1, res.2, st.2)
          else
            let t := padTruncBits (cfg.targetBits n) req.2
            (cfg.sig.sign sk t).eval.map fun s =>
              (List.take (sigBound n (cfg.targetBits n)) s, st.1, st.2 ++ [(t, s)]))
        (A n pk) (([], [], 0), []) := by
    congr 1
    funext req ⟨stRO, sl⟩
    dsimp only [pomfritSimStepWord, StateT.run]
    split_ifs with h1 h2
    · cases stRO.1.lookup req.2 with
      | some rv =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Function.comp_def]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, ysW]
      rfl
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map_apply, id_eq, PMF.map, Function.comp_def]
  have hR :
      ProbOracleComp.runWith
        (fun ⟨⟨b1, b2⟩, payload⟩ =>
          ProbOracleComp.runWith
            (fun q st =>
              (ProbOracleComp.runWith
                (fun q state =>
                  PMF.map (fun r => (r, state ++ [(q, r)]))
                    (cfg.sig.sign sk (targetVecToBits q)).eval)
                ((pomfritProgHandler ys
                  (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n) q).run st.1)
                st.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
            (if (!b1) = true then
              encBitString (cfg.voleOutBits n) <$> ProbOracleComp.query (Sum.inl payload)
            else if (!b2) = true then
              targetVecToBits <$>
                ProbOracleComp.query
                  (Sum.inr (Sum.inl ((Decoder.pair Decoder.bits Decoder.bits).decode payload)))
            else
              ProbOracleComp.query
                (Sum.inr (Sum.inr (bitsToTargetVec (cfg.targetBits n) payload)))))
        (A n pk) (⟨[], [], 0⟩, []) =
      ProbOracleComp.runWith
        (fun (req : (Bool × Bool) × List Bool)
            (st : ProgROState (List Bool) (BitString (cfg.voleOutBits n)) (List Bool × List Bool)
              (Fin (cfg.targetBits n) → ZMod 2) N ×
              List ((Fin (cfg.targetBits n) → ZMod 2) × List Bool)) =>
          if !req.1.1 then
            match st.1.voleTbl.lookup req.2 with
            | some rv => PMF.pure (encBitString (cfg.voleOutBits n) rv, st.1, st.2)
            | none =>
              (ProbComp.uniform (BitString (cfg.voleOutBits n))).eval.map fun rv =>
                (encBitString (cfg.voleOutBits n) rv,
                  ⟨(req.2, rv) :: st.1.voleTbl, st.1.entries, st.1.nextSlot⟩, st.2)
          else if !req.1.2 then
            let key := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
            let res := progROStep ys (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
              key st.1
            PMF.pure (targetVecToBits res.1, res.2, st.2)
          else
            let t := bitsToTargetVec (cfg.targetBits n) req.2
            (cfg.sig.sign sk (targetVecToBits t)).eval.map fun s => (s, st.1, st.2 ++ [(t, s)]))
        (A n pk) (⟨[], [], 0⟩, []) := by
    congr 1
    funext ⟨⟨b1, b2⟩, payload⟩ ⟨stRO, sl⟩
    dsimp only
    split_ifs with h1 h2
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      dsimp only [pomfritProgHandler, StateT.run]
      have hlkEq : @List.lookup _ _ instBEqOfDecidableEq payload stRO.voleTbl =
          stRO.voleTbl.lookup payload := by
        induction stRO.voleTbl with
        | nil => rfl
        | cons e es ih =>
          rcases e with ⟨q', rv⟩
          simp only [List.lookup_cons]
          by_cases h : payload = q'
          · subst h
            have h1 : @BEq.beq _ instBEqOfDecidableEq payload payload = true := by
              exact @beq_self_eq_true _ instBEqOfDecidableEq _ _
            simp only [h1, beq_self_eq_true]
          · have h1 : @BEq.beq _ instBEqOfDecidableEq payload q' = false :=
              @beq_false_of_ne _ instBEqOfDecidableEq _ _ _ h
            simp only [h1, beq_false_of_ne h]
            exact ih
      rw [hlkEq]
      cases stRO.voleTbl.lookup payload with
      | some rv =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Function.comp_def, Prod.map_apply, id_eq]
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, pomfritProgHandler, StateT.run, PMF.pure_map,
        Prod.map_apply, id_eq]
    · simp only [ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, pomfritProgHandler, StateT.run, pmf_norm,
        PMF.map, Function.comp_def]
  have hst0 : stMap (⟨[], [], 0⟩, []) = (([], [], 0), []) := rfl
  rw [hL, hR, ← hst0, ← hsim]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨claims, stRO, sl⟩ => congrArg PMF.pure ?_)
  dsimp only [stMap, logMap, Prod.map_apply, id_eq]
  rw [verifyClaimsProgStateWord_toWordProgROState cfg ext n ys pk claims stRO,
    extractPomfritClaimsWord_toWordProgROState,
    wordClaimListDecoder_encWordClaimList_map]
  have hmapId (l : List (Signature.PreimageClaim (qH n + budget n + 1) (List Bool))) :
      l.map (fun x => (⟨x.index, x.preimage⟩ :
        Signature.PreimageClaim (qH n + budget n + 1) (List Bool))) = l := by
    induction l with
    | nil => rfl
    | cons a tl ih => cases a; simpa only [List.map_cons] using congrArg _ ih
  simp only [Option.getD_some, hmapId, Signature.oneMoreAccept, List.length_map,
    WordSignatureScheme.toScheme_verify]

/-- Concrete per-`n` tight `1×` word-level OMUF upper bound for PoMFRIT (with `hRO` scoped to
supported key pairs `(pk, sk) ∈ (cfg.sig.keyGen n).eval.support`). -/
theorem succProbability_pomfritOmufWordGame_le (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (qH budget : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (cfg.sig.keyGen n).eval.support →
      ∀ msg, msg.length = cfg.targetBits n →
      ∀ s ∈ (cfg.sig.sign sk msg).eval.support, s.length ≤ sigBound n (cfg.targetBits n))
    (A : WordPomfritOmufAdversary)
    (hRO : ∀ pk sk, (pk, sk) ∈ (cfg.sig.keyGen n).eval.support → IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery (List Bool) (List Bool) (List Bool)
        (Fin (cfg.targetBits n) → ZMod 2) =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0))
      (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n pk) (qH n)) :
    Experiment.succProbability (pomfritOmufWordGame cfg budget A n) ≤
      Experiment.succProbability
        (oneMoreWordGame cfg.sig (fun m => qH m + budget m + 1)
          (cfg.uniformTargetWords (fun m => qH m + budget m + 1)) budget
          (pomfritToOneMoreWord cfg ext sigBound A) n) +
      Experiment.succProbability (pomfritExtractFailWordGame cfg ext A n) +
      Experiment.succProbability (pomfritPrefixBindFailWordGame cfg ext A n) := by
  have hle := pomfrit_omuf_succProbability_le (cfg.toDelayedCP n) (cfg.toTypedSig n)
    (cfg.hRef n) (ext.toTypedPrefix (cfg.voleOutBits n) (cfg.targetBits n) n)
    (ext.toTypedExtract (cfg.voleOutBits n) (cfg.targetBits n) n) (qH n) (budget n)
    (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n) (by
      intro pk sk hkp
      convert hRO pk sk hkp using 1
      funext x
      cases x with
      | inl _ => rfl
      | inr q => cases q with | inl _ => rfl | inr q' => cases q' <;> rfl)
  have heq := eval_oneMoreWordGame_pomfritToOneMoreWord_eq cfg ext qH budget sigBound n hsigLen A
  simp only [pomfritOmufWordGame, pomfritExtractFailWordGame, pomfritPrefixBindFailWordGame,
    Experiment.succProbability, Game.succProbability] at hle ⊢
  rwa [heq]

/-- **Asymptotic tight `1×` PoMFRIT ROM One-More Unforgeability theorem:**
assuming `WordOneMoreUnforgeable` on `cfg.sig` over `qH n + budget n + 1` uniform
`cfg.targetBits n`-bit targets (polynomially bounded in `n`), together with universally-quantified
online ROM straight-line proof extraction (`hExt`) and online ROM prefix binding (`hBind`) for
`ext : WordPomfritExtractors`, every uniform strict oracle-PPT adversary `A` making at most `qH n`
message-hash `H` queries on supported keys has negligible winning probability in
`pomfritOmufWordGame`. -/
theorem negligible_pomfritOmufWordGame_of_assumptions (cfg : WordPomfritConfig)
    (ext : WordPomfritExtractors) (qH budget : ℕ → ℕ)
    (hOneMore : WordOneMoreUnforgeable cfg.sig (fun n => qH n + budget n + 1)
      (cfg.uniformTargetWords (fun n => qH n + budget n + 1)) budget)
    (hExt : Game.Indistinguishable
      (fun B n => (pomfritExtractFailWordGame cfg ext B n).eval)
      (fun _ _ => PMF.pure false)
      (fun B => IsOraclePPT (encList encWordPomfritClaim) B))
    (hBind : Game.Indistinguishable
      (fun B n => (pomfritPrefixBindFailWordGame cfg ext B n).eval)
      (fun _ _ => PMF.pure false)
      (fun B => IsOraclePPT (encList encWordPomfritClaim) B))
    (A : WordPomfritOmufAdversary) (hA : IsOraclePPT (encList encWordPomfritClaim) A)
    (hRO : ∀ n pk sk, (pk, sk) ∈ (cfg.sig.keyGen n).eval.support → IsCostBounded
      (Sum.elim (fun _ => 0) (fun q : PomfritOmufQuery (List Bool) (List Bool) (List Bool)
        (Fin (cfg.targetBits n) → ZMod 2) =>
        match q with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0))
      (A.toTyped (cfg.voleOutBits n) (cfg.targetBits n) n pk) (qH n)) :
    Negligible fun n => Experiment.succProbability (pomfritOmufWordGame cfg budget A n) := by
  obtain ⟨sigBound, hsigPoly, hsigValid⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hredPPT := isOraclePPT_pomfritToOneMoreWord cfg ext hsigPoly hA
  have hOMNeg : Negligible fun n =>
      Experiment.succProbability
        (oneMoreWordGame cfg.sig (fun m => qH m + budget m + 1)
          (cfg.uniformTargetWords (fun m => qH m + budget m + 1)) budget
          (pomfritToOneMoreWord cfg ext sigBound A) n) :=
    (Game.indistinguishable_pure_false_iff _ _).mp hOneMore
      (pomfritToOneMoreWord cfg ext sigBound A) hredPPT
  have hExtNeg : Negligible fun n =>
      Experiment.succProbability (pomfritExtractFailWordGame cfg ext A n) :=
    (Game.indistinguishable_pure_false_iff _ _).mp hExt A hA
  have hBindNeg : Negligible fun n =>
      Experiment.succProbability (pomfritPrefixBindFailWordGame cfg ext A n) :=
    (Game.indistinguishable_pure_false_iff _ _).mp hBind A hA
  refine negligible_of_le ((hOMNeg.add hExtNeg).add hBindNeg) fun n => ?_
  exact succProbability_pomfritOmufWordGame_le cfg ext qH budget sigBound n
    (fun pk sk hkp msg hmsg s hs => by
      have := hsigValid n (pk, sk) hkp msg s hs
      rwa [hmsg] at this) A (hRO n)

/-! ### Checked non-vacuity and negative witnesses for word-level PoMFRIT games -/

/-- Non-vacuity and negative witnesses instantiating `WordPomfritConfig`, `WordPomfritExtractors`,
`pomfritOmufWordGame` (`0` on trivial adversary, `1` on unbound-`r` forging adversary),
`pomfritExtractFailWordGame` (`1` on failing extractor, `0` on succeeding extractor), and
`pomfritPrefixBindFailWordGame` (`1` when online prefix extractor disagrees with extracted `r`). -/
private example :
    let sig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], [])
        sign := fun _ msg => pure msg
        verify := fun _ msg s => decide (s = msg)
        keyGen_ppt := by realize_ppt
        sign_ppt := by realize_ppt
        verify_polyTime := by realize_ppt
        verify_sign := fun _ _ _ _ _ _ hs => by
          supp_cases hs
          exact decide_eq_true rfl }
    let cfg : WordPomfritConfig :=
      { sig := sig
        voleOutBits := fun _ => 1
        voleOutBits_poly := by realize_ppt
        targetBits := fun _ => 1
        targetBits_poly := by realize_ppt
        proofDigest := fun _ _ _ => some []
        proofDigest_poly := by realize_ppt
        verify := fun _ _ h _ _ pf =>
          let rs := (Decoder.pair Decoder.bits Decoder.bits).decode pf
          decide (rs.2 = xorBitsK 1 h rs.1)
        verify_poly := by
          have _ := computableInPolyTime_xorBitsK
          realize_ppt
        hRef := fun _ _ => []
        hRef_poly := by realize_ppt }
    let goodExt : WordPomfritExtractors :=
      { prefixOfDigest := fun _ voleTbl d => voleTbl.lookup d
        prefixOfDigest_poly := by realize_ppt
        proofExtract := fun _ _ _ _ _ _ pf =>
          some ((Decoder.pair Decoder.bits Decoder.bits).decode pf)
        proofExtract_poly := by realize_ppt }
    let badExt : WordPomfritExtractors :=
      { prefixOfDigest := fun _ _ _ => none
        prefixOfDigest_poly := by realize_ppt
        proofExtract := fun _ _ _ _ _ _ _ => none
        proofExtract_poly := by realize_ppt }
    let trivialAdv : WordPomfritOmufAdversary := fun _ _ => pure []
    let forgeAdv : WordPomfritOmufAdversary := fun _ _ => do
      let s₀ ← ProbOracleComp.query ((true, true), [false])
      let h₀ ← ProbOracleComp.query ((true, false), encProd encBits encBits ([], [false]))
      let h₁ ← ProbOracleComp.query ((true, false), encProd encBits encBits ([], [true]))
      return [⟨[false], encProd encBits encBits (h₀, s₀), []⟩,
              ⟨[true], encProd encBits encBits (h₁, s₀), []⟩]
    Experiment.succProbability (pomfritOmufWordGame cfg (fun _ => 1) trivialAdv 0) = 0 ∧
    Experiment.succProbability (pomfritOmufWordGame cfg (fun _ => 1) forgeAdv 0) = 1 ∧
    Experiment.succProbability (pomfritExtractFailWordGame cfg badExt forgeAdv 0) = 1 ∧
    Experiment.succProbability (pomfritExtractFailWordGame cfg goodExt forgeAdv 0) = 0 ∧
    Experiment.succProbability (pomfritPrefixBindFailWordGame cfg goodExt forgeAdv 0) = 1 := by
  intro sig cfg goodExt badExt trivialAdv forgeAdv
  have hxorSelf (v : Fin 1 → ZMod 2) :
      xorBitsK 1 (targetVecToBits v) (targetVecToBits v) = [false] := by
    rw [xorBitsK_eq_targetVecToBits_sub, bitsToTargetVec_targetVecToBits, sub_self,
      targetVecToBits_zero]
    rfl
  have htriv : Experiment.succProbability (pomfritOmufWordGame cfg (fun _ => 1) trivialAdv 0) =
      0 := by
    simp only [pomfritOmufWordGame, pomfritOmufExperiment, cfg, sig, trivialAdv,
      WordPomfritConfig.toTypedSig, WordPomfritConfig.toDelayedCP,
      WordPomfritOmufAdversary.toTyped, ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
      verifyClaimsWithRO, List.map_nil, List.length_nil, Experiment.succProbability,
      Game.succProbability, pmf_norm, Nat.zero_ne_add_one, false_and, and_false, decide_false,
      Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  have hne1 : @BEq.beq _ instBEqOfDecidableEq
      (([], [true]) : List Bool × List Bool) ([], [false]) = false := by decide
  have hne2 : @BEq.beq _ instBEqOfDecidableEq
      (([], [false]) : List Bool × List Bool) ([], [true]) = false := by decide
  have heq1 : @BEq.beq _ instBEqOfDecidableEq
      (([], [false]) : List Bool × List Bool) ([], [false]) = true := by decide
  have heq2 : @BEq.beq _ instBEqOfDecidableEq
      (([], [true]) : List Bool × List Bool) ([], [true]) = true := by decide
  have hForge1 : Experiment.succProbability (pomfritOmufWordGame cfg (fun _ => 1) forgeAdv 0) =
      1 := by
    have hev : (pomfritOmufWordGame cfg (fun _ => 1) forgeAdv 0).eval = PMF.pure true := by
      simp only [pomfritOmufWordGame, pomfritOmufExperiment, cfg, sig, forgeAdv,
        WordPomfritConfig.toTypedSig, WordPomfritConfig.toDelayedCP,
        WordPomfritOmufAdversary.toTyped, ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pomfritOmufOracle,
        roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, PMF.map, Function.comp_def,
        Prod.map_apply, id_eq, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.lookup_cons, hne2, heq1, heq2,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hxorSelf, decide_true,
        List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_singleton, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, le_refl, true_and, Bool.and_self, pmf_norm,
        targetVecToBits_bitsToTargetVec,
        padTruncBits_of_length_eq (show ([false] : List Bool).length = 1 from rfl)]
      rfl
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  have hBadExt1 : Experiment.succProbability
      (pomfritExtractFailWordGame cfg badExt forgeAdv 0) = 1 := by
    have hev : (pomfritExtractFailWordGame cfg badExt forgeAdv 0).eval = PMF.pure true := by
      simp only [pomfritExtractFailWordGame, pomfritExtractFailExperiment, cfg, sig, badExt,
        forgeAdv, WordPomfritConfig.toTypedSig, WordPomfritConfig.toDelayedCP,
        WordPomfritExtractors.toTypedExtract, WordPomfritOmufAdversary.toTyped,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pomfritOmufOracle,
        roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, PMF.map, Function.comp_def,
        Prod.map_apply, id_eq, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.map_cons, List.map_nil,
        List.lookup_cons, hne2, heq1, heq2, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
        hxorSelf, decide_true, targetVecToBits_bitsToTargetVec,
        padTruncBits_of_length_eq (show ([false] : List Bool).length = 1 from rfl),
        Option.map_none, List.any_cons, Bool.true_and, Bool.true_or, pmf_norm]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  have hGoodExt0 : Experiment.succProbability
      (pomfritExtractFailWordGame cfg goodExt forgeAdv 0) = 0 := by
    have hev : (pomfritExtractFailWordGame cfg goodExt forgeAdv 0).eval = PMF.pure false := by
      simp only [pomfritExtractFailWordGame, pomfritExtractFailExperiment, cfg, sig, goodExt,
        forgeAdv, WordPomfritConfig.toTypedSig, WordPomfritConfig.toDelayedCP,
        WordPomfritExtractors.toTypedExtract, WordPomfritOmufAdversary.toTyped,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pomfritOmufOracle,
        roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, PMF.map, Function.comp_def,
        Prod.map_apply, id_eq, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      have hadd0 (v : Fin 1 → ZMod 2) : targetVecToBits (v + v) = [false] := by
        have hvv : v + v = 0 := by funext i; exact CharTwo.add_self_eq_zero (v i)
        rw [hvv, targetVecToBits_zero]; rfl
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.map_cons, List.map_nil,
        List.lookup_cons, hne2, heq1, heq2, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
        hxorSelf, decide_true, targetVecToBits_bitsToTargetVec, bitsToTargetVec_targetVecToBits,
        hadd0, padTruncBits_of_length_eq (show ([false] : List Bool).length = 1 from rfl),
        Option.map_some, Bool.not_true, List.any_cons, List.any_nil, Bool.and_false, Bool.or_self,
        pmf_norm]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  have hBind1 : Experiment.succProbability
      (pomfritPrefixBindFailWordGame cfg goodExt forgeAdv 0) = 1 := by
    have hgoodPF : ∀ n vt pk h b r pf, goodExt.proofExtract n vt pk h b r pf =
        some ((Decoder.pair Decoder.bits Decoder.bits).decode pf) := fun _ _ _ _ _ _ _ => rfl
    have hneqNone (r : Fin 1 → ZMod 2) :
        decide (goodExt.toTypedPrefix 1 1 0 [] [] ≠ some r) = true := by
      simp only [goodExt, WordPomfritExtractors.toTypedPrefix, voleTblToWords, List.map_nil,
        List.lookup_nil, Option.map_none, ne_eq, reduceCtorEq, not_false_eq_true, decide_true]
    have hev : (pomfritPrefixBindFailWordGame cfg goodExt forgeAdv 0).eval = PMF.pure true := by
      simp only [pomfritPrefixBindFailWordGame, pomfritPrefixBindFailExperiment, cfg, sig,
        forgeAdv, WordPomfritConfig.toTypedSig, WordPomfritConfig.toDelayedCP,
        WordPomfritExtractors.toTypedExtract, hgoodPF,
        WordPomfritOmufAdversary.toTyped, ProbOracleComp.eval_runState, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pomfritOmufOracle,
        roLookupInsertSnap, List.lookup_nil, ProbComp.eval_uniform, PMF.map, Function.comp_def,
        Prod.map_apply, id_eq, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₀ _ => ?_
      simp only [List.lookup_cons, hne1, List.lookup_nil, ProbComp.eval_uniform, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h₁ _ => ?_
      simp only [verifyClaimsWithRO, roLookupInsertSnap, List.map_cons, List.map_nil,
        List.lookup_cons, hne2, heq1, heq2, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
        hxorSelf, decide_true, targetVecToBits_bitsToTargetVec, hneqNone,
        padTruncBits_of_length_eq (show ([false] : List Bool).length = 1 from rfl),
        Option.map_some, List.any_cons, Bool.true_and, Bool.true_or, pmf_norm]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  exact ⟨htriv, hForge1, hBadExt1, hGoodExt0, hBind1⟩

end Cslib.Crypto.AnonymousToken.PoMFRIT
