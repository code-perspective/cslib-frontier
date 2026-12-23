/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.PolyTime
public import CslibFrontier.Crypto.Computational.MLDSA.SignedExtraction
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.IID.FirstSome
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level quantum controllers for ML-DSA public-pair signing and extraction

Constructs explicit word-level classical controllers (`FunctionOracleComp PublicPairOp`) for the
fixed-level FIPS 204 ML-DSA public-pair signing simulator (`publicPairSigning`) and self-target
witness extractor (`publicPairWitness`), proves fixed-level finite-clock halting fair-coin
oracle-PTM realizability (`ComputesOracleInTimeOn`), establishes exact joint `PMF` equalities to
the semantic `QuantumSigningForger` experiments, and transfers the concrete fresh-mask/fresh-digest
extraction bound (`freshMask_freshDigest_le_openFullWitness`) directly to the controllers.

All private randomness uses exact fair-coin sampling (`BitString.sampleList`) with zero
distributional approximation error: drawing a uniform signing mask in `(-γ₁, γ₁]^(ℓ×256)` and
checking `ResponseShort` reproduces `simulateFreshSigningAttempt` exactly via
`PMF.shiftReject_eq_sampleWithRatio`. The persistent quantum register and raw SHAKE256 prefix
updates live on the external `PublicPairOp` oracle interface (`publicPairHandler`), while all
classical preprocessing, Algorithm 29 Fisher-Yates expansion, hint generation, signature packing,
prefix-override tracking, and witness extraction run on multitape probabilistic Turing machines.

Scope and limitations: `s : Level` ranges over the three fixed NIST parameter sets (`mlDSA44`,
`mlDSA65`, `mlDSA87`), so `PublicPairInput s` is a finite domain with bounded encoded length. On a
finite domain, `IsOraclePPTOn` collapses to arbitrary constant-clock (`d = 0`) realizability
without certifying any asymptotic polynomial-time bound or quantitative runtime-overhead relation
to the forger `A`. Accordingly, `exists_computesOracleInTimeOn_publicPairSigningController` and
`exists_computesOracleInTimeOn_publicPairWitnessController` state only fixed-level finite-clock
halting fair-coin oracle-PTM realizability (`∃ C : ℕ, ComputesOracleInTimeOn ... (fun _ => C) ...`),
and every consumer of `publicPairSigning`, `publicPairWitness`, and the two controllers is an
unconditional fixed-level concrete bound applying no computational hardness assumption. Coherent
quantum gate/query-cost accounting, quantitative step/query overhead in terms of `A`, and
asymptotic hardness reductions identifying the joint FIPS key-generation and raw-XOF law with
independent SelfTargetMSIS / Module-LWE assumptions remain separate steps.

## Main definitions

* `Cslib.Crypto.MLDSA.FIPS204.PublicPairOp`: external quantum-device and SHAKE256 channels.
* `Cslib.Crypto.MLDSA.FIPS204.WordQuantumForger`, `WordQuantumForger.toQuantumSigningForger`,
  `initialQuantumDevice`: word-level adaptive quantum signing forger and its typed interpretation.
* `Cslib.Crypto.MLDSA.FIPS204.encPublicPairSigningOutput`: canonical output encoding of
  `publicPairSigningController`.
* `Cslib.Crypto.MLDSA.FIPS204.publicPairSigningController`,
  `Cslib.Crypto.MLDSA.FIPS204.publicPairWitnessController`: word-level classical controllers.
* `Cslib.Crypto.MLDSA.FIPS204.publicPairHandler`: stateful quantum-device and SHAKE256 handler.

## Main results

* `Cslib.Crypto.MLDSA.FIPS204.exists_computesOracleInTimeOn_publicPairSigningController`,
  `Cslib.Crypto.MLDSA.FIPS204.exists_computesOracleInTimeOn_publicPairWitnessController`:
  fixed-level finite-clock halting fair-coin oracle-PTM realizability for both public-pair
  controllers from `IsOraclePPTOn` on the word quantum forger `A`.
* `Cslib.Crypto.MLDSA.FIPS204.runWith_publicPairSigningController_eq`,
  `Cslib.Crypto.MLDSA.FIPS204.runWith_publicPairWitnessController_eq`: exact `PMF` equalities to
  `QuantumSigningForger.publicPairSigning` and `QuantumSigningForger.publicPairWitness`.
* `Cslib.Crypto.MLDSA.FIPS204.freshMask_freshDigest_le_publicPairWitnessController`: concrete
  fixed-level QROM fresh-digest bound stated directly on the two word-level controllers.

## References

* [M. Barbosa et al., *On the (In)security of Signatures from Module Lattices*][BarbosaEtAl2023],
  Figure 7.
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium], §6.2.1, Appendix B.
* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204], Algorithms 3, 6–8, 17, 19–22, 26–27, 29, 39–40.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib Cslib.Probability Cslib.Quantum Turing.MultiTapeTM
open scoped ENNReal

/-! ### Exact fair-coin samplers for commitment digests and signing masks -/

/-- Sample a uniform FIPS 204 commitment digest from `8 * digestBytes s` independent fair bits. -/
private noncomputable def sampleDigest (s : Level) : ProbComp (FixedBytes (digestBytes s)) :=
  (fun bits => fun i => (Keccak.bitsToBytesLE (digestBytes s) bits).getD i.val 0) <$>
    BitString.sampleList (8 * digestBytes s)

/-- `sampleDigest s` evaluates to the exact uniform distribution on `FixedBytes (digestBytes s)`. -/
private theorem eval_sampleDigest (s : Level) :
    ProbComp.eval (sampleDigest s) = PMF.uniformOfFintype (FixedBytes (digestBytes s)) := by
  rw [sampleDigest, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList]
  relabel_uniform (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm with bits
  set d := (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm bits
  have hbits : List.ofFn bits = Keccak.bytesToBitsLE d.toList := by
    rw [← Keccak.ofFn_fixedBytesEquivBitsLE]
    simp only [d, Equiv.apply_symm_apply]
  rw [hbits, Keccak.bitsToBytesLE_bytesToBitsLE (FixedBytes.length_toList d)]
  funext i
  exact List.getD_ofFn d i 0

/-- `sampleDigest s` is strict fair-coin PPT for every input encoding. -/
@[local fun_prop]
private theorem isPPTOn_sampleDigest (s : Level) {α : Type} (input : α ↪ List Bool) :
    IsPPTOn input (encFixedBytes (digestBytes s)) (fun _ => sampleDigest s) := by
  have hraw : IsPPTOn input Keccak.encByteStringLE
      (fun _ => Keccak.bitsToBytesLE (digestBytes s) <$>
        BitString.sampleList (8 * digestBytes s)) := by
    realize_ppt
  refine hraw.congr_enc id (fun _ => rfl) fun _ => ?_
  simp only [sampleDigest, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun bits => ?_)
  exact congrArg Keccak.encByteStringLE
    (List.ofFn_getD_eq_of_length 0 (Keccak.length_bitsToBytesLE (digestBytes s) bits))

/-- Sample an ideal Algorithm 7 signing mask uniformly over `(-γ₁, γ₁]^(ℓ × 256)` using
`ℓ * 256 * (γ₁.log2 + 1)` independent fair bits. -/
private noncomputable def sampleSigningMask (s : Level) : ProbComp (Fin s.params.ℓ → Poly) :=
  let width := s.params.γ₁.log2 + 1
  (fun bits => fun i j =>
    let u := BitString.lsbValue ((bits.drop (width * (256 * i.val + j.val))).take width)
    ((s.params.γ₁ : ℤ) - (u : ℤ) : ZMod 8380417)) <$>
    BitString.sampleList (s.params.ℓ * 256 * width)

private def maskChunkEquiv (ℓ w : ℕ) :
    BitString (ℓ * 256 * (w + 1)) ≃ (Fin ℓ → Fin 256 → BitString (w + 1)) :=
  let idx := (Equiv.prodCongrLeft fun _ => finProdFinEquiv (m := ℓ) (n := 256)).trans
    (finProdFinEquiv (m := ℓ * 256) (n := w + 1))
  ((Equiv.arrowCongr idx.symm (.refl Bool)).trans
    (Equiv.curry (Fin ℓ × Fin 256) (Fin (w + 1)) Bool)).trans
    (Equiv.curry (Fin ℓ) (Fin 256) (BitString (w + 1)))

private def maskCoeffEquiv (γ₁ w : ℕ) (hpow : 2 ^ w = 2 * γ₁) :
    Fin (2 ^ w) ≃ Finset.Ioc (-(γ₁ : ℤ)) γ₁ where
  toFun u := ⟨(γ₁ : ℤ) - (u.val : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨((γ₁ : ℤ) - x.val).toNat, by
    have hx := Finset.mem_Ioc.mp x.property; omega⟩
  left_inv u := Fin.ext (by dsimp only; omega)
  right_inv x := Subtype.ext (by
    have hx := Finset.mem_Ioc.mp x.property; dsimp only; omega)

/-- `sampleSigningMask s` evaluates to the exact ideal Algorithm 7 mask law `signingMaskLaw`. -/
private theorem eval_sampleSigningMask (s : Level) :
    ProbComp.eval (sampleSigningMask s) = signingMaskLaw s.params (by cases s <;> decide) := by
  have hγ : 0 < s.params.γ₁ := by cases s <;> decide
  have hq : 2 * s.params.γ₁ < s.params.q := by cases s <;> decide
  have hpow : 2 ^ (s.params.γ₁.log2 + 1) = 2 * s.params.γ₁ := by cases s <;> decide
  set w := s.params.γ₁.log2 + 1
  have hne : Nonempty ↥(Finset.Ioc (-(s.params.γ₁ : ℤ)) s.params.γ₁) :=
    ⟨⟨0, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩⟩
  let e : BitString (s.params.ℓ * 256 * w) ≃
      (Fin s.params.ℓ → Fin s.params.n → Finset.Ioc (-(s.params.γ₁ : ℤ)) s.params.γ₁) :=
    (maskChunkEquiv s.params.ℓ s.params.γ₁.log2).trans <|
      Equiv.piCongrRight fun _ =>
        Equiv.piCongrRight fun _ =>
          (BitString.equivFin w).trans (maskCoeffEquiv s.params.γ₁ w hpow)
  rw [signingMaskLaw_eq_map_Ioc s.params hγ hq, sampleSigningMask, ProbComp.eval_map,
    BitString.eval_sampleList, BitString.uniformList]
  relabel_uniform e with bits
  funext i j
  have hslice : ((List.ofFn bits).drop (w * (256 * i.val + j.val))).take w =
      List.ofFn (maskChunkEquiv s.params.ℓ s.params.γ₁.log2 bits i j) := by
    have hi := i.isLt
    have hj := j.isLt
    have hlen : (((List.ofFn bits).drop (w * (256 * i.val + j.val))).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : w * (256 * i.val + j.val) + w ≤ s.params.ℓ * 256 * w := by nlinarith
      exact Nat.min_eq_left (by omega)
    refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k hk _ => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact congrArg bits (Fin.ext (by simp [finProdFinEquiv]; ring))
  rw [hslice, BitString.lsbValue_ofFn]
  dsimp only [e]
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply]
  simp only [maskCoeffEquiv, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_natCast]
  rfl

private theorem sampleWithRatio_congr {β : Type*} (p : PMF β) {k₁ k₂ s₁ s₂ : ℕ}
    {h₁ : 0 < s₁} {h₂ : 0 < s₂} (hk : k₁ = k₂) (hs : s₁ = s₂) :
    PMF.sampleWithRatio p k₁ s₁ h₁ = PMF.sampleWithRatio p k₂ s₂ h₂ := by
  subst hk; subst hs; rfl

/-- Filtering `sampleSigningMask s` by `ResponseShort` and running `finishSimulatedAttempt`
reproduces `simulateFreshSigningAttempt` with exact distributional equality. -/
private theorem eval_sampleSigningMask_simulatedAttempt (s : Level) (pk : MLDSA.PublicKey s.params)
    (c : Poly) :
    (ProbComp.eval (sampleSigningMask s)).map (fun z =>
      if ResponseShort s.params z then
        finishSimulatedAttempt s.params 13 (hintLimit s) pk c z
      else none) =
      simulateFreshSigningAttempt s.params 13 (hintLimit s) (by cases s <;> decide) pk c := by
  classical
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  have hγ : 0 < s.params.γ₁ := by cases s <;> decide
  have hβ : s.params.β < s.params.γ₁ := by cases s <;> decide
  have hq : 2 * s.params.γ₁ < s.params.q := by cases s <;> decide
  have hsub : ∀ z ∈ simulatedResponseSet s.params, z - 0 ∈ signingMaskSet s.params := by
    intro z hz
    rw [sub_zero]
    simp only [signingMaskSet, simulatedResponseSet, intervalVectors, Fintype.mem_piFinset,
      Finset.mem_image, Finset.mem_Icc] at hz ⊢
    exact fun i j => let ⟨x, _, hx⟩ := hz i j; ⟨x, ⟨by omega, by omega⟩, hx⟩
  have hmaskCard :
      (signingMaskSet s.params).card = (2 * s.params.γ₁) ^ (s.params.ℓ * s.params.n) := by
    rw [signingMaskSet, intervalVectors_card s.params (by omega) (by omega)]
    exact congrArg (· ^ (s.params.ℓ * s.params.n)) (by omega)
  have hrespCard : (simulatedResponseSet s.params).card =
      (2 * (s.params.γ₁ - s.params.β) - 1) ^ (s.params.ℓ * s.params.n) := by
    rw [simulatedResponseSet, intervalVectors_card s.params (by omega) (by omega)]
    exact congrArg (· ^ (s.params.ℓ * s.params.n)) (by omega)
  have hgate := PMF.shiftReject_eq_sampleWithRatio (hB := signingMaskSet_nonempty s.params hγ)
    hsub (simulatedResponseSet_nonempty s.params hβ)
  have hratio :
      PMF.sampleWithRatio
        (PMF.uniformOfFinset (simulatedResponseSet s.params)
          (simulatedResponseSet_nonempty s.params hβ))
        ((2 * (s.params.γ₁ - s.params.β) - 1) ^ (s.params.ℓ * s.params.n))
        ((2 * s.params.γ₁) ^ (s.params.ℓ * s.params.n))
        (pow_pos (by omega) _) =
      PMF.shiftReject (signingMaskSet s.params) (simulatedResponseSet s.params)
        (signingMaskSet_nonempty s.params hγ) 0 :=
    hgate ▸ sampleWithRatio_congr _ hrespCard.symm hmaskCard.symm
  unfold simulateFreshSigningAttempt
  dsimp only
  rw [hratio, PMF.shiftReject, eval_sampleSigningMask, signingMaskLaw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun z => ?_)
  simp only [Function.comp_apply, add_zero, mem_response_iff s.params hq z]
  split_ifs <;> rfl

/-- `sampleSigningMask s` is strict fair-coin PPT for every input encoding. -/
@[local fun_prop]
private theorem isPPTOn_sampleSigningMask (s : Level) {α : Type} (input : α ↪ List Bool) :
    IsPPTOn input (encPolyVec s.params.ℓ) (fun _ => sampleSigningMask s) := by
  let width := s.params.γ₁.log2 + 1
  let f (bits : List Bool) : List (List ℕ) :=
    (List.range s.params.ℓ).map fun i =>
      (List.range s.params.n).map fun j =>
        let u := BitString.lsbValue ((bits.drop (width * (256 * i + j))).take width)
        (((s.params.γ₁ : ℤ) - (u : ℤ)) % (8380417 : ℤ)).toNat
  have hcalc : ComputableInPolyTime f encBits encPolyVecResidues := by
    dsimp only [f]
    polytime
  have hraw : IsPPTOn input encPolyVecResidues
      (fun _ => f <$> BitString.sampleList (s.params.ℓ * 256 * width)) :=
    (ComputableInPolyTime.sampleList
      (ComputableInPolyTime.const (s.params.ℓ * 256 * width))).map hcalc
  refine hraw.congr_enc id (fun _ => rfl) fun _ => ?_
  simp only [sampleSigningMask, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun bits => ?_)
  rw [encPolyVec_eq_polyVecResidues]
  congr 1
  simp only [f, polyVecResidues, polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat] using
    (ZMod.toNat_emod_eq_val (m := 8380417) ((s.params.γ₁ : ℤ) -
      (BitString.lsbValue ((bits.drop (width * (256 * i.val + j.val))).take width) : ℤ))).symm

/-! ### External channel interface, word quantum forger, and internal attempt record -/

/-- External oracle channels of the word-level ML-DSA public-pair controllers: the three quantum
device channels (`gate`, `query`, `measure`), commitment-digest installation into the shared
SHAKE256 table (`writeCommitment`), and 64-byte / 221-byte reads from the initial SHAKE256
stream (`read256_64`, `read256_221`). -/
inductive PublicPairOp where
  /-- Apply one elementary quantum gate to the retained device. -/
  | gate
  /-- Apply one coherent XOR query to the current shared XOFs. -/
  | query
  /-- Measure one wire of the retained quantum device. -/
  | measure
  /-- Install a terminal commitment digest into the shared SHAKE256 table. -/
  | writeCommitment
  /-- Read 64 bytes from the initial (base) SHAKE256 stream at a bit address. -/
  | read256_64
  /-- Read 221 bytes from the initial (base) SHAKE256 stream at a bit address. -/
  | read256_221
  deriving DecidableEq

instance : Fintype PublicPairOp where
  elems := {.gate, .query, .measure, .writeCommitment, .read256_64, .read256_221}
  complete op := by cases op <;> simp

/-- A word-level adaptive quantum signing forger: receives the rounded FIPS 204 public-key bytes
and calls the persistent quantum device (`DeviceOperation`) and classical signing channel (`Unit`)
as a `FunctionOracleComp`. -/
abbrev WordQuantumForger := List Byte → FunctionOracleComp (DeviceOperation ⊕ Unit) Forgery

/-- Output encoding of `publicPairSigningController`: framed `encForgery` followed by the
chronological list of `TerminalSigningWrite s`. -/
abbrev encPublicPairSigningOutput (s : Level) :
    (Forgery × List (TerminalSigningWrite s)) ↪ List Bool :=
  encProd encForgery (encList (encTerminalSigningWrite s))

/-- All-zero initial quantum device state of width `width` with trivial reference and service
state, matching `QuantumSigningForger.initialDevice`. -/
@[expose] noncomputable def initialQuantumDevice (width : ℕ) : DeviceState width Unit Unit :=
  ⟨pureState (ket ((fun _ => false), ())), isDensityMatrix_pureState (norm_ket _), ()⟩

/-- Interpret a word-level quantum signing forger as a typed `QuantumSigningForger` at register
widths `(addressBits, responseBytes, workQubits)`. Canonical device words invoke the typed device
channels, canonical `encSigningQuery` words invoke classical signing and return `encSigningReply`,
and malformed words receive `[]` without invoking either oracle. -/
@[expose] noncomputable def WordQuantumForger.toQuantumSigningForger
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) : QuantumSigningForger where
  addressBits := addressBits
  responseBytes := responseBytes
  workQubits := workQubits
  program pk :=
    let width := addressBits + 2 + 8 * responseBytes + workQubits
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (fun req : (DeviceOperation ⊕ Unit) × List Bool =>
          match req.1 with
          | .inl op =>
            match (DeviceRequest.codec width Empty).decodeQuery (.inl op, req.2) with
            | some cmd => ProbOracleComp.query (Sum.inl cmd)
            | none => pure []
          | .inr () =>
            match decSigningQuery.decode req.2 with
            | some q => encSigningReply <$> ProbOracleComp.query (Sum.inr q)
            | none => pure []))
      (A pk)

/-- Plain terminating outcome of one simulated signing attempt: commitment high-order point,
fresh digest, and optional encoded signature. -/
private structure TerminalData (s : Level) where
  point : Fin s.params.k → Fin 256 → ℤ
  digest : FixedBytes (digestBytes s)
  reply : Option (List Byte)

private enc_structure encTerminalData (s : Level) : TerminalData s where
  point : (encIntVec s.params.k), digest : (encFixedBytes (digestBytes s)),
  reply : encSigningReply

private def defaultTerminalData (s : Level) : TerminalData s :=
  ⟨fun _ _ => 0, fun _ => 0, none⟩

private def TerminalData.Bounded (s : Level) (td : TerminalData s) : Prop :=
  (∀ i j, 0 ≤ td.point i j ∧ td.point i j < ((s.params.q - 1) / (2 * s.params.γ₂) : ℕ)) ∧
    ∀ sig, td.reply = some sig → sig.length = signatureBytes s

private theorem length_encIntVec_bounded (s : Level) (w : Fin s.params.k → Fin 256 → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j < ((s.params.q - 1) / (2 * s.params.γ₂) : ℕ)) :
    (encIntVec s.params.k w).length ≤ s.params.k * (2 * (256 * (2 * 8 + 1)) + 1) := by
  have hmax : (s.params.q - 1) / (2 * s.params.γ₂) ≤ 64 := by cases s <;> decide
  refine length_encFinFn_le _ _ _ fun i => length_encFinFn_le _ _ _ fun j => ?_
  have ⟨h0, hlt⟩ := hw i j
  rw [length_encIntBin]
  have hsize : (w i j).natAbs.size ≤ 7 := Nat.size_le.mpr (by omega)
  omega

private theorem length_encByteStringLE_le (bs : List Byte) :
    (Keccak.encByteStringLE bs).length ≤ bs.length * (2 * 8 + 1) :=
  length_encList_le Keccak.encByteLE bs fun _ _ => by
    simp only [Keccak.encByteLE, Function.Embedding.coeFn_mk, Keccak.byteBitsLE,
      BitString.length_lowBits, le_refl]

private theorem length_encFixedBytes_le (n : ℕ) (v : FixedBytes n) :
    (encFixedBytes n v).length ≤ n * (2 * 8 + 1) := by
  have h := length_encByteStringLE_le v.toList
  rwa [FixedBytes.length_toList] at h

private theorem length_encSigningReply_le (s : Level) (reply : Option (List Byte))
    (hreply : ∀ sig, reply = some sig → sig.length = signatureBytes s) :
    (encSigningReply reply).length ≤ 1 + signatureBytes s * (2 * 8 + 1) := by
  cases hr : reply with
  | none => simp [encSigningReply]
  | some sig =>
    have hbs := length_encByteStringLE_le sig
    rw [hreply sig hr] at hbs
    simp only [encSigningReply, encSilentOption_some, List.length_cons]
    omega

private def terminalDataBound (s : Level) : ℕ :=
  2 * (s.params.k * (2 * (256 * (2 * 8 + 1)) + 1)) +
    2 * (digestBytes s * (2 * 8 + 1)) +
    (1 + signatureBytes s * (2 * 8 + 1)) + 8

private theorem length_encTerminalData_le {s : Level} {td : TerminalData s}
    (h : td.Bounded) : (encTerminalData s td).length ≤ terminalDataBound s := by
  have hpt := length_encIntVec_bounded s td.point h.1
  have hdig := length_encFixedBytes_le (digestBytes s) td.digest
  have hrep := length_encSigningReply_le s td.reply h.2
  rw [encTerminalData_apply]
  unfold terminalDataBound
  dsimp only [Level.params] at hpt ⊢
  enc_len [hpt, hdig, hrep]

/-! ### Word-level controllers (`publicPairSigningController` and `publicPairWitnessController`) -/

@[local fun_prop]
private theorem cpt_fixedBytes_toList {n : ℕ} {α : Type} {input : α ↪ List Bool}
    {f : α → FixedBytes n} (hf : ComputableInPolyTime f input (encFixedBytes n)) :
    ComputableInPolyTime (fun x => (f x).toList) input Keccak.encByteStringLE :=
  hf.of_enc_eq fun _ => rfl

private def read256_64_prog (addr : List Bool) : FunctionOracleComp PublicPairOp (List Byte) :=
  Keccak.bitsToBytesLE 64 <$> (List.take 512 <$> ProbOracleComp.query (.read256_64, addr))

@[local fun_prop]
private theorem isOraclePPTOn_read256_64_prog :
    IsOraclePPTOn encBits Keccak.encByteStringLE read256_64_prog := by
  unfold read256_64_prog; realize_ppt

private def read256_221_prog (addr : List Bool) : FunctionOracleComp PublicPairOp (List Byte) :=
  Keccak.bitsToBytesLE 221 <$> (List.take 1768 <$> ProbOracleComp.query (.read256_221, addr))

@[local fun_prop]
private theorem isOraclePPTOn_read256_221_prog :
    IsOraclePPTOn encBits Keccak.encByteStringLE read256_221_prog := by
  unfold read256_221_prog; realize_ppt

private def writeCommitment_prog (s : Level) (addr : List Bool) (d : FixedBytes (digestBytes s)) :
    FunctionOracleComp PublicPairOp (List Bool) :=
  List.take 0 <$> ProbOracleComp.query
    (.writeCommitment, encProd encBits (encFixedBytes (digestBytes s)) (addr, d))

@[local fun_prop]
private theorem isOraclePPTOn_writeCommitment_prog (s : Level) :
    IsOraclePPTOn (encProd encBits (encFixedBytes (digestBytes s))) encBits
      (fun p => writeCommitment_prog s p.1 p.2) := by
  unfold writeCommitment_prog; realize_ppt

private noncomputable def finishPublicDraw (s : Level) (inp : PublicPairInput s)
    (d : FixedBytes (digestBytes s)) (ballBytes : List Byte) (y : Fin s.params.ℓ → Poly) :
    Option (TerminalData s) :=
  match sampleInBallBytes s ballBytes with
  | none => some ⟨highBitsVec s.params (moduleSISMap inp.pair.A y), d, none⟩
  | some c =>
    (if ResponseShort s.params y then
      (finishSimulatedAttempt s.params 13 (hintLimit s) inp.pair c y).map fun tr =>
        (tr.commitment, encodeSignature s ⟨d.toList, tr.signature.z, tr.signature.h⟩)
    else none).map fun p => ⟨p.1, d, some p.2⟩

private theorem finishPublicDraw_bounded (s : Level) (inp : PublicPairInput s)
    (d : FixedBytes (digestBytes s)) (ballBytes : List Byte) (y : Fin s.params.ℓ → Poly)
    {td : TerminalData s} (htd : finishPublicDraw s inp d ballBytes y = some td) :
    td.Bounded := by
  have hγ : 0 < s.params.γ₂ := s.valid.γ₂_pos
  have hdvd : 2 * s.params.γ₂ ∣ s.params.q - 1 := s.valid.two_mul_γ₂_dvd
  have hq : 1 < s.params.q := s.valid.one_lt_q
  unfold finishPublicDraw at htd
  cases hball : sampleInBallBytes s ballBytes with
  | none =>
    simp only [hball, Option.some.injEq] at htd
    subst htd
    exact ⟨fun i j => ⟨highBits_nonneg hγ _, highBits_lt hγ hdvd hq _⟩, by simp⟩
  | some c =>
    simp only [hball] at htd
    split_ifs at htd with hshort
    · simp only [Option.map_eq_some_iff] at htd
      obtain ⟨⟨w, sig⟩, ⟨tr, hfin, hpair⟩, rfl⟩ := htd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hfail : (failure : Option Unit) = none := rfl
      simp only [finishSimulatedAttempt, guard, Option.bind_eq_bind, Option.pure_def, hfail] at hfin
      split_ifs at hfin with h1 h2
      · obtain rfl := Option.some.inj (by simpa only [Option.bind_some] using hfin)
        refine ⟨fun i j => ⟨highBits_nonneg hγ _, highBits_lt hγ hdvd hq _⟩, fun sig' hsig => ?_⟩
        obtain rfl := Option.some.inj hsig
        exact length_encodeSignature s _ (FixedBytes.length_toList d) h2.2
      all_goals
        change none = some tr at hfin
        cases hfin
    · simp at htd

private theorem computableInPolyTime_finishPublicDraw (s : Level) :
    ComputableInPolyTime
      (fun x : ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) ×
          (Fin s.params.ℓ → Poly) =>
        finishPublicDraw s x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
          Keccak.encByteStringLE)
        (encPolyVec s.params.ℓ))
      (encSilentOption (encTerminalData s)) := by
  let X := ((PublicPairInput s × FixedBytes (digestBytes s)) × List Byte) × (Fin s.params.ℓ → Poly)
  let encX := encProd (encProd (encProd (encPublicPairInput s) (encFixedBytes (digestBytes s)))
      Keccak.encByteStringLE) (encPolyVec s.params.ℓ)
  let someBody (x : X) (c : Poly) : Option (TerminalData s) :=
    (if ResponseShort s.params x.2 then
      (finishSimulatedAttempt s.params 13 (hintLimit s) x.1.1.1.pair c x.2).map fun tr =>
        (tr.commitment, encodeSignature s ⟨x.1.1.2.toList, tr.signature.z, tr.signature.h⟩)
    else none).elim none fun q => some (TerminalData.mk q.1 x.1.1.2 (some q.2))
  have hball : ComputableInPolyTime (fun x : X => sampleInBallBytes s x.1.2)
      encX (encSilentOption encPoly) := by realize_ppt
  have hnone : ComputableInPolyTime
      (fun x : X => (some ⟨highBitsVec s.params (moduleSISMap x.1.1.1.pair.A x.2),
        x.1.1.2, none⟩ : Option (TerminalData s)))
      encX (encSilentOption (encTerminalData s)) := by realize_ppt
  have hsome : ComputableInPolyTime (fun p : X × Poly => someBody p.1 p.2)
      (encProd encX encPoly) (encSilentOption (encTerminalData s)) := by
    have hsim := computableInPolyTime_simulateAttempt s (input := encProd encX encPoly)
      (inp := fun p : X × Poly => p.1.1.1.1) (d := fun p : X × Poly => p.1.1.1.2)
      (c := fun p : X × Poly => p.2) (z := fun p : X × Poly => p.1.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    exact hsim.optionElimWithInput (ComputableInPolyTime.const none) (by realize_ppt)
  refine (hball.optionElimWithInput hnone hsome).of_enc_eq fun x => ?_
  unfold finishPublicDraw
  cases sampleInBallBytes s x.1.2 with
  | none => rfl
  | some c =>
    dsimp only [Option.elim_some, someBody]
    cases (if ResponseShort s.params x.2 then _ else none) <;> rfl

private noncomputable def publicDrawProgram (s : Level) (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) := do
  let d ← ProbOracleComp.sample (sampleDigest s)
  let ballBytes ← read256_221_prog (Keccak.bytesToBitsLE d.toList)
  finishPublicDraw s inp d ballBytes <$> ProbOracleComp.sample (sampleSigningMask s)

private theorem publicDrawProgram_support_bounded (s : Level) (inp : PublicPairInput s)
    {td : TerminalData s} (h : some td ∈ OracleComp.support (publicDrawProgram s inp)) :
    td.Bounded := by
  unfold publicDrawProgram at h
  supp_cases h with ⟨d, _, ballBytes, _, y, _, heq⟩
  exact finishPublicDraw_bounded s inp d ballBytes y heq

private theorem isOraclePPTOn_publicDrawProgram (s : Level) :
    IsOraclePPTOn (encPublicPairInput s) (encSilentOption (encTerminalData s))
      (publicDrawProgram s) := by
  have _ := computableInPolyTime_finishPublicDraw s
  unfold publicDrawProgram
  realize_ppt

@[irreducible] private def signingAttemptLimit : ℕ := 814

private theorem signingAttemptLimit_eq : signingAttemptLimit = 814 := by
  unfold signingAttemptLimit; rfl

private theorem computableInPolyTime_signingAttemptLimit {α : Type} (input : α ↪ List Bool) :
    ComputableInPolyTime (fun _ => signingAttemptLimit) input encUnary :=
  (by realize_ppt : ComputableInPolyTime (fun _ : α => 20 * 40 + 14) input encUnary).of_enc_eq
    fun _ => congrArg encUnary (by rw [signingAttemptLimit_eq])

private noncomputable def publicDrawStep (s : Level) (inp : PublicPairInput s)
    (acc : Option (TerminalData s)) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) :=
  if acc.isSome then pure acc else publicDrawProgram s inp

private noncomputable def publicDrawLoop (s : Level) (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (TerminalData s)) :=
  OracleComp.iterate signingAttemptLimit (publicDrawStep s inp) none

private theorem publicDrawLoop_spec (s : Level) :
    IsOraclePPTOn (encPublicPairInput s) (encSilentOption (encTerminalData s))
        (publicDrawLoop s) ∧
      ∀ inp, ∀ acc ∈ OracleComp.support (publicDrawLoop s inp),
        ∀ td, acc = some td → td.Bounded := by
  have hstep : IsOraclePPTOn
      (encProd (encPublicPairInput s) (encSilentOption (encTerminalData s)))
      (encSilentOption (encTerminalData s))
      (fun p => publicDrawStep s p.1 p.2) := by
    have _ := isOraclePPTOn_publicDrawProgram s
    unfold publicDrawStep
    realize_ppt
  refine IsOraclePPTOn.iterateWith_spec
    (computableInPolyTime_signingAttemptLimit _) (ComputableInPolyTime.const none) hstep
    (fun _ _ acc => ∀ td, acc = some td → td.Bounded)
    (fun _ _ h => nomatch h)
    (fun inp _ acc _ hacc next hnext => ?_)
    (.const (terminalDataBound s + 1))
    (fun _ _ acc _ hacc => by
      cases acc with
      | none => simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
      | some td =>
        simp only [encSilentOption_some, List.length_cons]
        exact Nat.add_le_add_right (length_encTerminalData_le (hacc td rfl)) 1)
  unfold publicDrawStep at hnext
  split_ifs at hnext with hsome
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hnext
    exact hacc
  · intro td htd
    subst htd
    exact publicDrawProgram_support_bounded s inp hnext

private noncomputable def publicSigningCall (s : Level) (caller : PublicPairInput s × List Byte)
    (q : SigningQuery) (revWrites : List (TerminalSigningWrite s)) :
    FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
  if 255 < q.context.length then
    pure (encSigningReply none, revWrites)
  else do
    let repAddr := representativeInput caller.2 (formatMessage q.message q.context)
    let baseRep ← read256_64_prog repAddr
    let μ := Keccak.bytesToBitsLE (readWithRevWrites revWrites repAddr 64 baseRep)
    let res ← publicDrawLoop s caller.1
    if res.isSome then
      let td := res.getD (defaultTerminalData s)
      let addr := commitmentInput s td.point μ
      let _ ← writeCommitment_prog s addr td.digest
      pure (encSigningReply td.reply, ⟨q, td.point, addr, td.digest, td.reply⟩ :: revWrites)
    else
      pure (encSigningReply none, revWrites)

private noncomputable def publicSigningBranch (s : Level) (caller : PublicPairInput s × List Byte)
    (choice : DeviceOperation ⊕ Unit) (raw : List Bool)
    (revWrites : List (TerminalSigningWrite s)) :
    FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
  match choice with
  | .inl .gate => (·, revWrites) <$> (List.take 0 <$> ProbOracleComp.query (.gate, raw))
  | .inl .query => (·, revWrites) <$> (List.take 0 <$> ProbOracleComp.query (.query, raw))
  | .inl .measure => (·, revWrites) <$> (List.take 1 <$> ProbOracleComp.query (.measure, raw))
  | .inr () =>
    if (decSigningQuery.decode raw).isSome then
      publicSigningCall s caller ((decSigningQuery.decode raw).getD ⟨[], []⟩) revWrites
    else
      pure ([], revWrites)

private noncomputable def publicSigningHandler (s : Level)
    (caller : PublicPairInput s × List Byte)
    (req : (DeviceOperation ⊕ Unit) × List Bool)
    (revWrites : List (TerminalSigningWrite s)) :
    FunctionOracleComp PublicPairOp (List Bool × List (TerminalSigningWrite s)) :=
  publicSigningBranch s caller req.1 req.2 revWrites

private theorem isOraclePPTOn_publicSigningCall (s : Level) :
    IsOraclePPTOn
      (encProd (encProd (encPublicPairInput s) Keccak.encByteStringLE)
        (encProd encSigningQuery (encList (encTerminalSigningWrite s))))
      (encProd encBits (encList (encTerminalSigningWrite s)))
      (fun x => publicSigningCall s x.1 x.2.1 x.2.2) := by
  have _ := (publicDrawLoop_spec s).1
  unfold publicSigningCall
  realize_ppt

private theorem isOraclePPTOn_publicSigningHandler (s : Level) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encPublicPairInput s) Keccak.encByteStringLE)
        (encFinite (DeviceOperation ⊕ Unit)) (encList (encTerminalSigningWrite s)))
      (encProd encBits (encList (encTerminalSigningWrite s)))
      (fun ⟨caller, req, revWrites⟩ => publicSigningHandler s caller req revWrites) := by
  let encC := encProd (encPublicPairInput s) Keccak.encByteStringLE
  let encW := encList (encTerminalSigningWrite s)
  let encH := encHandlerCall encC (encFinite (DeviceOperation ⊕ Unit)) encW
  let encOut := encProd encBits encW
  let H := (PublicPairInput s × List Byte) × ((DeviceOperation ⊕ Unit) × List Bool) ×
    List (TerminalSigningWrite s)
  have hdev (op : PublicPairOp) (k : ℕ) :
      IsOraclePPTOn encH encOut
        (fun x : H => (·, x.2.2) <$> (List.take k <$> ProbOracleComp.query (op, x.2.1.2))) := by
    realize_ppt
  refine IsOraclePPTOn.finite_cases (Operation := PublicPairOp)
    (branch := fun choice (x : H) => publicSigningBranch s x.1 choice x.2.1.2 x.2.2)
    (by realize_ppt) fun choice => ?_
  rcases choice with op | ⟨⟩
  · cases op with
    | gate => exact hdev .gate 0
    | query => exact hdev .query 0
    | measure => exact hdev .measure 1
  · have _ := decSigningQuery.computable
    have _ := isOraclePPTOn_publicSigningCall s
    dsimp only [publicSigningBranch]
    realize_ppt

private def writeExtraBound (s : Level) : ℕ :=
  2 * (s.params.k * (2 * (256 * (2 * 8 + 1)) + 1)) +
    2 * s.commitmentInputBits +
    2 * (digestBytes s * (2 * 8 + 1)) +
    (1 + signatureBytes s * (2 * 8 + 1)) + 16

private theorem length_readWithRevWrites_64 (s : Level)
    (revWrites : List (TerminalSigningWrite s)) (addr : List Bool) (baseRep : List Byte)
    (hbase : baseRep.length = 64) :
    (readWithRevWrites revWrites addr 64 baseRep).length = 64 := by
  have hd : digestBytes s ≤ 64 := by cases s <;> decide
  unfold readWithRevWrites
  cases revWrites.find? (fun w => w.address == addr) with
  | none => exact hbase
  | some w =>
    simp only [Option.elim_some, List.length_append, List.length_take, FixedBytes.length_toList,
      List.length_drop, hbase]
    omega

private theorem publicSigningHandler_step_cons_le (s : Level)
    (caller : PublicPairInput s × List Byte) (req : (DeviceOperation ⊕ Unit) × List Bool)
    (revWrites : List (TerminalSigningWrite s))
    (result : List Bool × List (TerminalSigningWrite s))
    (hres : result ∈ OracleComp.support (publicSigningHandler s caller req revWrites)) :
    result.2 = revWrites ∨
      ∃ w, result.2 = w :: revWrites ∧
        (encTerminalSigningWrite s w).length ≤ 2 * req.2.length + writeExtraBound s := by
  unfold publicSigningHandler publicSigningBranch at hres
  rcases req with ⟨op | ⟨⟩, raw⟩
  · cases op
    all_goals
      supp_cases hres
      exact Or.inl rfl
  · cases hdec : decSigningQuery.decode raw with
    | none =>
      simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hres
      supp_cases hres
      exact Or.inl rfl
    | some q =>
      simp only [hdec, Option.isSome_some, ↓reduceIte, Option.getD_some, publicSigningCall] at hres
      by_cases hctx : 255 < q.context.length
      · simp only [hctx, ↓reduceIte] at hres
        supp_cases hres
        exact Or.inl rfl
      · simp only [hctx, ↓reduceIte] at hres
        supp_cases hres with ⟨baseRep, hbase, res, hresLoop, ⟨hsome, _, _, rfl⟩ | ⟨_, rfl⟩⟩
        · obtain ⟨td, rfl⟩ := Option.isSome_iff_exists.mp hsome
          have htd := (publicDrawLoop_spec s).2 caller.1 (some td) hresLoop td rfl
          have hqEnc := (decSigningQuery.decode_eq_some_iff raw q).mp hdec
          set μ := Keccak.bytesToBitsLE
            (readWithRevWrites revWrites
              (representativeInput caller.2 (formatMessage q.message q.context)) 64 baseRep)
          have hμLen : μ.length = 512 := by
            have hbaseLen : baseRep.length = 64 := by
              unfold read256_64_prog at hbase
              supp_cases hbase
              exact Keccak.length_bitsToBytesLE 64 _
            rw [Keccak.length_bytesToBitsLE, length_readWithRevWrites_64 s revWrites _ _ hbaseLen]
          have haddrLen := commitmentInput_length s td.point hμLen
          have hptLen := length_encIntVec_bounded s td.point htd.1
          have hdigLen := length_encFixedBytes_le (digestBytes s) td.digest
          have hrepLen := length_encSigningReply_le s td.reply htd.2
          refine Or.inr
            ⟨⟨q, td.point, commitmentInput s td.point μ, td.digest, td.reply⟩, rfl, ?_⟩
          rw [encTerminalSigningWrite_apply, writeExtraBound]
          dsimp only [Level.params] at hptLen ⊢
          enc_len [hqEnc, hptLen, haddrLen, hdigLen, hrepLen]
        · exact Or.inl rfl

/-- At a fixed security level `s : Level`, `PublicPairInput s` is a finite type. -/
instance (s : Level) : Finite (PublicPairInput s) := by
  have : NeZero s.params.q := ⟨by cases s <;> decide⟩
  refine Finite.of_injective
    (fun inp : PublicPairInput s => (inp.rho, inp.pair.A, inp.pair.t)) ?_
  rintro ⟨r₁, ⟨A₁, t₁⟩⟩ ⟨r₂, ⟨A₂, t₂⟩⟩ h
  simpa only [Prod.mk.injEq, PublicPairInput.mk.injEq, MLDSA.PublicKey.mk.injEq] using h

private theorem exists_const_computesOracleInTimeOn_of_finite
    {Operation α β : Type} [DecidableEq Operation] [Finite α]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn input output program) :
    ∃ C : ℕ, ComputesOracleInTimeOn input output (fun _ => C) program := by
  obtain ⟨t, _, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp h
  let _ := Fintype.ofFinite α
  exact ⟨Finset.univ.sup t, hcomp.mono fun a => Finset.le_sup (Finset.mem_univ a)⟩

/-- Word-level quantum controller implementing the fixed-level ML-DSA public-pair signing simulator
for a word quantum signing forger `A`. -/
noncomputable def publicPairSigningController (s : Level) (A : WordQuantumForger)
    (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Forgery × List (TerminalSigningWrite s)) := do
  let pk := encodePublic s inp.rho.toList inp.pair.t
  let tr ← read256_64_prog (Keccak.bytesToBitsLE pk)
  (fun p : Forgery × List (TerminalSigningWrite s) => (p.1, p.2.reverse)) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (publicSigningHandler s (inp, tr)))
      (A pk)).run []

/-- Fixed-level finite-clock halting fair-coin oracle-PTM realizability for
`publicPairSigningController s A` from an `IsOraclePPTOn` certificate on the word quantum forger
`A`. Because `PublicPairInput s` is a finite domain at fixed `s : Level`, this states only a
fixed-level constant step bound `C : ℕ` (`ComputesOracleInTimeOn ... (fun _ => C) ...`) and
certifies neither an asymptotic polynomial-time bound nor a quantitative runtime-overhead relation
to `A`. -/
theorem exists_computesOracleInTimeOn_publicPairSigningController (s : Level)
    (A : WordQuantumForger) (hA : IsOraclePPTOn Keccak.encByteStringLE encForgery A) :
    ∃ C : ℕ,
      ComputesOracleInTimeOn (encPublicPairInput s) (encPublicPairSigningOutput s)
        (fun _ => C) (publicPairSigningController s A) := by
  let encC := encProd (encPublicPairInput s) Keccak.encByteStringLE
  have hrun : IsOraclePPTOn encC (encPublicPairSigningOutput s)
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (publicSigningHandler s caller))
          (A (encodePublic s caller.1.rho.toList caller.1.pair.t))).run []) :=
    hA.run_interpret_preprocess_open_of_cons_le
      (by realize_ppt)
      (isOraclePPTOn_publicSigningHandler s)
      (ComputableInPolyTime.const [])
      (entryBound := fun _ w => 2 * w.length + writeExtraBound s)
      (by
        refine PolyBounded.of_forall_le (2 + writeExtraBound s) 1 fun p => ?_
        have hw : p.2.length ≤ (encProd encC encBits p).length := by enc_len
        have h1 : 2 * p.2.length + writeExtraBound s ≤
            (2 + writeExtraBound s) * ((encProd encC encBits p).length + 1) := by nlinarith
        simpa only [pow_one] using h1)
      (publicSigningHandler_step_cons_le s)
  apply exists_const_computesOracleInTimeOn_of_finite
  unfold publicPairSigningController
  realize_ppt

/-- Word-level quantum controller implementing the fixed-level ML-DSA public-pair self-target
witness extractor for a word quantum signing forger `A`. -/
noncomputable def publicPairWitnessController (s : Level) (A : WordQuantumForger)
    (inp : PublicPairInput s) :
    FunctionOracleComp PublicPairOp (Option (SelfTargetCandidate s.params)) := do
  let (f, _) ← publicPairSigningController s A inp
  let pk := encodePublic s inp.rho.toList inp.pair.t
  let tr ← read256_64_prog (Keccak.bytesToBitsLE pk)
  let repBytes ← read256_64_prog (representativeInput tr (formattedMessage f))
  let ballBytes ← read256_221_prog (Keccak.bytesToBitsLE (f.signature.take (digestBytes s)))
  pure (extractFullFromReads s inp f repBytes ballBytes)

/-- Fixed-level finite-clock halting fair-coin oracle-PTM realizability for
`publicPairWitnessController s A` from an `IsOraclePPTOn` certificate on the word quantum forger
`A`. Because `PublicPairInput s` is a finite domain at fixed `s : Level`, this states only a
fixed-level constant step bound `C : ℕ` (`ComputesOracleInTimeOn ... (fun _ => C) ...`) and
certifies neither an asymptotic polynomial-time bound nor a quantitative runtime-overhead relation
to `A`. -/
theorem exists_computesOracleInTimeOn_publicPairWitnessController (s : Level)
    (A : WordQuantumForger) (hA : IsOraclePPTOn Keccak.encByteStringLE encForgery A) :
    ∃ C : ℕ,
      ComputesOracleInTimeOn (encPublicPairInput s) (encSelfTargetCandidateOption s)
        (fun _ => C) (publicPairWitnessController s A) := by
  obtain ⟨C₀, hsign⟩ := exists_computesOracleInTimeOn_publicPairSigningController s A hA
  have _ : IsOraclePPTOn (encPublicPairInput s) (encPublicPairSigningOutput s)
      (publicPairSigningController s A) :=
    hsign.isOraclePPTOn (.const C₀)
  apply exists_const_computesOracleInTimeOn_of_finite
  unfold publicPairWitnessController formattedMessage
  realize_ppt

/-! ### Stateful external handler and exact `PMF` equalities -/

/-- Stateful external oracle for `publicPairSigningController` and `publicPairWitnessController`:
quantum device channels execute against the current shared XOFs `G`, `writeCommitment` installs a
digest prefix into `G`, and `read256_64` / `read256_221` read from the fixed base stream `base`. -/
noncomputable def publicPairHandler (base : Xofs) (addressBits responseBytes workQubits : ℕ) :
    PublicPairOp × List Bool →
      DeviceState (addressBits + 2 + 8 * responseBytes + workQubits) Unit Unit × Xofs →
      PMF (List Bool ×
        (DeviceState (addressBits + 2 + 8 * responseBytes + workQubits) Unit Unit × Xofs))
  | (.gate, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .gate, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.query, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .query, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.measure, w), (dev, G) =>
    (deviceWordHandler (m := addressBits + 2 + 8 * responseBytes + workQubits) (κ := Unit)
      (G.queryTable addressBits responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool)))
      (.inl .measure, w) dev).map fun (reply, dev') => (reply, dev', G)
  | (.writeCommitment, w), (dev, G) =>
    match (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        Keccak.decByteStringLE).decode w with
    | some (addr, val) => PMF.pure ([], dev, G.writeCommitment addr val)
    | none => PMF.pure ([], dev, G)
  | (.read256_64, addr), st =>
    PMF.pure (Keccak.bytesToBitsLE (base.h256.read addr 64), st)
  | (.read256_221, addr), st =>
    PMF.pure (Keccak.bytesToBitsLE (base.h256.read addr 221), st)

private theorem runWith_read256_64_prog (base : Xofs) (a r w : ℕ) (addr : List Bool)
    (st : DeviceState (a + 2 + 8 * r + w) Unit Unit × Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (read256_64_prog addr) st =
      PMF.pure (base.h256.read addr 64, st) := by
  have hlen : (Keccak.bytesToBitsLE (base.h256.read addr 64)).length = 512 := by
    rw [Keccak.length_bytesToBitsLE, base.h256.length_read]
  simp only [read256_64_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, PMF.pure_map, Prod.map_apply, id_eq, List.take_of_length_le hlen.le,
    Keccak.bitsToBytesLE_bytesToBitsLE (base.h256.length_read addr 64)]

private theorem runWith_read256_221_prog (base : Xofs) (a r w : ℕ) (addr : List Bool)
    (st : DeviceState (a + 2 + 8 * r + w) Unit Unit × Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (read256_221_prog addr) st =
      PMF.pure (base.h256.read addr 221, st) := by
  have hlen : (Keccak.bytesToBitsLE (base.h256.read addr 221)).length = 1768 := by
    rw [Keccak.length_bytesToBitsLE, base.h256.length_read]
  simp only [read256_221_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, PMF.pure_map, Prod.map_apply, id_eq, List.take_of_length_le hlen.le,
    Keccak.bitsToBytesLE_bytesToBitsLE (base.h256.length_read addr 221)]

private theorem runWith_writeCommitment_prog (s : Level) (base : Xofs) (a r w : ℕ)
    (addr : List Bool) (d : FixedBytes (digestBytes s))
    (dev : DeviceState (a + 2 + 8 * r + w) Unit Unit) (G : Xofs) :
    ProbOracleComp.runWith (publicPairHandler base a r w)
        (writeCommitment_prog s addr d) (dev, G) =
      PMF.pure ([], dev, G.writeCommitment addr d.toList) := by
  have hdec :
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits) Keccak.decByteStringLE).decode
        (encProd encBits (encFixedBytes (digestBytes s)) (addr, d)) =
      some (addr, d.toList) :=
    ((PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      Keccak.decByteStringLE).decode_eq_some_iff _ (addr, d.toList)).mpr rfl
  simp only [writeCommitment_prog, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    publicPairHandler, hdec, PMF.pure_map, Prod.map_apply, List.take_zero, id_eq]

private theorem runWith_publicDrawProgram (s : Level) (base G : Xofs) (a r w : ℕ)
    (inp : PublicPairInput s) (dev : DeviceState (a + 2 + 8 * r + w) Unit Unit)
    (hball : ∀ d : FixedBytes (digestBytes s),
      G.sampleInBall s d.toList = base.sampleInBall s d.toList) :
    ProbOracleComp.runWith (publicPairHandler base a r w) (publicDrawProgram s inp) (dev, G) =
      ((QuantumSigningForger.publicDraw s inp.pair G).map fun o =>
        o.map fun t => (⟨t.point, t.digest, t.reply⟩ : TerminalData s)).map (·, (dev, G)) := by
  unfold publicDrawProgram QuantumSigningForger.publicDraw QuantumSigningForger.draw
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    runWith_read256_221_prog, eval_sampleDigest,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
    PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  have hread : sampleInBallBytes s (base.h256.read (Keccak.bytesToBitsLE d.toList) 221) =
      G.sampleInBall s d.toList := by
    rw [hball d]
    rfl
  split
  · rename_i hsb
    simp only [PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def,
      finishPublicDraw, hread, hsb, Option.map_some, PMF.map]
    exact congrArg (PMF.bind · _) (eval_sampleSigningMask s)
  · rename_i c hsb
    simp only [Prod.map_apply, id_eq, Function.comp_def]
    change (ProbComp.eval (sampleSigningMask s)).map _ =
      ((simulateFreshSigningAttempt s.params 13 (hintLimit s) (by cases s <;> decide)
        inp.pair c).map (Option.map (QuantumSigningForger.packTranscript s G d))).map _
    rw [← eval_sampleSigningMask_simulatedAttempt s inp.pair c, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp_apply, finishPublicDraw, hread, hsb]
    by_cases hshort : ResponseShort s.params y
    · simp only [hshort, ↓reduceIte]
      cases finishSimulatedAttempt s.params 13 (hintLimit s) inp.pair c y <;> rfl
    · simp only [hshort, ↓reduceIte, Option.map_none]

private theorem findSomeM?_map_const {α β γ : Type} (l : List β) (f : β → γ)
    (p : PMF (Option α)) :
    (l.map f).findSomeM? (fun _ => p) = l.findSomeM? (fun _ => p) := by
  induction l with
  | nil => simp only [List.map_nil, List.findSomeM?_nil]
  | cons _ rest ih =>
    simp only [List.map_cons, List.findSomeM?_cons, ih]

private theorem runWith_iterate_findSome {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (step : ProbOracleComp spec (Option α)) (p : PMF (Option α)) (st : State)
    (hstep : ProbOracleComp.runWith oracle step st = p.map (·, st)) (k : ℕ) :
    ProbOracleComp.runWith oracle
      (OracleComp.iterate k (fun acc => if acc.isSome then pure acc else step) none) st =
      ((List.range k).findSomeM? fun _ => p).map (·, st) := by
  induction k with
  | zero =>
    simp only [OracleComp.iterate_zero, List.range_zero, List.findSomeM?_nil, runWith_norm,
      pmf_norm]
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, List.range_succ_eq_map, List.findSomeM?_cons,
      findSomeM?_map_const]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hstep, runWith_norm, pmf_norm]
    refine congrArg (PMF.bind p) (funext fun o => ?_)
    cases o with
    | none => exact ih
    | some a =>
      have hconst : OracleComp.iterate k (fun acc => if acc.isSome then pure acc else step)
          (some a) = pure (some a) :=
        OracleComp.iterate_eq_pure k _ (some a) (by simp)
      simp [hconst]

/-- Running `publicPairSigningController` against `publicPairHandler` from `initialQuantumDevice`
and `H` has the exact joint `PMF` law of `QuantumSigningForger.publicPairSigning` on
`(forgery, writes, device, xofs)`. -/
theorem runWith_publicPairSigningController_eq (s : Level) (H : Xofs)
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey s.params)
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
        (publicPairSigningController s A ⟨rho, pair⟩)
        (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
      (fun ((f, writes), dev, G) => (f, writes, dev, G)) =
    ((A.toQuantumSigningForger addressBits responseBytes workQubits).publicPairSigning
        s H rho pair).map
      (fun r => (r.trial.forgery, r.writes, r.device, r.trial.xofs)) := by
  let C := A.toQuantumSigningForger addressBits responseBytes workQubits
  let pk := encodePublic s rho.toList pair.t
  let tr := H.h256.readBytes pk 64
  let ext := publicPairHandler H addressBits responseBytes workQubits
  let width := addressBits + 2 + 8 * responseBytes + workQubits
  let initHist : QuantumSigningForger.History s H tr := ⟨H, [], [], .initial, by simp, by simp⟩
  let spec := OracleSpec.sum (fun _ : DeviceRequest width Empty => List Bool)
    (fun _ : SigningQuery => Option (List Byte))
  let typedDecode (req : (DeviceOperation ⊕ Unit) × List Bool) : ProbOracleComp spec (List Bool) :=
    match req.1 with
    | .inl op => match (DeviceRequest.codec width Empty).decodeQuery (.inl op, req.2) with
      | some cmd => ProbOracleComp.query (Sum.inl cmd) | none => pure []
    | .inr () => match decSigningQuery.decode req.2 with
      | some q => encSigningReply <$> ProbOracleComp.query (Sum.inr q) | none => pure []
  let typedCmds : (q : DeviceRequest width Empty ⊕ SigningQuery) →
      StateT (DeviceState width Unit Unit × QuantumSigningForger.History s H tr) PMF (spec q) :=
    C.programmedCommands s H tr (QuantumSigningForger.publicDraw s pair) (·.xofs)
  let typedOracle req := ProbOracleComp.runWith typedCmds (typedDecode req)
  have hrun := ProbOracleComp.runWith_run_interpret_map
    (publicSigningHandler s (⟨rho, pair⟩, tr)) ext typedOracle
    (fun p => p.2.writes.reverse) (fun p => (p.1, p.2.xofs))
    (fun ⟨tag, raw⟩ ⟨dev, hist⟩ => by
      dsimp only [StateT.run]
      rcases tag with op | ⟨⟩
      · let qtab := hist.xofs.queryTable addressBits responseBytes
        let noSvc : Empty × List Bool → StateT Unit PMF (Fin 0 → Bool) := fun p => p.1.elim
        cases hdec : (DeviceRequest.codec width Empty).decodeQuery (.inl op, raw) with
        | none =>
          have hinv := deviceWordHandler_of_invalid (m := width) (κ := Unit) qtab noSvc
            (.inl op, raw) hdec dev
          cases op
          all_goals simp [typedOracle, typedDecode, publicSigningHandler, publicSigningBranch,
            ext, publicPairHandler, hdec, hinv, qtab, noSvc]
        | some cmd =>
          have hcmd : cmd.encode = (.inl op, raw) := by
            simpa only [DeviceRequest.codec_encodeQuery] using
              ((DeviceRequest.codec width Empty).decodeQuery_eq_some_iff _ _).mp hdec
          have henc := hcmd ▸ deviceWordHandler_encode (m := width) (κ := Unit) qtab noSvc cmd
          dsimp only [qtab, noSvc] at henc
          simp only [typedOracle, typedDecode, hdec, ProbOracleComp.runWith_query, typedCmds,
            QuantumSigningForger.programmedCommands, QuantumSigningForger.statefulSigningCommands,
            QuantumSigningForger.deviceCommand, OracleComp.sumHandler, C,
            WordQuantumForger.toQuantumSigningForger]
          cases cmd
          case service e _ => exact e.elim
          all_goals
            obtain rfl : op = _ := by
              simpa [DeviceRequest.encode] using (congrArg Prod.fst hcmd).symm
            simp only [publicSigningHandler, publicSigningBranch, ext, publicPairHandler,
              runWith_norm, pmf_norm, henc, deviceHandler_gate, deviceHandler_query,
              deviceHandler_measure, Prod.map_apply, id_eq, List.take_succ_cons, List.take_zero]
          rfl
      · cases hdec : decSigningQuery.decode raw with
        | none =>
          simp [typedOracle, typedDecode, publicSigningHandler, publicSigningBranch, hdec]
        | some q =>
          simp only [typedOracle, typedDecode, hdec, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, typedCmds, QuantumSigningForger.programmedCommands,
            QuantumSigningForger.statefulSigningCommands, OracleComp.sumHandler, C,
            WordQuantumForger.toQuantumSigningForger, publicSigningHandler, publicSigningBranch,
            publicSigningCall, QuantumSigningForger.signingCall, Option.isSome_some, ↓reduceIte,
            Option.getD_some]
          by_cases hctx : 255 < q.context.length
          · simp [hctx]
          · have hloop : ProbOracleComp.runWith ext (publicDrawLoop s ⟨rho, pair⟩)
                (dev, hist.xofs) = _ :=
              (runWith_iterate_findSome ext (publicDrawProgram s ⟨rho, pair⟩) _ (dev, hist.xofs)
                (runWith_publicDrawProgram s H hist.xofs addressBits responseBytes workQubits
                  ⟨rho, pair⟩ dev hist.trace.challenge) signingAttemptLimit).trans
                (by rw [signingAttemptLimit_eq, PMF.findSomeM_map_option])
            simp only [hctx, ↓reduceIte, runWith_read256_64_prog,
              readWithRevWrites_eq_of_history hist.trace _ 64, hloop, runWith_norm, pmf_norm, ext]
            refine congrArg (PMF.bind _) (funext fun o => ?_)
            cases o with
            | none => simp [runWith_norm, pmf_norm]
            | some w =>
              simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.getD_some,
                runWith_writeCommitment_prog, runWith_norm, pmf_norm,
                List.reverse_append, List.reverse_singleton, List.singleton_append]
              rfl)
    (A pk) (initialQuantumDevice width, initHist)
  unfold publicPairSigningController QuantumSigningForger.publicPairSigning
    QuantumSigningForger.runProgrammed QuantumSigningForger.runSigningProgram
  simp only [ProbOracleComp.runWith_bind, runWith_read256_64_prog, ProbOracleComp.runWith_map,
    pmf_norm, show H.h256.read (Keccak.bytesToBitsLE (encodePublic s rho.toList pair.t)) 64 = tr
      from rfl]
  dsimp only [initHist, List.reverse_nil, pk, ext, width] at hrun
  rw [hrun, PMF.map_comp, show ProbOracleComp.runWith
      (C.programmedCommands s H tr (QuantumSigningForger.publicDraw s pair) (·.xofs))
      (C.program pk) (C.initial.1, initHist) =
      ProbOracleComp.runWith typedOracle (A pk) (initialQuantumDevice width, initHist) from
    ProbOracleComp.runWith_interpret_sumHandler typedCmds typedDecode _ _]
  exact congrArg (PMF.bind _) (funext fun _ => by
    simp only [Function.comp_apply, Prod.map_apply, id_eq, List.reverse_reverse])

/-- Running `publicPairWitnessController` against `publicPairHandler` from `initialQuantumDevice`
and `H` has the exact output `PMF` law of `QuantumSigningForger.publicPairWitness`. -/
theorem runWith_publicPairWitnessController_eq (s : Level) (H : Xofs)
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey s.params)
    (addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
        (publicPairWitnessController s A ⟨rho, pair⟩)
        (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
      Prod.fst =
    (A.toQuantumSigningForger addressBits responseBytes workQubits).publicPairWitness
      s H rho pair := by
  have hsign := congrArg (PMF.map fun p => p.1)
    (runWith_publicPairSigningController_eq s H rho pair addressBits responseBytes workQubits A)
  simp only [PMF.map_comp, Function.comp_def] at hsign
  unfold publicPairWitnessController QuantumSigningForger.publicPairWitness
  simp only [ProbOracleComp.runWith_bind, runWith_read256_64_prog, runWith_read256_221_prog,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  conv_lhs =>
    arg 2
    ext x
    tactic => exact congrArg PMF.pure (extractFullFromReads_eq s H ⟨rho, pair⟩ x.1.1)
  change (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
      (publicPairSigningController s A ⟨rho, pair⟩)
      (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
    (H.extractFull s rho pair.A pair.t ∘ fun x => x.1.1) = _
  rw [← PMF.map_comp, hsign, PMF.map_comp]
  rfl

/-! ### Concrete fixed-level QROM bound on the word-level controllers -/

/-- Concrete fixed-level QROM fresh-mask/fresh-digest extraction bound stated directly on the
word-level controllers `publicPairWitnessController` and `publicPairSigningController`.
Transfers `QuantumSigningForger.freshMask_freshDigest_le_openFullWitness` via
`runWith_publicPairWitnessController_eq` and `runWith_publicPairSigningController_eq`. -/
theorem freshMask_freshDigest_le_publicPairWitnessController (s : Level) (base : Xofs)
    (a b addressBits responseBytes workQubits : ℕ) (A : WordQuantumForger) :
    Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.keyExperiment s fun keys =>
      ((A.toQuantumSigningForger addressBits responseBytes workQubits).freshMaskSigning
          s H keys).map
        (·.any fun r => r.trial.newDigestWin)) ≤
      Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.fullPairExperiment s
        fun rho pk =>
          (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
              (publicPairWitnessController s A ⟨rho, pk⟩)
              (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
            fun p => (p.1.bind (H.openFullWitness s pk)).isSome) +
      Game.succProbability ((base.uniformPrefixes a b).bind fun H => H.fullPairExperiment s
        fun rho pk =>
          (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
              (publicPairSigningController s A ⟨rho, pk⟩)
              (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
            fun ((_, writes), _) =>
              H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes) := by
  let C := A.toQuantumSigningForger addressBits responseBytes workQubits
  have hbase := C.freshMask_freshDigest_le_openFullWitness s base a b
  have hwit (H : Xofs) (rho : FixedBytes 32) (pk : MLDSA.PublicKey s.params) :
      (C.publicPairWitness s H rho pk).map (fun o => (o.bind (H.openFullWitness s pk)).isSome) =
        (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
            (publicPairWitnessController s A ⟨rho, pk⟩)
            (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
          fun p => (p.1.bind (H.openFullWitness s pk)).isSome := by
    rw [← runWith_publicPairWitnessController_eq s H rho pk addressBits responseBytes workQubits A,
      PMF.map_comp]
    rfl
  have hmatch (H : Xofs) (rho : FixedBytes 32) (pk : MLDSA.PublicKey s.params) :
      (C.publicPairSigning s H rho pk).map
          (fun r => H.terminalRepresentativeMatch r.trial.publicKey r.writes) =
        (ProbOracleComp.runWith (publicPairHandler H addressBits responseBytes workQubits)
            (publicPairSigningController s A ⟨rho, pk⟩)
            (initialQuantumDevice (addressBits + 2 + 8 * responseBytes + workQubits), H)).map
          fun ((_, writes), _) =>
            H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes := by
    have hkey := PMF.map_congr_on_support (C.publicPairSigning s H rho pk)
      (fun r => H.terminalRepresentativeMatch r.trial.publicKey r.writes)
      (fun r => H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) r.writes)
      fun r hr => congrArg (H.terminalRepresentativeMatch · r.writes)
        (QuantumSigningForger.publicPairSigning_key_of_mem hr).1
    have hproj := congrArg
      (PMF.map fun (_, writes, _, _) =>
        H.terminalRepresentativeMatch (encodePublic s rho.toList pk.t) writes)
      (runWith_publicPairSigningController_eq s H rho pk addressBits responseBytes workQubits A)
    simp only [PMF.map_comp, Function.comp_def] at hproj
    exact hkey.trans hproj.symm
  simpa only [hwit, hmatch] using hbase

/-! ### Fixed-level finite-clock realizability witness -/

private example (s : Level) :
    let inlineQueryForger : WordQuantumForger := fun pk => do
      let msg := Keccak.bytesToBitsLE (pk.take 1)
      let replyBits ← List.take 8 <$>
        ProbOracleComp.query (.inr (), encSigningQuery ⟨[], msg⟩)
      return ⟨pk.take 1, msg, Keccak.bitsToBytesLE 1 replyBits⟩
    ∃ C₁ C₂ : ℕ,
      ComputesOracleInTimeOn (encPublicPairInput s) (encPublicPairSigningOutput s)
        (fun _ => C₁) (publicPairSigningController s inlineQueryForger) ∧
      ComputesOracleInTimeOn (encPublicPairInput s) (encSelfTargetCandidateOption s)
        (fun _ => C₂) (publicPairWitnessController s inlineQueryForger) := by
  intro inlineQueryForger
  have hforger : IsOraclePPTOn Keccak.encByteStringLE encForgery inlineQueryForger := by
    unfold inlineQueryForger
    realize_ppt
  obtain ⟨C₁, hsign⟩ := exists_computesOracleInTimeOn_publicPairSigningController s
    inlineQueryForger hforger
  obtain ⟨C₂, hwit⟩ := exists_computesOracleInTimeOn_publicPairWitnessController s
    inlineQueryForger hforger
  exact ⟨C₁, C₂, hsign, hwit⟩

end Cslib.Crypto.MLDSA.FIPS204
