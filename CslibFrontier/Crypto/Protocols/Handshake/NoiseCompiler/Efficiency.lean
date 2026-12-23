/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Efficiency Certificates for Parametric Noise Pattern Compiler Reductions

Uniform `(1^n, d)`-indexed strict-PPT (`IsPPTOn`) and classical strict oracle-PPT (`IsOraclePPTOn`,
lowered to word oracles via `Cslib.OracleCodec.toWord` with unary-polynomial reply caps) efficiency
certificates over a `PrimeOrderGroupFamily` for every explicit security reduction in
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.SuffixEngine` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security`.

Key properties:
* All reduction certificates scale uniformly in `(1^n, d)` (`NoiseParam F` encoded by
  `encNoiseParam F`), using `PrimeOrderGroupFamily.sampleExp` (`familySampleExp F`) with
  statistical distance `1 / 2 ^ n` to uniform on `ZMod (F.order d)`.
* `isPPTOn_sampleOverrides` is uniform in `(1^n, d, 1^m)` (unary override count `m`).
* `computable_evalPatternWith` is uniform in `(1^n, d, captureIdx, cutStart, inp, overrides)` for
  every fixed `HandshakePattern`.
* The DDH reductions (`isPPT_dhAnchorToDDH`, `isPPT_ikInitStaticToDDH`) directly discharge
  `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`, yielding asymptotic negligibility corollaries
  (`negligible_dhAnchorToDDH_of_ddh`, `negligible_ikInitStaticToDDH_of_ddh`) under
  `PrimeOrderGroupFamily.DDH`.
* `isOraclePPTOn_pskToDualPRF` certifies classical uniform strict oracle-PPT (not QPT) for the
  DH-assumption-free PSK confidentiality reduction.
* Includes a growing-parameter `schnorrGroups` positive witness (zero
  `ComputableInPolyTime.of_finite`) and negative witnesses showing that constant finite groups fail
  `PrimeOrderGroupFamily.DDH` and that fixed-group `IsPPTOn` does not separate `noisePatternIKNoEE`
  from `noisePatternIK`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.encWireToken`, `encCompiledMessage`,
  `encHandshakeDHInputs`, `encNoiseFSView`, `encNoisePSKView`: polynomial-time encodings for
  parametric Noise wire messages, DH inputs, and adversary views.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseParam`, `encNoiseParam`, `ParamInput`,
  `encParamInput`, `familySampleExp`: uniform `(1^n, d)` parameter bundle, dependent fiber input
  encoding, and fair-coin exponent sampler over a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerFamilyCtx`: uniform `(1^n, d)`
  encoding and primitive-PPT family context over a `PrimeOrderGroupFamily`.
* `NoiseCompilerFamilyCtx.dhAnchorToDDHFamily`, `NoiseCompilerFamilyCtx.ikInitStaticToDDHFamily`:
  family DDH distinguishers connecting directly to `PrimeOrderGroupFamily.DDH`.

## Main results

* `NoiseCompilerFamilyCtx.isPPTOn_sampleOverrides`: uniform strict-PPT certificate for
  `sampleOverrides` in `(1^n, d, 1^m)`.
* `NoiseCompilerFamilyCtx.computable_evalPatternWith`,
  `NoiseCompilerFamilyCtx.computable_evalPattern`: uniform polynomial-time evaluation of
  `evalPatternWith` and `evalPattern` for every fixed `HandshakePattern`.
* Uniform strict-PPT and classical strict oracle-PPT certificates for all suffix-engine and
  security reductions (`isOraclePPTOn_suffixStepPRF2`, `isOraclePPTOn_suffixStepPRF3`,
  `isPPTOn_suffixSplitKDF`, `isPPTOn_dhAnchorBase`, `isPPT_dhAnchorToDDH`,
  `negligible_dhAnchorToDDH_of_ddh`, `isOraclePPTOn_dhAnchorToDualPRF`, `isPPTOn_fsCtxSampler`,
  `computable_fsMkInputs`, `isPPTOn_fsViewAdapter`, `isPPTOn_pskBase`, `isPPTOn_pskViewAdapter`,
  `isOraclePPTOn_pskToDualPRF`, `isPPTOn_kciCtxSampler`, `computable_respKCIMkInputs`,
  `computable_initKCIMkInputs`, `isPPTOn_kciPhase2Adapter`, `isPPT_ikInitStaticToDDH`,
  `negligible_ikInitStaticToDDH_of_ddh`, `isOraclePPTOn_ikInitStaticToDualPRF`,
  `isPPTOn_ikInitStaticToAEADChoose`, `isPPTOn_ikInitStaticToAEADGuess`, and
  `isPPTOn_ikNoEEFSAttack`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM
open NoiseCompilerScheme
open scoped NNReal

/-! ### 1. Encodings for Noise compiler wire types and adversary views -/

section Encodings

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}

/-- Sum representation of `WireToken G CTStatic`: `ephemeral` maps to `Sum.inl`, `staticPlain` to
`Sum.inr ∘ Sum.inl`, and `staticCipher` to `Sum.inr ∘ Sum.inr`. -/
@[expose] def wireTokenToSum : WireToken G CTStatic → G ⊕ (G ⊕ CTStatic)
  | .ephemeral pk => Sum.inl pk
  | .staticPlain pk => Sum.inr (Sum.inl pk)
  | .staticCipher ct => Sum.inr (Sum.inr ct)

/-- Polynomial-time encoding of `WireToken G CTStatic` via right-nested `encSum`. -/
@[expose] def encWireToken (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    WireToken G CTStatic ↪ List Bool :=
  ⟨fun wt => encSum encG (encSum encG encS) (wireTokenToSum wt), fun a b h => by
    have hsum := (encSum encG (encSum encG encS)).injective h
    cases a <;> cases b <;> simp only [wireTokenToSum, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hsum
    all_goals subst_vars; rfl⟩

/-- Constructing `WireToken.ephemeral` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_ephemeral (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.ephemeral (G := G) (CTStatic := CTStatic))
      encG (encWireToken encG encS) :=
  (ComputableInPolyTime.sumInl encG (encSum encG encS)).of_enc_eq fun _ => rfl

/-- Constructing `WireToken.staticPlain` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_staticPlain (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.staticPlain (G := G) (CTStatic := CTStatic))
      encG (encWireToken encG encS) :=
  ((ComputableInPolyTime.sumInr encG (encSum encG encS)).comp
    (ComputableInPolyTime.sumInl encG encS)).of_enc_eq fun _ => rfl

/-- Constructing `WireToken.staticCipher` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_staticCipher (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.staticCipher (G := G) (CTStatic := CTStatic))
      encS (encWireToken encG encS) :=
  ((ComputableInPolyTime.sumInr encG (encSum encG encS)).comp
    (ComputableInPolyTime.sumInr encG encS)).of_enc_eq fun _ => rfl

/-- Converting `WireToken` to its sum representation is polynomial-time under `encWireToken`. -/
theorem computable_wireTokenToSum (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (wireTokenToSum (G := G) (CTStatic := CTStatic))
      (encWireToken encG encS) (encSum encG (encSum encG encS)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Polynomial-time encoding of `CompiledMessage`. -/
enc_structure encCompiledMessage (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    CompiledMessage G CTStatic CTEmpty where
  wireTokens : (encList (encWireToken encG encS)), payload : (encOption encE)

/-- Polynomial-time encoding of `NoiseSymmetricState`. -/
enc_structure encCompilerCoreState (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

/-- Polynomial-time encoding of `CompilerSymmetricState`. -/
enc_structure encCompilerSymmetricState (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    CompilerSymmetricState K D where
  core : (encCompilerCoreState encK encD), cipherKey : (encOption encK), nonce : encNat

/-- Polynomial-time encoding of `HandshakeDHInputs`. -/
enc_structure encHandshakeDHInputs (encG : G ↪ List Bool) (encPSK : PSK ↪ List Bool) :
    HandshakeDHInputs G PSK where
  sIPub : encG, sRPub : encG, eIPub : encG, eRPub : encG,
  dhEE : encG, dhES : encG, dhSE : encG, dhSS : encG, psk : encPSK

/-- Polynomial-time encoding of `EvalAcc`. -/
enc_structure encEvalAcc (encG : G ↪ List Bool) (encK : K ↪ List Bool) (encD : D ↪ List Bool)
    (encS : CTStatic ↪ List Bool) :
    EvalAcc G K D CTStatic where
  sym : (encCompilerSymmetricState encK encD), mixIdx : encNat, capturedCK : encK,
  wireRev : (encList (encWireToken encG encS))

/-- Polynomial-time encoding of `NoiseFSView`. -/
enc_structure encNoiseFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encPSK : PSK ↪ List Bool)
    (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseFSView G q K D PSK CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp, psk : encPSK,
  transcript : (encList (encCompiledMessage encG encS encE)),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of `NoisePSKView`. -/
enc_structure encNoisePSKView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoisePSKView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  initEphemPriv : encExp, respEphemPriv : encExp,
  transcript : (encList (encCompiledMessage encG encS encE)),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

end Encodings

/-! ### 2. Uniform `(1^n, d)` parameter bundle, `familySampleExp`, and `NoiseCompilerFamilyCtx` -/

/-- Security-parameter and group-descriptor bundle `(1^n, d)` for uniform Noise compiler
families over a `PrimeOrderGroupFamily` `F`. -/
structure NoiseParam (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`, encoded in unary (`encUnary`). -/
  secParam : ℕ
  /-- Public group parameters `d : F.Desc` selecting `F.Carrier d`, `F.order d`, and
  `F.generator d`. -/
  desc : F.Desc

/-- Polynomial-time encoding of `NoiseParam F`: framed unary `secParam` (`encUnary`) followed by
unframed `F.encDesc`. -/
enc_structure encNoiseParam (F : PrimeOrderGroupFamily) : NoiseParam F where
  secParam : encUnary, desc : F.encDesc

/-- Dependent input `(param, val)` coupling `(1^n, d)` with a value in the fiber `β param`. -/
structure ParamInput (F : PrimeOrderGroupFamily) (β : NoiseParam F → Type) where
  /-- Security parameter and group descriptor `(1^n, d)`. -/
  param : NoiseParam F
  /-- Fiber value living at `param`. -/
  val : β param

/-- Polynomial-time encoding of `ParamInput F β`: framed `encNoiseParam F` followed by the
parameter-dependent encoded word `encβ param val`. -/
enc_structure encParamInput (F : PrimeOrderGroupFamily) (β : NoiseParam F → Type)
    (encβ : ∀ p, β p ↪ List Bool) : ParamInput F β where
  param : (encNoiseParam F), val : (encβ param) using (encβ param).injective

/-- Canonical group-element encoding `F.encode p.desc` packaged as an embedding at `p`. -/
abbrev familyEncG (F : PrimeOrderGroupFamily) (p : NoiseParam F) : F.Carrier p.desc ↪ List Bool :=
  ⟨F.encode p.desc, F.encode_injective p.desc⟩

/-- Canonical binary scalar encoding `a ↦ encNat a.val` on `ZMod (F.order p.desc)`. -/
abbrev familyEncExp (F : PrimeOrderGroupFamily) (p : NoiseParam F) :
    ZMod (F.order p.desc) ↪ List Bool :=
  ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective (F.order p.desc))⟩

/-- Encoding of a framed bit-string pair `(w₁, w₂)` via `encProd encBits encBits`. -/
abbrev encBitsPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of a right-nested framed bit-string triple `(w₁, w₂, w₃)` via `encProd`. -/
abbrev encBitsTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Encoding of `(param, (a, b))` as framed `encNoiseParam F` followed by framed `encA param a`
and unframed `encB param b`. -/
abbrev encParamPair (F : PrimeOrderGroupFamily) {A B : NoiseParam F → Type}
    (encA : ∀ p, A p ↪ List Bool) (encB : ∀ p, B p ↪ List Bool) :
    ParamInput F (fun p => A p × B p) ↪ List Bool :=
  encParamInput F (fun p => A p × B p) fun p => encProd (encA p) (encB p)

/-- Encoding of `(param, m)` with framed `encNoiseParam F` followed by unary `m` (`encUnary`). -/
abbrev encParamCount (F : PrimeOrderGroupFamily) : (NoiseParam F × ℕ) ↪ List Bool :=
  encProd (encNoiseParam F) encUnary

/-- Encoding of `(param, word)` with framed `encNoiseParam F` followed by raw `encBits`. -/
abbrev encParamBits (F : PrimeOrderGroupFamily) : (NoiseParam F × List Bool) ↪ List Bool :=
  encProd (encNoiseParam F) encBits

/-- Encoding of `(param, (k, pt, ad, n))` for static-key AEAD encryption: framed `encNoiseParam F`
followed by right-nested `encProd` of `encK`, `familyEncG F`, `encD`, and binary nonce `encNat`. -/
abbrev encParamAEADStaticIn (F : PrimeOrderGroupFamily) {K D : NoiseParam F → Type}
    (encK : ∀ p, K p ↪ List Bool) (encD : ∀ p, D p ↪ List Bool) :
    ParamInput F (fun p => K p × F.Carrier p.desc × D p × ℕ) ↪ List Bool :=
  encParamInput F (fun p => K p × F.Carrier p.desc × D p × ℕ) fun p =>
    encProd (encK p) (encProd (familyEncG F p) (encProd (encD p) encNat))

/-- Encoding of `(param, (k, ad, n))` for empty-payload AEAD encryption: framed `encNoiseParam F`
followed by right-nested `encProd` of `encK`, `encD`, and binary nonce `encNat`. -/
abbrev encParamAEADEmptyIn (F : PrimeOrderGroupFamily) {K D : NoiseParam F → Type}
    (encK : ∀ p, K p ↪ List Bool) (encD : ∀ p, D p ↪ List Bool) :
    ParamInput F (fun p => K p × D p × ℕ) ↪ List Bool :=
  encParamInput F (fun p => K p × D p × ℕ) fun p =>
    encProd (encK p) (encProd (encD p) encNat)

/-- Uniform fair-coin scalar sampler over `F : PrimeOrderGroupFamily`: casts `F.sampleExp n d`
modulo `F.order d`, staying within statistical distance `1 / 2 ^ n` of exact uniform on
`ZMod (F.order d)`. -/
@[expose] noncomputable def familySampleExp (F : PrimeOrderGroupFamily) (p : NoiseParam F) :
    ProbComp (ZMod (F.order p.desc)) :=
  (Nat.cast : ℕ → ZMod (F.order p.desc)) <$> F.sampleExp p.secParam p.desc

/-- `familySampleExp F` is uniform strict-PPT over `(1^n, d)` (`encNoiseParam F`). -/
theorem isPPTOn_familySampleExp (F : PrimeOrderGroupFamily) :
    IsPPTOn (encNoiseParam F) encBits
      (fun p => familyEncExp F p <$> familySampleExp F p) := by
  have hS : IsPPTOn (encNoiseParam F) encNat (fun p => F.sampleExp p.secParam p.desc) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hmod : ComputableInPolyTime (fun x : NoiseParam F × ℕ => encNat (x.2 % F.order x.1.desc))
      (encProd (encNoiseParam F) encNat) encBits := by
    have hrem : ComputableInPolyTime (fun x : NoiseParam F × ℕ => x.2 % F.order x.1.desc)
        (encProd (encNoiseParam F) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _)
        (F.computableInPolyTime_order.comp
          (encNoiseParam_desc_polyTime F (ComputableInPolyTime.fst _ _)))
    exact hrem.of_enc_eq fun _ => rfl
  refine (hS.map_with (f := fun p m => encNat (m % F.order p.desc)) hmod).congr fun p => ?_
  simp only [familySampleExp, familyEncExp, Function.Embedding.coeFn_mk, ProbComp.eval_map,
    PMF.map_comp, Function.comp_def, ZMod.val_natCast]

/-- `familySampleExp F p` is within statistical distance `1 / 2 ^ p.secParam` of exact uniform on
`ZMod (F.order p.desc)`. -/
theorem closeTo_uniform_familySampleExp (F : PrimeOrderGroupFamily) (p : NoiseParam F) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order p.desc)))
      (ProbComp.eval (familySampleExp F p)) (1 / 2 ^ p.secParam : ℝ≥0) := by
  simpa only [familySampleExp, ProbComp.eval_map] using
    F.closeTo_uniform_sampleExp p.secParam p.desc

/-- Uniform `(1^n, d)` encoding and primitive-PPT family context for a family of
`NoiseCompilerScheme`s over a `PrimeOrderGroupFamily` `F`. Group operations, scalar multiplication,
and approximate uniform exponent sampling (`familySampleExp F`) are supplied directly by `F`. -/
structure NoiseCompilerFamilyCtx (F : PrimeOrderGroupFamily) where
  /-- Parameter-indexed symmetric key space `K`. -/
  K : NoiseParam F → Type
  /-- Parameter-indexed handshake digest space `D`. -/
  D : NoiseParam F → Type
  /-- Parameter-indexed pre-shared key space `PSK`. -/
  PSK : NoiseParam F → Type
  /-- Parameter-indexed static-key ciphertext space `CTStatic`. -/
  CTStatic : NoiseParam F → Type
  /-- Parameter-indexed empty-payload ciphertext space `CTEmpty`. -/
  CTEmpty : NoiseParam F → Type
  /-- Finiteness of `K p`. -/
  [fintypeK : ∀ p, Fintype (K p)]
  /-- Nonemptiness of `K p`. -/
  [nonemptyK : ∀ p, Nonempty (K p)]
  /-- Decidable equality on `K p`. -/
  [decEqK : ∀ p, DecidableEq (K p)]
  /-- Finiteness of `D p`. -/
  [fintypeD : ∀ p, Fintype (D p)]
  /-- Nonemptiness of `D p`. -/
  [nonemptyD : ∀ p, Nonempty (D p)]
  /-- Decidable equality on `D p`. -/
  [decEqD : ∀ p, DecidableEq (D p)]
  /-- Finiteness of `PSK p`. -/
  [fintypePSK : ∀ p, Fintype (PSK p)]
  /-- Nonemptiness of `PSK p`. -/
  [nonemptyPSK : ∀ p, Nonempty (PSK p)]
  /-- Decidable equality on `PSK p`. -/
  [decEqPSK : ∀ p, DecidableEq (PSK p)]
  /-- Parameter-indexed algebraic Noise compiler primitive suite over `F.Carrier p.desc`. -/
  scheme : ∀ p : NoiseParam F,
    NoiseCompilerScheme (F.Carrier p.desc) (F.order p.desc)
      (K p) (D p) (PSK p) (CTStatic p) (CTEmpty p)
  /-- Each scheme uses the family's canonical generator `F.generator p.desc`. -/
  generator_eq : ∀ p : NoiseParam F, (scheme p).g = F.generator p.desc
  /-- Encoding of symmetric keys at parameter `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of handshake digests at parameter `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of pre-shared keys at parameter `p`. -/
  encPSK : ∀ p, PSK p ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts at parameter `p`. -/
  encS : ∀ p, CTStatic p ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts at parameter `p`. -/
  encE : ∀ p, CTEmpty p ↪ List Bool
  /-- Uniform poly-time initial chaining key `initChainingKey`. -/
  hInitCK : ComputableInPolyTime (fun p => encK p (scheme p).initChainingKey)
    (encNoiseParam F) encBits
  /-- Uniform poly-time initial handshake hash `initHash`. -/
  hInitHash : ComputableInPolyTime (fun p => encD p (scheme p).initHash)
    (encNoiseParam F) encBits
  /-- Uniform poly-time empty-payload hashing flag `hashEmptyPlainPayload`. -/
  hHashEmptyFlag : ComputableInPolyTime (fun p => (scheme p).hashEmptyPlainPayload)
    (encNoiseParam F) encBool
  /-- Uniform strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn (encNoiseParam F) encBits (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform strict-PPT uniform digest sampler. -/
  hUnifD : IsPPTOn (encNoiseParam F) encBits (fun p => encD p <$> ProbComp.uniform (D p))
  /-- Uniform strict-PPT uniform PSK sampler. -/
  hUnifPSK : IsPPTOn (encNoiseParam F) encBits (fun p => encPSK p <$> ProbComp.uniform (PSK p))
  /-- Uniform poly-time `hkdf2`. -/
  hHkdf2 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.desc) =>
      let r := (scheme x.param).hkdf2 x.val.1 x.val.2
      (encK x.param r.1, encK x.param r.2))
    (encParamPair F encK (familyEncG F)) encBitsPair
  /-- Uniform poly-time `hkdf3`. -/
  hHkdf3 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × PSK p) =>
      let r := (scheme x.param).hkdf3 x.val.1 x.val.2
      (encK x.param r.1, encD x.param r.2.1, encK x.param r.2.2))
    (encParamPair F encK encPSK) encBitsTriple
  /-- Uniform poly-time `splitOp`. -/
  hSplitOp : ComputableInPolyTime
    (fun x : ParamInput F K =>
      let r := (scheme x.param).splitOp x.val
      (encK x.param r.1, encK x.param r.2))
    (encParamInput F K encK) encBitsPair
  /-- Uniform poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × F.Carrier p.desc) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeGroup x.val.2)))
    (encParamPair F encD (familyEncG F)) encBits
  /-- Uniform poly-time `mixHashOp` on encoded digests. -/
  hMixHashD : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × D p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeDigest x.val.2)))
    (encParamPair F encD encD) encBits
  /-- Uniform poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTStatic p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeCTStatic x.val.2)))
    (encParamPair F encD encS) encBits
  /-- Uniform poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTEmpty p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeCTEmpty x.val.2)))
    (encParamPair F encD encE) encBits
  /-- Uniform poly-time `mixHashOp` on the empty byte string `[]`. -/
  hMixHashEmpty : ComputableInPolyTime
    (fun x : ParamInput F D => encD x.param ((scheme x.param).mixHashOp x.val []))
    (encParamInput F D encD) encBits
  /-- Uniform poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.desc × D p × ℕ) =>
      encS x.param ((scheme x.param).aeadStatic.encrypt x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (encParamAEADStaticIn F encK encD) encBits
  /-- Uniform poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p × ℕ) =>
      encE x.param ((scheme x.param).aeadEmpty.encrypt x.val.1 () x.val.2.1 x.val.2.2))
    (encParamAEADEmptyIn F encK encD) encBits

attribute [instance] NoiseCompilerFamilyCtx.fintypeK NoiseCompilerFamilyCtx.nonemptyK
  NoiseCompilerFamilyCtx.decEqK NoiseCompilerFamilyCtx.fintypeD NoiseCompilerFamilyCtx.nonemptyD
  NoiseCompilerFamilyCtx.decEqD NoiseCompilerFamilyCtx.fintypePSK
  NoiseCompilerFamilyCtx.nonemptyPSK NoiseCompilerFamilyCtx.decEqPSK

/-- Encoded peer group-element pair `(X, Y)` at `p`. -/
abbrev encGroupPair (F : PrimeOrderGroupFamily) (p : NoiseParam F) :=
  encProd (familyEncG F p) (familyEncG F p)

/-- Encoded four-scalar tuple `(s_i, s_r, e_i, e_r)` at `p`: right-nested `encProd` of four
`familyEncExp F p` binary residues. -/
abbrev encFourExp (F : PrimeOrderGroupFamily) (p : NoiseParam F) :=
  encProd (familyEncExp F p)
    (encProd (familyEncExp F p) (encProd (familyEncExp F p) (familyEncExp F p)))

/-- Encoded KCI phase-1 output `(e_a, st₁)` at `p`: framed `familyEncExp F p` followed by
`encSt₁ p`. -/
abbrev encKCIPhase1Out (F : PrimeOrderGroupFamily) {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) (p : NoiseParam F) :=
  encProd (familyEncExp F p) (encSt₁ p)

/-- Encoded DH-anchor input constructor argument `(X, Y, Z, ctxVal)` at `p`: right-nested
`encProd` framing the three group elements followed by `encCtx p`. -/
abbrev encDHInputsArgs (F : PrimeOrderGroupFamily) {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool) (p : NoiseParam F) :=
  encProd (familyEncG F p) (encProd (familyEncG F p) (encProd (familyEncG F p) (encCtx p)))

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding choose output `(S₀, S₁, st)` at `p`:
right-nested `encProd` framing both candidate static keys followed by `encSt p`. -/
abbrev encIKChooseOut (F : PrimeOrderGroupFamily) {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (p : NoiseParam F) :=
  encProd (familyEncG F p) (encProd (familyEncG F p) (encSt p))

namespace NoiseCompilerFamilyCtx

section EncAbbrevs

variable {F : PrimeOrderGroupFamily} (ctx : NoiseCompilerFamilyCtx F)

/-- Encoded transport key pair `(k₁, k₂)` at parameter `p`: framed `ctx.encK p` followed by
unframed `ctx.encK p`. -/
abbrev encKeyPair (p : NoiseParam F) := encProd (ctx.encK p) (ctx.encK p)

/-- Wire-message list (transcript) encoding at `p`: framed `encList` of `encCompiledMessage`. -/
abbrev encTranscript (p : NoiseParam F) :=
  encList (encCompiledMessage (familyEncG F p) (ctx.encS p) (ctx.encE p))

/-- Override triple encoding `(ck, th, ek)` at `p`: right-nested `encProd` of `encK`, `encD`,
`encK`. -/
abbrev encOverride (p : NoiseParam F) :=
  encProd (ctx.encK p) (encProd (ctx.encD p) (ctx.encK p))

/-- Symmetric-state encoding at `p`. -/
abbrev encSym (p : NoiseParam F) := encCompilerSymmetricState (ctx.encK p) (ctx.encD p)

/-- DH-input bundle encoding at `p`. -/
abbrev encInp (p : NoiseParam F) := encHandshakeDHInputs (familyEncG F p) (ctx.encPSK p)

/-- Forward-secrecy view encoding at `p`. -/
abbrev encFSView (p : NoiseParam F) :=
  encNoiseFSView (familyEncExp F p) (familyEncG F p) (ctx.encK p) (ctx.encD p) (ctx.encPSK p)
    (ctx.encS p) (ctx.encE p)

/-- DH-assumption-free PSK view encoding at `p`. -/
abbrev encPSKView (p : NoiseParam F) :=
  encNoisePSKView (familyEncExp F p) (familyEncG F p) (ctx.encK p) (ctx.encD p) (ctx.encS p)
    (ctx.encE p)

/-- Encoded handshake output `(transcript, handshakeHash, (k₁, k₂))` at `p`: right-nested
`encProd` framing transcript, digest, and transport key pair. -/
abbrev encTranscriptOut (p : NoiseParam F) :=
  encProd (ctx.encTranscript p) (encProd (ctx.encD p) (ctx.encKeyPair p))

/-- Encoded suffix-stage adversary input `(ctxVal, transcript, handshakeHash, (k₁, k₂))` at `p`:
framed `encCtx p` followed by `ctx.encTranscriptOut p`. -/
abbrev encStageView {Ctx : NoiseParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : NoiseParam F) :=
  encProd (encCtx p) (ctx.encTranscriptOut p)

/-- Encoded Forward-Secrecy context `(s_i, s_r, psk)` at `p`: right-nested `encProd` framing both
static scalars followed by `ctx.encPSK p`. -/
abbrev encFSCtx (p : NoiseParam F) :=
  encProd (familyEncExp F p) (encProd (familyEncExp F p) (ctx.encPSK p))

/-- Encoded KCI phase-1 input `(S_peer, E_peer, s_comp, psk)` at `p`: right-nested `encProd`
framing both peer group elements and the compromised static scalar followed by `ctx.encPSK p`. -/
abbrev encKCIPhase1In (p : NoiseParam F) :=
  encProd (familyEncG F p)
    (encProd (familyEncG F p) (encProd (familyEncExp F p) (ctx.encPSK p)))

/-- Encoded KCI context `(s_comp, psk, e_a, st₁)` at `p`: right-nested `encProd` framing the
compromised static scalar, `psk`, adversary ephemeral scalar, and phase-1 state `encSt₁ p`. -/
abbrev encKCICtx {St₁ : NoiseParam F → Type} (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (p : NoiseParam F) :=
  encProd (familyEncExp F p) (encProd (ctx.encPSK p) (encProd (familyEncExp F p) (encSt₁ p)))

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding guess input `(st, E_i, ct_s)` at `p`:
right-nested `encProd` framing `encSt p` and `E_i` followed by `ctx.encS p`. -/
abbrev encIKGuessIn {St : NoiseParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : NoiseParam F) :=
  encProd (encSt p) (encProd (familyEncG F p) (ctx.encS p))

/-- Encoded `ikInitStaticToAEADChoose` output `(s0, s1, ad, (st, E_i))` at `p`: right-nested
`encProd` of both candidate static keys, digest `ad`, and pair `(st, E_i)`. -/
abbrev encIKAEADChooseOut {St : NoiseParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : NoiseParam F) :=
  encProd (familyEncG F p)
    (encProd (familyEncG F p) (encProd (ctx.encD p) (encProd (encSt p) (familyEncG F p))))

/-- Encoded `ikInitStaticToAEADGuess` input `((st, E_i), ct_s)` at `p`: framed `(st, E_i)` pair
followed by `ctx.encS p`. -/
abbrev encIKAEADGuessIn {St : NoiseParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : NoiseParam F) :=
  encProd (encProd (encSt p) (familyEncG F p)) (ctx.encS p)

/-- Encoded `evalPatternWith` input `(captureIdx, cutStart, inp, overrides)` at `p`: right-nested
`encProd` framing binary `captureIdx`, binary `cutStart`, `ctx.encInp p`, and
`encList (ctx.encOverride p)`. -/
abbrev encEvalWithIn (p : NoiseParam F) :=
  encProd encNat (encProd encNat (encProd (ctx.encInp p) (encList (ctx.encOverride p))))

/-- Encoded `evalPatternWith` output `(transcript, sym, capturedCK)` at `p`: right-nested
`encProd` framing `ctx.encTranscript p`, `ctx.encSym p`, and `ctx.encK p`. -/
abbrev encEvalWithOut (p : NoiseParam F) :=
  encProd (ctx.encTranscript p) (encProd (ctx.encSym p) (ctx.encK p))

/-- Encoded `evalPattern` output `(transcript, sym)` at `p`: framed `ctx.encTranscript p`
followed by `ctx.encSym p`. -/
abbrev encEvalOut (p : NoiseParam F) := encProd (ctx.encTranscript p) (ctx.encSym p)

end EncAbbrevs

/-! ### 3. Word-level bridge, dependent bind combinators, and evaluator certificates -/

section EvaluatorCerts

variable {F : PrimeOrderGroupFamily} (ctx : NoiseCompilerFamilyCtx F)

private theorem paramInput_param {β : NoiseParam F → Type} {encβ : ∀ p, β p ↪ List Bool} :
    ComputableInPolyTime (ParamInput.param (F := F) (β := β))
      (encParamInput F β encβ) (encNoiseParam F) :=
  encParamInput_param_polyTime F β encβ ComputableInPolyTime.id'

private theorem paramInput_val {β : NoiseParam F → Type} {encβ : ∀ p, β p ↪ List Bool} :
    ComputableInPolyTime (fun x : ParamInput F β => encβ x.param x.val)
      (encParamInput F β encβ) encBits :=
  encParamInput_val_polyTime F β encβ ComputableInPolyTime.id'

private theorem paramInput_mk {α : Type} {enc : α ↪ List Bool}
    {β : NoiseParam F → Type} {encβ : ∀ p, β p ↪ List Bool}
    {p : α → NoiseParam F} {v : (a : α) → β (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hv : ComputableInPolyTime (fun a => encβ (p a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => (⟨p a, v a⟩ : ParamInput F β)) enc
      (encParamInput F β encβ) :=
  encParamInput_mk_polyTime F β encβ hp hv

private theorem encOption_eq_map_bits {α : Type} (e : α ↪ List Bool) (ox : Option α) :
    encOption e ox = encOption encBits (ox.map e) := by
  cases ox <;> rfl

private def mapSym (p : NoiseParam F) (st : CompilerSymmetricState (ctx.K p) (ctx.D p)) :
    CompilerSymmetricState (List Bool) (List Bool) :=
  ⟨⟨ctx.encK p st.core.chainingKey, ctx.encD p st.core.handshakeHash⟩,
    st.cipherKey.map (ctx.encK p), st.nonce⟩

private def mapInp (p : NoiseParam F) (inp : HandshakeDHInputs (F.Carrier p.desc) (ctx.PSK p)) :
    HandshakeDHInputs (List Bool) (List Bool) :=
  ⟨F.encode p.desc inp.sIPub, F.encode p.desc inp.sRPub, F.encode p.desc inp.eIPub,
    F.encode p.desc inp.eRPub, F.encode p.desc inp.dhEE, F.encode p.desc inp.dhES,
    F.encode p.desc inp.dhSE, F.encode p.desc inp.dhSS, ctx.encPSK p inp.psk⟩

private def mapWT (p : NoiseParam F) (wt : WireToken (F.Carrier p.desc) (ctx.CTStatic p)) :
    WireToken (List Bool) (List Bool) :=
  match wt with
  | .ephemeral pk => .ephemeral (F.encode p.desc pk)
  | .staticPlain pk => .staticPlain (F.encode p.desc pk)
  | .staticCipher ct => .staticCipher (ctx.encS p ct)

private def mapMsg (p : NoiseParam F)
    (m : CompiledMessage (F.Carrier p.desc) (ctx.CTStatic p) (ctx.CTEmpty p)) :
    CompiledMessage (List Bool) (List Bool) (List Bool) :=
  ⟨m.wireTokens.map (ctx.mapWT p), m.payload.map (ctx.encE p)⟩

private def mapAcc (p : NoiseParam F)
    (acc : EvalAcc (F.Carrier p.desc) (ctx.K p) (ctx.D p) (ctx.CTStatic p)) :
    EvalAcc (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨ctx.mapSym p acc.sym, acc.mixIdx, ctx.encK p acc.capturedCK,
    acc.wireRev.map (ctx.mapWT p)⟩

private def mapOv (p : NoiseParam F) (ov : ctx.K p × ctx.D p × ctx.K p) :
    List Bool × List Bool × List Bool :=
  (ctx.encK p ov.1, ctx.encD p ov.2.1, ctx.encK p ov.2.2)

private abbrev encSymW := encCompilerSymmetricState encBits encBits
private abbrev encInpW := encHandshakeDHInputs encBits encBits
private abbrev encWTW := encWireToken encBits encBits
private abbrev encMsgW := encCompiledMessage encBits encBits encBits
private abbrev encTrW := encList encMsgW
private abbrev encAccW := encEvalAcc encBits encBits encBits encBits

private theorem encSym_eq_mapSym (p : NoiseParam F)
    (st : CompilerSymmetricState (ctx.K p) (ctx.D p)) :
    ctx.encSym p st = encSymW (ctx.mapSym p st) := by
  rcases st with ⟨⟨ck, hh⟩, ock, n⟩
  cases ock <;> rfl

private theorem encInp_eq_mapInp (p : NoiseParam F)
    (inp : HandshakeDHInputs (F.Carrier p.desc) (ctx.PSK p)) :
    ctx.encInp p inp = encInpW (ctx.mapInp p inp) := rfl

private theorem encWT_eq_mapWT (p : NoiseParam F)
    (wt : WireToken (F.Carrier p.desc) (ctx.CTStatic p)) :
    encWireToken (familyEncG F p) (ctx.encS p) wt = encWTW (ctx.mapWT p wt) := by
  cases wt <;> rfl

private theorem encMsg_eq_mapMsg (p : NoiseParam F)
    (m : CompiledMessage (F.Carrier p.desc) (ctx.CTStatic p) (ctx.CTEmpty p)) :
    encCompiledMessage (familyEncG F p) (ctx.encS p) (ctx.encE p) m = encMsgW (ctx.mapMsg p m) := by
  simp only [encCompiledMessage_apply, encCompiledMessageFields, mapMsg, encProd_apply]
  rw [encList_eq_encList_bits_map _ m.wireTokens, encList_eq_encList_bits_map encWTW, List.map_map,
    encOption_eq_map_bits]
  congr 3
  exact List.map_congr_left fun wt _ => ctx.encWT_eq_mapWT p wt

private theorem encTranscript_eq_mapMsg (p : NoiseParam F)
    (tr : List (CompiledMessage (F.Carrier p.desc) (ctx.CTStatic p) (ctx.CTEmpty p))) :
    ctx.encTranscript p tr = encTrW (tr.map (ctx.mapMsg p)) := by
  rw [encList_eq_encList_bits_map _ tr, encList_eq_encList_bits_map encMsgW, List.map_map]
  congr 1
  exact List.map_congr_left fun m _ => ctx.encMsg_eq_mapMsg p m

private theorem encOvList_eq_mapOv (p : NoiseParam F)
    (ov : List (ctx.K p × ctx.D p × ctx.K p)) :
    encList (ctx.encOverride p) ov = encList encBitsTriple (ov.map (ctx.mapOv p)) := by
  rw [encList_eq_encList_bits_map _ ov, encList_eq_encList_bits_map encBitsTriple, List.map_map]
  rfl

private theorem sym_ck {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => ctx.encK (p a) (st a).core.chainingKey) enc encBits :=
  encCompilerCoreState_chainingKey_polyTime encBits encBits
    (encCompilerSymmetricState_core_polyTime encBits encBits h)

private theorem sym_hh {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => ctx.encD (p a) (st a).core.handshakeHash) enc encBits :=
  encCompilerCoreState_handshakeHash_polyTime encBits encBits
    (encCompilerSymmetricState_core_polyTime encBits encBits h)

private theorem sym_cipherKey {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => (st a).cipherKey.map (ctx.encK (p a))) enc (encOption encBits) :=
  encCompilerSymmetricState_cipherKey_polyTime encBits encBits h

private theorem sym_nonce {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => (st a).nonce) enc encNat :=
  encCompilerSymmetricState_nonce_polyTime encBits encBits h

private theorem sym_mk {α : Type} {enc : α ↪ List Bool}
    {ck hh : α → List Bool} {ock : α → Option (List Bool)} {n : α → ℕ}
    (hck : ComputableInPolyTime ck enc encBits)
    (hhh : ComputableInPolyTime hh enc encBits)
    (hock : ComputableInPolyTime ock enc (encOption encBits))
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => (⟨⟨ck a, hh a⟩, ock a, n a⟩ : CompilerSymmetricState (List Bool) (List Bool)))
      enc encSymW :=
  encCompilerSymmetricState_mk_polyTime encBits encBits
    (encCompilerCoreState_mk_polyTime encBits encBits hck hhh) hock hn

private theorem acc_sym {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => ctx.mapSym (p a) (acc a).sym) enc encSymW :=
  encEvalAcc_sym_polyTime encBits encBits encBits encBits h

private theorem acc_mixIdx {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => (acc a).mixIdx) enc encNat :=
  encEvalAcc_mixIdx_polyTime encBits encBits encBits encBits h

private theorem acc_capturedCK {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => ctx.encK (p a) (acc a).capturedCK) enc encBits :=
  encEvalAcc_capturedCK_polyTime encBits encBits encBits encBits h

private theorem acc_wireRev {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => (acc a).wireRev.map (ctx.mapWT (p a))) enc (encList encWTW) :=
  encEvalAcc_wireRev_polyTime encBits encBits encBits encBits h

private theorem acc_mk {α : Type} {enc : α ↪ List Bool}
    {sym : α → CompilerSymmetricState (List Bool) (List Bool)} {idx : α → ℕ}
    {cap : α → List Bool} {wr : α → List (WireToken (List Bool) (List Bool))}
    (hsym : ComputableInPolyTime sym enc encSymW)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hcap : ComputableInPolyTime cap enc encBits)
    (hwr : ComputableInPolyTime wr enc (encList encWTW)) :
    ComputableInPolyTime (fun a => (⟨sym a, idx a, cap a, wr a⟩ : EvalAcc _ _ _ _)) enc encAccW :=
  encEvalAcc_mk_polyTime encBits encBits encBits encBits hsym hidx hcap hwr

private theorem computable_packProdWord {α : Type} (encIn : α ↪ List Bool) :
    ComputableInPolyTime (fun pair : α × List Bool => encProd encIn encBits (pair.1, pair.2))
      (encProd encIn encBits) encBits :=
  (ComputableInPolyTime.id' (encIn := encProd encIn encBits)).of_enc_eq fun _ => rfl

private theorem isPPTOn_bind_dep {α γ : Type} {β : α → Type}
    {encIn : α ↪ List Bool} {encβ : ∀ a, β a ↪ List Bool} {encOut : γ ↪ List Bool}
    {prog : (a : α) → ProbComp (β a)} {cont : (a : α) → β a → ProbComp γ}
    (hprog : IsPPTOn encIn encBits (fun a => encβ a <$> prog a))
    (hcont : IsPPTOn (encSigma encIn encβ) encOut (fun x => cont x.1 x.2)) :
    IsPPTOn encIn encOut (fun a => prog a >>= cont a) := by
  have hpair : IsPPTOn encIn (encSigma encIn encβ) (fun a => Sigma.mk a <$> prog a) :=
    (hprog.map_with (f := fun a w => encProd encIn encBits (a, w))
      (computable_packProdWord encIn)).congr_enc id (fun _ => rfl) fun a => by
        simp only [id_eq, ProbComp.eval_map, PMF.map_comp, Function.comp_def, encSigma_apply,
          encProd_apply, encBits_apply]
  simpa only [bind_map_left] using hpair.bind hcont

private theorem isOraclePPTOn_bind_dep {Op α γ : Type} {β : α → Type}
    [DecidableEq Op]
    {encIn : α ↪ List Bool} {encβ : ∀ a, β a ↪ List Bool} {encOut : γ ↪ List Bool}
    {prog : (a : α) → FunctionOracleComp Op (β a)}
    {cont : (a : α) → β a → FunctionOracleComp Op γ}
    (hprog : IsOraclePPTOn encIn encBits (fun a => encβ a <$> prog a))
    (hcont : IsOraclePPTOn (encSigma encIn encβ) encOut (fun x => cont x.1 x.2)) :
    IsOraclePPTOn encIn encOut (fun a => prog a >>= cont a) := by
  have hpair : IsOraclePPTOn encIn (encSigma encIn encβ) (fun a => Sigma.mk a <$> prog a) := by
    refine (hprog.map_with (f := fun a w => encProd encIn encBits (a, w))
      (computable_packProdWord encIn)).congr_enc id (fun _ => rfl) fun a State oracle s => ?_
    simp only [id_eq, ProbOracleComp.runWith_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨b, st⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, id_eq, encSigma_apply, encProd_apply,
      encBits_apply]
  simpa only [bind_map_left] using hpair.bind hcont

private theorem isOraclePPTOn_queryWord_dep {Op α : Type} {Q R : α → Type}
    [DecidableEq Op] [Finite Op] {encIn : α ↪ List Bool} {opEncoding : Op ↪ List Bool}
    {encR : ∀ a, R a ↪ List Bool}
    (c : ∀ a, OracleCodec Op (Q a) fun _ => R a) (q : ∀ a, Q a)
    (replyCap : α → ℕ) (decR : ∀ a, List Bool → R a)
    (hEncQ : ComputableInPolyTime (fun a => (c a).encodeQuery (q a))
      encIn (encProd opEncoding encBits))
    (hCap : ComputableInPolyTime replyCap encIn encUnary)
    (hDecR : ComputableInPolyTime (fun p : α × List Bool => encR p.1 (decR p.1 p.2))
      (encProd encIn encBits) encBits) :
    IsOraclePPTOn encIn encBits
      (fun a => encR a <$> (c a).queryWord (fun _ => replyCap a) (fun _ => decR a) (q a)) := by
  simpa only [OracleCodec.queryWord, Functor.map_map, Function.comp_def] using
    (IsOraclePPTOn.query_take_with hEncQ.fst' hEncQ.snd' hCap).map_with
      (f := fun a w => encR a (decR a w)) hDecR

private theorem isOraclePPTOn_bindQueryWord {Op α γ : Type} [DecidableEq Op] [Finite Op]
    {Q R : NoiseParam F → Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {encQ : ∀ p, Q p ↪ List Bool} {encR : ∀ p, R p ↪ List Bool}
    (opEncoding : Op ↪ List Bool) {param : α → NoiseParam F}
    (c : ∀ p, OracleCodec Op (Q p) fun _ => R p)
    {q : (a : α) → Q (param a)} {replyCap : NoiseParam F → ℕ}
    {decR : ∀ p, List Bool → R p} {cont : (a : α) → R (param a) → FunctionOracleComp Op γ}
    (hp : ComputableInPolyTime param encIn (encNoiseParam F))
    (hq : ComputableInPolyTime (fun a => encQ (param a) (q a)) encIn encBits)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary)
    (hDecR : ComputableInPolyTime (fun x : NoiseParam F × List Bool => encR x.1 (decR x.1 x.2))
      (encParamBits F) encBits)
    (hcont : IsOraclePPTOn (encSigma encIn (fun a => encR (param a))) encOut
      (fun x => cont x.1 x.2)) :
    IsOraclePPTOn encIn encOut (fun a =>
      (c (param a)).queryWord (fun _ => replyCap (param a)) (fun _ => decR (param a)) (q a) >>=
        cont a) :=
  isOraclePPTOn_bind_dep (encβ := fun a => encR (param a))
    (isOraclePPTOn_queryWord_dep (opEncoding := opEncoding) (encR := fun a => encR (param a))
      (fun a => c (param a)) q (fun a => replyCap (param a)) (fun a => decR (param a))
      (hEncQ.comp (paramInput_mk hp hq)) (hReplyCap.comp hp)
      (hDecR.comp ((hp.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
    hcont

private theorem ddhInput_param (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.DDHInput => (⟨x.secParam, x.groupParameters⟩ : NoiseParam F))
      F.encDDHInput (encNoiseParam F) :=
  encNoiseParam_mk_polyTime F (F.encDDHInput_secParam_polyTime .id')
    (F.encDDHInput_groupParameters_polyTime .id')

private theorem computable_sigmaSnd_word {α : Type} {β : α → Type}
    (encIn : α ↪ List Bool) (encβ : ∀ a, β a ↪ List Bool) :
    ComputableInPolyTime (fun x : Σ a, β a => encβ x.1 x.2) (encSigma encIn encβ) encBits :=
  (ComputableInPolyTime.sigmaView encIn encBits (fun a b => encβ a b) fun _ _ => rfl).snd'

private abbrev TwoExpState (F : PrimeOrderGroupFamily) :=
  Σ x : Σ p : NoiseParam F, ZMod (F.order p.desc), ZMod (F.order x.1.desc)

private abbrev encTwoExpState (F : PrimeOrderGroupFamily) : TwoExpState F ↪ List Bool :=
  encSigma (encSigma (encNoiseParam F) (familyEncExp F)) (fun x => familyEncExp F x.1)

private theorem twoExpState_param :
    ComputableInPolyTime (fun x : TwoExpState F => x.1.1) (encTwoExpState F) (encNoiseParam F) :=
  (ComputableInPolyTime.sigmaFst (encNoiseParam F) (familyEncExp F)).comp
    (ComputableInPolyTime.sigmaFst (encSigma (encNoiseParam F) (familyEncExp F))
      (fun x => familyEncExp F x.1))

private theorem twoExpState_fst :
    ComputableInPolyTime (fun x : TwoExpState F => familyEncExp F x.1.1 x.1.2)
      (encTwoExpState F) encBits :=
  (computable_sigmaSnd_word (encNoiseParam F) (familyEncExp F)).comp
    (ComputableInPolyTime.sigmaFst (encSigma (encNoiseParam F) (familyEncExp F))
      (fun x => familyEncExp F x.1))

private theorem twoExpState_snd :
    ComputableInPolyTime (fun x : TwoExpState F => familyEncExp F x.1.1 x.2)
      (encTwoExpState F) encBits :=
  computable_sigmaSnd_word (encSigma (encNoiseParam F) (familyEncExp F))
    (fun x => familyEncExp F x.1)

private theorem isPPTOn_bind2Exp {γ : Type} {encOut : γ ↪ List Bool}
    {cont : ∀ p : NoiseParam F, ZMod (F.order p.desc) → ZMod (F.order p.desc) → ProbComp γ}
    (hcont : IsPPTOn (encTwoExpState F) encOut (fun x => cont x.1.1 x.1.2 x.2)) :
    IsPPTOn (encNoiseParam F) encOut (fun p => do
      let a ← familySampleExp F p
      let b ← familySampleExp F p
      cont p a b) :=
  isPPTOn_bind_dep (encβ := familyEncExp F) (isPPTOn_familySampleExp F)
    (isPPTOn_bind_dep
      (encβ := fun x : Σ p : NoiseParam F, ZMod (F.order p.desc) => familyEncExp F x.1)
      ((isPPTOn_familySampleExp F).preprocess (ComputableInPolyTime.sigmaFst _ _)) hcont)

private theorem isOraclePPTOn_bind2Exp {Op γ : Type} [DecidableEq Op] [Finite Op]
    {encOut : γ ↪ List Bool}
    {cont : ∀ p : NoiseParam F, ZMod (F.order p.desc) → ZMod (F.order p.desc) →
      FunctionOracleComp Op γ}
    (hcont : IsOraclePPTOn (encTwoExpState F) encOut (fun x => cont x.1.1 x.1.2 x.2)) :
    IsOraclePPTOn (encNoiseParam F) encOut (fun p => do
      let a ← ProbOracleComp.sample (familySampleExp F p)
      let b ← ProbOracleComp.sample (familySampleExp F p)
      cont p a b) :=
  isOraclePPTOn_bind_dep (encβ := familyEncExp F)
    (by simpa only [ProbOracleComp.sample_map] using (isPPTOn_familySampleExp F).isOraclePPTOn)
    (isOraclePPTOn_bind_dep
      (encβ := fun x : Σ p : NoiseParam F, ZMod (F.order p.desc) => familyEncExp F x.1)
      (by simpa only [ProbOracleComp.sample_map] using
        ((isPPTOn_familySampleExp F).preprocess (ComputableInPolyTime.sigmaFst _ _)).isOraclePPTOn)
      hcont)

private abbrev ThreeExpState (F : PrimeOrderGroupFamily) :=
  Σ x : TwoExpState F, ZMod (F.order x.1.1.desc)

private abbrev FourExpState (F : PrimeOrderGroupFamily) :=
  Σ x : ThreeExpState F, ZMod (F.order x.1.1.1.desc)

private abbrev encThreeExpState (F : PrimeOrderGroupFamily) : ThreeExpState F ↪ List Bool :=
  encSigma (encTwoExpState F) (fun x => familyEncExp F x.1.1)

private abbrev encFourExpState (F : PrimeOrderGroupFamily) : FourExpState F ↪ List Bool :=
  encSigma (encThreeExpState F) (fun x => familyEncExp F x.1.1.1)

private theorem fourExpState_param :
    ComputableInPolyTime (fun x : FourExpState F => x.1.1.1.1)
      (encFourExpState F) (encNoiseParam F) :=
  (twoExpState_param (F := F)).comp
    ((ComputableInPolyTime.sigmaFst (encTwoExpState F) _).comp
      (ComputableInPolyTime.sigmaFst (encThreeExpState F) _))

private theorem fourExpState_sI :
    ComputableInPolyTime (fun x : FourExpState F => familyEncExp F x.1.1.1.1 x.1.1.1.2)
      (encFourExpState F) encBits :=
  (twoExpState_fst (F := F)).comp
    ((ComputableInPolyTime.sigmaFst (encTwoExpState F) _).comp
      (ComputableInPolyTime.sigmaFst (encThreeExpState F) _))

private theorem fourExpState_sR :
    ComputableInPolyTime (fun x : FourExpState F => familyEncExp F x.1.1.1.1 x.1.1.2)
      (encFourExpState F) encBits :=
  (twoExpState_snd (F := F)).comp
    ((ComputableInPolyTime.sigmaFst (encTwoExpState F) _).comp
      (ComputableInPolyTime.sigmaFst (encThreeExpState F) _))

private theorem fourExpState_eI :
    ComputableInPolyTime (fun x : FourExpState F => familyEncExp F x.1.1.1.1 x.1.2)
      (encFourExpState F) encBits :=
  (computable_sigmaSnd_word (encTwoExpState F) (fun x : TwoExpState F => familyEncExp F x.1.1)).comp
    (ComputableInPolyTime.sigmaFst (encThreeExpState F) _)

private theorem fourExpState_eR :
    ComputableInPolyTime (fun x : FourExpState F => familyEncExp F x.1.1.1.1 x.2)
      (encFourExpState F) encBits :=
  computable_sigmaSnd_word (encThreeExpState F) (fun x : ThreeExpState F => familyEncExp F x.1.1.1)

private theorem isPPTOn_bind4Exp {γ : Type} {encOut : γ ↪ List Bool}
    {cont : ∀ p : NoiseParam F, ZMod (F.order p.desc) → ZMod (F.order p.desc) →
      ZMod (F.order p.desc) → ZMod (F.order p.desc) → ProbComp γ}
    (hcont : IsPPTOn (encFourExpState F) encOut
      (fun x => cont x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)) :
    IsPPTOn (encNoiseParam F) encOut (fun p => do
      let sI ← familySampleExp F p
      let sR ← familySampleExp F p
      let eI ← familySampleExp F p
      let eR ← familySampleExp F p
      cont p sI sR eI eR) :=
  isPPTOn_bind2Exp <|
    isPPTOn_bind_dep (encβ := fun x : TwoExpState F => familyEncExp F x.1.1)
      ((isPPTOn_familySampleExp F).preprocess (twoExpState_param (F := F))) <|
    isPPTOn_bind_dep (encβ := fun x : ThreeExpState F => familyEncExp F x.1.1.1)
      ((isPPTOn_familySampleExp F).preprocess
        ((twoExpState_param (F := F)).comp (ComputableInPolyTime.sigmaFst _ _))) hcont

private theorem isOraclePPTOn_bind4Exp {Op γ : Type} [DecidableEq Op] [Finite Op]
    {encOut : γ ↪ List Bool}
    {cont : ∀ p : NoiseParam F, ZMod (F.order p.desc) → ZMod (F.order p.desc) →
      ZMod (F.order p.desc) → ZMod (F.order p.desc) → FunctionOracleComp Op γ}
    (hcont : IsOraclePPTOn (encFourExpState F) encOut
      (fun x => cont x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)) :
    IsOraclePPTOn (encNoiseParam F) encOut (fun p => do
      let sI ← ProbOracleComp.sample (familySampleExp F p)
      let sR ← ProbOracleComp.sample (familySampleExp F p)
      let eI ← ProbOracleComp.sample (familySampleExp F p)
      let eR ← ProbOracleComp.sample (familySampleExp F p)
      cont p sI sR eI eR) :=
  isOraclePPTOn_bind2Exp <|
    isOraclePPTOn_bind_dep (encβ := fun x : TwoExpState F => familyEncExp F x.1.1)
      (by simpa only [ProbOracleComp.sample_map] using
        ((isPPTOn_familySampleExp F).preprocess (twoExpState_param (F := F))).isOraclePPTOn) <|
    isOraclePPTOn_bind_dep (encβ := fun x : ThreeExpState F => familyEncExp F x.1.1.1)
      (by simpa only [ProbOracleComp.sample_map, Function.comp_apply] using
        ((isPPTOn_familySampleExp F).preprocess
          ((twoExpState_param (F := F)).comp (ComputableInPolyTime.sigmaFst _ _))).isOraclePPTOn)
      hcont

private theorem computable_familySmul {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {c : (a : α) → ZMod (F.order (p a).desc)}
    {x : (a : α) → F.Carrier (p a).desc}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hc : ComputableInPolyTime (fun a => familyEncExp F (p a) (c a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => F.encode (p a).desc (x a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encode (p a).desc (c a • x a)) enc encBits := by
  have hval : ComputableInPolyTime (fun a => (c a).val) enc encNat := hc.of_enc_eq fun _ => rfl
  refine (PrimeOrderGroupFamily.computableInPolyTime_encode_natCast_smul
    (encNoiseParam_desc_polyTime F hp) hval hx).of_enc_eq fun a => ?_
  simp only [ZMod.natCast_zmod_val]

private theorem computable_familyMulExp {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {x y : (a : α) → ZMod (F.order (p a).desc)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hx : ComputableInPolyTime (fun a => familyEncExp F (p a) (x a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => familyEncExp F (p a) (y a)) enc encBits) :
    ComputableInPolyTime (fun a => familyEncExp F (p a) (x a * y a)) enc encBits := by
  have hmul : ComputableInPolyTime (fun a => ((x a).val * (y a).val) % F.order (p a).desc)
      enc encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (hx.of_enc_eq fun _ => rfl) (hy.of_enc_eq fun _ => rfl))
      (F.computableInPolyTime_order.comp (encNoiseParam_desc_polyTime F hp))
  exact hmul.of_enc_eq fun a => congrArg encNat (ZMod.val_mul (x a) (y a))

private theorem computable_familyGen {α : Type} {enc : α ↪ List Bool} {p : α → NoiseParam F}
    (hp : ComputableInPolyTime p enc (encNoiseParam F)) :
    ComputableInPolyTime (fun a => F.encode (p a).desc (ctx.scheme (p a)).g) enc encBits := by
  refine (PrimeOrderGroupFamily.computableInPolyTime_encode_generator
    (encNoiseParam_desc_polyTime F hp)).of_enc_eq fun a => ?_
  simp only [ctx.generator_eq]

private theorem computable_hkdf2 {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {k : (a : α) → ctx.K (p a)} {g : (a : α) → F.Carrier (p a).desc}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hg : ComputableInPolyTime (fun a => F.encode (p a).desc (g a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (p a)).hkdf2 (k a) (g a)
        (ctx.encK (p a) r.1, ctx.encK (p a) r.2))
      enc encBitsPair := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (k a, g a)⟩ : ParamInput F (fun q => ctx.K q × F.Carrier q.desc)))
      enc (encParamPair F ctx.encK (familyEncG F)) :=
    paramInput_mk hp ((hk.prod hg).of_enc_eq fun _ => rfl)
  exact ctx.hHkdf2.comp harg

private theorem computable_hkdf3 {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {k : (a : α) → ctx.K (p a)} {psk : (a : α) → ctx.PSK (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hpsk : ComputableInPolyTime (fun a => ctx.encPSK (p a) (psk a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (p a)).hkdf3 (k a) (psk a)
        (ctx.encK (p a) r.1, ctx.encD (p a) r.2.1, ctx.encK (p a) r.2.2))
      enc encBitsTriple := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (k a, psk a)⟩ : ParamInput F (fun q => ctx.K q × ctx.PSK q)))
      enc (encParamPair F ctx.encK ctx.encPSK) :=
    paramInput_mk hp ((hk.prod hpsk).of_enc_eq fun _ => rfl)
  exact ctx.hHkdf3.comp harg

private theorem computable_splitOp {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {k : (a : α) → ctx.K (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (p a)).splitOp (k a)
        (ctx.encK (p a) r.1, ctx.encK (p a) r.2))
      enc encBitsPair :=
  ctx.hSplitOp.comp (paramInput_mk hp hk)

private theorem computable_mixHashG {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {d : (a : α) → ctx.D (p a)} {g : (a : α) → F.Carrier (p a).desc}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (hg : ComputableInPolyTime (fun a => F.encode (p a).desc (g a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeGroup (g a))))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (d a, g a)⟩ : ParamInput F (fun q => ctx.D q × F.Carrier q.desc)))
      enc (encParamPair F ctx.encD (familyEncG F)) :=
    paramInput_mk hp ((hd.prod hg).of_enc_eq fun _ => rfl)
  exact ctx.hMixHashG.comp harg

private theorem computable_mixHashD {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {d₁ d₂ : (a : α) → ctx.D (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hd₁ : ComputableInPolyTime (fun a => ctx.encD (p a) (d₁ a)) enc encBits)
    (hd₂ : ComputableInPolyTime (fun a => ctx.encD (p a) (d₂ a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d₁ a)
        ((ctx.scheme (p a)).encodeDigest (d₂ a))))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (d₁ a, d₂ a)⟩ : ParamInput F (fun q => ctx.D q × ctx.D q)))
      enc (encParamPair F ctx.encD ctx.encD) :=
    paramInput_mk hp ((hd₁.prod hd₂).of_enc_eq fun _ => rfl)
  exact ctx.hMixHashD.comp harg

private theorem computable_mixHashS {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {d : (a : α) → ctx.D (p a)} {s : (a : α) → ctx.CTStatic (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (hs : ComputableInPolyTime (fun a => ctx.encS (p a) (s a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeCTStatic (s a))))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (d a, s a)⟩ : ParamInput F (fun q => ctx.D q × ctx.CTStatic q)))
      enc (encParamPair F ctx.encD ctx.encS) :=
    paramInput_mk hp ((hd.prod hs).of_enc_eq fun _ => rfl)
  exact ctx.hMixHashS.comp harg

private theorem computable_mixHashE {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {d : (a : α) → ctx.D (p a)} {e : (a : α) → ctx.CTEmpty (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (he : ComputableInPolyTime (fun a => ctx.encE (p a) (e a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeCTEmpty (e a))))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (d a, e a)⟩ : ParamInput F (fun q => ctx.D q × ctx.CTEmpty q)))
      enc (encParamPair F ctx.encD ctx.encE) :=
    paramInput_mk hp ((hd.prod he).of_enc_eq fun _ => rfl)
  exact ctx.hMixHashE.comp harg

private theorem computable_mixHashEmpty {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {d : (a : α) → ctx.D (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a) [])) enc encBits :=
  ctx.hMixHashEmpty.comp (paramInput_mk hp hd)

private theorem computable_encStatic {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {k : (a : α) → ctx.K (p a)} {pt : (a : α) → F.Carrier (p a).desc}
    {ad : (a : α) → ctx.D (p a)} {n : α → ℕ}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hpt : ComputableInPolyTime (fun a => F.encode (p a).desc (pt a)) enc encBits)
    (had : ComputableInPolyTime (fun a => ctx.encD (p a) (ad a)) enc encBits)
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => ctx.encS (p a) ((ctx.scheme (p a)).aeadStatic.encrypt (k a) (pt a) (ad a) (n a)))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (k a, pt a, ad a, n a)⟩ :
        ParamInput F (fun q => ctx.K q × F.Carrier q.desc × ctx.D q × ℕ)))
      enc (encParamAEADStaticIn F ctx.encK ctx.encD) :=
    paramInput_mk hp ((hk.prod (hpt.prod (had.prod hn))).of_enc_eq fun _ => rfl)
  exact ctx.hEncStatic.comp harg

private theorem computable_encEmpty {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {k : (a : α) → ctx.K (p a)} {ad : (a : α) → ctx.D (p a)} {n : α → ℕ}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (had : ComputableInPolyTime (fun a => ctx.encD (p a) (ad a)) enc encBits)
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => ctx.encE (p a) ((ctx.scheme (p a)).aeadEmpty.encrypt (k a) () (ad a) (n a)))
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨p a, (k a, ad a, n a)⟩ : ParamInput F (fun q => ctx.K q × ctx.D q × ℕ)))
      enc (encParamAEADEmptyIn F ctx.encK ctx.encD) :=
    paramInput_mk hp ((hk.prod (had.prod hn)).of_enc_eq fun _ => rfl)
  exact ctx.hEncEmpty.comp harg

private theorem isPPTOn_unifKK :
    IsPPTOn (encNoiseParam F) encBits
      (fun p => ctx.encKeyPair p <$> ProbComp.uniform (ctx.K p × ctx.K p)) := by
  have hPair : IsPPTOn (encNoiseParam F) encBits (fun p => do
      let a ← ctx.encK p <$> ($ᵗ ctx.K p)
      let b ← ctx.encK p <$> ($ᵗ ctx.K p)
      return encProd encBits encBits (a, b)) := by
    have := ctx.hUnifK
    realize_ppt
  refine hPair.congr fun p => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform,
    ← PMF.uniformOfFintype_prod, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    encProd_apply, encBits_apply]

private theorem eval_sampleOverrides_eq_replicate (p : NoiseParam F) (m : ℕ) :
    (ProbComp.eval (sampleOverrides (K := ctx.K p) (D := ctx.D p) m)).map
        (List.map (ctx.encOverride p)) =
      ProbComp.eval (OracleComp.replicate m (do
        let ck ← ctx.encK p <$> ($ᵗ ctx.K p)
        let th ← ctx.encD p <$> ($ᵗ ctx.D p)
        let ek ← ctx.encK p <$> ($ᵗ ctx.K p)
        return encProd encBits (encProd encBits encBits) (ck, th, ek))) := by
  induction m with
  | zero => simp [sampleOverrides, OracleComp.replicate_zero]
  | succ m ih =>
    rw [OracleComp.replicate_snoc]
    simp only [sampleOverrides, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map_bind, ← ih, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun pre => ?_)
    simp only [PMF.map, PMF.pure_bind, Function.comp_def, List.map_append, List.map_singleton,
      encProd_apply, encBits_apply]

/-- **Uniform strict-PPT certificate for `sampleOverrides`**: sampling `m` independent uniform
override triples `(ck, th, ek)` is uniform strict-PPT in `(1^n, d, 1^m)` (`encParamCount F`). -/
theorem isPPTOn_sampleOverrides :
    IsPPTOn (encParamCount F) encBits
      (fun x : NoiseParam F × ℕ =>
        encList (ctx.encOverride x.1) <$>
          sampleOverrides (K := ctx.K x.1) (D := ctx.D x.1) x.2) := by
  let step : NoiseParam F → ProbComp (List Bool) := fun p => do
    let ck ← ctx.encK p <$> ($ᵗ ctx.K p)
    let th ← ctx.encD p <$> ($ᵗ ctx.D p)
    let ek ← ctx.encK p <$> ($ᵗ ctx.K p)
    return encProd encBits (encProd encBits encBits) (ck, th, ek)
  have hStep : IsPPTOn (encParamCount F) encBits (fun x => step x.1) := by
    have := ctx.hUnifK
    have := ctx.hUnifD
    unfold step
    realize_ppt
  have hRep : IsPPTOn (encParamCount F) (encList encBits)
      (fun x => OracleComp.replicate x.2 (step x.1)) :=
    hStep.replicate (ComputableInPolyTime.snd (encNoiseParam F) encUnary)
  refine (isPPTOn_iff_encoded.mp hRep).congr fun x => ?_
  have hmap : (encList (ctx.encOverride x.1) : _ → List Bool) =
      encList encBits ∘ List.map (ctx.encOverride x.1) :=
    funext fun xs => encList_eq_encList_bits_map (ctx.encOverride x.1) xs
  rw [ProbComp.eval_map, ProbComp.eval_map, hmap, ← PMF.map_comp,
    ctx.eval_sampleOverrides_eq_replicate x.1 x.2]

private theorem computable_mixGroupInputW {α : Type} {enc : α ↪ List Bool}
    {param : α → NoiseParam F}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (param a).desc) (ctx.PSK (param a))}
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (param a) (inp a)) enc encInpW)
    (ev : MixEvent) :
    ComputableInPolyTime (fun a => F.encode (param a).desc ((inp a).mixGroupInput ev))
      enc encBits := by
  cases ev with
  | dhEE | psk => exact encHandshakeDHInputs_dhEE_polyTime encBits encBits hinp
  | dhES => exact encHandshakeDHInputs_dhES_polyTime encBits encBits hinp
  | dhSE => exact encHandshakeDHInputs_dhSE_polyTime encBits encBits hinp
  | dhSS => exact encHandshakeDHInputs_dhSS_polyTime encBits encBits hinp
  | ephemInit => exact encHandshakeDHInputs_eIPub_polyTime encBits encBits hinp
  | ephemResp => exact encHandshakeDHInputs_eRPub_polyTime encBits encBits hinp

private theorem computable_applyMixEvent {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a) ((ctx.scheme (p a)).applyMixEvent (inp a) ev (st a)))
      enc encSymW := by
  have hg := ctx.computable_mixGroupInputW hinp ev
  cases ev with
  | psk =>
    have h3 := ctx.computable_hkdf3 hp (ctx.sym_ck hst)
      (encHandshakeDHInputs_psk_polyTime encBits encBits hinp)
    exact sym_mk h3.fst' (ctx.computable_mixHashD hp (ctx.sym_hh hst) h3.snd'.fst')
      ((ComputableInPolyTime.optionSome encBits).comp h3.snd'.snd') (.const 0)
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    have h2 := ctx.computable_hkdf2 hp (ctx.sym_ck hst) hg
    dsimp only [applyMixEvent, mixKey, mapSym]
    exact sym_mk h2.fst' (ctx.sym_hh hst) ((ComputableInPolyTime.optionSome encBits).comp h2.snd')
      (.const 0)

private theorem computable_applyOverride {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {ov : (a : α) → ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hov : ComputableInPolyTime (fun a => ctx.mapOv (p a) (ov a)) enc encBitsTriple) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a) ((ctx.scheme (p a)).applyOverride ev (st a) (ov a)))
      enc encSymW := by
  cases ev with
  | psk =>
    exact sym_mk hov.fst' (ctx.computable_mixHashD hp (ctx.sym_hh hst) hov.snd'.fst')
      ((ComputableInPolyTime.optionSome encBits).comp hov.snd'.snd') (.const 0)
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    dsimp only [applyOverride, mapSym]
    exact sym_mk hov.fst' (ctx.sym_hh hst)
      ((ComputableInPolyTime.optionSome encBits).comp hov.snd'.snd') (.const 0)

private theorem computable_overrideHandler {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cut idx : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    (hidx : ComputableInPolyTime idx enc encNat)
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a)
        ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a) (idx a) ev (st a)))
      enc encSymW := by
  have hlen : ComputableInPolyTime (fun a => (ovs a).length) enc encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encBitsTriple).comp hovs)).of_enc_eq fun _ => by
        simp only [Function.comp_apply, List.length_map]
  have hsub := ComputableInPolyTime.binary_sub' hidx hcut
  have hlt := ComputableInPolyTime.binary_lt' hsub hlen
  have hdef := (ctx.hInitCK.comp hp).prod ((ctx.hInitHash.comp hp).prod (ctx.hInitCK.comp hp))
  have hentry : ComputableInPolyTime
      (fun a => let d := ((ctx.scheme (p a)).initChainingKey, (ctx.scheme (p a)).initHash,
          (ctx.scheme (p a)).initChainingKey)
        ctx.mapOv (p a) (if idx a - cut a < (ovs a).length then (ovs a).getD (idx a - cut a) d
          else d)) enc encBitsTriple := by
    refine (ComputableInPolyTime.ite' hlt
      (ComputableInPolyTime.listGetD_binary (encA := encBitsTriple) ([], [], []) hovs hsub)
      hdef).of_enc_eq fun a => ?_
    simp only [decide_eq_true_eq]
    split_ifs with h
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h, Option.map_some, Option.getD_some, mapOv]
    · rfl
  refine (ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hcut hidx) hlt)
    (ctx.computable_applyOverride ev hp hst hentry)
    (ctx.computable_applyMixEvent ev hp hinp hst)).of_enc_eq fun a => by
      unfold overrideHandler
      by_cases hc : cut a ≤ idx a ∧ idx a - cut a < (ovs a).length <;> simp [hc]

private theorem computable_symCipherKeyGetD {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hsym : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => (st a).cipherKey.isSome) enc encBool ∧
    ComputableInPolyTime
      (fun a => ctx.encK (p a) ((st a).cipherKey.getD (ctx.scheme (p a)).initChainingKey))
      enc encBits := by
  have hopt := ctx.sym_cipherKey hsym
  have hisSome : ComputableInPolyTime (fun a => (st a).cipherKey.isSome) enc encBool := by
    simpa only [Option.isSome_map] using ComputableInPolyTime.optionIsSome hopt
  refine ⟨hisSome, (ComputableInPolyTime.optionGetDWithInput hopt (ctx.hInitCK.comp hp)).of_enc_eq
    fun a => ?_⟩
  cases (st a).cipherKey <;> rfl

private theorem computable_encryptAndHashStatic {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {pk : (a : α) → F.Carrier (p a).desc}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hpk : ComputableInPolyTime (fun a => F.encode (p a).desc (pk a)) enc encBits) :
    ComputableInPolyTime
      (fun a => let r := (ctx.scheme (p a)).encryptAndHashStatic (st a) (pk a)
        (ctx.mapWT (p a) r.1, ctx.mapSym (p a) r.2)) enc (encProd encWTW encSymW) := by
  obtain ⟨hisSome, hkGet⟩ := ctx.computable_symCipherKeyGetD hp hst
  have hct := ctx.computable_encStatic hp hkGet hpk (ctx.sym_hh hst) (ctx.sym_nonce hst)
  have hNone := ((computable_wireToken_staticPlain encBits encBits).comp hpk).prod
    (sym_mk (ctx.sym_ck hst) (ctx.computable_mixHashG hp (ctx.sym_hh hst) hpk) (.const none)
      (ctx.sym_nonce hst))
  have hSome := ((computable_wireToken_staticCipher encBits encBits).comp hct).prod
    (sym_mk (ctx.sym_ck hst) (ctx.computable_mixHashS hp (ctx.sym_hh hst) hct)
      ((ComputableInPolyTime.optionSome encBits).comp hkGet)
      (ComputableInPolyTime.binary_add' (ctx.sym_nonce hst) (.const 1)))
  refine (ComputableInPolyTime.ite' hisSome hSome hNone).of_enc_eq fun a => ?_
  cases hk : (st a).cipherKey <;>
    simp [encryptAndHashStatic, NoiseCompilerScheme.mixHash, mapWT, mapSym, hk]

private theorem computable_encryptAndHashPayload {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => let r := (ctx.scheme (p a)).encryptAndHashPayload (st a)
        (r.1.map (ctx.encE (p a)), ctx.mapSym (p a) r.2))
      enc (encProd (encOption encBits) encSymW) := by
  obtain ⟨hisSome, hkGet⟩ := ctx.computable_symCipherKeyGetD hp hst
  have hct := ctx.computable_encEmpty hp hkGet (ctx.sym_hh hst) (ctx.sym_nonce hst)
  have hNone := (ComputableInPolyTime.const (encOut := encOption encBits) none).prod
    (ComputableInPolyTime.ite' (ctx.hHashEmptyFlag.comp hp)
      (sym_mk (ctx.sym_ck hst) (ctx.computable_mixHashEmpty hp (ctx.sym_hh hst)) (.const none)
        (ctx.sym_nonce hst)) hst)
  have hSome := ((ComputableInPolyTime.optionSome encBits).comp hct).prod
    (sym_mk (ctx.sym_ck hst) (ctx.computable_mixHashE hp (ctx.sym_hh hst) hct)
      ((ComputableInPolyTime.optionSome encBits).comp hkGet)
      (ComputableInPolyTime.binary_add' (ctx.sym_nonce hst) (.const 1)))
  refine (ComputableInPolyTime.ite' hisSome hSome hNone).of_enc_eq fun a => ?_
  cases hk : (st a).cipherKey <;> cases hp' : (ctx.scheme (p a)).hashEmptyPlainPayload <;>
    simp [encryptAndHashPayload, NoiseCompilerScheme.mixHash, mapSym, hk, hp']

private theorem computable_evalMixStepBy {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    (hacc : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime
      (fun a => ctx.mapAcc (p a) (evalMixStepBy (cap a)
        ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a)) ev (acc a)))
      enc encAccW := by
  have hidx := ctx.acc_mixIdx hacc
  have hov := ctx.computable_overrideHandler ev hp hcut hinp hovs hidx (ctx.acc_sym hacc)
  have hcap' : ComputableInPolyTime
      (fun a => ctx.encK (p a) (if (acc a).mixIdx = cap a then
        (acc a).sym.core.chainingKey else (acc a).capturedCK)) enc encBits :=
    (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hidx hcap)
      (ctx.sym_ck (ctx.acc_sym hacc)) (ctx.acc_capturedCK hacc)).of_enc_eq fun a => by
        simp only [decide_eq_true_eq]
        split_ifs <;> rfl
  dsimp only [evalMixStepBy, mapAcc]
  exact acc_mk hov (ComputableInPolyTime.binary_add' hidx (.const 1)) hcap' (ctx.acc_wireRev hacc)

private theorem computable_evalTokenBy {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (isPSK : Bool) (sender : HandshakeRole) (tok : NoiseToken)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    (hacc : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime
      (fun a => ctx.mapAcc (p a) ((ctx.scheme (p a)).evalTokenBy isPSK sender (inp a) (cap a)
        ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a)) (acc a) tok))
      enc encAccW := by
  have hsym := ctx.acc_sym hacc
  cases tok with
  | e =>
    have hePub : ComputableInPolyTime (fun a => F.encode (p a).desc
        (match sender with | .initiator => (inp a).eIPub | .responder => (inp a).eRPub))
        enc encBits := by
      cases sender with
      | initiator => exact encHandshakeDHInputs_eIPub_polyTime encBits encBits hinp
      | responder => exact encHandshakeDHInputs_eRPub_polyTime encBits encBits hinp
    have hpre := acc_mk
      (sym_mk (ctx.sym_ck hsym) (ctx.computable_mixHashG hp (ctx.sym_hh hsym) hePub)
        (ctx.sym_cipherKey hsym) (ctx.sym_nonce hsym))
      (ctx.acc_mixIdx hacc) (ctx.acc_capturedCK hacc)
      ((ComputableInPolyTime.cons encWTW).comp
        (((computable_wireToken_ephemeral encBits encBits).comp hePub).prod (ctx.acc_wireRev hacc)))
    cases isPSK with
    | false => cases sender <;> exact hpre
    | true =>
      cases sender with
      | initiator => exact ctx.computable_evalMixStepBy .ephemInit hp hcap hcut hinp hovs hpre
      | responder => exact ctx.computable_evalMixStepBy .ephemResp hp hcap hcut hinp hovs hpre
  | s =>
    have hsPub : ComputableInPolyTime (fun a => F.encode (p a).desc
        (match sender with | .initiator => (inp a).sIPub | .responder => (inp a).sRPub))
        enc encBits := by
      cases sender with
      | initiator => exact encHandshakeDHInputs_sIPub_polyTime encBits encBits hinp
      | responder => exact encHandshakeDHInputs_sRPub_polyTime encBits encBits hinp
    have hst := ctx.computable_encryptAndHashStatic hp hsym hsPub
    cases sender <;> (
      dsimp only [evalTokenBy, mapAcc]
      exact acc_mk hst.snd' (ctx.acc_mixIdx hacc) (ctx.acc_capturedCK hacc)
        ((ComputableInPolyTime.cons encWTW).comp (hst.fst'.prod (ctx.acc_wireRev hacc))))
  | ee => exact ctx.computable_evalMixStepBy .dhEE hp hcap hcut hinp hovs hacc
  | es => exact ctx.computable_evalMixStepBy .dhES hp hcap hcut hinp hovs hacc
  | se => exact ctx.computable_evalMixStepBy .dhSE hp hcap hcut hinp hovs hacc
  | ss => exact ctx.computable_evalMixStepBy .dhSS hp hcap hcut hinp hovs hacc
  | psk => exact ctx.computable_evalMixStepBy .psk hp hcap hcut hinp hovs hacc

private theorem computable_foldl_evalTokenBy {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    (isPSK : Bool) (sender : HandshakeRole) (ts : List NoiseToken)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    {acc : (a : α) →
      EvalAcc (F.Carrier (p a).desc) (ctx.K (p a)) (ctx.D (p a)) (ctx.CTStatic (p a))}
    (hacc : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime
      (fun a => ctx.mapAcc (p a) (ts.foldl ((ctx.scheme (p a)).evalTokenBy isPSK sender (inp a)
        (cap a) ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a))) (acc a)))
      enc encAccW := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons tok rest ih =>
    exact ih (ctx.computable_evalTokenBy isPSK sender tok hp hcap hcut hinp hovs hacc)

private theorem computable_evalMessageBy {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {idx : α → ℕ} {capCK : (a : α) → ctx.K (p a)}
    (isPSK : Bool) (m : MessagePattern)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hcapCK : ComputableInPolyTime (fun a => ctx.encK (p a) (capCK a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (p a)).evalMessageBy isPSK (inp a) (cap a)
          ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a)) m (st a) (idx a) (capCK a)
        (ctx.mapMsg (p a) r.1, ctx.mapSym (p a) r.2.1, r.2.2.1, ctx.encK (p a) r.2.2.2))
      enc (encProd encMsgW (encProd encSymW (encProd encNat encBits))) := by
  have hfold := ctx.computable_foldl_evalTokenBy isPSK m.sender m.tokens hp hcap hcut hinp hovs
    (acc := fun a => ⟨st a, idx a, capCK a, []⟩)
    (acc_mk hst hidx hcapCK (ComputableInPolyTime.const []))
  have hpl := ctx.computable_encryptAndHashPayload hp (ctx.acc_sym hfold)
  have hmsg := encCompiledMessage_mk_polyTime encBits encBits encBits
    ((ComputableInPolyTime.listReverse encWTW).comp (ctx.acc_wireRev hfold)) hpl.fst'
  exact (hmsg.prod (hpl.snd'.prod
    ((ctx.acc_mixIdx hfold).prod (ctx.acc_capturedCK hfold)))).of_enc_eq fun _ => by
      simp only [evalMessageBy, mapMsg, List.map_reverse, Function.comp_apply]

private theorem computable_evalMessagesBy {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (p a).desc) (ctx.PSK (p a))}
    {ovs : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    (isPSK : Bool) (ms : List MessagePattern)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc
      (encList encBitsTriple))
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {idx : α → ℕ} {capCK : (a : α) → ctx.K (p a)}
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hcapCK : ComputableInPolyTime (fun a => ctx.encK (p a) (capCK a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (p a)).evalMessagesBy isPSK (inp a) (cap a)
          ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a)) ms (st a) (idx a) (capCK a)
        (r.1.map (ctx.mapMsg (p a)), ctx.mapSym (p a) r.2.1, r.2.2.1, ctx.encK (p a) r.2.2.2))
      enc (encProd encTrW (encProd encSymW (encProd encNat encBits))) := by
  induction ms generalizing st idx capCK with
  | nil =>
    exact (ComputableInPolyTime.const (encOut := encTrW) []).prod (hst.prod (hidx.prod hcapCK))
  | cons m rest ih =>
    have hm := ctx.computable_evalMessageBy isPSK m hp hcap hcut hinp hovs hst hidx hcapCK
    have hr := ih hm.snd'.fst' hm.snd'.snd'.fst' hm.snd'.snd'.snd'
    exact ((ComputableInPolyTime.cons encMsgW).comp (hm.fst'.prod hr.fst')).prod hr.snd'

private theorem computable_mixPreToken {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {ePub sPub : (a : α) → F.Carrier (p a).desc}
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (isPSK : Bool) (tok : PreMessageToken)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hePub : ComputableInPolyTime (fun a => F.encode (p a).desc (ePub a)) enc encBits)
    (hsPub : ComputableInPolyTime (fun a => F.encode (p a).desc (sPub a)) enc encBits)
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a =>
        ctx.mapSym (p a) ((ctx.scheme (p a)).mixPreToken isPSK (ePub a) (sPub a) (st a) tok))
      enc encSymW := by
  cases tok with
  | s =>
    dsimp only [mixPreToken, NoiseCompilerScheme.mixHash, mapSym]
    exact sym_mk (ctx.sym_ck hst) (ctx.computable_mixHashG hp (ctx.sym_hh hst) hsPub)
      (ctx.sym_cipherKey hst) (ctx.sym_nonce hst)
  | e =>
    have hmh := ctx.computable_mixHashG hp (ctx.sym_hh hst) hePub
    cases isPSK with
    | false =>
      simp only [mixPreToken, NoiseCompilerScheme.mixHash, mapSym, Bool.false_eq_true, ↓reduceIte]
      exact sym_mk (ctx.sym_ck hst) hmh (ctx.sym_cipherKey hst) (ctx.sym_nonce hst)
    | true =>
      have h2 := ctx.computable_hkdf2 hp (ctx.sym_ck hst) hePub
      dsimp only [mixPreToken, NoiseCompilerScheme.mixHash, mixKey, mapSym]
      exact sym_mk h2.fst' hmh ((ComputableInPolyTime.optionSome encBits).comp h2.snd') (.const 0)

private theorem computable_foldl_mixPreToken {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {ePub sPub : (a : α) → F.Carrier (p a).desc}
    (isPSK : Bool) (ps : List PreMessageToken)
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hePub : ComputableInPolyTime (fun a => F.encode (p a).desc (ePub a)) enc encBits)
    (hsPub : ComputableInPolyTime (fun a => F.encode (p a).desc (sPub a)) enc encBits)
    {st : (a : α) → CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a)
        (ps.foldl ((ctx.scheme (p a)).mixPreToken isPSK (ePub a) (sPub a)) (st a)))
      enc encSymW := by
  induction ps generalizing st with
  | nil => exact hst
  | cons tok rest ih => exact ih (ctx.computable_mixPreToken isPSK tok hp hePub hsPub hst)

private theorem computable_initPreMessagesState {α : Type} {enc : α ↪ List Bool}
    {param : α → NoiseParam F}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (param a).desc) (ctx.PSK (param a))}
    (p : HandshakePattern) (hp : ComputableInPolyTime param enc (encNoiseParam F))
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (param a) (inp a)) enc encInpW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (param a) ((ctx.scheme (param a)).initPreMessagesState p (inp a)))
      enc encSymW :=
  ctx.computable_foldl_mixPreToken p.isPSK p.respPreMessages hp
    (encHandshakeDHInputs_eRPub_polyTime encBits encBits hinp)
    (encHandshakeDHInputs_sRPub_polyTime encBits encBits hinp)
    (ctx.computable_foldl_mixPreToken p.isPSK p.initPreMessages hp
      (encHandshakeDHInputs_eIPub_polyTime encBits encBits hinp)
      (encHandshakeDHInputs_sIPub_polyTime encBits encBits hinp)
      (sym_mk (ctx.hInitCK.comp hp) (ctx.hInitHash.comp hp) (.const none) (.const 0)))

/-- **Uniform polynomial-time evaluation of `evalPatternWith`** for every fixed `HandshakePattern`,
uniformly in `(1^n, d, captureIdx, cutStart, inp, overrides)`. -/
theorem computable_evalPatternWith (p : HandshakePattern) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          ℕ × ℕ × HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) ×
            List (ctx.K param × ctx.D param × ctx.K param)) =>
        ctx.encEvalWithOut x.param
          ((ctx.scheme x.param).evalPatternWith p x.val.2.2.1 x.val.1 x.val.2.1 x.val.2.2.2))
      (encParamInput F _ ctx.encEvalWithIn) encBits := by
  let encIn := encParamInput F _ ctx.encEvalWithIn
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          ℕ × ℕ × HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) ×
            List (ctx.K param × ctx.D param × ctx.K param)) =>
        (x.val.1, x.val.2.1, ctx.mapInp x.param x.val.2.2.1,
          x.val.2.2.2.map (ctx.mapOv x.param)))
      encIn (encProd encNat (encProd encNat (encProd encInpW (encList encBitsTriple)))) :=
    (paramInput_val (F := F)).of_enc_eq fun x => by
      simp only [encProd_apply, encBits_apply, ctx.encInp_eq_mapInp, ctx.encOvList_eq_mapOv]
  have hpre := ctx.computable_initPreMessagesState p hp hval.snd'.snd'.fst'
  have hmsgs := ctx.computable_evalMessagesBy p.isPSK p.messages hp hval.fst' hval.snd'.fst'
    hval.snd'.snd'.fst' hval.snd'.snd'.snd' hpre (.const 0) (ctx.hInitCK.comp hp)
  refine (hmsgs.fst'.prod (hmsgs.snd'.fst'.prod hmsgs.snd'.snd'.snd')).of_enc_eq fun x => ?_
  simp only [evalPatternWith, evalPatternBy, encProd_apply, encBits_apply,
    ctx.encTranscript_eq_mapMsg, ctx.encSym_eq_mapSym]

/-- **Uniform polynomial-time evaluation of `evalPattern`** for every fixed `HandshakePattern`,
uniformly in `(1^n, d, inp)`. -/
theorem computable_evalPattern (p : HandshakePattern) :
    ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param)) =>
        ctx.encEvalOut x.param ((ctx.scheme x.param).evalPattern p x.val))
      (encParamInput F _ ctx.encInp) encBits := by
  let encIn := encParamInput F _ ctx.encInp
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hinp : ComputableInPolyTime (fun x => ctx.encInp x.param x.val) encIn encBits :=
    paramInput_val
  have h0 : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param)) =>
        (⟨x.param, (0, 0, x.val, [])⟩ : ParamInput F _))
      encIn (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp (((ComputableInPolyTime.const (encOut := encNat) 0).prod
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        (hinp.prod (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool))))).of_enc_eq
      fun x => by simp only [encProd_apply, encBits_apply, encList_nil])
  have hwith : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param)) =>
        let r := (ctx.scheme x.param).evalPatternWith p x.val 0 0 []
        (ctx.encTranscript x.param r.1, ctx.encSym x.param r.2.1, ctx.encK x.param r.2.2))
      encIn encBitsTriple :=
    ((ctx.computable_evalPatternWith p).comp h0).of_enc_eq fun _ => rfl
  exact (hwith.fst'.prod hwith.snd'.fst').of_enc_eq fun _ => rfl

private theorem computable_evalPatternWith_captureCK {α : Type} {enc : α ↪ List Bool}
    (p : HandshakePattern) (k : ℕ) {param : α → NoiseParam F}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (param a).desc) (ctx.PSK (param a))}
    (hp : ComputableInPolyTime param enc (encNoiseParam F))
    (hinp : ComputableInPolyTime (fun a => ctx.encInp (param a) (inp a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encK (param a) ((ctx.scheme (param a)).evalPatternWith p (inp a) k k []).2.2)
      enc encBits := by
  have harg : ComputableInPolyTime
      (fun a => (⟨param a, (k, k, inp a, [])⟩ : ParamInput F _))
      enc (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp (((ComputableInPolyTime.const (encOut := encNat) k).prod
      ((ComputableInPolyTime.const (encOut := encNat) k).prod
        (hinp.prod (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool))))).of_enc_eq
      fun _ => by simp only [encProd_apply, encBits_apply, encList_nil])
  have hres : ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (param a)).evalPatternWith p (inp a) k k []
        (ctx.encTranscript (param a) r.1, ctx.encSym (param a) r.2.1, ctx.encK (param a) r.2.2))
      enc encBitsTriple :=
    ((ctx.computable_evalPatternWith p).comp harg).of_enc_eq fun _ => rfl
  exact hres.snd'.snd'

private theorem computable_evalWith_split_view {α : Type} {enc : α ↪ List Bool}
    {Ctx : NoiseParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) {param : α → NoiseParam F}
    {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (param a).desc) (ctx.PSK (param a))}
    {ov : (a : α) → List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a))}
    {cVal : (a : α) → Ctx (param a)}
    (hp : ComputableInPolyTime param enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat)
    (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.encInp (param a) (inp a)) enc encBits)
    (hov : ComputableInPolyTime (fun a => encList (ctx.encOverride (param a)) (ov a)) enc encBits)
    (hc : ComputableInPolyTime (fun a => encCtx (param a) (cVal a)) enc encBits) :
    ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (param a)).evalPatternWith p (inp a) (cap a) (cut a) (ov a)
        (ctx.encStageView encCtx (param a)
          (cVal a, r.1, r.2.1.core.handshakeHash, (ctx.scheme (param a)).split r.2.1),
         ctx.encTranscript (param a) r.1,
         ctx.encD (param a) r.2.1.core.handshakeHash))
      enc (encProd encBits encBitsPair) := by
  have harg : ComputableInPolyTime
      (fun a => (⟨param a, (cap a, cut a, inp a, ov a)⟩ : ParamInput F _))
      enc (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp ((hcap.prod (hcut.prod (hinp.prod hov))).of_enc_eq fun _ => rfl)
  have heval : ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (param a)).evalPatternWith p (inp a) (cap a) (cut a) (ov a)
        (ctx.encTranscript (param a) r.1, ctx.mapSym (param a) r.2.1,
          ctx.encK (param a) r.2.2))
      enc (encProd encBits (encProd encSymW encBits)) :=
    ((ctx.computable_evalPatternWith p).comp harg).of_enc_eq fun a => by
      simp only [encProd_apply, encBits_apply, ctx.encSym_eq_mapSym, Function.comp_apply]
  have hck := ctx.sym_ck heval.snd'.fst'
  have hhh := ctx.sym_hh heval.snd'.fst'
  have hsp := ctx.computable_splitOp hp hck
  have hview : ComputableInPolyTime
      (fun a =>
        let r := (ctx.scheme (param a)).evalPatternWith p (inp a) (cap a) (cut a) (ov a)
        ctx.encStageView encCtx (param a)
          (cVal a, r.1, r.2.1.core.handshakeHash, (ctx.scheme (param a)).split r.2.1))
      enc encBits :=
    (hc.prod (heval.fst'.prod (hhh.prod hsp))).of_enc_eq fun _ => rfl
  exact hview.prod (heval.fst'.prod hhh)

private theorem isPPTOn_finishStage {α : Type} {enc : α ↪ List Bool}
    {Ctx : NoiseParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) {param : α → NoiseParam F}
    {cap cut : α → ℕ}
    {inp : (a : α) → HandshakeDHInputs (F.Carrier (param a).desc) (ctx.PSK (param a))}
    {ov : (a : α) → List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a))}
    {cVal : (a : α) → Ctx (param a)}
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    (hp : ComputableInPolyTime param enc (encNoiseParam F))
    (hcap : ComputableInPolyTime cap enc encNat)
    (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.encInp (param a) (inp a)) enc encBits)
    (hov : ComputableInPolyTime (fun a => encList (ctx.encOverride (param a)) (ov a)) enc encBits)
    (hc : ComputableInPolyTime (fun a => encCtx (param a) (cVal a)) enc encBits) :
    IsPPTOn enc encBool (fun a =>
      let r := (ctx.scheme (param a)).evalPatternWith p (inp a) (cap a) (cut a) (ov a)
      (if ideal then $ᵗ (ctx.K (param a) × ctx.K (param a))
        else pure ((ctx.scheme (param a)).split r.2.1)) >>=
        A (param a) (cVal a) r.1 r.2.1.core.handshakeHash) := by
  have hcomp := ctx.computable_evalWith_split_view encCtx p hp hcap hcut hinp hov hc
  cases ideal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact hA.preprocess (paramInput_mk hp hcomp.fst')
  | true =>
    simp only [↓reduceIte]
    refine isPPTOn_bind_dep (encβ := fun a => ctx.encKeyPair (param a))
      ((ctx.isPPTOn_unifKK).preprocess hp) ?_
    have hsfst := ComputableInPolyTime.sigmaFst enc (fun a => ctx.encKeyPair (param a))
    have hkeys := computable_sigmaSnd_word enc (fun a => ctx.encKeyPair (param a))
    have harg : ComputableInPolyTime
        (fun x : Σ a : α, ctx.K (param a) × ctx.K (param a) =>
          let r := (ctx.scheme (param x.1)).evalPatternWith p (inp x.1) (cap x.1) (cut x.1) (ov x.1)
          (⟨param x.1, (cVal x.1, r.1, r.2.1.core.handshakeHash, x.2)⟩ : ParamInput F _))
        (encSigma enc (fun a => ctx.encKeyPair (param a)))
        (encParamInput F _ (ctx.encStageView encCtx)) :=
      paramInput_mk (hp.comp hsfst) (((hc.comp hsfst).prod ((hcomp.snd'.fst'.comp hsfst).prod
        ((hcomp.snd'.snd'.comp hsfst).prod hkeys))).of_enc_eq fun _ => rfl)
    exact hA.preprocess harg

/-! ### 4. Uniform suffix-engine and generic DH-anchor PPT certificates -/

private noncomputable def samplePreThEk (p : NoiseParam F) (r : ℕ) :
    ProbComp (List (ctx.K p × ctx.D p × ctx.K p) × ctx.D p × ctx.K p) := do
  let pre ← sampleOverrides (K := ctx.K p) (D := ctx.D p) r
  let th ← $ᵗ ctx.D p
  let ek ← $ᵗ ctx.K p
  return (pre, th, ek)

private abbrev encPreThEk (p : NoiseParam F) :=
  encProd (encList (ctx.encOverride p)) (encProd (ctx.encD p) (ctx.encK p))

private theorem isPPTOn_samplePreThEk :
    IsPPTOn (encParamCount F) encBits
      (fun x : NoiseParam F × ℕ => ctx.encPreThEk x.1 <$> ctx.samplePreThEk x.1 x.2) := by
  have heq : (fun x : NoiseParam F × ℕ => ctx.encPreThEk x.1 <$> ctx.samplePreThEk x.1 x.2) =
      (fun x => do
        let pre ← encList (ctx.encOverride x.1) <$>
          sampleOverrides (K := ctx.K x.1) (D := ctx.D x.1) x.2
        let th ← ctx.encD x.1 <$> ($ᵗ ctx.D x.1)
        let ek ← ctx.encK x.1 <$> ($ᵗ ctx.K x.1)
        return encProd encBits (encProd encBits encBits) (pre, th, ek)) := by
    funext x
    simp only [samplePreThEk, map_bind, bind_map_left]
    rfl
  rw [heq]
  have := ctx.isPPTOn_sampleOverrides
  have := ctx.hUnifD
  have := ctx.hUnifK
  realize_ppt

private theorem isPPTOn_bindPreThEk {α γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {param : α → NoiseParam F} (r : ℕ)
    (hp : ComputableInPolyTime param encIn (encNoiseParam F))
    {cont : (a : α) → List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) →
      ctx.D (param a) → ctx.K (param a) → ProbComp γ}
    (hcont : IsPPTOn (encSigma encIn (fun a => ctx.encPreThEk (param a))) encOut
      (fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    IsPPTOn encIn encOut (fun a => do
      let pre ← sampleOverrides (K := ctx.K (param a)) (D := ctx.D (param a)) r
      let th ← $ᵗ ctx.D (param a)
      let ek ← $ᵗ ctx.K (param a)
      cont a pre th ek) := by
  simpa only [samplePreThEk, bind_assoc, pure_bind] using
    isPPTOn_bind_dep (encβ := fun a => ctx.encPreThEk (param a))
      (cont := fun a t => cont a t.1 t.2.1 t.2.2)
      (ctx.isPPTOn_samplePreThEk.preprocess (hp.prod (.const r))) hcont

private theorem isOraclePPTOn_bindPreThEk {Op α γ : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {param : α → NoiseParam F} (r : ℕ)
    (hp : ComputableInPolyTime param encIn (encNoiseParam F))
    {cont : (a : α) → List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) →
      ctx.D (param a) → ctx.K (param a) → FunctionOracleComp Op γ}
    (hcont : IsOraclePPTOn (encSigma encIn (fun a => ctx.encPreThEk (param a))) encOut
      (fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    IsOraclePPTOn encIn encOut (fun a => do
      let pre ← ProbOracleComp.sample
        (sampleOverrides (K := ctx.K (param a)) (D := ctx.D (param a)) r)
      let th ← ProbOracleComp.sample ($ᵗ ctx.D (param a))
      let ek ← ProbOracleComp.sample ($ᵗ ctx.K (param a))
      cont a pre th ek) :=
  (isOraclePPTOn_bind_dep (Op := Op) (encβ := fun a => ctx.encPreThEk (param a))
    (cont := fun a t => cont a t.1 t.2.1 t.2.2)
    (by simpa only [ProbOracleComp.sample_map] using
      (ctx.isPPTOn_samplePreThEk.preprocess (hp.prod (.const r))).isOraclePPTOn) hcont).congr
    fun _ _ _ _ => by
      simp only [samplePreThEk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]

private theorem computable_appendOverrides {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F}
    {pre suf : (a : α) → List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    (hpre : ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a)) enc encBits)
    (hsuf : ComputableInPolyTime (fun a => (suf a).map (ctx.encOverride (p a)))
      enc (encList encBits)) :
    ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a ++ suf a))
      enc encBits := by
  have hpreL : ComputableInPolyTime (fun a => (pre a).map (ctx.encOverride (p a)))
      enc (encList encBits) :=
    hpre.of_enc_eq fun a => (encList_eq_encList_bits_map (ctx.encOverride (p a)) (pre a)).symm
  exact (by realize_ppt : ComputableInPolyTime
    (fun a => (pre a).map (ctx.encOverride (p a)) ++ (suf a).map (ctx.encOverride (p a)))
    enc (encList encBits)).of_enc_eq fun a => by
    rw [encList_eq_encList_bits_map (ctx.encOverride (p a)), List.map_append]
    rfl

private theorem computable_singletonOverride {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F} {t : (a : α) → ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
    (ht : ComputableInPolyTime (fun a => ctx.encOverride (p a) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) [t a]) enc encBits :=
  (by realize_ppt : ComputableInPolyTime (fun a => [ctx.encOverride (p a) (t a)])
    enc (encList encBits)).of_enc_eq fun _ => by
    rw [encList_eq_encList_bits_map]
    rfl

private theorem computable_twoExpGenPair :
    ComputableInPolyTime
      (fun x : TwoExpState F =>
        (⟨x.1.1, (x.1.2 • (ctx.scheme x.1.1).g, x.2 • (ctx.scheme x.1.1).g)⟩ : ParamInput F _))
      (encTwoExpState F) (encParamInput F _ (encGroupPair F)) := by
  have hp := twoExpState_param (F := F)
  have hA := computable_familySmul hp (twoExpState_fst (F := F)) (ctx.computable_familyGen hp)
  have hB := computable_familySmul hp (twoExpState_snd (F := F)) (ctx.computable_familyGen hp)
  exact paramInput_mk hp ((hA.prod hB).of_enc_eq fun _ => rfl)

private theorem computable_twoExpDHInputsArgs {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool) :
    ComputableInPolyTime
      (fun x : Σ y : TwoExpState F, Ctx y.1.1 =>
        (⟨x.1.1.1, (x.1.1.2 • (ctx.scheme x.1.1.1).g, x.1.2 • (ctx.scheme x.1.1.1).g, 0, x.2)⟩ :
          ParamInput F _))
      (encSigma (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1))
      (encParamInput F _ (encDHInputsArgs F encCtx)) := by
  have hsfst := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encCtx x.1.1)
  have hp := (twoExpState_param (F := F)).comp hsfst
  have hA := computable_familySmul hp ((twoExpState_fst (F := F)).comp hsfst)
    (ctx.computable_familyGen hp)
  have hB := computable_familySmul hp ((twoExpState_snd (F := F)).comp hsfst)
    (ctx.computable_familyGen hp)
  have h0 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (encNoiseParam_desc_polyTime F hp)
  have hc := computable_sigmaSnd_word (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1)
  exact paramInput_mk hp ((hA.prod (hB.prod (h0.prod hc))).of_enc_eq fun _ => rfl)

private theorem isOraclePPTOn_suffixStepCore {Ctx Q R : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool) (encQ : ∀ p, Q p ↪ List Bool) (encR : ∀ p, R p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ)
    (base : ∀ param : NoiseParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    (qFn : ∀ param, HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) → Q param)
    (hqFn : ComputableInPolyTime (fun x : ParamInput F _ => encQ x.param (qFn x.param x.val))
      (encParamInput F _ ctx.encInp) encBits)
    (mkOv : ∀ param, R param → ctx.K param × ctx.D param × ctx.K param)
    (hMkOv : ComputableInPolyTime
      (fun x : ParamInput F R => ctx.encOverride x.param (mkOv x.param x.val))
      (encParamInput F R encR) encBits)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F, OracleCodec Op (Q param) fun _ => R param)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decR : ∀ param : NoiseParam F, List Bool → R param)
    (hDecR : ComputableInPolyTime (fun x : NoiseParam F × List Bool => encR x.1 (decR x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param => do
      let b ← ProbOracleComp.sample (base param)
      let pre ← ProbOracleComp.sample (sampleOverrides (K := ctx.K param) (D := ctx.D param) r)
      let th ← ProbOracleComp.sample ($ᵗ ctx.D param)
      let ek ← ProbOracleComp.sample ($ᵗ ctx.K param)
      let rep ← (c param).queryWord (fun _ => replyCap param) (fun _ => decR param) (qFn param b.1)
      ProbOracleComp.sample
        ((if ideal then $ᵗ (ctx.K param × ctx.K param)
          else pure ((ctx.scheme param).split ((ctx.scheme param).evalPatternWith p b.1 k k
            (pre ++ [((ctx.scheme param).initChainingKey, th, ek), mkOv param rep])).2.1)) >>=
          A param b.2
            ((ctx.scheme param).evalPatternWith p b.1 k k
              (pre ++ [((ctx.scheme param).initChainingKey, th, ek), mkOv param rep])).1
            ((ctx.scheme param).evalPatternWith p b.1 k k
              (pre ++ [((ctx.scheme param).initChainingKey, th, ek),
                mkOv param rep])).2.1.core.handshakeHash)) := by
  let S1 := Σ param : NoiseParam F,
    HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) × Ctx param
  let S2 := Σ x : S1, List (ctx.K x.1 × ctx.D x.1 × ctx.K x.1) × ctx.D x.1 × ctx.K x.1
  let enc1 := encSigma (encNoiseParam F) (fun param => encProd (ctx.encInp param) (encCtx param))
  let enc2 := encSigma enc1 (fun x : S1 => ctx.encPreThEk x.1)
  let enc3 := encSigma enc2 (fun x : S2 => encR x.1.1)
  refine isOraclePPTOn_bind_dep (encβ := fun param => encProd (ctx.encInp param) (encCtx param))
    (by simpa only [ProbOracleComp.sample_map] using hBase.isOraclePPTOn) ?_
  have hf01 := ComputableInPolyTime.sigmaFst (encNoiseParam F)
    (fun param => encProd (ctx.encInp param) (encCtx param))
  refine ctx.isOraclePPTOn_bindPreThEk r hf01 ?_
  have hf12 := ComputableInPolyTime.sigmaFst enc1 (fun x : S1 => ctx.encPreThEk x.1)
  have hp2 := hf01.comp hf12
  have hbase2 : ComputableInPolyTime
      (fun x : S2 => (ctx.encInp x.1.1 x.1.2.1, encCtx x.1.1 x.1.2.2)) enc2 encBitsPair :=
    ((computable_sigmaSnd_word (encNoiseParam F)
      (fun param => encProd (ctx.encInp param) (encCtx param))).comp hf12).of_enc_eq fun _ => rfl
  refine isOraclePPTOn_bindQueryWord opEncoding c hp2
    (hqFn.comp (paramInput_mk hp2 hbase2.fst')) hEncQ hReplyCap hDecR ?_
  have hsfst := ComputableInPolyTime.sigmaFst enc2 (fun x : S2 => encR x.1.1)
  have hp3 := hp2.comp hsfst
  have hbase3 := hbase2.comp hsfst
  have htri3 : ComputableInPolyTime
      (fun x : Σ y : S2, R y.1.1 =>
        (encList (ctx.encOverride x.1.1.1) x.1.2.1, ctx.encD x.1.1.1 x.1.2.2.1,
         ctx.encK x.1.1.1 x.1.2.2.2)) enc3 encBitsTriple :=
    ((computable_sigmaSnd_word enc1 (fun x : S1 => ctx.encPreThEk x.1)).comp hsfst).of_enc_eq
      fun _ => rfl
  have ht1 : ComputableInPolyTime
      (fun x : Σ y : S2, R y.1.1 =>
        ctx.encOverride x.1.1.1 ((ctx.scheme x.1.1.1).initChainingKey, x.1.2.2.1, x.1.2.2.2))
      enc3 encBits :=
    ((ctx.hInitCK.comp hp3).prod (htri3.snd'.fst'.prod htri3.snd'.snd')).of_enc_eq fun _ => rfl
  have ht2 : ComputableInPolyTime
      (fun x : Σ y : S2, R y.1.1 => ctx.encOverride x.1.1.1 (mkOv x.1.1.1 x.2)) enc3 encBits :=
    hMkOv.comp (paramInput_mk hp3 (computable_sigmaSnd_word enc2 (fun x : S2 => encR x.1.1)))
  have hsuf : ComputableInPolyTime
      (fun x : Σ y : S2, R y.1.1 =>
        [ctx.encOverride x.1.1.1 ((ctx.scheme x.1.1.1).initChainingKey, x.1.2.2.1, x.1.2.2.2),
         ctx.encOverride x.1.1.1 (mkOv x.1.1.1 x.2)]) enc3 (encList encBits) := by realize_ppt
  have hov3 := ctx.computable_appendOverrides htri3.fst'
    (suf := fun x : Σ y : S2, R y.1.1 =>
      [((ctx.scheme x.1.1.1).initChainingKey, x.1.2.2.1, x.1.2.2.2), mkOv x.1.1.1 x.2]) hsuf
  exact (ctx.isPPTOn_finishStage encCtx p A hA ideal hp3 (.const k) (.const k)
    hbase3.fst' hov3 hbase3.snd').isOraclePPTOn

/-- **Classical uniform strict oracle-PPT certificate for `suffixStepPRF2`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_suffixStepPRF2 {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ) (evJ : MixEvent)
    (base : ∀ param : NoiseParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F,
      OracleCodec Op (F.Carrier param.desc) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F (fun param => F.Carrier param.desc) => (c x.param).encodeQuery x.val)
      (encParamInput F _ (familyEncG F)) (encProd opEncoding encBits))
    (decKK : ∀ param : NoiseParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : NoiseParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).suffixStepPRF2 p k r evJ (base param) (A param) ideal)) := by
  simp only [suffixStepPRF2, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  have hqFn := ctx.computable_mixGroupInputW
    ((paramInput_val (F := F) (encβ := ctx.encInp)).of_enc_eq (encD := encInpW)
      (g := fun x => ctx.mapInp x.param x.val) fun x => by
        simp only [encBits_apply, ctx.encInp_eq_mapInp]) evJ
  have hMkOv : ComputableInPolyTime
      (fun x : ParamInput F (fun param => ctx.K param × ctx.K param) =>
        ctx.encOverride x.param (x.val.1, (ctx.scheme x.param).initHash, x.val.2))
      (encParamInput F _ ctx.encKeyPair) encBits := by
    have hp : ComputableInPolyTime ParamInput.param (encParamInput F _ ctx.encKeyPair)
        (encNoiseParam F) := paramInput_param
    have hv : ComputableInPolyTime
        (fun x : ParamInput F (fun param => ctx.K param × ctx.K param) =>
          (ctx.encK x.param x.val.1, ctx.encK x.param x.val.2))
        (encParamInput F _ ctx.encKeyPair) encBitsPair :=
      (paramInput_val (F := F)).of_enc_eq fun _ => rfl
    exact (hv.fst'.prod ((ctx.hInitHash.comp hp).prod hv.snd')).of_enc_eq fun _ => rfl
  exact ctx.isOraclePPTOn_suffixStepCore encCtx (familyEncG F) ctx.encKeyPair p k r base hBase A hA
    ideal (fun _ inp => inp.mixGroupInput evJ) hqFn
    (fun param kk => (kk.1, (ctx.scheme param).initHash, kk.2)) hMkOv
    opEncoding c hEncQ decKK hDecKK replyCap hReplyCap

/-- **Classical uniform strict oracle-PPT certificate for `suffixStepPRF3`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_suffixStepPRF3 {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ)
    (base : ∀ param : NoiseParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F,
      OracleCodec Op (ctx.PSK param) fun _ => ctx.K param × ctx.D param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.PSK => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encPSK) (encProd opEncoding encBits))
    (decKDK : ∀ param : NoiseParam F, List Bool → ctx.K param × ctx.D param × ctx.K param)
    (hDecKDK : ComputableInPolyTime
      (fun x : NoiseParam F × List Bool => ctx.encOverride x.1 (decKDK x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKDK param)
        ((ctx.scheme param).suffixStepPRF3 p k r (base param) (A param) ideal)) := by
  simp only [suffixStepPRF3, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  have hqFn : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param)) =>
        ctx.encPSK x.param x.val.psk) (encParamInput F _ ctx.encInp) encBits := by
    have hm : ComputableInPolyTime (fun x => ctx.mapInp x.param x.val)
        (encParamInput F _ ctx.encInp) encInpW :=
      (paramInput_val (F := F)).of_enc_eq fun x => by
        simp only [encBits_apply, ctx.encInp_eq_mapInp]
    exact encHandshakeDHInputs_psk_polyTime encBits encBits hm
  exact ctx.isOraclePPTOn_suffixStepCore encCtx ctx.encPSK ctx.encOverride p k r base hBase A hA
    ideal (fun _ inp => inp.psk) hqFn (fun _ t => t) paramInput_val
    opEncoding c hEncQ decKDK hDecKDK replyCap hReplyCap

/-- **Uniform strict-PPT certificate for `suffixSplitKDF`** over `(1^n, d, keys)`. -/
theorem isPPTOn_suffixSplitKDF {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (base : ∀ param : NoiseParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ ctx.encKeyPair) encBool
      (fun x => (ctx.scheme x.param).suffixSplitKDF p k (base x.param) (A x.param) x.val) := by
  unfold suffixSplitKDF
  let S0 := ParamInput F (fun p => ctx.K p × ctx.K p)
  let S1 := Σ x : S0, HandshakeDHInputs (F.Carrier x.param.desc) (ctx.PSK x.param) × Ctx x.param
  let S2 := Σ x : S1, List (ctx.K x.1.param × ctx.D x.1.param × ctx.K x.1.param) ×
    ctx.D x.1.param × ctx.K x.1.param
  let enc0 := encParamInput F (fun p => ctx.K p × ctx.K p) ctx.encKeyPair
  let enc1 := encSigma enc0 (fun x : S0 => encProd (ctx.encInp x.param) (encCtx x.param))
  let enc2 := encSigma enc1 (fun x : S1 => ctx.encPreThEk x.1.param)
  refine isPPTOn_bind_dep
    (encβ := fun x : S0 => encProd (ctx.encInp x.param) (encCtx x.param))
    (hBase.preprocess paramInput_param) ?_
  have hf01 := ComputableInPolyTime.sigmaFst enc0
    (fun x : S0 => encProd (ctx.encInp x.param) (encCtx x.param))
  refine ctx.isPPTOn_bindPreThEk (p.mixSchedule.length - 1 - k)
    ((paramInput_param (F := F)).comp hf01) ?_
  have hf12 := ComputableInPolyTime.sigmaFst enc1 (fun x : S1 => ctx.encPreThEk x.1.param)
  have hs0 : ComputableInPolyTime (fun x : S2 => x.1.1) enc2 enc0 := hf01.comp hf12
  have hp2 := (paramInput_param (F := F)).comp hs0
  have hkeys2 := (paramInput_val (F := F)).comp hs0
  have hbase2 : ComputableInPolyTime
      (fun x : S2 => (ctx.encInp x.1.1.param x.1.2.1, encCtx x.1.1.param x.1.2.2))
      enc2 encBitsPair :=
    ((computable_sigmaSnd_word enc0 (fun x : S0 =>
      encProd (ctx.encInp x.param) (encCtx x.param))).comp hf12).of_enc_eq fun _ => rfl
  have htri2 : ComputableInPolyTime
      (fun x : S2 => (encList (ctx.encOverride x.1.1.param) x.2.1,
        ctx.encD x.1.1.param x.2.2.1, ctx.encK x.1.1.param x.2.2.2)) enc2 encBitsTriple :=
    (computable_sigmaSnd_word enc1 (fun x : S1 => ctx.encPreThEk x.1.param)).of_enc_eq
      fun _ => rfl
  have ht1 : ComputableInPolyTime
      (fun x : S2 => ctx.encOverride x.1.1.param
        ((ctx.scheme x.1.1.param).initChainingKey, x.2.2.1, x.2.2.2)) enc2 encBits :=
    ((ctx.hInitCK.comp hp2).prod (htri2.snd'.fst'.prod htri2.snd'.snd')).of_enc_eq fun _ => rfl
  have hsuf : ComputableInPolyTime
      (fun x : S2 => [ctx.encOverride x.1.1.param
        ((ctx.scheme x.1.1.param).initChainingKey, x.2.2.1, x.2.2.2)]) enc2 (encList encBits) := by
    realize_ppt
  have hov2 := ctx.computable_appendOverrides htri2.fst'
    (suf := fun x : S2 => [((ctx.scheme x.1.1.param).initChainingKey, x.2.2.1, x.2.2.2)]) hsuf
  have hcomp := ctx.computable_evalWith_split_view encCtx p hp2 (.const k) (.const k)
    hbase2.fst' hov2 hbase2.snd'
  have harg : ComputableInPolyTime
      (fun x : S2 =>
        let r := (ctx.scheme x.1.1.param).evalPatternWith p x.1.2.1 k k
          (x.2.1 ++ [((ctx.scheme x.1.1.param).initChainingKey, x.2.2.1, x.2.2.2)])
        (⟨x.1.1.param, (x.1.2.2, r.1, r.2.1.core.handshakeHash, x.1.1.val)⟩ : ParamInput F _))
      enc2 (encParamInput F _ (ctx.encStageView encCtx)) :=
    paramInput_mk hp2
      ((hbase2.snd'.prod (hcomp.snd'.fst'.prod (hcomp.snd'.snd'.prod hkeys2))).of_enc_eq
        fun _ => rfl)
  exact hA.preprocess harg

/-- **Uniform strict-PPT certificate for `dhAnchorBase`** over `(1^n, d)`. -/
theorem isPPTOn_dhAnchorBase {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (sampleCtx : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → F.Carrier param.desc →
      Ctx param → HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits) :
    IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$>
        (ctx.scheme param).dhAnchorBase (familySampleExp F param) (sampleCtx param)
          (mkInputs param)) := by
  simp only [dhAnchorBase, map_bind, map_pure]
  refine isPPTOn_bind2Exp ?_
  refine isPPTOn_bind_dep (encβ := fun x : TwoExpState F => encCtx x.1.1)
    (hSampleCtx.preprocess ctx.computable_twoExpGenPair) ?_
  have hc3 := computable_sigmaSnd_word (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1)
  have hinp3 := hMk.comp (ctx.computable_twoExpDHInputsArgs encCtx)
  have hfin : ComputableInPolyTime
      (fun x : Σ y : TwoExpState F, Ctx y.1.1 =>
        encProd (ctx.encInp x.1.1.1) (encCtx x.1.1.1)
          (mkInputs x.1.1.1 (x.1.1.2 • (ctx.scheme x.1.1.1).g)
            (x.1.2 • (ctx.scheme x.1.1.1).g) 0 x.2, x.2))
      (encSigma (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1)) encBits :=
    (hinp3.prod hc3).of_enc_eq fun _ => rfl
  exact hfin.isPPTOn

/-- Uniform family DDH distinguisher wrapping `NoiseCompilerScheme.dhAnchorToDDH` for a
`PrimeOrderGroupFamily` `F`. -/
@[expose] noncomputable def dhAnchorToDDHFamily {Ctx : NoiseParam F → Type}
    (p : HandshakePattern)
    (sampleCtx : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ProbComp (Ctx param))
    (mkInputs : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → F.Carrier param.desc →
      Ctx param → HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param))
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (ideal : Bool) : F.DDHDistinguisher :=
  fun n d X Y Z =>
    let param : NoiseParam F := ⟨n, d⟩
    (ctx.scheme param).dhAnchorToDDH p (sampleCtx param) (mkInputs param) (A param) ideal X Y Z

/-- **Uniform strict-PPT DDH distinguisher certificate for `dhAnchorToDDH`**: directly discharges
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT` (one uniform machine on `F.encDDHInput`). -/
theorem isPPT_dhAnchorToDDH {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern)
    (sampleCtx : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → F.Carrier param.desc →
      Ctx param → HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits)
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool) :
    (ctx.dhAnchorToDDHFamily p sampleCtx mkInputs A ideal).IsPPT := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (ctx.scheme ⟨x.secParam, x.groupParameters⟩).dhAnchorToDDH p
      (sampleCtx ⟨x.secParam, x.groupParameters⟩) (mkInputs ⟨x.secParam, x.groupParameters⟩)
      (A ⟨x.secParam, x.groupParameters⟩) ideal x.leftPublic x.rightPublic x.candidateShared
  unfold dhAnchorToDDH
  have hp := ddhInput_param F
  have hX := F.encDDHInput_leftPublic_polyTime .id'
  have hY := F.encDDHInput_rightPublic_polyTime .id'
  have hZ := F.encDDHInput_candidateShared_polyTime .id'
  have hctxArg : ComputableInPolyTime
      (fun x : F.DDHInput => (⟨⟨x.secParam, x.groupParameters⟩, (x.leftPublic, x.rightPublic)⟩ :
        ParamInput F _)) F.encDDHInput (encParamInput F _ (encGroupPair F)) :=
    paramInput_mk hp ((hX.prod hY).of_enc_eq fun _ => rfl)
  refine isPPTOn_bind_dep (encβ := fun x : F.DDHInput => encCtx ⟨x.secParam, x.groupParameters⟩)
    (hSampleCtx.preprocess hctxArg) ?_
  have hsfst := ComputableInPolyTime.sigmaFst F.encDDHInput
    (fun x : F.DDHInput => encCtx ⟨x.secParam, x.groupParameters⟩)
  have hc := computable_sigmaSnd_word F.encDDHInput
    (fun x : F.DDHInput => encCtx ⟨x.secParam, x.groupParameters⟩)
  have hinp := hMk.comp (paramInput_mk (hp.comp hsfst)
    (((hX.comp hsfst).prod ((hY.comp hsfst).prod ((hZ.comp hsfst).prod hc))).of_enc_eq
      (encD := encBits) (g := fun x => encDHInputsArgs F encCtx
        ⟨x.1.secParam, x.1.groupParameters⟩
        (x.1.leftPublic, x.1.rightPublic, x.1.candidateShared, x.2)) fun _ => rfl))
  have hov0 : ComputableInPolyTime
      (fun x : Σ y : F.DDHInput, Ctx ⟨y.secParam, y.groupParameters⟩ =>
        encList (ctx.encOverride ⟨x.1.secParam, x.1.groupParameters⟩) [])
      (encSigma F.encDDHInput (fun x : F.DDHInput => encCtx ⟨x.secParam, x.groupParameters⟩))
      encBits :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun _ => by
      simp only [encList_nil, encBits_apply]
  refine (ctx.isPPTOn_finishStage encCtx p A hA ideal (hp.comp hsfst)
    (.const 0) (.const 0) hinp hov0 hc).congr fun x => ?_
  cases ideal <;> simp [evalPattern]

/-- **Asymptotic DDH negligibility corollary for `dhAnchorToDDH`**: under `F.DDH setup`, the
setup-averaged DDH advantage of `dhAnchorToDDHFamily` is negligible in `n`. -/
theorem negligible_dhAnchorToDDH_of_ddh {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {Ctx : NoiseParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern)
    (sampleCtx : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → F.Carrier param.desc →
      Ctx param → HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits)
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool) :
    Negligible fun n =>
      Game.advantage
        (F.ddhRealGame setup (ctx.dhAnchorToDDHFamily p sampleCtx mkInputs A ideal) n)
        (F.ddhRandomGame setup (ctx.dhAnchorToDDHFamily p sampleCtx mkInputs A ideal) n) :=
  hDDH _ (ctx.isPPT_dhAnchorToDDH encCtx p sampleCtx hSampleCtx mkInputs hMk A hA ideal)

/-- **Classical uniform strict oracle-PPT certificate for `dhAnchorToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_dhAnchorToDualPRF {Ctx : NoiseParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (sampleCtx : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → F.Carrier param.desc →
      Ctx param → HandshakeDHInputs (F.Carrier param.desc) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits)
    (A : ∀ param : NoiseParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F, OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKK : ∀ param : NoiseParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : NoiseParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).dhAnchorToDualPRF (familySampleExp F param) p k
          (sampleCtx param) (mkInputs param) (A param) ideal)) := by
  simp only [dhAnchorToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  refine isOraclePPTOn_bind2Exp ?_
  let S3 := Σ y : TwoExpState F, Ctx y.1.1
  let enc3 := encSigma (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1)
  let enc4 := encSigma enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)
  refine isOraclePPTOn_bind_dep (encβ := fun x : TwoExpState F => encCtx x.1.1)
    (by simpa only [ProbOracleComp.sample_map] using
      (hSampleCtx.preprocess ctx.computable_twoExpGenPair).isOraclePPTOn) ?_
  have hsfst3 := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encCtx x.1.1)
  have hp3 := (twoExpState_param (F := F)).comp hsfst3
  have hc3 := computable_sigmaSnd_word (encTwoExpState F) (fun x : TwoExpState F => encCtx x.1.1)
  have hinp3 := hMk.comp (ctx.computable_twoExpDHInputsArgs encCtx)
  refine isOraclePPTOn_bindQueryWord opEncoding c hp3
    (ctx.computable_evalPatternWith_captureCK p k hp3 hinp3) hEncQ hReplyCap hDecKK ?_
  have hsfst4 := ComputableInPolyTime.sigmaFst enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)
  have hp4 := hp3.comp hsfst4
  have hrep4 : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        (ctx.encK x.1.1.1.1 x.2.1, ctx.encK x.1.1.1.1 x.2.2)) enc4 encBitsPair :=
    (computable_sigmaSnd_word enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)).of_enc_eq fun _ => rfl
  have ht : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        ctx.encOverride x.1.1.1.1 (x.2.1, (ctx.scheme x.1.1.1.1).initHash, x.2.2))
      enc4 encBits :=
    (hrep4.fst'.prod ((ctx.hInitHash.comp hp4).prod hrep4.snd')).of_enc_eq fun _ => rfl
  have hov4 := ctx.computable_singletonOverride ht
  exact (ctx.isPPTOn_finishStage encCtx p A hA ideal hp4 (.const k) (.const k)
    (hinp3.comp hsfst4) hov4 (hc3.comp hsfst4)).isOraclePPTOn

/-! ### 5. Instantiated FS, PSK, KCI, identity-hiding, and counterexample PPT certificates -/

/-- **Uniform strict-PPT certificate for `fsCtxSampler`** over `(1^n, d, X, Y)`. -/
theorem isPPTOn_fsCtxSampler :
    IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => ctx.encFSCtx x.param <$>
        fsCtxSampler (G := F.Carrier x.param.desc) (PSK := ctx.PSK x.param)
          (familySampleExp F x.param) x.val.1 x.val.2) := by
  have heq : (fun x : ParamInput F (fun param => F.Carrier param.desc × F.Carrier param.desc) =>
      ctx.encFSCtx x.param <$>
        fsCtxSampler (G := F.Carrier x.param.desc) (PSK := ctx.PSK x.param)
          (familySampleExp F x.param) x.val.1 x.val.2) =
      (fun x => do
        let sI ← familyEncExp F x.param <$> familySampleExp F x.param
        let sR ← familyEncExp F x.param <$> familySampleExp F x.param
        let psk ← ctx.encPSK x.param <$> ($ᵗ ctx.PSK x.param)
        return encProd encBits (encProd encBits encBits) (sI, sR, psk)) := by
    funext x
    simp only [fsCtxSampler, map_bind, bind_map_left]
    rfl
  rw [heq]
  have := isPPTOn_familySampleExp F
  have := ctx.hUnifPSK
  realize_ppt

/-- **Uniform poly-time certificate for `fsMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_fsMkInputs :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ZMod (F.order param.desc) × ctx.PSK param)) =>
        ctx.encInp x.param
          ((ctx.scheme x.param).fsMkInputs x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F ctx.encFSCtx)) encBits := by
  let encIn := encParamInput F _ (encDHInputsArgs F ctx.encFSCtx)
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ZMod (F.order param.desc) × ctx.PSK param)) =>
        (F.encode x.param.desc x.val.1, F.encode x.param.desc x.val.2.1,
         F.encode x.param.desc x.val.2.2.1, familyEncExp F x.param x.val.2.2.2.1,
         familyEncExp F x.param x.val.2.2.2.2.1, ctx.encPSK x.param x.val.2.2.2.2.2))
      encIn (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits encBits))))) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have hgen := ctx.computable_familyGen hp
  have hsI := computable_familySmul hp hval.snd'.snd'.snd'.fst' hgen
  have hsR := computable_familySmul hp hval.snd'.snd'.snd'.snd'.fst' hgen
  have hes := computable_familySmul hp hval.snd'.snd'.snd'.snd'.fst' hval.fst'
  have hse := computable_familySmul hp hval.snd'.snd'.snd'.fst' hval.snd'.fst'
  have hmul := computable_familyMulExp hp hval.snd'.snd'.snd'.fst' hval.snd'.snd'.snd'.snd'.fst'
  have hss := computable_familySmul hp hmul hgen
  exact (hsI.prod (hsR.prod (hval.fst'.prod (hval.snd'.fst'.prod (hval.snd'.snd'.fst'.prod
    (hes.prod (hse.prod (hss.prod hval.snd'.snd'.snd'.snd'.snd')))))))).of_enc_eq fun _ => rfl

/-- **Uniform strict-PPT certificate for `fsViewAdapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_fsViewAdapter
    (A : ∀ param : NoiseParam F,
      NoiseFSAdversary (F.Carrier param.desc) (F.order param.desc)
        (ctx.K param) (ctx.D param) (ctx.PSK param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encFSView) encBool (fun x => A x.param x.val)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView ctx.encFSCtx)) encBool
      (fun x => fsViewAdapter (A x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  let encIn := encParamInput F _ (ctx.encStageView ctx.encFSCtx)
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ZMod (F.order param.desc) × ctx.PSK param) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        ((familyEncExp F x.param x.val.1.1, familyEncExp F x.param x.val.1.2.1,
          ctx.encPSK x.param x.val.1.2.2),
         ctx.encTranscript x.param x.val.2.1, ctx.encD x.param x.val.2.2.1,
         ctx.encKeyPair x.param x.val.2.2.2))
      encIn (encProd encBitsTriple (encProd encBits (encProd encBits encBits))) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ZMod (F.order param.desc) × ctx.PSK param) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        (⟨x.param, ⟨x.val.1.1, x.val.1.2.1, x.val.1.2.2, x.val.2.1, x.val.2.2.1, x.val.2.2.2⟩⟩ :
          ParamInput F _)) encIn (encParamInput F _ ctx.encFSView) :=
    paramInput_mk hp
      ((hval.fst'.fst'.prod (hval.fst'.snd'.fst'.prod (hval.fst'.snd'.snd'.prod
        (hval.snd'.fst'.prod (hval.snd'.snd'.fst'.prod hval.snd'.snd'.snd'))))).of_enc_eq
        fun _ => rfl)
  exact hA.preprocess harg

private theorem computable_ofScalars {α : Type} {enc : α ↪ List Bool}
    {p : α → NoiseParam F}
    {sI sR eI eR : (a : α) → ZMod (F.order (p a).desc)} {psk : (a : α) → ctx.PSK (p a)}
    (hp : ComputableInPolyTime p enc (encNoiseParam F))
    (hsI : ComputableInPolyTime (fun a => familyEncExp F (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => familyEncExp F (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => familyEncExp F (p a) (eI a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => familyEncExp F (p a) (eR a)) enc encBits)
    (hpsk : ComputableInPolyTime (fun a => ctx.encPSK (p a) (psk a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encInp (p a)
        (HandshakeDHInputs.ofScalars (ctx.scheme (p a)).g ⟨sI a, sR a, eI a, eR a, psk a⟩))
      enc encBits := by
  have hgen := ctx.computable_familyGen hp
  have hsIP := computable_familySmul hp hsI hgen
  have hsRP := computable_familySmul hp hsR hgen
  have heIP := computable_familySmul hp heI hgen
  have heRP := computable_familySmul hp heR hgen
  have hEE := computable_familySmul hp (computable_familyMulExp hp heI heR) hgen
  have hES := computable_familySmul hp (computable_familyMulExp hp heI hsR) hgen
  have hSE := computable_familySmul hp (computable_familyMulExp hp hsI heR) hgen
  have hSS := computable_familySmul hp (computable_familyMulExp hp hsI hsR) hgen
  exact (hsIP.prod (hsRP.prod (heIP.prod (heRP.prod
    (hEE.prod (hES.prod (hSE.prod (hSS.prod hpsk)))))))).of_enc_eq fun _ => rfl

private theorem computable_fourExpInp (psk₀ : ∀ param : NoiseParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encNoiseParam F) encBits) :
    ComputableInPolyTime
      (fun x : FourExpState F => ctx.encInp x.1.1.1.1
        (HandshakeDHInputs.ofScalars (ctx.scheme x.1.1.1.1).g
          ⟨x.1.1.1.2, x.1.1.2, x.1.2, x.2, psk₀ x.1.1.1.1⟩))
      (encFourExpState F) encBits :=
  ctx.computable_ofScalars (fourExpState_param (F := F)) (fourExpState_sI (F := F))
    (fourExpState_sR (F := F)) (fourExpState_eI (F := F)) (fourExpState_eR (F := F))
    (hPsk0.comp (fourExpState_param (F := F)))

private theorem fourExpState_tuple :
    ComputableInPolyTime
      (fun x : FourExpState F => encFourExp F x.1.1.1.1 (x.1.1.1.2, x.1.1.2, x.1.2, x.2))
      (encFourExpState F) encBits :=
  ((fourExpState_sI (F := F)).prod ((fourExpState_sR (F := F)).prod
    ((fourExpState_eI (F := F)).prod (fourExpState_eR (F := F))))).of_enc_eq fun _ => rfl

/-- **Uniform strict-PPT certificate for `pskBase`** over `(1^n, d)` for any uniformly
polynomial-time dummy PSK family `psk₀`. -/
theorem isPPTOn_pskBase (psk₀ : ∀ param : NoiseParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encNoiseParam F) encBits) :
    IsPPTOn (encNoiseParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encFourExp F param) <$>
        (ctx.scheme param).pskBase (familySampleExp F param) (psk₀ param)) := by
  simp only [pskBase, map_bind, map_pure]
  refine isPPTOn_bind4Exp ?_
  have hfin : ComputableInPolyTime
      (fun x : FourExpState F => encProd (ctx.encInp x.1.1.1.1) (encFourExp F x.1.1.1.1)
        (HandshakeDHInputs.ofScalars (ctx.scheme x.1.1.1.1).g
          ⟨x.1.1.1.2, x.1.1.2, x.1.2, x.2, psk₀ x.1.1.1.1⟩,
          (x.1.1.1.2, x.1.1.2, x.1.2, x.2))) (encFourExpState F) encBits :=
    ((ctx.computable_fourExpInp psk₀ hPsk0).prod (fourExpState_tuple (F := F))).of_enc_eq
      fun _ => rfl
  exact hfin.isPPTOn

/-- **Uniform strict-PPT certificate for `pskViewAdapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_pskViewAdapter
    (A : ∀ param : NoiseParam F,
      NoisePSKAdversary (F.Carrier param.desc) (F.order param.desc)
        (ctx.K param) (ctx.D param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encPSKView) encBool (fun x => A x.param x.val)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView (encFourExp F))) encBool
      (fun x => pskViewAdapter (A x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  let encIn := encParamInput F _ (ctx.encStageView (encFourExp F))
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ZMod (F.order param.desc) ×
            ZMod (F.order param.desc) × ZMod (F.order param.desc)) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        ((familyEncExp F x.param x.val.1.1, familyEncExp F x.param x.val.1.2.1,
          familyEncExp F x.param x.val.1.2.2.1, familyEncExp F x.param x.val.1.2.2.2),
         ctx.encTranscript x.param x.val.2.1, ctx.encD x.param x.val.2.2.1,
         ctx.encKeyPair x.param x.val.2.2.2))
      encIn (encProd (encProd encBits encBitsTriple) (encProd encBits (encProd encBits encBits))) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ZMod (F.order param.desc) ×
            ZMod (F.order param.desc) × ZMod (F.order param.desc)) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        (⟨x.param, ⟨x.val.1.1, x.val.1.2.1, x.val.1.2.2.1, x.val.1.2.2.2,
          x.val.2.1, x.val.2.2.1, x.val.2.2.2⟩⟩ : ParamInput F _))
      encIn (encParamInput F _ ctx.encPSKView) :=
    paramInput_mk hp
      ((hval.fst'.fst'.prod (hval.fst'.snd'.fst'.prod (hval.fst'.snd'.snd'.fst'.prod
        (hval.fst'.snd'.snd'.snd'.prod (hval.snd'.fst'.prod
          (hval.snd'.snd'.fst'.prod hval.snd'.snd'.snd')))))).of_enc_eq fun _ => rfl)
  exact hA.preprocess harg

/-- **Classical uniform strict oracle-PPT certificate for `pskToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. Certifies classical uniform strict oracle-PPT (not QPT) for the DH-assumption-free
PSK confidentiality reduction. -/
theorem isOraclePPTOn_pskToDualPRF (psk₀ : ∀ param : NoiseParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encNoiseParam F) encBits)
    (p : HandshakePattern) (k : ℕ)
    (A : ∀ param : NoiseParam F,
      NoisePSKAdversary (F.Carrier param.desc) (F.order param.desc)
        (ctx.K param) (ctx.D param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encPSKView) encBool (fun x => A x.param x.val))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F,
      OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.D param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKDK : ∀ param : NoiseParam F, List Bool → ctx.K param × ctx.D param × ctx.K param)
    (hDecKDK : ComputableInPolyTime
      (fun x : NoiseParam F × List Bool => ctx.encOverride x.1 (decKDK x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKDK param)
        ((ctx.scheme param).pskToDualPRF (familySampleExp F param) (psk₀ param) p k
          (A param) ideal)) := by
  simp only [pskToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  refine isOraclePPTOn_bind4Exp ?_
  have hp4 := fourExpState_param (F := F)
  have hinp4 := ctx.computable_fourExpInp psk₀ hPsk0
  refine isOraclePPTOn_bindQueryWord opEncoding c hp4
    (ctx.computable_evalPatternWith_captureCK p k hp4 hinp4) hEncQ hReplyCap hDecKDK ?_
  have hsfst := ComputableInPolyTime.sigmaFst (encFourExpState F)
    (fun x : FourExpState F => ctx.encOverride x.1.1.1.1)
  have hov5 := ctx.computable_singletonOverride
    (computable_sigmaSnd_word (encFourExpState F)
      (fun x : FourExpState F => ctx.encOverride x.1.1.1.1))
  exact (ctx.isPPTOn_finishStage (encFourExp F) p (fun param => pskViewAdapter (A param))
    (ctx.isPPTOn_pskViewAdapter A hA) ideal (hp4.comp hsfst) (.const k) (.const k)
    (hinp4.comp hsfst) hov5 ((fourExpState_tuple (F := F)).comp hsfst)).isOraclePPTOn

/-- **Uniform strict-PPT certificate for `kciCtxSampler`** over `(1^n, d, X, Y)`. -/
theorem isPPTOn_kciCtxSampler {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (phase1 : ∀ param : NoiseParam F,
      F.Carrier param.desc → F.Carrier param.desc → ZMod (F.order param.desc) →
        ctx.PSK param → ProbComp (ZMod (F.order param.desc) × St₁ param))
    (hP1 : IsPPTOn (encParamInput F _ ctx.encKCIPhase1In) encBits
      (fun x => encKCIPhase1Out F encSt₁ x.param <$>
        phase1 x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => ctx.encKCICtx encSt₁ x.param <$>
        kciCtxSampler (familySampleExp F x.param) (phase1 x.param) x.val.1 x.val.2) := by
  simp only [kciCtxSampler, map_bind, map_pure]
  let S0 := ParamInput F (fun param => F.Carrier param.desc × F.Carrier param.desc)
  let S1 := Σ x : S0, ZMod (F.order x.param.desc)
  let S2 := Σ x : S1, ctx.PSK x.1.param
  let enc0 := encParamInput F (fun param => F.Carrier param.desc × F.Carrier param.desc)
    (encGroupPair F)
  let enc1 := encSigma enc0 (fun x : S0 => familyEncExp F x.param)
  let enc2 := encSigma enc1 (fun x : S1 => ctx.encPSK x.1.param)
  let enc3 := encSigma enc2 (fun x : S2 => encKCIPhase1Out F encSt₁ x.1.1.param)
  refine isPPTOn_bind_dep (encβ := fun x : S0 => familyEncExp F x.param)
    ((isPPTOn_familySampleExp F).preprocess paramInput_param) ?_
  have hf01 := ComputableInPolyTime.sigmaFst enc0 (fun x : S0 => familyEncExp F x.param)
  refine isPPTOn_bind_dep (encβ := fun x : S1 => ctx.encPSK x.1.param)
    (ctx.hUnifPSK.preprocess ((paramInput_param (F := F)).comp hf01)) ?_
  have hf12 := ComputableInPolyTime.sigmaFst enc1 (fun x : S1 => ctx.encPSK x.1.param)
  have hp2 : ComputableInPolyTime (fun x : S2 => x.1.1.param) enc2 (encNoiseParam F) :=
    (paramInput_param (F := F)).comp (hf01.comp hf12)
  have hxy2 : ComputableInPolyTime
      (fun x : S2 => (F.encode x.1.1.param.desc x.1.1.val.1, F.encode x.1.1.param.desc x.1.1.val.2))
      enc2 encBitsPair :=
    ((paramInput_val (F := F)).comp (hf01.comp hf12)).of_enc_eq fun _ => rfl
  have hsComp2 := (computable_sigmaSnd_word enc0 (fun x : S0 => familyEncExp F x.param)).comp hf12
  have hpsk2 := computable_sigmaSnd_word enc1 (fun x : S1 => ctx.encPSK x.1.param)
  have hp1Arg : ComputableInPolyTime
      (fun x : S2 => (⟨x.1.1.param, (x.1.1.val.1, x.1.1.val.2, x.1.2, x.2)⟩ : ParamInput F _))
      enc2 (encParamInput F _ ctx.encKCIPhase1In) :=
    paramInput_mk hp2
      ((hxy2.fst'.prod (hxy2.snd'.prod (hsComp2.prod hpsk2))).of_enc_eq fun _ => rfl)
  refine isPPTOn_bind_dep (encβ := fun x : S2 => encKCIPhase1Out F encSt₁ x.1.1.param)
    (hP1.preprocess hp1Arg) ?_
  have hsfst := ComputableInPolyTime.sigmaFst enc2
    (fun x : S2 => encKCIPhase1Out F encSt₁ x.1.1.param)
  have hres3 : ComputableInPolyTime
      (fun x : Σ y : S2, ZMod (F.order y.1.1.param.desc) × St₁ y.1.1.param =>
        (familyEncExp F x.1.1.1.param x.2.1, encSt₁ x.1.1.1.param x.2.2)) enc3 encBitsPair :=
    (computable_sigmaSnd_word enc2 (fun x : S2 => encKCIPhase1Out F encSt₁ x.1.1.param)).of_enc_eq
      fun _ => rfl
  have hfin : ComputableInPolyTime
      (fun x : Σ y : S2, ZMod (F.order y.1.1.param.desc) × St₁ y.1.1.param =>
        ctx.encKCICtx encSt₁ x.1.1.1.param (x.1.1.2, x.1.2, x.2.1, x.2.2)) enc3 encBits :=
    ((hsComp2.comp hsfst).prod ((hpsk2.comp hsfst).prod (hres3.fst'.prod hres3.snd'))).of_enc_eq
      fun _ => rfl
  exact hfin.isPPTOn

private theorem computable_kciMkInputs {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) (isResp : Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param)) =>
        ctx.encInp x.param (if isResp then
            (ctx.scheme x.param).respKCIMkInputs (St₁ := St₁ x.param)
              x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2
          else
            (ctx.scheme x.param).initKCIMkInputs (St₁ := St₁ x.param)
              x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits := by
  let encIn := encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param)) =>
        (F.encode x.param.desc x.val.1, F.encode x.param.desc x.val.2.1,
         F.encode x.param.desc x.val.2.2.1, familyEncExp F x.param x.val.2.2.2.1,
         ctx.encPSK x.param x.val.2.2.2.2.1, familyEncExp F x.param x.val.2.2.2.2.2.1,
         encSt₁ x.param x.val.2.2.2.2.2.2))
      encIn (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits (encProd encBits (encProd encBits encBits)))))) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have hgen := ctx.computable_familyGen hp
  have hsComp := computable_familySmul hp hval.snd'.snd'.snd'.fst' hgen
  have heA := computable_familySmul hp hval.snd'.snd'.snd'.snd'.snd'.fst' hgen
  have hee := computable_familySmul hp hval.snd'.snd'.snd'.snd'.snd'.fst' hval.snd'.fst'
  have hss := computable_familySmul hp hval.snd'.snd'.snd'.fst' hval.fst'
  cases isResp with
  | true =>
    have hes := computable_familySmul hp
      (computable_familyMulExp hp hval.snd'.snd'.snd'.snd'.snd'.fst' hval.snd'.snd'.snd'.fst') hgen
    exact (hval.fst'.prod (hsComp.prod (heA.prod (hval.snd'.fst'.prod
      (hee.prod (hes.prod (hval.snd'.snd'.fst'.prod
        (hss.prod hval.snd'.snd'.snd'.snd'.fst')))))))).of_enc_eq fun _ => rfl
  | false =>
    have hse := computable_familySmul hp
      (computable_familyMulExp hp hval.snd'.snd'.snd'.fst' hval.snd'.snd'.snd'.snd'.snd'.fst') hgen
    exact (hsComp.prod (hval.fst'.prod (hval.snd'.fst'.prod (heA.prod
      (hee.prod (hval.snd'.snd'.fst'.prod (hse.prod
        (hss.prod hval.snd'.snd'.snd'.snd'.fst')))))))).of_enc_eq fun _ => rfl

/-- **Uniform poly-time certificate for `respKCIMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_respKCIMkInputs {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param)) =>
        ctx.encInp x.param ((ctx.scheme x.param).respKCIMkInputs (St₁ := St₁ x.param)
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits :=
  ctx.computable_kciMkInputs encSt₁ true

/-- **Uniform poly-time certificate for `initKCIMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_initKCIMkInputs {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.desc × F.Carrier param.desc × F.Carrier param.desc ×
            (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param)) =>
        ctx.encInp x.param ((ctx.scheme x.param).initKCIMkInputs (St₁ := St₁ x.param)
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits :=
  ctx.computable_kciMkInputs encSt₁ false

/-- **Uniform strict-PPT certificate for `kciPhase2Adapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_kciPhase2Adapter {St₁ : NoiseParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (phase2 : ∀ param : NoiseParam F,
      St₁ param → List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hP2 : IsPPTOn (encParamInput F _ (ctx.encStageView encSt₁)) encBool
      (fun x => phase2 x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView (ctx.encKCICtx encSt₁))) encBool
      (fun x => kciPhase2Adapter (phase2 x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  let encIn := encParamInput F _ (ctx.encStageView (ctx.encKCICtx encSt₁))
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        ((familyEncExp F x.param x.val.1.1, ctx.encPSK x.param x.val.1.2.1,
          familyEncExp F x.param x.val.1.2.2.1, encSt₁ x.param x.val.1.2.2.2),
         ctx.encTranscript x.param x.val.2.1, ctx.encD x.param x.val.2.2.1,
         ctx.encKeyPair x.param x.val.2.2.2))
      encIn (encProd (encProd encBits encBitsTriple) (encProd encBits (encProd encBits encBits))) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.desc) × ctx.PSK param × ZMod (F.order param.desc) × St₁ param) ×
            List (CompiledMessage (F.Carrier param.desc) (ctx.CTStatic param) (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        (⟨x.param, (x.val.1.2.2.2, x.val.2.1, x.val.2.2.1, x.val.2.2.2)⟩ : ParamInput F _))
      encIn (encParamInput F _ (ctx.encStageView encSt₁)) :=
    paramInput_mk hp ((hval.fst'.snd'.snd'.snd'.prod (hval.snd'.fst'.prod
      (hval.snd'.snd'.fst'.prod hval.snd'.snd'.snd'))).of_enc_eq fun _ => rfl)
  exact hP2.preprocess harg

private theorem computable_ikPreESState (isPSK : Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param => F.Carrier param.desc × F.Carrier param.desc) =>
        ctx.mapSym x.param ((ctx.scheme x.param).ikPreESState isPSK x.val.1 x.val.2))
      (encParamInput F _ (encGroupPair F)) encSymW := by
  let encIn := encParamInput F _ (encGroupPair F)
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param => F.Carrier param.desc × F.Carrier param.desc) =>
        (F.encode x.param.desc x.val.1, F.encode x.param.desc x.val.2))
      encIn encBitsPair :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have hck0 := ctx.hInitCK.comp hp
  have hh1 := ctx.computable_mixHashG hp (ctx.hInitHash.comp hp) hval.fst'
  have hh2 := ctx.computable_mixHashG hp hh1 hval.snd'
  cases isPSK with
  | false =>
    exact sym_mk hck0 hh2 (ComputableInPolyTime.const none) (ComputableInPolyTime.const 0)
  | true =>
    have h2 := ctx.computable_hkdf2 hp hck0 hval.snd'
    exact sym_mk h2.fst' hh2 ((ComputableInPolyTime.optionSome encBits).comp h2.snd')
      (ComputableInPolyTime.const 0)

/-- Uniform family DDH distinguisher wrapping `NoiseCompilerScheme.ikInitStaticToDDH` for a
`PrimeOrderGroupFamily` `F`. -/
@[expose] noncomputable def ikInitStaticToDDHFamily {St : NoiseParam F → Type}
    (isPSK : Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (b : Bool) : F.DDHDistinguisher :=
  fun n d X Y Z =>
    (ctx.scheme ⟨n, d⟩).ikInitStaticToDDH isPSK (A ⟨n, d⟩) b X Y Z

/-- **Uniform strict-PPT DDH distinguisher certificate for `ikInitStaticToDDH`**: directly
discharges `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_ikInitStaticToDDH {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ (familyEncG F)) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2))
    (b : Bool) :
    (ctx.ikInitStaticToDDHFamily isPSK A b).IsPPT := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (ctx.scheme ⟨x.secParam, x.groupParameters⟩).ikInitStaticToDDH isPSK
      (A ⟨x.secParam, x.groupParameters⟩) b x.leftPublic x.rightPublic x.candidateShared
  unfold ikInitStaticToDDH
  have hp := ddhInput_param F
  have hX := F.encDDHInput_leftPublic_polyTime .id'
  have hY := F.encDDHInput_rightPublic_polyTime .id'
  have hZ := F.encDDHInput_candidateShared_polyTime .id'
  let S1 := Σ y : F.DDHInput, F.Carrier y.groupParameters × F.Carrier y.groupParameters ×
    St ⟨y.secParam, y.groupParameters⟩
  let enc1 := encSigma F.encDDHInput
    (fun x : F.DDHInput => encIKChooseOut F encSt ⟨x.secParam, x.groupParameters⟩)
  refine isPPTOn_bind_dep
    (encβ := fun x : F.DDHInput => encIKChooseOut F encSt ⟨x.secParam, x.groupParameters⟩)
    (hChoose.preprocess (paramInput_mk hp hY)) ?_
  have hsfst := ComputableInPolyTime.sigmaFst F.encDDHInput
    (fun x : F.DDHInput => encIKChooseOut F encSt ⟨x.secParam, x.groupParameters⟩)
  have hp1 := hp.comp hsfst
  have hX1 := hX.comp hsfst
  have hch : ComputableInPolyTime
      (fun x : S1 => (F.encode x.1.groupParameters x.2.1, F.encode x.1.groupParameters x.2.2.1,
        encSt ⟨x.1.secParam, x.1.groupParameters⟩ x.2.2.2)) enc1 encBitsTriple :=
    (computable_sigmaSnd_word F.encDDHInput
      (fun x : F.DDHInput => encIKChooseOut F encSt ⟨x.secParam, x.groupParameters⟩)).of_enc_eq
        fun _ => rfl
  have hpre := (ctx.computable_ikPreESState isPSK).comp
    (paramInput_mk hp1 (((hY.comp hsfst).prod hX1).of_enc_eq (encD := encBits)
      (g := fun x => encGroupPair F ⟨x.1.secParam, x.1.groupParameters⟩
        (x.1.rightPublic, x.1.leftPublic)) fun _ => rfl))
  have hkES := (ctx.computable_hkdf2 hp1 (ctx.sym_ck hpre) (hZ.comp hsfst)).snd'
  have hpt : ComputableInPolyTime
      (fun x : S1 => F.encode x.1.groupParameters (if b then x.2.2.1 else x.2.1))
      enc1 encBits := by
    cases b with
    | false => exact hch.fst'
    | true => exact hch.snd'.fst'
  have hct := ctx.computable_encStatic hp1 hkES hpt (ctx.sym_hh hpre) (.const 0)
  have harg : ComputableInPolyTime
      (fun x : S1 =>
        let pre := (ctx.scheme ⟨x.1.secParam, x.1.groupParameters⟩).ikPreESState isPSK
          x.1.rightPublic x.1.leftPublic
        let kES := ((ctx.scheme ⟨x.1.secParam, x.1.groupParameters⟩).hkdf2
          pre.core.chainingKey x.1.candidateShared).2
        (⟨⟨x.1.secParam, x.1.groupParameters⟩, (x.2.2.2, x.1.leftPublic,
          (ctx.scheme ⟨x.1.secParam, x.1.groupParameters⟩).aeadStatic.encrypt
            kES (if b then x.2.2.1 else x.2.1) pre.core.handshakeHash 0)⟩ : ParamInput F _))
      enc1 (encParamInput F _ (ctx.encIKGuessIn encSt)) :=
    paramInput_mk hp1 ((hch.snd'.snd'.prod (hX1.prod hct)).of_enc_eq fun _ => rfl)
  exact hGuess.preprocess harg

/-- **Asymptotic DDH negligibility corollary for `ikInitStaticToDDH`**: under `F.DDH setup`, the
setup-averaged DDH advantage of `ikInitStaticToDDHFamily` is negligible in `n`. -/
theorem negligible_ikInitStaticToDDH_of_ddh {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {St : NoiseParam F → Type} (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ (familyEncG F)) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2))
    (b : Bool) :
    Negligible fun n =>
      Game.advantage
        (F.ddhRealGame setup (ctx.ikInitStaticToDDHFamily isPSK A b) n)
        (F.ddhRandomGame setup (ctx.ikInitStaticToDDHFamily isPSK A b) n) :=
  hDDH _ (ctx.isPPT_ikInitStaticToDDH encSt isPSK A hChoose hGuess b)

private theorem computable_ikTwoExpPreESState {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool) :
    ComputableInPolyTime
      (fun x : Σ y : TwoExpState F, F.Carrier y.1.1.desc × F.Carrier y.1.1.desc × St y.1.1 =>
        ctx.mapSym x.1.1.1 ((ctx.scheme x.1.1.1).ikPreESState isPSK
          (x.1.2 • (ctx.scheme x.1.1.1).g) (x.1.1.2 • (ctx.scheme x.1.1.1).g)))
      (encSigma (encTwoExpState F) (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1))
      encSymW := by
  have hsfst := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  have hp := (twoExpState_param (F := F)).comp hsfst
  have hEI := computable_familySmul hp ((twoExpState_fst (F := F)).comp hsfst)
    (ctx.computable_familyGen hp)
  have hSR := computable_familySmul hp ((twoExpState_snd (F := F)).comp hsfst)
    (ctx.computable_familyGen hp)
  exact (ctx.computable_ikPreESState isPSK).comp
    (paramInput_mk hp ((hSR.prod hEI).of_enc_eq (encD := encBits)
      (g := fun x => encGroupPair F x.1.1.1
        (x.1.2 • (ctx.scheme x.1.1.1).g, x.1.1.2 • (ctx.scheme x.1.1.1).g)) fun _ => rfl))

/-- **Classical uniform strict oracle-PPT certificate for `ikInitStaticToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_ikInitStaticToDualPRF {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ (familyEncG F)) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2))
    (b : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : NoiseParam F, OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKK : ∀ param : NoiseParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : NoiseParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encParamBits F) encBits)
    (replyCap : NoiseParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encNoiseParam F) encUnary) :
    IsOraclePPTOn (encNoiseParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).ikInitStaticToDualPRF (familySampleExp F param)
          isPSK (A param) b)) := by
  simp only [ikInitStaticToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query]
  refine isOraclePPTOn_bind2Exp ?_
  let S3 := Σ y : TwoExpState F, F.Carrier y.1.1.desc × F.Carrier y.1.1.desc × St y.1.1
  let enc3 := encSigma (encTwoExpState F) (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  let enc4 := encSigma enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)
  have hp2 := twoExpState_param (F := F)
  have hSR2 := computable_familySmul hp2 (twoExpState_snd (F := F)) (ctx.computable_familyGen hp2)
  refine isOraclePPTOn_bind_dep (encβ := fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
    (by simpa only [ProbOracleComp.sample_map] using
      (hChoose.preprocess (paramInput_mk hp2 hSR2)).isOraclePPTOn) ?_
  have hsfst3 := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  have hp3 := hp2.comp hsfst3
  have hpre3 := ctx.computable_ikTwoExpPreESState encSt isPSK
  refine isOraclePPTOn_bindQueryWord opEncoding c hp3 (ctx.sym_ck hpre3) hEncQ hReplyCap hDecKK ?_
  have hsfst4 := ComputableInPolyTime.sigmaFst enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)
  have hp4 := hp3.comp hsfst4
  have hEI4 := computable_familySmul hp4 ((twoExpState_fst (F := F)).comp (hsfst3.comp hsfst4))
    (ctx.computable_familyGen hp4)
  have hch4 : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        (F.encode x.1.1.1.1.desc x.1.2.1, F.encode x.1.1.1.1.desc x.1.2.2.1,
          encSt x.1.1.1.1 x.1.2.2.2)) enc4 encBitsTriple :=
    ((computable_sigmaSnd_word (encTwoExpState F)
      (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)).comp hsfst4).of_enc_eq fun _ => rfl
  have hk4 : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        (ctx.encK x.1.1.1.1 x.2.1, ctx.encK x.1.1.1.1 x.2.2)) enc4 encBitsPair :=
    (computable_sigmaSnd_word enc3 (fun x : S3 => ctx.encKeyPair x.1.1.1)).of_enc_eq fun _ => rfl
  have hpt : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        F.encode x.1.1.1.1.desc (if b then x.1.2.2.1 else x.1.2.1)) enc4 encBits := by
    cases b with
    | false => exact hch4.fst'
    | true => exact hch4.snd'.fst'
  have hct := ctx.computable_encStatic hp4 hk4.snd' hpt ((ctx.sym_hh hpre3).comp hsfst4) (.const 0)
  have harg : ComputableInPolyTime
      (fun x : Σ y : S3, ctx.K y.1.1.1 × ctx.K y.1.1.1 =>
        let pre := (ctx.scheme x.1.1.1.1).ikPreESState isPSK
          (x.1.1.2 • (ctx.scheme x.1.1.1.1).g) (x.1.1.1.2 • (ctx.scheme x.1.1.1.1).g)
        (⟨x.1.1.1.1, (x.1.2.2.2, x.1.1.1.2 • (ctx.scheme x.1.1.1.1).g,
          (ctx.scheme x.1.1.1.1).aeadStatic.encrypt
            x.2.2 (if b then x.1.2.2.1 else x.1.2.1) pre.core.handshakeHash 0)⟩ : ParamInput F _))
      enc4 (encParamInput F _ (ctx.encIKGuessIn encSt)) :=
    paramInput_mk hp4 ((hch4.snd'.snd'.prod (hEI4.prod hct)).of_enc_eq fun _ => rfl)
  exact (hGuess.preprocess harg).isOraclePPTOn

/-- **Uniform strict-PPT certificate for `ikInitStaticToAEADChoose`** over `(1^n, d)`. -/
theorem isPPTOn_ikInitStaticToAEADChoose {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ (familyEncG F)) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val)) :
    IsPPTOn (encNoiseParam F) encBits (fun param =>
      ctx.encIKAEADChooseOut encSt param <$>
        (ctx.scheme param).ikInitStaticToAEADChoose (familySampleExp F param) isPSK (A param)) := by
  simp only [ikInitStaticToAEADChoose, map_bind, map_pure]
  refine isPPTOn_bind2Exp ?_
  let S3 := Σ y : TwoExpState F, F.Carrier y.1.1.desc × F.Carrier y.1.1.desc × St y.1.1
  let enc3 := encSigma (encTwoExpState F) (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  have hp2 := twoExpState_param (F := F)
  have hSR2 := computable_familySmul hp2 (twoExpState_snd (F := F)) (ctx.computable_familyGen hp2)
  refine isPPTOn_bind_dep (encβ := fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
    (hChoose.preprocess (paramInput_mk hp2 hSR2)) ?_
  have hsfst := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  have hEI3 := computable_familySmul (hp2.comp hsfst) ((twoExpState_fst (F := F)).comp hsfst)
    (ctx.computable_familyGen (hp2.comp hsfst))
  have hch3 : ComputableInPolyTime
      (fun x : S3 => (F.encode x.1.1.1.desc x.2.1, F.encode x.1.1.1.desc x.2.2.1,
        encSt x.1.1.1 x.2.2.2)) enc3 encBitsTriple :=
    (computable_sigmaSnd_word (encTwoExpState F)
      (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)).of_enc_eq fun _ => rfl
  have hhh3 := ctx.sym_hh (ctx.computable_ikTwoExpPreESState encSt isPSK)
  exact ((hch3.fst'.prod (hch3.snd'.fst'.prod
    (hhh3.prod (hch3.snd'.snd'.prod hEI3)))).of_enc_eq (encD := encBits) (g := fun x =>
      ctx.encIKAEADChooseOut encSt x.1.1.1 (x.2.1, x.2.2.1,
        ((ctx.scheme x.1.1.1).ikPreESState isPSK (x.1.2 • (ctx.scheme x.1.1.1).g)
          (x.1.1.2 • (ctx.scheme x.1.1.1).g)).core.handshakeHash,
        x.2.2.2, x.1.1.2 • (ctx.scheme x.1.1.1).g)) fun _ => rfl).isPPTOn

/-- **Uniform strict-PPT certificate for `ikInitStaticToAEADGuess`** over `(1^n, d, stE, ctS)`. -/
theorem isPPTOn_ikInitStaticToAEADGuess {St : NoiseParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool)
    (A : ∀ param : NoiseParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.desc) (ctx.CTStatic param) (St param))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2)) :
    IsPPTOn (encParamInput F _ (ctx.encIKAEADGuessIn encSt)) encBool
      (fun x => ikInitStaticToAEADGuess (A x.param) x.val.1 x.val.2) := by
  let encIn := encParamInput F _ (ctx.encIKAEADGuessIn encSt)
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param => (St param × F.Carrier param.desc) × ctx.CTStatic param) =>
        ((encSt x.param x.val.1.1, F.encode x.param.desc x.val.1.2), ctx.encS x.param x.val.2))
      encIn (encProd encBitsPair encBits) :=
    (paramInput_val (F := F)).of_enc_eq fun _ => rfl
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param => (St param × F.Carrier param.desc) × ctx.CTStatic param) =>
        (⟨x.param, (x.val.1.1, x.val.1.2, x.val.2)⟩ : ParamInput F _))
      encIn (encParamInput F _ (ctx.encIKGuessIn encSt)) :=
    paramInput_mk hp ((hval.fst'.fst'.prod (hval.fst'.snd'.prod hval.snd')).of_enc_eq fun _ => rfl)
  exact hGuess.preprocess harg

private def extractEphemeral? {G CTStatic : Type} (wt : WireToken G CTStatic) : Option G :=
  match wireTokenToSum wt with
  | Sum.inl pk => some pk
  | Sum.inr _ => none

private def parseIKTwoMsgEphem? {G CTStatic CTEmpty : Type}
    (tr : List (CompiledMessage G CTStatic CTEmpty)) : Option (G × G) :=
  match tr with
  | [m1, m2] =>
    match m1.wireTokens, m2.wireTokens with
    | [.ephemeral eIPub, _], [.ephemeral eRPub] => some (eIPub, eRPub)
    | _, _ => none
  | _ => none

private theorem parseIKTwoMsgEphem?_mapMsg (p : NoiseParam F)
    (tr : List (CompiledMessage (F.Carrier p.desc) (ctx.CTStatic p) (ctx.CTEmpty p))) :
    parseIKTwoMsgEphem? (tr.map (ctx.mapMsg p)) =
      (parseIKTwoMsgEphem? tr).map (Prod.map (F.encode p.desc) (F.encode p.desc)) := by
  rcases tr with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩
  · rfl
  · rfl
  · rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
      (try cases w1) <;> (try cases u1) <;> rfl
  · rfl

private theorem computable_parseIKTwoMsgEphem? :
    ComputableInPolyTime
      (parseIKTwoMsgEphem? (G := List Bool) (CTStatic := List Bool) (CTEmpty := List Bool))
      encTrW (encOption encBitsPair) := by
  have hExt : ComputableInPolyTime
      (extractEphemeral? (G := List Bool) (CTStatic := List Bool)) encWTW (encOption encBits) := by
    have := computable_wireTokenToSum encBits encBits
    unfold extractEphemeral?
    realize_ppt
  have hm1 := ComputableInPolyTime.listHeadDWithInput (encIn := encTrW) (encA := encMsgW)
    ComputableInPolyTime.id' (ComputableInPolyTime.const ⟨[], none⟩)
  have hm2 := ComputableInPolyTime.listHeadDWithInput (encIn := encTrW) (encA := encMsgW)
    (ComputableInPolyTime.listTail encMsgW) (ComputableInPolyTime.const ⟨[], none⟩)
  have hwt1 := encCompiledMessage_wireTokens_polyTime encBits encBits encBits hm1
  have hwt2 := encCompiledMessage_wireTokens_polyTime encBits encBits encBits hm2
  have he1 := hExt.comp (ComputableInPolyTime.listHeadDWithInput hwt1
    (ComputableInPolyTime.const (.ephemeral [])))
  have he2 := hExt.comp (ComputableInPolyTime.listHeadDWithInput hwt2
    (ComputableInPolyTime.const (.ephemeral [])))
  have hlen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_list encMsgW) (ComputableInPolyTime.const 2)
  have hl1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length_list encWTW).comp hwt1) (ComputableInPolyTime.const 2)
  have hl2 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length_list encWTW).comp hwt2) (ComputableInPolyTime.const 1)
  have hcond := ComputableInPolyTime.bool_and' hlen
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hl1 hl2)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome he1)
        (ComputableInPolyTime.optionIsSome he2)))
  have hval := (ComputableInPolyTime.optionSome encBitsPair).comp
    ((ComputableInPolyTime.optionGetDWithInput he1 (ComputableInPolyTime.const [])).prod
      (ComputableInPolyTime.optionGetDWithInput he2 (ComputableInPolyTime.const [])))
  refine (ComputableInPolyTime.ite' hcond hval (ComputableInPolyTime.const none)).of_enc_eq
    fun tr => ?_
  rcases tr with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩
  · rfl
  · rfl
  · rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
      (try cases w1) <;> (try cases u1) <;> rfl
  · rfl

private def ikNoEEInputs (p : NoiseParam F)
    (v : NoiseFSView (F.Carrier p.desc) (F.order p.desc) (ctx.K p) (ctx.D p)
      (ctx.PSK p) (ctx.CTStatic p) (ctx.CTEmpty p))
    (pr : F.Carrier p.desc × F.Carrier p.desc) :
    HandshakeDHInputs (F.Carrier p.desc) (ctx.PSK p) :=
  ⟨v.initStaticPriv • (ctx.scheme p).g, v.respStaticPriv • (ctx.scheme p).g, pr.1, pr.2, 0,
   v.respStaticPriv • pr.1, v.initStaticPriv • pr.2,
   (v.initStaticPriv * v.respStaticPriv) • (ctx.scheme p).g, v.psk⟩

private def ikNoEEBit (p : NoiseParam F)
    (v : NoiseFSView (F.Carrier p.desc) (F.order p.desc) (ctx.K p) (ctx.D p)
      (ctx.PSK p) (ctx.CTStatic p) (ctx.CTEmpty p)) : Bool :=
  match parseIKTwoMsgEphem? v.transcript with
  | none => false
  | some pr => decide (v.challengeKeys = (ctx.scheme p).split
      ((ctx.scheme p).evalPattern noisePatternIKNoEE (ctx.ikNoEEInputs p v pr)).2)

/-- **Uniform strict-PPT certificate for the defensive counterexample attacker `ikNoEEFSAttack`**:
proves the passive Forward-Secrecy attack against `noisePatternIKNoEE` runs in uniform strict-PPT
over `(1^n, d)` and the encoded `NoiseFSView` across the entire `PrimeOrderGroupFamily` `F`. -/
theorem isPPTOn_ikNoEEFSAttack :
    IsPPTOn (encParamInput F _ ctx.encFSView) encBool
      (fun x => (ctx.scheme x.param).ikNoEEFSAttack x.val) := by
  let encIn := encParamInput F _ ctx.encFSView
  have hp : ComputableInPolyTime ParamInput.param encIn (encNoiseParam F) := paramInput_param
  have hval : ComputableInPolyTime (fun x : ParamInput F _ =>
      (familyEncExp F x.param x.val.initStaticPriv, familyEncExp F x.param x.val.respStaticPriv,
       ctx.encPSK x.param x.val.psk, x.val.transcript.map (ctx.mapMsg x.param),
       ctx.encD x.param x.val.handshakeHash, ctx.encKeyPair x.param x.val.challengeKeys)) encIn
      (encProd encBits (encProd encBits (encProd encBits (encProd encTrW encBitsPair)))) :=
    (paramInput_val (F := F)).of_enc_eq fun x => by
      simp only [encNoiseFSView_apply, encNoiseFSViewFields, encProd_apply,
        ctx.encTranscript_eq_mapMsg, encBits_apply]
  have hparse := (computable_parseIKTwoMsgEphem?.comp hval.snd'.snd'.snd'.fst').of_enc_eq
    (encD := encOption encBitsPair)
    (g := fun x => (parseIKTwoMsgEphem? x.val.transcript).map
      (Prod.map (F.encode x.param.desc) (F.encode x.param.desc))) fun x => by
        simp only [Function.comp_apply, ctx.parseIKTwoMsgEphem?_mapMsg]
  have hisSome : ComputableInPolyTime (fun x => (parseIKTwoMsgEphem? x.val.transcript).isSome)
      encIn encBool := by
    simpa only [Option.isSome_map] using ComputableInPolyTime.optionIsSome hparse
  have h0 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (encNoiseParam_desc_polyTime F hp)
  have hpairG := (ComputableInPolyTime.optionGetDWithInput hparse (h0.prod h0)).of_enc_eq
    (encD := encBitsPair) (g := fun x =>
      let pr := (parseIKTwoMsgEphem? x.val.transcript).getD (0, 0)
      (F.encode x.param.desc pr.1, F.encode x.param.desc pr.2)) fun x => by
        cases parseIKTwoMsgEphem? x.val.transcript <;> rfl
  have hgen := ctx.computable_familyGen hp
  have hss := computable_familySmul hp (computable_familyMulExp hp hval.fst' hval.snd'.fst') hgen
  have hinp := ((computable_familySmul hp hval.fst' hgen).prod
    ((computable_familySmul hp hval.snd'.fst' hgen).prod (hpairG.fst'.prod (hpairG.snd'.prod
      (h0.prod ((computable_familySmul hp hval.snd'.fst' hpairG.fst').prod
        ((computable_familySmul hp hval.fst' hpairG.snd').prod
          (hss.prod hval.snd'.snd'.fst')))))))).of_enc_eq (encD := encBits)
    (g := fun x => ctx.encInp x.param (ctx.ikNoEEInputs x.param x.val
      ((parseIKTwoMsgEphem? x.val.transcript).getD (0, 0)))) fun _ => rfl
  have heval := ((ctx.computable_evalPattern noisePatternIKNoEE).comp
    (paramInput_mk hp hinp)).of_enc_eq (encD := encProd encBits encSymW)
    (g := fun x : ParamInput F _ =>
      let r := (ctx.scheme x.param).evalPattern noisePatternIKNoEE
        (ctx.ikNoEEInputs x.param x.val ((parseIKTwoMsgEphem? x.val.transcript).getD (0, 0)))
      (ctx.encTranscript x.param r.1, ctx.mapSym x.param r.2)) fun x => by
        simp only [encProd_apply, encBits_apply, ctx.encSym_eq_mapSym, Function.comp_apply]
  have hsp := (ctx.computable_splitOp hp (ctx.sym_ck heval.snd')).of_enc_eq (encD := encBits)
    (g := fun x => ctx.encKeyPair x.param ((ctx.scheme x.param).split
      ((ctx.scheme x.param).evalPattern noisePatternIKNoEE (ctx.ikNoEEInputs x.param x.val
        ((parseIKTwoMsgEphem? x.val.transcript).getD (0, 0)))).2)) fun _ => rfl
  have hbit := (ComputableInPolyTime.ite' hisSome
    (ComputableInPolyTime.decide_eq' hval.snd'.snd'.snd'.snd'.snd' hsp) (.const false)).of_enc_eq
    (encD := encBool) (g := fun x : ParamInput F _ => ctx.ikNoEEBit x.param x.val) fun x => by
      cases h : parseIKTwoMsgEphem? x.val.transcript with
      | none => simp [ikNoEEBit, h]
      | some pr =>
        simp only [ikNoEEBit, h, Option.isSome_some, Option.getD_some, ↓reduceIte,
          (ctx.encKeyPair x.param).injective.eq_iff]
  refine hbit.isPPTOn.congr fun x => ?_
  unfold ikNoEEFSAttack ikNoEEBit parseIKTwoMsgEphem? ikNoEEInputs
  rcases x.val.transcript with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩ <;> try rfl
  rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
    (try cases w1) <;> (try cases u1) <;> rfl

end EvaluatorCerts

end NoiseCompilerFamilyCtx

/-! ### 6. Growing-parameter positive witness (`schnorrGroups`) and negative witnesses -/

section Witnesses

private noncomputable def schnorrNoiseScheme (p : NoiseParam schnorrGroups) :
    NoiseCompilerScheme (schnorrGroups.Carrier p.desc) (schnorrGroups.order p.desc)
      Bool Bool Bool (schnorrGroups.Carrier p.desc × Bool) Bool where
  g := schnorrGroups.generator p.desc
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck ((schnorrGroups.encode p.desc dh).headD false), ck)
  hkdf3 ck psk := (xor ck psk, psk, ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad _ =>
        (pt + (if k then schnorrGroups.generator p.desc else 0), ad)
      decrypt := fun k ct ad _ =>
        if ct.2 = ad then
          some (ct.1 - (if k then schnorrGroups.generator p.desc else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [(if (schnorrGroups.encode p.desc x).headD false then 1 else 0)]
  encodeDigest d := [if d then 1 else 0]
  encodeCTStatic c := [if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private theorem schnorrNoise_aeadStatic_correct (p : NoiseParam schnorrGroups) :
    (schnorrNoiseScheme p).aeadStatic.Correct := by
  intro k pt ad n
  simp [schnorrNoiseScheme]

private theorem schnorrNoise_aeadEmpty_correct (p : NoiseParam schnorrGroups) :
    (schnorrNoiseScheme p).aeadEmpty.Correct := by
  intro k pt ad n
  cases pt
  simp [schnorrNoiseScheme]

private theorem computable_encBool_head :
    ComputableInPolyTime (fun x : Bool => encBool x) encBool encBits :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computable_encBool_decode :
    ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
  ComputableInPolyTime.bitsHeadDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const false)

private theorem schnorr_paramPairBoolG_val :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × schnorrGroups.Carrier p.desc) =>
        (x.val.1, schnorrGroups.encode x.param.desc x.val.2))
      (encParamPair schnorrGroups (fun _ => encBool) (familyEncG schnorrGroups))
      (encProd encBool encBits) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBool_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool) => x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBool :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBoolPair_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) => x.val)
      (encParamPair schnorrGroups (fun _ => encBool) (fun _ => encBool))
      (encProd encBool encBool) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_computable_mixHashBool :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1 [if x.val.2 then 1 else 0]))
      (encParamPair schnorrGroups (fun _ => encBool) (fun _ => encBool)) encBits := by
  have hval := schnorr_paramBoolPair_val
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool (xor x.val.1 x.val.2))
      (encParamPair schnorrGroups (fun _ => encBool) (fun _ => encBool)) encBits).of_enc_eq
    fun x => by
      simp only [schnorrNoiseScheme, List.headD_cons]
      cases x.val.2 <;> rfl

private theorem schnorr_hHkdf2 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × schnorrGroups.Carrier p.desc) =>
        let r := (schnorrNoiseScheme x.param).hkdf2 x.val.1 x.val.2
        (encBool r.1, encBool r.2))
      (encParamPair schnorrGroups (fun _ => encBool) (familyEncG schnorrGroups)) encBitsPair := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_head
  have := computable_encBool_decode
  unfold schnorrNoiseScheme
  realize_ppt

private theorem schnorr_hHkdf3 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        let r := (schnorrNoiseScheme x.param).hkdf3 x.val.1 x.val.2
        (encBool r.1, encBool r.2.1, encBool r.2.2))
      (encParamPair schnorrGroups (fun _ => encBool) (fun _ => encBool)) encBitsTriple := by
  have hval := schnorr_paramBoolPair_val
  have := computable_encBool_head
  unfold schnorrNoiseScheme
  realize_ppt

private theorem schnorr_hSplitOp :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        let r := (schnorrNoiseScheme x.param).splitOp x.val
        (encBool r.1, encBool r.2))
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBitsPair := by
  have hval := schnorr_paramBool_val
  have := computable_encBool_head
  unfold schnorrNoiseScheme
  realize_ppt

private theorem schnorr_hMixHashG :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × schnorrGroups.Carrier p.desc) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeGroup x.val.2)))
      (encParamPair schnorrGroups (fun _ => encBool) (familyEncG schnorrGroups)) encBits := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_head
  have := computable_encBool_decode
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × schnorrGroups.Carrier p.desc) =>
        encBool (xor x.val.1 ((schnorrGroups.encode x.param.desc x.val.2).headD false)))
      (encParamPair schnorrGroups (fun _ => encBool) (familyEncG schnorrGroups))
      encBits).of_enc_eq fun x => by
    simp only [schnorrNoiseScheme, List.headD_cons]
    cases (schnorrGroups.encode x.param.desc x.val.2).headD false <;> rfl

private theorem schnorr_hMixHashS :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × (schnorrGroups.Carrier p.desc × Bool)) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeCTStatic x.val.2)))
      (encParamPair schnorrGroups (fun _ => encBool)
        (fun p => encProd (familyEncG schnorrGroups p) encBool)) encBits := by
  let encIn := encParamPair schnorrGroups (fun _ => encBool)
    (fun p => encProd (familyEncG schnorrGroups p) encBool)
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × (schnorrGroups.Carrier p.desc × Bool)) =>
        (x.val.1, schnorrGroups.encode x.param.desc x.val.2.1, x.val.2.2))
      encIn (encProd encBool (encProd encBits encBool)) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have h1 := hval.fst'
  have h2 := hval.snd'.snd'
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => Bool × (schnorrGroups.Carrier p.desc × Bool)) =>
        encBool (xor x.val.1 x.val.2.2)) encIn encBits).of_enc_eq fun x => by
    simp only [schnorrNoiseScheme, List.headD_cons]
    cases x.val.2.2 <;> rfl

private theorem schnorr_hMixHashEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val []))
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits := by
  have hval := schnorr_paramBool_val
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => encBool x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits).of_enc_eq fun x => by
    simp [schnorrNoiseScheme]

private theorem schnorr_hEncStatic :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.desc × Bool × ℕ) =>
        encProd (familyEncG schnorrGroups x.param) encBool
          ((schnorrNoiseScheme x.param).aeadStatic.encrypt
            x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamAEADStaticIn schnorrGroups (fun _ => encBool) (fun _ => encBool)) encBits := by
  let encIn := encParamAEADStaticIn schnorrGroups (fun _ => encBool) (fun _ => encBool)
  have hd := encNoiseParam_desc_polyTime schnorrGroups
    (encParamInput_param_polyTime schnorrGroups _ _ (ComputableInPolyTime.id' (encIn := encIn)))
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.desc × Bool × ℕ) =>
        (x.val.1, schnorrGroups.encode x.param.desc x.val.2.1, x.val.2.2.1, x.val.2.2.2))
      encIn (encProd encBool (encProd encBits (encProd encBool encNat))) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.desc × Bool × ℕ) =>
        schnorrGroups.encode x.param.desc
          (if x.val.1 then schnorrGroups.generator x.param.desc else 0)) encIn encBits :=
    (ComputableInPolyTime.ite' hval.fst'
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)).of_enc_eq fun x => by
        cases x.val.1 <;> rfl
  exact ((PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hval.snd'.fst' hmask).prod
    hval.snd'.snd'.fst').of_enc_eq fun _ => rfl

private theorem schnorr_hEncEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool × ℕ) =>
        encBool ((schnorrNoiseScheme x.param).aeadEmpty.encrypt x.val.1 () x.val.2.1 x.val.2.2))
      (encParamAEADEmptyIn schnorrGroups (fun _ => encBool) (fun _ => encBool)) encBits := by
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool × ℕ) => x.val)
      (encParamAEADEmptyIn schnorrGroups (fun _ => encBool) (fun _ => encBool))
      (encProd encBool (encProd encBool encNat)) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have := computable_encBool_head
  unfold schnorrNoiseScheme
  realize_ppt

/-- Growing-parameter `NoiseCompilerFamilyCtx schnorrGroups` with zero
`ComputableInPolyTime.of_finite`: every group operation and primitive scales uniformly in
`(1^n, d)` across all Schnorr groups of arbitrary prime order `q`. -/
private noncomputable def schnorrNoiseCtx : NoiseCompilerFamilyCtx schnorrGroups where
  K _ := Bool
  D _ := Bool
  PSK _ := Bool
  CTStatic p := schnorrGroups.Carrier p.desc × Bool
  CTEmpty _ := Bool
  scheme := schnorrNoiseScheme
  generator_eq _ := rfl
  encK _ := encBool
  encD _ := encBool
  encPSK _ := encBool
  encS p := encProd (familyEncG schnorrGroups p) encBool
  encE _ := encBool
  hInitCK := ComputableInPolyTime.const (encBool false)
  hInitHash := ComputableInPolyTime.const (encBool false)
  hHashEmptyFlag := ComputableInPolyTime.const true
  hUnifK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encNoiseParam schnorrGroups))
  hUnifD := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encNoiseParam schnorrGroups))
  hUnifPSK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encNoiseParam schnorrGroups))
  hHkdf2 := schnorr_hHkdf2
  hHkdf3 := schnorr_hHkdf3
  hSplitOp := schnorr_hSplitOp
  hMixHashG := schnorr_hMixHashG
  hMixHashD := schnorr_computable_mixHashBool
  hMixHashS := schnorr_hMixHashS
  hMixHashE := schnorr_computable_mixHashBool
  hMixHashEmpty := schnorr_hMixHashEmpty
  hEncStatic := schnorr_hEncStatic
  hEncEmpty := schnorr_hEncEmpty

private def boolPairCodec : OracleCodec Unit Bool fun _ => Bool × Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [eq_comm]
  encodeReply _ := ⟨fun p => [p.1, p.2], fun a b h => by
    cases a; cases b; simpa using h⟩

private def decBoolPairNC (w : List Bool) : Bool × Bool :=
  (w.getD 0 false, w.getD 1 false)

private noncomputable def schnorrD23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
jointly certifies uniform `evalPattern`, unary-count `sampleOverrides`, `DDHDistinguisher.IsPPT`
for `dhAnchorToDDH`, `IsOraclePPTOn` for `dhAnchorToDualPRF` with a unary-polynomial reply cap,
uniform `ikNoEEFSAttack`, asymptotic `negligible_dhAnchorToDDH_of_ddh`, and concrete `IKpsk2` FS
and PSK bounds with explicit `δ = 1 / 2 ^ p.secParam` for every `p : NoiseParam schnorrGroups`. -/
private example (setup : ℕ → PMF schnorrGroups.Desc) (hDDH : schnorrGroups.DDH setup) :
    (∀ p : NoiseParam schnorrGroups,
      let _ : Fintype (schnorrGroups.Carrier p.desc) :=
        Fintype.ofEquiv _ (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.desc))
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) false)
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) true) ≤
        (schnorrNoiseScheme p).noiseFSBound (familySampleExp schnorrGroups p)
          (1 / 2 ^ p.secParam : ℝ≥0) noisePatternIKpsk2 4 (fun _ => pure false)) ∧
    (∀ p : NoiseParam schnorrGroups,
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack false)
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack true) =
        1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹) ∧
    (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
      (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
      (fun p => (schnorrNoiseScheme p).fsMkInputs)
      (fun _ => fsViewAdapter (fun _ => pure false)) false).IsPPT ∧
    Negligible (fun n => Game.advantage
      (schnorrGroups.ddhRealGame setup
        (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
          (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
          (fun p => (schnorrNoiseScheme p).fsMkInputs)
          (fun _ => fsViewAdapter (fun _ => pure false)) false) n)
      (schnorrGroups.ddhRandomGame setup
        (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
          (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
          (fun p => (schnorrNoiseScheme p).fsMkInputs)
          (fun _ => fsViewAdapter (fun _ => pure false)) false) n)) ∧
    IsOraclePPTOn (encNoiseParam schnorrGroups) encBool (fun p =>
      boolPairCodec.toWord (fun _ => p.secParam + 2) (fun _ => decBoolPairNC)
        ((schnorrNoiseScheme p).dhAnchorToDualPRF (familySampleExp schnorrGroups p)
          noisePatternIKpsk2 4 (fsCtxSampler (familySampleExp schnorrGroups p))
          (schnorrNoiseScheme p).fsMkInputs (fsViewAdapter (fun _ => pure false)) false)) ∧
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun x => (schnorrNoiseScheme x.param).ikNoEEFSAttack x.val) := by
  have hTriv : IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun _ => pure false) := by realize_ppt
  have hEncQ : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => boolPairCodec.encodeQuery x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) (encProd encUnit encBits) := by
    have hval : ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool) => x.val)
        (encParamInput schnorrGroups _ (fun _ => encBool)) encBool :=
      (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
    unfold boolPairCodec
    realize_ppt
  have hDec : ComputableInPolyTime
      (fun x : NoiseParam schnorrGroups × List Bool =>
        schnorrNoiseCtx.encKeyPair x.1 (decBoolPairNC x.2))
      (encParamBits schnorrGroups) encBits :=
    (by unfold decBoolPairNC; realize_ppt :
      ComputableInPolyTime (fun x : NoiseParam schnorrGroups × List Bool => decBoolPairNC x.2)
        (encParamBits schnorrGroups) (encProd encBool encBool)).of_enc_eq fun _ => rfl
  have hCap : ComputableInPolyTime (fun p : NoiseParam schnorrGroups => p.secParam + 2)
      (encNoiseParam schnorrGroups) encUnary :=
    (encNoiseParam_secParam_polyTime schnorrGroups ComputableInPolyTime.id').unary_add'
      (ComputableInPolyTime.const 2)
  have _ := schnorrNoiseCtx.computable_evalPattern noisePatternIKpsk2
  have _ := schnorrNoiseCtx.isPPTOn_sampleOverrides
  have hAdapt := schnorrNoiseCtx.isPPTOn_fsViewAdapter (fun _ => fun _ => pure false) hTriv
  refine ⟨fun p => ?_,
    fun p => (schnorrNoiseScheme p).noiseIKNoEE_breaks_forwardSecrecy_counterexample,
    schnorrNoiseCtx.isPPT_dhAnchorToDDH schnorrNoiseCtx.encFSCtx noisePatternIKpsk2
      (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
      schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
      schnorrNoiseCtx.computable_fsMkInputs (fun _ => fsViewAdapter (fun _ => pure false))
      hAdapt false,
    schnorrNoiseCtx.negligible_dhAnchorToDDH_of_ddh hDDH schnorrNoiseCtx.encFSCtx noisePatternIKpsk2
      (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
      schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
      schnorrNoiseCtx.computable_fsMkInputs (fun _ => fsViewAdapter (fun _ => pure false))
      hAdapt false,
    schnorrNoiseCtx.isOraclePPTOn_dhAnchorToDualPRF schnorrNoiseCtx.encFSCtx noisePatternIKpsk2 4
      (fun p => fsCtxSampler (familySampleExp schnorrGroups p))
      schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
      schnorrNoiseCtx.computable_fsMkInputs (fun _ => fsViewAdapter (fun _ => pure false))
      hAdapt false encUnit (fun _ => boolPairCodec)
      hEncQ (fun _ => decBoolPairNC) hDec (fun p => p.secParam + 2) hCap,
    schnorrNoiseCtx.isPPTOn_ikNoEEFSAttack⟩
  let _ : Fintype (schnorrGroups.Carrier p.desc) :=
    Fintype.ofEquiv _ (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.desc))
  exact (schnorrNoiseScheme p).noiseIKpsk2_compiler_forwardSecrecy_adv_le
    (schnorrNoise_aeadStatic_correct p) (schnorrNoise_aeadEmpty_correct p)
    (schnorrGroups.smul_generator_bijective p.desc) (familySampleExp schnorrGroups p)
    (closeTo_uniform_familySampleExp schnorrGroups p) _

/-- Negative witness 1: any constant finite Schnorr group setup (`schnorrD23`, order `11` mod `23`)
fails `PrimeOrderGroupFamily.DDH`, confirming that `DDH` genuinely requires growing group orders. -/
private example : ¬ schnorrGroups.DDH (fun _ => PMF.pure schnorrD23) := by
  rw [← PrimeOrderGroupFamily.ddh_toCyclicGroupFamily_iff]
  refine CyclicGroupFamily.not_ddh_of_polynomiallyBounded_minFac schnorrGroups.toCyclicGroupFamily
    (fun _ => 11) (polynomiallyBounded_iff_le.mpr ⟨11, 0, fun _ => by simp⟩)
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ d hd => ?_))
  change d ∈ (PMF.pure schnorrD23).support at hd
  simp only [PMF.support_pure] at hd
  subst hd
  exact show 1 < 11 ∧ Nat.minFac 11 ≤ 11 from ⟨by omega, Nat.minFac_le (by omega)⟩

private noncomputable def fixedGroupIKBruteForceCore (p : NoiseParam schnorrGroups)
    (x : ZMod (schnorrGroups.order p.desc) × ZMod (schnorrGroups.order p.desc) ×
      Option (schnorrGroups.Carrier p.desc × schnorrGroups.Carrier p.desc) ×
      Bool × (Bool × Bool)) : Bool :=
  match x.2.2.1 with
  | none => false
  | some (e1, e2) =>
    let eI := ((schnorrGroups.smul_generator_bijective p.desc).surjective e1).choose
    let S := schnorrNoiseScheme p
    let inp : HandshakeDHInputs (schnorrGroups.Carrier p.desc) Bool :=
      ⟨x.1 • S.g, x.2.1 • S.g, e1, e2, eI • e2, x.2.1 • e1, x.1 • e2,
       (x.1 * x.2.1) • S.g, x.2.2.2.1⟩
    decide (x.2.2.2.2 = S.split (S.evalPattern noisePatternIK inp).2)

private noncomputable def fixedGroupIKBruteForceBit (p : NoiseParam schnorrGroups)
    (v : NoiseFSView (schnorrGroups.Carrier p.desc) (schnorrGroups.order p.desc)
      Bool Bool Bool (schnorrGroups.Carrier p.desc × Bool) Bool) : Bool :=
  fixedGroupIKBruteForceCore p
    (v.initStaticPriv, v.respStaticPriv, NoiseCompilerFamilyCtx.parseIKTwoMsgEphem? v.transcript,
      v.psk, v.challengeKeys)

/-- Negative witness 2 (fixed-group `IsPPTOn` collapse): at any fixed `p : NoiseParam
schnorrGroups`, a brute-force discrete-log attacker against the forward-secret `noisePatternIK`
(which includes `ee`) still satisfies fixed-group `IsPPTOn (schnorrNoiseCtx.encFSView p) encBool`
via `ComputableInPolyTime.of_finite` and achieves exact distinguishing advantage
`1 - |Bool × Bool|⁻¹`, demonstrating why fixed-group `IsPPTOn` does not separate
`noisePatternIKNoEE` from `noisePatternIK`. -/
private example (p : NoiseParam schnorrGroups) :
    let _ : Fintype (schnorrGroups.Carrier p.desc) :=
      Fintype.ofEquiv _ (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.desc))
    IsPPTOn (schnorrNoiseCtx.encFSView p) encBool (fun v => pure (fixedGroupIKBruteForceBit p v)) ∧
    Experiment.advantage
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) false)
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) true) =
      1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ := by
  let _ : Fintype (schnorrGroups.Carrier p.desc) :=
    Fintype.ofEquiv _ (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.desc))
  have htr : ComputableInPolyTime (fun v => v.transcript.map (schnorrNoiseCtx.mapMsg p))
      (schnorrNoiseCtx.encFSView p) NoiseCompilerFamilyCtx.encTrW :=
    (encNoiseFSView_transcript_polyTime _ _ _ _ _ _ _ ComputableInPolyTime.id').of_enc_eq fun v =>
      (schnorrNoiseCtx.encTranscript_eq_mapMsg p v.transcript).symm
  have hparse : ComputableInPolyTime
      (fun v => NoiseCompilerFamilyCtx.parseIKTwoMsgEphem? v.transcript)
      (schnorrNoiseCtx.encFSView p)
      (encOption (encProd (familyEncG schnorrGroups p) (familyEncG schnorrGroups p))) :=
    (NoiseCompilerFamilyCtx.computable_parseIKTwoMsgEphem?.comp htr).of_enc_eq fun v => by
      simp only [Function.comp_apply, schnorrNoiseCtx.parseIKTwoMsgEphem?_mapMsg]
      cases NoiseCompilerFamilyCtx.parseIKTwoMsgEphem? v.transcript <;> rfl
  have hbit : IsPPTOn (schnorrNoiseCtx.encFSView p) encBool
      (fun v => pure (fixedGroupIKBruteForceBit p v)) :=
    ((ComputableInPolyTime.of_finite (fixedGroupIKBruteForceCore p)).comp
      ((encNoiseFSView_initStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
      ((encNoiseFSView_respStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
        (hparse.prod ((encNoiseFSView_psk_polyTime _ _ _ _ _ _ _ .id').prod
          (encNoiseFSView_challengeKeys_polyTime _ _ _ _ _ _ _ .id')))))).isPPTOn
  refine ⟨hbit, ?_⟩
  have hRecomp : ∀ (sI sR eI eR : ZMod (schnorrGroups.order p.desc)) (psk : Bool)
      (keys : Bool × Bool),
      let (tr, stF) := (schnorrNoiseScheme p).evalPattern noisePatternIK
        (HandshakeDHInputs.ofScalars (schnorrNoiseScheme p).g ⟨sI, sR, eI, eR, psk⟩)
      fixedGroupIKBruteForceBit p ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩ =
        decide (keys = (schnorrNoiseScheme p).split stF) := by
    intro sI sR eI eR psk keys
    have heI : ((schnorrGroups.smul_generator_bijective p.desc).surjective
        (eI • (schnorrNoiseScheme p).g)).choose = eI :=
      (schnorrGroups.smul_generator_bijective p.desc).injective
        ((schnorrGroups.smul_generator_bijective p.desc).surjective _).choose_spec
    have hTr : NoiseCompilerFamilyCtx.parseIKTwoMsgEphem?
        ((schnorrNoiseScheme p).evalPattern noisePatternIK
          (HandshakeDHInputs.ofScalars (schnorrNoiseScheme p).g ⟨sI, sR, eI, eR, psk⟩)).1 =
        some (eI • (schnorrNoiseScheme p).g, eR • (schnorrNoiseScheme p).g) := rfl
    simp only [fixedGroupIKBruteForceBit, fixedGroupIKBruteForceCore, hTr, heI]
    simp [HandshakeDHInputs.ofScalars, smul_smul, mul_comm]
  have hReal : Game.succProbability (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment
      noisePatternIK (fun v => pure (fixedGroupIKBruteForceBit p v)) false)) = 1 := by
    simp only [noiseFSExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      pmf_norm, hRecomp, decide_true, PMF.bind_const, Game.succProbability, PMF.pure_apply,
      ENNReal.toNNReal_one]
  have hIdeal : Game.succProbability (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment
      noisePatternIK (fun v => pure (fixedGroupIKBruteForceBit p v)) true)) =
      (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ := by
    have hTrue : (ProbComp.eval ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) true)) true =
        (Fintype.card (Bool × Bool) : ENNReal)⁻¹ := by
      simp only [noiseFSExperiment, ↓reduceIte, ProbComp.eval_uniform, pmf_norm, hRecomp]
      iterate 5 refine Probability.PMF.bind_apply_of_forall _ fun _ => ?_
      simpa only [eq_comm] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (α := Bool × Bool) _
    simp only [Game.succProbability, hTrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [Experiment.advantage, Game.advantage_eq_tsub_of_le (by
    rw [hReal, hIdeal]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Bool × Bool))),
    hReal, hIdeal]

end Witnesses

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
