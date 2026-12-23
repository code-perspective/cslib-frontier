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
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Efficiency Certificates for Parametric Noise Pattern Compiler Reductions

Uniform `(1^n, d)`-indexed strict-PPT (`IsPPTOn`) and classical strict oracle-PPT (`IsOraclePPTOn`,
lowered to word oracles via `Cslib.OracleCodec.toWord` with unary-polynomial reply caps) efficiency
certificates over a `PrimeOrderGroupFamily` for every explicit security reduction in
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.SuffixEngine` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security`.

Key properties:
* All reduction certificates scale uniformly in `(1^n, d)` (`HandshakeParam F` encoded by
  `encHandshakeParam F`, with dependent fiber inputs encoded by `ParamInput` / `encParamInput`),
  using `PrimeOrderGroupFamily.familySampleExp` with statistical distance `1 / 2 ^ n` to uniform on
  `ZMod (F.order d)`.
* `isPPTOn_sampleOverrides` is uniform in `(1^n, d, 1^m)` (unary override count `m`).
* `computable_evalPatternWith` is uniform in `(1^n, d, captureIdx, cutStart, inp, overrides)` for
  every fixed `HandshakePattern`.
* The DDH reductions (`isPPT_dhAnchorToDDH`, `isPPT_ikInitStaticToDDH`) directly discharge
  `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`, allowing clients to apply
  `PrimeOrderGroupFamily.DDH` directly.
* `isOraclePPTOn_pskToDualPRF` certifies classical uniform strict oracle-PPT (not QPT) for the
  DH-assumption-free PSK confidentiality reduction.
* Growing-parameter `schnorrGroups` positive and negative witnesses live in
  `CslibFrontierTests.Crypto.NoiseCompilerPQXDH`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.encWireToken`, `encCompiledMessage`,
  `encHandshakeDHInputs`, `encNoiseFSView`, `encNoisePSKView`: polynomial-time encodings for
  parametric Noise wire messages, DH inputs, and adversary views.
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
  `isOraclePPTOn_dhAnchorToDualPRF`, `isPPTOn_fsCtxSampler`, `computable_fsMkInputs`,
  `isPPTOn_fsViewAdapter`, `isPPTOn_pskBase`, `isPPTOn_pskViewAdapter`,
  `isOraclePPTOn_pskToDualPRF`, `isPPTOn_kciCtxSampler`, `computable_respKCIMkInputs`,
  `computable_initKCIMkInputs`, `isPPTOn_kciPhase2Adapter`, `isPPT_ikInitStaticToDDH`,
  `isOraclePPTOn_ikInitStaticToDualPRF`, `isPPTOn_ikInitStaticToAEADChoose`,
  `isPPTOn_ikInitStaticToAEADGuess`, and `isPPTOn_ikNoEEFSAttack`).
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

/-! ### 2. Uniform `(1^n, d)` `NoiseCompilerFamilyCtx` and view-encoding abbreviations -/

/-- Uniform `(1^n, d)` encoding and primitive-PPT family context for a family of
`NoiseCompilerScheme`s over a `PrimeOrderGroupFamily` `F`. Group operations, scalar multiplication,
and approximate uniform exponent sampling (`PrimeOrderGroupFamily.familySampleExp`) are supplied
directly by `F`. -/
structure NoiseCompilerFamilyCtx (F : PrimeOrderGroupFamily) where
  /-- Parameter-indexed symmetric key space `K`. -/
  K : HandshakeParam F → Type
  /-- Parameter-indexed handshake digest space `D`. -/
  D : HandshakeParam F → Type
  /-- Parameter-indexed pre-shared key space `PSK`. -/
  PSK : HandshakeParam F → Type
  /-- Parameter-indexed static-key ciphertext space `CTStatic`. -/
  CTStatic : HandshakeParam F → Type
  /-- Parameter-indexed empty-payload ciphertext space `CTEmpty`. -/
  CTEmpty : HandshakeParam F → Type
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
  /-- Parameter-indexed algebraic Noise compiler primitive suite over
  `F.Carrier p.groupParameters`. -/
  scheme : ∀ p : HandshakeParam F,
    NoiseCompilerScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (K p) (D p) (PSK p) (CTStatic p) (CTEmpty p)
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  generator_eq : ∀ p : HandshakeParam F, (scheme p).g = F.generator p.groupParameters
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
    (encHandshakeParam F) encBits
  /-- Uniform poly-time initial handshake hash `initHash`. -/
  hInitHash : ComputableInPolyTime (fun p => encD p (scheme p).initHash)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time empty-payload hashing flag `hashEmptyPlainPayload`. -/
  hHashEmptyFlag : ComputableInPolyTime (fun p => (scheme p).hashEmptyPlainPayload)
    (encHandshakeParam F) encBool
  /-- Uniform strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform strict-PPT uniform digest sampler. -/
  hUnifD : IsPPTOn (encHandshakeParam F) encBits (fun p => encD p <$> ProbComp.uniform (D p))
  /-- Uniform strict-PPT uniform PSK sampler. -/
  hUnifPSK : IsPPTOn (encHandshakeParam F) encBits (fun p => encPSK p <$> ProbComp.uniform (PSK p))
  /-- Uniform poly-time `hkdf2`. -/
  hHkdf2 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters) =>
      encProd (encK x.param) (encK x.param) ((scheme x.param).hkdf2 x.val.1 x.val.2))
    (encParamInput F _ fun p => encProd (encK p) (F.encodeEmbedding p.groupParameters)) encBits
  /-- Uniform poly-time `hkdf3`. -/
  hHkdf3 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × PSK p) =>
      encProd (encK x.param) (encProd (encD x.param) (encK x.param))
        ((scheme x.param).hkdf3 x.val.1 x.val.2))
    (encParamInput F _ fun p => encProd (encK p) (encPSK p)) encBits
  /-- Uniform poly-time `splitOp`. -/
  hSplitOp : ComputableInPolyTime
    (fun x : ParamInput F K =>
      encProd (encK x.param) (encK x.param) ((scheme x.param).splitOp x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × F.Carrier p.groupParameters) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeGroup x.val.2)))
    (encParamInput F _ fun p => encProd (encD p) (F.encodeEmbedding p.groupParameters)) encBits
  /-- Uniform poly-time `mixHashOp` on encoded digests. -/
  hMixHashD : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × D p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeDigest x.val.2)))
    (encParamInput F _ fun p => encProd (encD p) (encD p)) encBits
  /-- Uniform poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTStatic p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeCTStatic x.val.2)))
    (encParamInput F _ fun p => encProd (encD p) (encS p)) encBits
  /-- Uniform poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTEmpty p) =>
      encD x.param ((scheme x.param).mixHashOp x.val.1 ((scheme x.param).encodeCTEmpty x.val.2)))
    (encParamInput F _ fun p => encProd (encD p) (encE p)) encBits
  /-- Uniform poly-time `mixHashOp` on the empty byte string `[]`. -/
  hMixHashEmpty : ComputableInPolyTime
    (fun x : ParamInput F D => encD x.param ((scheme x.param).mixHashOp x.val []))
    (encParamInput F D encD) encBits
  /-- Uniform poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters × D p × ℕ) =>
      encS x.param ((scheme x.param).aeadStatic.encrypt x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (encParamInput F _ fun p =>
      encAEADNonceIn (encK p) (F.encodeEmbedding p.groupParameters) (encD p))
    encBits
  /-- Uniform poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p × ℕ) =>
      encE x.param ((scheme x.param).aeadEmpty.encrypt x.val.1 () x.val.2.1 x.val.2.2))
    (encParamInput F _ fun p => encProd (encK p) (encProd (encD p) encNat)) encBits

attribute [instance] NoiseCompilerFamilyCtx.fintypeK NoiseCompilerFamilyCtx.nonemptyK
  NoiseCompilerFamilyCtx.decEqK NoiseCompilerFamilyCtx.fintypeD NoiseCompilerFamilyCtx.nonemptyD
  NoiseCompilerFamilyCtx.decEqD NoiseCompilerFamilyCtx.fintypePSK
  NoiseCompilerFamilyCtx.nonemptyPSK NoiseCompilerFamilyCtx.decEqPSK

/-- Encoded peer group-element pair `(X, Y)` at `p`. -/
abbrev encGroupPair (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :=
  encProd (F.encodeEmbedding p.groupParameters) (F.encodeEmbedding p.groupParameters)

/-- Encoded four-scalar tuple `(s_i, s_r, e_i, e_r)` at `p`: right-nested `encProd` of four
`F.encScalar p.groupParameters` binary residues. -/
abbrev encFourExp (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :=
  encProd (F.encScalar p.groupParameters)
    (encProd (F.encScalar p.groupParameters)
      (encProd (F.encScalar p.groupParameters) (F.encScalar p.groupParameters)))

/-- Encoded KCI phase-1 output `(e_a, st₁)` at `p`: framed `F.encScalar p.groupParameters` followed
by `encSt₁ p`. -/
abbrev encKCIPhase1Out (F : PrimeOrderGroupFamily) {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) (p : HandshakeParam F) :=
  encProd (F.encScalar p.groupParameters) (encSt₁ p)

/-- Encoded DH-anchor input constructor argument `(X, Y, Z, ctxVal)` at `p`: right-nested
`encProd` framing the three group elements followed by `encCtx p`. -/
abbrev encDHInputsArgs (F : PrimeOrderGroupFamily) {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool) (p : HandshakeParam F) :=
  encProd (F.encodeEmbedding p.groupParameters)
    (encProd (F.encodeEmbedding p.groupParameters)
      (encProd (F.encodeEmbedding p.groupParameters) (encCtx p)))

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding choose output `(S₀, S₁, st)` at `p`:
right-nested `encProd` framing both candidate static keys followed by `encSt p`. -/
abbrev encIKChooseOut (F : PrimeOrderGroupFamily) {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (p : HandshakeParam F) :=
  encProd (F.encodeEmbedding p.groupParameters)
    (encProd (F.encodeEmbedding p.groupParameters) (encSt p))

namespace NoiseCompilerFamilyCtx

section EncAbbrevs

variable {F : PrimeOrderGroupFamily} (ctx : NoiseCompilerFamilyCtx F)

/-- Encoded transport key pair `(k₁, k₂)` at parameter `p`: framed `ctx.encK p` followed by
unframed `ctx.encK p`. -/
abbrev encKeyPair (p : HandshakeParam F) := encProd (ctx.encK p) (ctx.encK p)

/-- Wire-message list (transcript) encoding at `p`: framed `encList` of `encCompiledMessage`. -/
abbrev encTranscript (p : HandshakeParam F) :=
  encList (encCompiledMessage (F.encodeEmbedding p.groupParameters) (ctx.encS p) (ctx.encE p))

/-- Override triple encoding `(ck, th, ek)` at `p`: right-nested `encProd` of `encK`, `encD`,
`encK`. -/
abbrev encOverride (p : HandshakeParam F) :=
  encProd (ctx.encK p) (encProd (ctx.encD p) (ctx.encK p))

/-- Symmetric-state encoding at `p`. -/
abbrev encSym (p : HandshakeParam F) := encCompilerSymmetricState (ctx.encK p) (ctx.encD p)

/-- DH-input bundle encoding at `p`. -/
abbrev encInp (p : HandshakeParam F) :=
  encHandshakeDHInputs (F.encodeEmbedding p.groupParameters) (ctx.encPSK p)

/-- Forward-secrecy view encoding at `p`. -/
abbrev encFSView (p : HandshakeParam F) :=
  encNoiseFSView (F.encScalar p.groupParameters) (F.encodeEmbedding p.groupParameters)
    (ctx.encK p) (ctx.encD p) (ctx.encPSK p) (ctx.encS p) (ctx.encE p)

/-- DH-assumption-free PSK view encoding at `p`. -/
abbrev encPSKView (p : HandshakeParam F) :=
  encNoisePSKView (F.encScalar p.groupParameters) (F.encodeEmbedding p.groupParameters)
    (ctx.encK p) (ctx.encD p) (ctx.encS p) (ctx.encE p)

/-- Encoded handshake output `(transcript, handshakeHash, (k₁, k₂))` at `p`: right-nested
`encProd` framing transcript, digest, and transport key pair. -/
abbrev encTranscriptOut (p : HandshakeParam F) :=
  encProd (ctx.encTranscript p) (encProd (ctx.encD p) (ctx.encKeyPair p))

/-- Encoded suffix-stage adversary input `(ctxVal, transcript, handshakeHash, (k₁, k₂))` at `p`:
framed `encCtx p` followed by `ctx.encTranscriptOut p`. -/
abbrev encStageView {Ctx : HandshakeParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakeParam F) :=
  encProd (encCtx p) (ctx.encTranscriptOut p)

/-- Encoded Forward-Secrecy context `(s_i, s_r, psk)` at `p`: right-nested `encProd` framing both
static scalars followed by `ctx.encPSK p`. -/
abbrev encFSCtx (p : HandshakeParam F) :=
  encProd (F.encScalar p.groupParameters)
    (encProd (F.encScalar p.groupParameters) (ctx.encPSK p))

/-- Encoded KCI phase-1 input `(S_peer, E_peer, s_comp, psk)` at `p`: right-nested `encProd`
framing both peer group elements and the compromised static scalar followed by `ctx.encPSK p`. -/
abbrev encKCIPhase1In (p : HandshakeParam F) :=
  encProd (F.encodeEmbedding p.groupParameters)
    (encProd (F.encodeEmbedding p.groupParameters)
      (encProd (F.encScalar p.groupParameters) (ctx.encPSK p)))

/-- Encoded KCI context `(s_comp, psk, e_a, st₁)` at `p`: right-nested `encProd` framing the
compromised static scalar, `psk`, adversary ephemeral scalar, and phase-1 state `encSt₁ p`. -/
abbrev encKCICtx {St₁ : HandshakeParam F → Type} (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (p : HandshakeParam F) :=
  encProd (F.encScalar p.groupParameters)
    (encProd (ctx.encPSK p) (encProd (F.encScalar p.groupParameters) (encSt₁ p)))

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding guess input `(st, E_i, ct_s)` at `p`:
right-nested `encProd` framing `encSt p` and `E_i` followed by `ctx.encS p`. -/
abbrev encIKGuessIn {St : HandshakeParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : HandshakeParam F) :=
  encProd (encSt p) (encProd (F.encodeEmbedding p.groupParameters) (ctx.encS p))

/-- Encoded `ikInitStaticToAEADChoose` output `(s0, s1, ad, (st, E_i))` at `p`: right-nested
`encProd` of both candidate static keys, digest `ad`, and pair `(st, E_i)`. -/
abbrev encIKAEADChooseOut {St : HandshakeParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : HandshakeParam F) :=
  encProd (F.encodeEmbedding p.groupParameters)
    (encProd (F.encodeEmbedding p.groupParameters)
      (encProd (ctx.encD p) (encProd (encSt p) (F.encodeEmbedding p.groupParameters))))

/-- Encoded `ikInitStaticToAEADGuess` input `((st, E_i), ct_s)` at `p`: framed `(st, E_i)` pair
followed by `ctx.encS p`. -/
abbrev encIKAEADGuessIn {St : HandshakeParam F → Type} (encSt : ∀ p, St p ↪ List Bool)
    (p : HandshakeParam F) :=
  encProd (encProd (encSt p) (F.encodeEmbedding p.groupParameters)) (ctx.encS p)

/-- Encoded `evalPatternWith` input `(captureIdx, cutStart, inp, overrides)` at `p`: right-nested
`encProd` framing binary `captureIdx`, binary `cutStart`, `ctx.encInp p`, and
`encList (ctx.encOverride p)`. -/
abbrev encEvalWithIn (p : HandshakeParam F) :=
  encProd encNat (encProd encNat (encProd (ctx.encInp p) (encList (ctx.encOverride p))))

/-- Encoded `evalPatternWith` output `(transcript, sym, capturedCK)` at `p`: right-nested
`encProd` framing `ctx.encTranscript p`, `ctx.encSym p`, and `ctx.encK p`. -/
abbrev encEvalWithOut (p : HandshakeParam F) :=
  encProd (ctx.encTranscript p) (encProd (ctx.encSym p) (ctx.encK p))

/-- Encoded `evalPattern` output `(transcript, sym)` at `p`: framed `ctx.encTranscript p`
followed by `ctx.encSym p`. -/
abbrev encEvalOut (p : HandshakeParam F) := encProd (ctx.encTranscript p) (ctx.encSym p)

end EncAbbrevs

/-! ### 3. Word-level bridge, dependent bind combinators, and evaluator certificates -/

section EvaluatorCerts

open ComputableInPolyTime (encProd_mk encProd_fst encProd_snd)

variable {F : PrimeOrderGroupFamily} (ctx : NoiseCompilerFamilyCtx F)

private theorem param_sec :
    ComputableInPolyTime (HandshakeParam.secParam (F := F)) (encHandshakeParam F) encUnary :=
  encHandshakeParam_secParam_polyTime F ComputableInPolyTime.id'

private theorem param_desc :
    ComputableInPolyTime (HandshakeParam.groupParameters (F := F))
      (encHandshakeParam F) F.encDesc :=
  encHandshakeParam_groupParameters_polyTime F ComputableInPolyTime.id'

private theorem paramInput_param {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (ParamInput.param (F := F) (V := V))
      (encParamInput F V encV) (encHandshakeParam F) :=
  encParamInput_param_polyTime F V encV ComputableInPolyTime.id'

private theorem paramInput_val {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (fun x : ParamInput F V => encV x.param x.val)
      (encParamInput F V encV) encBits :=
  encParamInput_val_polyTime F V encV ComputableInPolyTime.id'

private theorem paramInput_mk {α : Type} {enc : α ↪ List Bool}
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool}
    {p : α → HandshakeParam F} {v : ∀ a, V (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hv : ComputableInPolyTime (fun a => encV (p a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => (⟨p a, v a⟩ : ParamInput F V)) enc
      (encParamInput F V encV) :=
  encParamInput_mk_polyTime F V encV hp hv

private theorem isPPTOn_paramSampleExp :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p : HandshakeParam F =>
        F.encScalar p.groupParameters <$> F.familySampleExp p.secParam p.groupParameters) :=
  F.isPPTOn_familySampleExp param_sec param_desc

private theorem encOption_eq_map_bits {α : Type} (e : α ↪ List Bool) (ox : Option α) :
    encOption e ox = encOption encBits (ox.map e) := by
  cases ox <;> rfl

private def mapSym (p : HandshakeParam F) (st : CompilerSymmetricState (ctx.K p) (ctx.D p)) :
    CompilerSymmetricState (List Bool) (List Bool) :=
  ⟨⟨ctx.encK p st.core.chainingKey, ctx.encD p st.core.handshakeHash⟩,
    st.cipherKey.map (ctx.encK p), st.nonce⟩

private def mapInp (p : HandshakeParam F)
    (inp : HandshakeDHInputs (F.Carrier p.groupParameters) (ctx.PSK p)) :
    HandshakeDHInputs (List Bool) (List Bool) :=
  ⟨F.encode p.groupParameters inp.sIPub, F.encode p.groupParameters inp.sRPub,
    F.encode p.groupParameters inp.eIPub, F.encode p.groupParameters inp.eRPub,
    F.encode p.groupParameters inp.dhEE, F.encode p.groupParameters inp.dhES,
    F.encode p.groupParameters inp.dhSE, F.encode p.groupParameters inp.dhSS,
    ctx.encPSK p inp.psk⟩

private def mapWT (p : HandshakeParam F)
    (wt : WireToken (F.Carrier p.groupParameters) (ctx.CTStatic p)) :
    WireToken (List Bool) (List Bool) :=
  match wt with
  | .ephemeral pk => .ephemeral (F.encode p.groupParameters pk)
  | .staticPlain pk => .staticPlain (F.encode p.groupParameters pk)
  | .staticCipher ct => .staticCipher (ctx.encS p ct)

private def mapMsg (p : HandshakeParam F)
    (m : CompiledMessage (F.Carrier p.groupParameters) (ctx.CTStatic p) (ctx.CTEmpty p)) :
    CompiledMessage (List Bool) (List Bool) (List Bool) :=
  ⟨m.wireTokens.map (ctx.mapWT p), m.payload.map (ctx.encE p)⟩

private def mapAcc (p : HandshakeParam F)
    (acc : EvalAcc (F.Carrier p.groupParameters) (ctx.K p) (ctx.D p) (ctx.CTStatic p)) :
    EvalAcc (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨ctx.mapSym p acc.sym, acc.mixIdx, ctx.encK p acc.capturedCK,
    acc.wireRev.map (ctx.mapWT p)⟩

private def mapOv (p : HandshakeParam F) (ov : ctx.K p × ctx.D p × ctx.K p) :
    List Bool × List Bool × List Bool :=
  (ctx.encK p ov.1, ctx.encD p ov.2.1, ctx.encK p ov.2.2)

private abbrev encOvW := encProd encBits (encProd encBits encBits)
private abbrev encSymW := encCompilerSymmetricState encBits encBits
private abbrev encInpW := encHandshakeDHInputs encBits encBits
private abbrev encWTW := encWireToken encBits encBits
private abbrev encMsgW := encCompiledMessage encBits encBits encBits
private abbrev encTrW := encList encMsgW
private abbrev encAccW := encEvalAcc encBits encBits encBits encBits

private theorem encSym_eq_mapSym (p : HandshakeParam F)
    (st : CompilerSymmetricState (ctx.K p) (ctx.D p)) :
    ctx.encSym p st = encSymW (ctx.mapSym p st) := by
  rcases st with ⟨⟨ck, hh⟩, ock, n⟩
  cases ock <;> rfl

private theorem encInp_eq_mapInp (p : HandshakeParam F)
    (inp : HandshakeDHInputs (F.Carrier p.groupParameters) (ctx.PSK p)) :
    ctx.encInp p inp = encInpW (ctx.mapInp p inp) := rfl

private theorem encWT_eq_mapWT (p : HandshakeParam F)
    (wt : WireToken (F.Carrier p.groupParameters) (ctx.CTStatic p)) :
    encWireToken (F.encodeEmbedding p.groupParameters) (ctx.encS p) wt = encWTW (ctx.mapWT p wt) :=
  by cases wt <;> rfl

private theorem encMsg_eq_mapMsg (p : HandshakeParam F)
    (m : CompiledMessage (F.Carrier p.groupParameters) (ctx.CTStatic p) (ctx.CTEmpty p)) :
    encCompiledMessage (F.encodeEmbedding p.groupParameters) (ctx.encS p) (ctx.encE p) m =
      encMsgW (ctx.mapMsg p m) := by
  simp only [encCompiledMessage_apply, encCompiledMessageFields, mapMsg, encProd_apply]
  rw [encList_eq_encList_bits_map _ m.wireTokens, encList_eq_encList_bits_map encWTW, List.map_map,
    encOption_eq_map_bits]
  congr 3
  exact List.map_congr_left fun wt _ => ctx.encWT_eq_mapWT p wt

private theorem encTranscript_eq_mapMsg (p : HandshakeParam F)
    (tr : List (CompiledMessage (F.Carrier p.groupParameters) (ctx.CTStatic p) (ctx.CTEmpty p))) :
    ctx.encTranscript p tr = encTrW (tr.map (ctx.mapMsg p)) := by
  rw [encList_eq_encList_bits_map _ tr, encList_eq_encList_bits_map encMsgW, List.map_map]
  congr 1
  exact List.map_congr_left fun m _ => ctx.encMsg_eq_mapMsg p m

private theorem encOvList_eq_mapOv (p : HandshakeParam F)
    (ov : List (ctx.K p × ctx.D p × ctx.K p)) :
    encList (ctx.encOverride p) ov = encList encOvW (ov.map (ctx.mapOv p)) := by
  rw [encList_eq_encList_bits_map _ ov, encList_eq_encList_bits_map encOvW, List.map_map]
  rfl

private theorem sym_ck {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => ctx.encK (p a) (st a).core.chainingKey) enc encBits :=
  encCompilerCoreState_chainingKey_polyTime encBits encBits
    (encCompilerSymmetricState_core_polyTime encBits encBits h)

private theorem sym_hh {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => ctx.encD (p a) (st a).core.handshakeHash) enc encBits :=
  encCompilerCoreState_handshakeHash_polyTime encBits encBits
    (encCompilerSymmetricState_core_polyTime encBits encBits h)

private theorem sym_cipherKey {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime (fun a => (st a).cipherKey.map (ctx.encK (p a))) enc (encOption encBits) :=
  encCompilerSymmetricState_cipherKey_polyTime encBits encBits h

private theorem sym_nonce {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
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

private theorem acc_sym {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => ctx.mapSym (p a) (acc a).sym) enc encSymW :=
  encEvalAcc_sym_polyTime encBits encBits encBits encBits h

private theorem acc_mixIdx {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => (acc a).mixIdx) enc encNat :=
  encEvalAcc_mixIdx_polyTime encBits encBits encBits encBits h

private theorem acc_capturedCK {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
    (h : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime (fun a => ctx.encK (p a) (acc a).capturedCK) enc encBits :=
  encEvalAcc_capturedCK_polyTime encBits encBits encBits encBits h

private theorem acc_wireRev {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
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

private theorem isOraclePPTOn_bindQueryWord {Op α γ : Type} [DecidableEq Op] [Finite Op]
    {Q R : HandshakeParam F → Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {encQ : ∀ p, Q p ↪ List Bool} {encR : ∀ p, R p ↪ List Bool}
    (opEncoding : Op ↪ List Bool) {param : α → HandshakeParam F}
    (c : ∀ p, OracleCodec Op (Q p) fun _ => R p)
    {q : ∀ a, Q (param a)} {replyCap : HandshakeParam F → ℕ}
    {decR : ∀ p, List Bool → R p} {cont : ∀ a, R (param a) → FunctionOracleComp Op γ}
    (hp : ComputableInPolyTime param encIn (encHandshakeParam F))
    (hq : ComputableInPolyTime (fun a => encQ (param a) (q a)) encIn encBits)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary)
    (hDecR : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => encR x.1 (decR x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (hcont : ComputableInPolyTime (Sigma.fst (β := fun a => R (param a)))
        (encSigma encIn (fun a => encR (param a))) encIn →
      ComputableInPolyTime (fun x : Σ a, R (param a) => encR (param x.1) x.2)
        (encSigma encIn (fun a => encR (param a))) encBits →
      IsOraclePPTOn (encSigma encIn (fun a => encR (param a))) encOut
        (fun x => cont x.1 x.2)) :
    IsOraclePPTOn encIn encOut (fun a =>
      (c (param a)).queryWord (fun _ => replyCap (param a)) (fun _ => decR (param a)) (q a) >>=
        cont a) := by
  have hEncQa := hEncQ.comp (paramInput_mk hp hq)
  have hQuery : IsOraclePPTOn encIn encBits (fun a =>
      encR (param a) <$>
        (c (param a)).queryWord (fun _ => replyCap (param a)) (fun _ => decR (param a)) (q a)) := by
    simpa only [OracleCodec.queryWord, Functor.map_map, Function.comp_def] using
      (IsOraclePPTOn.query_take_with hEncQa.fst' hEncQa.snd' (hReplyCap.comp hp)).map_with
        (f := fun a w => encR (param a) (decR (param a) w))
        (hDecR.comp ((hp.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  exact IsOraclePPTOn.dbind hQuery hcont

private theorem ddhInput_param (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.DDHInput => (⟨x.secParam, x.groupParameters⟩ : HandshakeParam F))
      F.encDDHInput (encHandshakeParam F) :=
  encHandshakeParam_mk_polyTime F (F.encDDHInput_secParam_polyTime .id')
    (F.encDDHInput_groupParameters_polyTime .id')

private theorem ddhInput_left (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : F.DDHInput => F.encodeEmbedding x.groupParameters x.leftPublic)
      F.encDDHInput encBits :=
  F.encDDHInput_leftPublic_polyTime .id'

private theorem ddhInput_right (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : F.DDHInput => F.encodeEmbedding x.groupParameters x.rightPublic)
      F.encDDHInput encBits :=
  F.encDDHInput_rightPublic_polyTime .id'

private theorem ddhInput_cand (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.DDHInput => F.encodeEmbedding x.groupParameters x.candidateShared)
      F.encDDHInput encBits :=
  F.encDDHInput_candidateShared_polyTime .id'

private abbrev TwoExpState (F : PrimeOrderGroupFamily) :=
  Σ x : Σ p : HandshakeParam F, ZMod (F.order p.groupParameters), ZMod (F.order x.1.groupParameters)

private abbrev encTwoExpState (F : PrimeOrderGroupFamily) : TwoExpState F ↪ List Bool :=
  encSigma (encSigma (encHandshakeParam F) (fun p => F.encScalar p.groupParameters))
    (fun x => F.encScalar x.1.groupParameters)

private theorem twoExpState_param :
    ComputableInPolyTime (fun x : TwoExpState F => x.1.1)
      (encTwoExpState F) (encHandshakeParam F) :=
  (ComputableInPolyTime.sigmaFst _ _).comp (ComputableInPolyTime.sigmaFst _ _)

private theorem twoExpState_fst :
    ComputableInPolyTime (fun x : TwoExpState F => F.encScalar x.1.1.groupParameters x.1.2)
      (encTwoExpState F) encBits :=
  (ComputableInPolyTime.sigmaSnd
      (enc := fun p : HandshakeParam F => F.encScalar p.groupParameters)).comp
    (ComputableInPolyTime.sigmaFst _ _)

private theorem twoExpState_snd :
    ComputableInPolyTime (fun x : TwoExpState F => F.encScalar x.1.1.groupParameters x.2)
      (encTwoExpState F) encBits :=
  ComputableInPolyTime.sigmaSnd
    (enc := fun x : Σ p : HandshakeParam F, ZMod (F.order p.groupParameters) =>
      F.encScalar x.1.groupParameters)

private theorem isPPTOn_bind2Exp {γ : Type} {encOut : γ ↪ List Bool}
    {cont : ∀ p : HandshakeParam F, ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → ProbComp γ}
    (hcont : IsPPTOn (encTwoExpState F) encOut (fun x => cont x.1.1 x.1.2 x.2)) :
    IsPPTOn (encHandshakeParam F) encOut (fun p => do
      let a ← F.familySampleExp p.secParam p.groupParameters
      let b ← F.familySampleExp p.secParam p.groupParameters
      cont p a b) :=
  IsPPTOn.dbind (isPPTOn_paramSampleExp (F := F)) fun hsfst _ =>
    IsPPTOn.dbind ((isPPTOn_paramSampleExp (F := F)).preprocess hsfst) fun _ _ => hcont

private theorem isOraclePPTOn_bind2Exp {Op γ : Type} [DecidableEq Op]
    {encOut : γ ↪ List Bool}
    {cont : ∀ p : HandshakeParam F, ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → FunctionOracleComp Op γ}
    (hcont : IsOraclePPTOn (encTwoExpState F) encOut (fun x => cont x.1.1 x.1.2 x.2)) :
    IsOraclePPTOn (encHandshakeParam F) encOut (fun p => do
      let a ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      let b ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      cont p a b) :=
  IsOraclePPTOn.dsample (isPPTOn_paramSampleExp (F := F)) fun hsfst _ =>
    IsOraclePPTOn.dsample ((isPPTOn_paramSampleExp (F := F)).preprocess hsfst) fun _ _ => hcont

private abbrev ThreeExpState (F : PrimeOrderGroupFamily) :=
  Σ x : TwoExpState F, ZMod (F.order x.1.1.groupParameters)

private abbrev FourExpState (F : PrimeOrderGroupFamily) :=
  Σ x : ThreeExpState F, ZMod (F.order x.1.1.1.groupParameters)

private abbrev encThreeExpState (F : PrimeOrderGroupFamily) : ThreeExpState F ↪ List Bool :=
  encSigma (encTwoExpState F) (fun x => F.encScalar x.1.1.groupParameters)

private abbrev encFourExpState (F : PrimeOrderGroupFamily) : FourExpState F ↪ List Bool :=
  encSigma (encThreeExpState F) (fun x => F.encScalar x.1.1.1.groupParameters)

private theorem fourExpState_param :
    ComputableInPolyTime (fun x : FourExpState F => x.1.1.1.1)
      (encFourExpState F) (encHandshakeParam F) :=
  (twoExpState_param (F := F)).comp
    ((ComputableInPolyTime.sigmaFst _ _).comp (ComputableInPolyTime.sigmaFst _ _))

private theorem fourExpState_sI :
    ComputableInPolyTime (fun x : FourExpState F => F.encScalar x.1.1.1.1.groupParameters x.1.1.1.2)
      (encFourExpState F) encBits :=
  (twoExpState_fst (F := F)).comp
    ((ComputableInPolyTime.sigmaFst _ _).comp (ComputableInPolyTime.sigmaFst _ _))

private theorem fourExpState_sR :
    ComputableInPolyTime (fun x : FourExpState F => F.encScalar x.1.1.1.1.groupParameters x.1.1.2)
      (encFourExpState F) encBits :=
  (twoExpState_snd (F := F)).comp
    ((ComputableInPolyTime.sigmaFst _ _).comp (ComputableInPolyTime.sigmaFst _ _))

private theorem fourExpState_eI :
    ComputableInPolyTime (fun x : FourExpState F => F.encScalar x.1.1.1.1.groupParameters x.1.2)
      (encFourExpState F) encBits :=
  (ComputableInPolyTime.sigmaSnd
      (enc := fun x : TwoExpState F => F.encScalar x.1.1.groupParameters)).comp
    (ComputableInPolyTime.sigmaFst _ _)

private theorem fourExpState_eR :
    ComputableInPolyTime (fun x : FourExpState F => F.encScalar x.1.1.1.1.groupParameters x.2)
      (encFourExpState F) encBits :=
  ComputableInPolyTime.sigmaSnd
    (enc := fun x : ThreeExpState F => F.encScalar x.1.1.1.groupParameters)

private theorem isPPTOn_bind4Exp {γ : Type} {encOut : γ ↪ List Bool}
    {cont : ∀ p : HandshakeParam F, ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → ProbComp γ}
    (hcont : IsPPTOn (encFourExpState F) encOut
      (fun x => cont x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)) :
    IsPPTOn (encHandshakeParam F) encOut (fun p => do
      let sI ← F.familySampleExp p.secParam p.groupParameters
      let sR ← F.familySampleExp p.secParam p.groupParameters
      let eI ← F.familySampleExp p.secParam p.groupParameters
      let eR ← F.familySampleExp p.secParam p.groupParameters
      cont p sI sR eI eR) :=
  isPPTOn_bind2Exp <|
    IsPPTOn.dbind ((isPPTOn_paramSampleExp (F := F)).preprocess (twoExpState_param (F := F)))
      fun hsfst _ =>
      IsPPTOn.dbind
        ((isPPTOn_paramSampleExp (F := F)).preprocess ((twoExpState_param (F := F)).comp hsfst))
        fun _ _ => hcont

private theorem isOraclePPTOn_bind4Exp {Op γ : Type} [DecidableEq Op]
    {encOut : γ ↪ List Bool}
    {cont : ∀ p : HandshakeParam F, ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → ZMod (F.order p.groupParameters) →
      ZMod (F.order p.groupParameters) → FunctionOracleComp Op γ}
    (hcont : IsOraclePPTOn (encFourExpState F) encOut
      (fun x => cont x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)) :
    IsOraclePPTOn (encHandshakeParam F) encOut (fun p => do
      let sI ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      let sR ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      let eI ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      let eR ← ProbOracleComp.sample (F.familySampleExp p.secParam p.groupParameters)
      cont p sI sR eI eR) :=
  isOraclePPTOn_bind2Exp <|
    IsOraclePPTOn.dsample
      ((isPPTOn_paramSampleExp (F := F)).preprocess (twoExpState_param (F := F))) fun hsfst _ =>
      IsOraclePPTOn.dsample
        ((isPPTOn_paramSampleExp (F := F)).preprocess ((twoExpState_param (F := F)).comp hsfst))
        fun _ _ => hcont

private theorem computable_familyMulExp {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {x y : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hx : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (x a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (y a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (x a * y a)) enc encBits := by
  have hmul : ComputableInPolyTime
      (fun a => ((x a).val * (y a).val) % F.order (p a).groupParameters) enc encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (hx.of_enc_eq fun _ => rfl) (hy.of_enc_eq fun _ => rfl))
      (F.computableInPolyTime_order.comp (param_desc.comp hp))
  exact hmul.of_enc_eq fun a => congrArg encNat (ZMod.val_mul (x a) (y a))

private theorem computable_schemeGenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {c : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hc : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (c a)) enc encBits) :
    ComputableInPolyTime
      (fun a => F.encodeEmbedding (p a).groupParameters (c a • (ctx.scheme (p a)).g))
      enc encBits :=
  (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul_generator
    (param_desc.comp hp) hc).of_enc_eq fun a => by rw [ctx.generator_eq]; rfl

private theorem computable_hkdf2 {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ctx.K (p a)}
    {g : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hg : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (g a))
      enc encBits) :
    ComputableInPolyTime
      (fun a => encProd (ctx.encK (p a)) (ctx.encK (p a)) ((ctx.scheme (p a)).hkdf2 (k a) (g a)))
      enc encBits :=
  ctx.hHkdf2.comp (paramInput_mk hp (encProd_mk hk hg))

private theorem computable_hkdf3 {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ctx.K (p a)} {psk : ∀ a, ctx.PSK (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hpsk : ComputableInPolyTime (fun a => ctx.encPSK (p a) (psk a)) enc encBits) :
    ComputableInPolyTime
      (fun a => encProd (ctx.encK (p a)) (encProd (ctx.encD (p a)) (ctx.encK (p a)))
        ((ctx.scheme (p a)).hkdf3 (k a) (psk a)))
      enc encBits :=
  ctx.hHkdf3.comp (paramInput_mk hp (encProd_mk hk hpsk))

private theorem computable_splitOp {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ctx.K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encKeyPair (p a) ((ctx.scheme (p a)).splitOp (k a)))
      enc encBits :=
  ctx.hSplitOp.comp (paramInput_mk hp hk)

private theorem computable_mixHashG {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {d : ∀ a, ctx.D (p a)}
    {g : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (hg : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (g a))
      enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeGroup (g a))))
      enc encBits :=
  ctx.hMixHashG.comp (paramInput_mk hp (encProd_mk hd hg))

private theorem computable_mixHashD {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {d₁ d₂ : ∀ a, ctx.D (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hd₁ : ComputableInPolyTime (fun a => ctx.encD (p a) (d₁ a)) enc encBits)
    (hd₂ : ComputableInPolyTime (fun a => ctx.encD (p a) (d₂ a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d₁ a)
        ((ctx.scheme (p a)).encodeDigest (d₂ a))))
      enc encBits :=
  ctx.hMixHashD.comp (paramInput_mk hp (encProd_mk hd₁ hd₂))

private theorem computable_mixHashS {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {d : ∀ a, ctx.D (p a)} {s : ∀ a, ctx.CTStatic (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (hs : ComputableInPolyTime (fun a => ctx.encS (p a) (s a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeCTStatic (s a))))
      enc encBits :=
  ctx.hMixHashS.comp (paramInput_mk hp (encProd_mk hd hs))

private theorem computable_mixHashE {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {d : ∀ a, ctx.D (p a)} {e : ∀ a, ctx.CTEmpty (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits)
    (he : ComputableInPolyTime (fun a => ctx.encE (p a) (e a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a)
        ((ctx.scheme (p a)).encodeCTEmpty (e a))))
      enc encBits :=
  ctx.hMixHashE.comp (paramInput_mk hp (encProd_mk hd he))

private theorem computable_mixHashEmpty {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {d : ∀ a, ctx.D (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hd : ComputableInPolyTime (fun a => ctx.encD (p a) (d a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((ctx.scheme (p a)).mixHashOp (d a) [])) enc encBits :=
  ctx.hMixHashEmpty.comp (paramInput_mk hp hd)

private theorem computable_encStatic {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ctx.K (p a)}
    {pt : ∀ a, F.Carrier (p a).groupParameters}
    {ad : ∀ a, ctx.D (p a)} {n : α → ℕ}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (hpt : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (pt a))
      enc encBits)
    (had : ComputableInPolyTime (fun a => ctx.encD (p a) (ad a)) enc encBits)
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => ctx.encS (p a) ((ctx.scheme (p a)).aeadStatic.encrypt (k a) (pt a) (ad a) (n a)))
      enc encBits :=
  ctx.hEncStatic.comp (paramInput_mk hp
    (encProd_mk hk (encProd_mk hpt (encProd_mk had (hn.of_enc_eq fun _ => rfl)))))

private theorem computable_encEmpty {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ctx.K (p a)} {ad : ∀ a, ctx.D (p a)} {n : α → ℕ}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encK (p a) (k a)) enc encBits)
    (had : ComputableInPolyTime (fun a => ctx.encD (p a) (ad a)) enc encBits)
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => ctx.encE (p a) ((ctx.scheme (p a)).aeadEmpty.encrypt (k a) () (ad a) (n a)))
      enc encBits :=
  ctx.hEncEmpty.comp (paramInput_mk hp
    (encProd_mk hk (encProd_mk had (hn.of_enc_eq fun _ => rfl))))

private theorem isPPTOn_unifKK :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => ctx.encKeyPair p <$> ProbComp.uniform (ctx.K p × ctx.K p)) := by
  have hPair : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let a ← ctx.encK p <$> ($ᵗ ctx.K p)
      let b ← ctx.encK p <$> ($ᵗ ctx.K p)
      return encProd encBits encBits (a, b)) := by
    have := ctx.hUnifK
    realize_ppt
  refine hPair.congr fun p => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform,
    ← PMF.uniformOfFintype_prod, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    encProd_apply, encBits_apply]

private theorem eval_sampleOverrides_eq_replicate (p : HandshakeParam F) (m : ℕ) :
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
override triples `(ck, th, ek)` is uniform strict-PPT in `(1^n, d, 1^m)`. -/
theorem isPPTOn_sampleOverrides :
    IsPPTOn (encProd (encHandshakeParam F) encUnary) encBits
      (fun x : HandshakeParam F × ℕ =>
        encList (ctx.encOverride x.1) <$>
          sampleOverrides (K := ctx.K x.1) (D := ctx.D x.1) x.2) := by
  let step : HandshakeParam F → ProbComp (List Bool) := fun p => do
    let ck ← ctx.encK p <$> ($ᵗ ctx.K p)
    let th ← ctx.encD p <$> ($ᵗ ctx.D p)
    let ek ← ctx.encK p <$> ($ᵗ ctx.K p)
    return encProd encBits (encProd encBits encBits) (ck, th, ek)
  have hStep : IsPPTOn (encProd (encHandshakeParam F) encUnary) encBits (fun x => step x.1) := by
    have := ctx.hUnifK
    have := ctx.hUnifD
    unfold step
    realize_ppt
  have hRep : IsPPTOn (encProd (encHandshakeParam F) encUnary) (encList encBits)
      (fun x => OracleComp.replicate x.2 (step x.1)) :=
    hStep.replicate (ComputableInPolyTime.snd (encHandshakeParam F) encUnary)
  refine (isPPTOn_iff_encoded.mp hRep).congr fun x => ?_
  have hmap : (encList (ctx.encOverride x.1) : _ → List Bool) =
      encList encBits ∘ List.map (ctx.encOverride x.1) :=
    funext fun xs => encList_eq_encList_bits_map (ctx.encOverride x.1) xs
  rw [ProbComp.eval_map, ProbComp.eval_map, hmap, ← PMF.map_comp,
    ctx.eval_sampleOverrides_eq_replicate x.1 x.2]

private theorem computable_mixGroupInputW {α : Type} {enc : α ↪ List Bool}
    {param : α → HandshakeParam F}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (param a).groupParameters) (ctx.PSK (param a))}
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (param a) (inp a)) enc encInpW)
    (ev : MixEvent) :
    ComputableInPolyTime
      (fun a => F.encodeEmbedding (param a).groupParameters ((inp a).mixGroupInput ev))
      enc encBits := by
  cases ev with
  | dhEE | psk => exact encHandshakeDHInputs_dhEE_polyTime encBits encBits hinp
  | dhES => exact encHandshakeDHInputs_dhES_polyTime encBits encBits hinp
  | dhSE => exact encHandshakeDHInputs_dhSE_polyTime encBits encBits hinp
  | dhSS => exact encHandshakeDHInputs_dhSS_polyTime encBits encBits hinp
  | ephemInit => exact encHandshakeDHInputs_eIPub_polyTime encBits encBits hinp
  | ephemResp => exact encHandshakeDHInputs_eRPub_polyTime encBits encBits hinp

private theorem computable_applyMixEvent {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encHandshakeParam F))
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
    exact sym_mk (encProd_fst h3)
      (ctx.computable_mixHashD hp (ctx.sym_hh hst) (encProd_fst (encProd_snd h3)))
      ((ComputableInPolyTime.optionSome encBits).comp (encProd_snd (encProd_snd h3))) (.const 0)
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    have h2 := ctx.computable_hkdf2 hp (ctx.sym_ck hst) hg
    dsimp only [applyMixEvent, mixKey, mapSym]
    exact sym_mk (encProd_fst h2) (ctx.sym_hh hst)
      ((ComputableInPolyTime.optionSome encBits).comp (encProd_snd h2)) (.const 0)

private theorem computable_applyOverride {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {ov : ∀ a, ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hov : ComputableInPolyTime (fun a => ctx.mapOv (p a) (ov a)) enc encOvW) :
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
    {p : α → HandshakeParam F} {cut idx : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
    (hidx : ComputableInPolyTime idx enc encNat)
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a)
        ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a) (idx a) ev (st a)))
      enc encSymW := by
  have hlen : ComputableInPolyTime (fun a => (ovs a).length) enc encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encOvW).comp hovs)).of_enc_eq fun _ => by
        simp only [Function.comp_apply, List.length_map]
  have hsub := ComputableInPolyTime.binary_sub' hidx hcut
  have hlt := ComputableInPolyTime.binary_lt' hsub hlen
  have hdef := (ctx.hInitCK.comp hp).prod ((ctx.hInitHash.comp hp).prod (ctx.hInitCK.comp hp))
  have hentry : ComputableInPolyTime
      (fun a => let d := ((ctx.scheme (p a)).initChainingKey, (ctx.scheme (p a)).initHash,
          (ctx.scheme (p a)).initChainingKey)
        ctx.mapOv (p a) (if idx a - cut a < (ovs a).length then (ovs a).getD (idx a - cut a) d
          else d)) enc encOvW := by
    refine (ComputableInPolyTime.ite' hlt
      (ComputableInPolyTime.listGetD_binary (encA := encOvW) ([], [], []) hovs hsub)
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
    {p : α → HandshakeParam F} {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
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
    {p : α → HandshakeParam F} {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {pk : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW)
    (hpk : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (pk a))
      enc encBits) :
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
    simp [encryptAndHashStatic, NoiseCompilerScheme.mixHash, mapWT, mapSym, hk,
      PrimeOrderGroupFamily.encodeEmbedding]

private theorem computable_encryptAndHashPayload {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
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
    {p : α → HandshakeParam F} {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
    (ev : MixEvent) (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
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
    {p : α → HandshakeParam F} {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
    (isPSK : Bool) (sender : HandshakeRole) (tok : NoiseToken)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
    (hacc : ComputableInPolyTime (fun a => ctx.mapAcc (p a) (acc a)) enc encAccW) :
    ComputableInPolyTime
      (fun a => ctx.mapAcc (p a) ((ctx.scheme (p a)).evalTokenBy isPSK sender (inp a) (cap a)
        ((ctx.scheme (p a)).overrideHandler (inp a) (cut a) (ovs a)) (acc a) tok))
      enc encAccW := by
  have hsym := ctx.acc_sym hacc
  cases tok with
  | e =>
    have hePub : ComputableInPolyTime
        (fun a => F.encodeEmbedding (p a).groupParameters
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
    have hsPub : ComputableInPolyTime
        (fun a => F.encodeEmbedding (p a).groupParameters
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
    {p : α → HandshakeParam F} {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    (isPSK : Bool) (sender : HandshakeRole) (ts : List NoiseToken)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
    {acc : ∀ a, EvalAcc (F.Carrier (p a).groupParameters) (ctx.K (p a)) (ctx.D (p a))
      (ctx.CTStatic (p a))}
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
    {p : α → HandshakeParam F} {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {idx : α → ℕ} {capCK : ∀ a, ctx.K (p a)}
    (isPSK : Bool) (m : MessagePattern)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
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
    {p : α → HandshakeParam F} {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (p a).groupParameters) (ctx.PSK (p a))}
    {ovs : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    (isPSK : Bool) (ms : List MessagePattern)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hcap : ComputableInPolyTime cap enc encNat) (hcut : ComputableInPolyTime cut enc encNat)
    (hinp : ComputableInPolyTime (fun a => ctx.mapInp (p a) (inp a)) enc encInpW)
    (hovs : ComputableInPolyTime (fun a => (ovs a).map (ctx.mapOv (p a))) enc (encList encOvW))
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    {idx : α → ℕ} {capCK : ∀ a, ctx.K (p a)}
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
    {p : α → HandshakeParam F} {ePub sPub : ∀ a, F.Carrier (p a).groupParameters}
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (isPSK : Bool) (tok : PreMessageToken)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hePub : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (ePub a))
      enc encBits)
    (hsPub : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (sPub a))
      enc encBits)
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
      exact sym_mk (encProd_fst h2) hmh
        ((ComputableInPolyTime.optionSome encBits).comp (encProd_snd h2)) (.const 0)

private theorem computable_foldl_mixPreToken {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {ePub sPub : ∀ a, F.Carrier (p a).groupParameters}
    (isPSK : Bool) (ps : List PreMessageToken)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hePub : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (ePub a))
      enc encBits)
    (hsPub : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (sPub a))
      enc encBits)
    {st : ∀ a, CompilerSymmetricState (ctx.K (p a)) (ctx.D (p a))}
    (hst : ComputableInPolyTime (fun a => ctx.mapSym (p a) (st a)) enc encSymW) :
    ComputableInPolyTime
      (fun a => ctx.mapSym (p a)
        (ps.foldl ((ctx.scheme (p a)).mixPreToken isPSK (ePub a) (sPub a)) (st a)))
      enc encSymW := by
  induction ps generalizing st with
  | nil => exact hst
  | cons tok rest ih => exact ih (ctx.computable_mixPreToken isPSK tok hp hePub hsPub hst)

private theorem computable_initPreMessagesState {α : Type} {enc : α ↪ List Bool}
    {param : α → HandshakeParam F}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (param a).groupParameters) (ctx.PSK (param a))}
    (p : HandshakePattern) (hp : ComputableInPolyTime param enc (encHandshakeParam F))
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
          ℕ × ℕ × HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) ×
            List (ctx.K param × ctx.D param × ctx.K param)) =>
        ctx.encEvalWithOut x.param
          ((ctx.scheme x.param).evalPatternWith p x.val.2.2.1 x.val.1 x.val.2.1 x.val.2.2.2))
      (encParamInput F _ ctx.encEvalWithIn) encBits := by
  let encIn := encParamInput F _ ctx.encEvalWithIn
  have hp : ComputableInPolyTime ParamInput.param encIn (encHandshakeParam F) := paramInput_param
  have hval : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          ℕ × ℕ × HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) ×
            List (ctx.K param × ctx.D param × ctx.K param)) =>
        (x.val.1, x.val.2.1, ctx.mapInp x.param x.val.2.2.1,
          x.val.2.2.2.map (ctx.mapOv x.param)))
      encIn (encProd encNat (encProd encNat (encProd encInpW (encList encOvW)))) :=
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
          (fun param => HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param)) =>
        ctx.encEvalOut x.param ((ctx.scheme x.param).evalPattern p x.val))
      (encParamInput F _ ctx.encInp) encBits := by
  let encIn := encParamInput F _ ctx.encInp
  have hp : ComputableInPolyTime ParamInput.param encIn (encHandshakeParam F) := paramInput_param
  have hinp : ComputableInPolyTime (fun x => ctx.encInp x.param x.val) encIn encBits :=
    paramInput_val
  have h0 : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param)) =>
        (⟨x.param, (0, 0, x.val, [])⟩ : ParamInput F _))
      encIn (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp (encProd_mk
      ((ComputableInPolyTime.const (encOut := encNat) 0).of_enc_eq fun _ => rfl)
      (encProd_mk
        ((ComputableInPolyTime.const (encOut := encNat) 0).of_enc_eq fun _ => rfl)
        (encProd_mk hinp
          ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun _ => by
            simp only [encList_nil, encBits_apply]))))
  have hwith : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param)) =>
        ctx.encEvalWithOut x.param ((ctx.scheme x.param).evalPatternWith p x.val 0 0 []))
      encIn encBits :=
    (ctx.computable_evalPatternWith p).comp h0
  exact (encProd_mk (encProd_fst hwith) (encProd_fst (encProd_snd hwith))).of_enc_eq fun _ => rfl

private theorem computable_evalPatternWith_captureCK {α : Type} {enc : α ↪ List Bool}
    (p : HandshakePattern) (k : ℕ) {param : α → HandshakeParam F}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (param a).groupParameters) (ctx.PSK (param a))}
    (hp : ComputableInPolyTime param enc (encHandshakeParam F))
    (hinp : ComputableInPolyTime (fun a => ctx.encInp (param a) (inp a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encK (param a) ((ctx.scheme (param a)).evalPatternWith p (inp a) k k []).2.2)
      enc encBits := by
  have hk : ComputableInPolyTime (fun _ : α => encNat k) enc encBits :=
    (ComputableInPolyTime.const (encOut := encNat) k).of_enc_eq fun _ => rfl
  have hnil : ComputableInPolyTime (fun a => encList (ctx.encOverride (param a)) []) enc encBits :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun _ => by
      simp only [encList_nil, encBits_apply]
  have harg : ComputableInPolyTime
      (fun a => (⟨param a, (k, k, inp a, [])⟩ : ParamInput F _))
      enc (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp (encProd_mk hk (encProd_mk hk (encProd_mk hinp hnil)))
  exact encProd_snd (encProd_snd ((ctx.computable_evalPatternWith p).comp harg))

private theorem computable_evalWith_split_view {α : Type} {enc : α ↪ List Bool}
    {Ctx : HandshakeParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) {param : α → HandshakeParam F}
    {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (param a).groupParameters) (ctx.PSK (param a))}
    {ov : ∀ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a))}
    {cVal : ∀ a, Ctx (param a)}
    (hp : ComputableInPolyTime param enc (encHandshakeParam F))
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
      enc (encProd encBits (encProd encBits encBits)) := by
  have harg : ComputableInPolyTime
      (fun a => (⟨param a, (cap a, cut a, inp a, ov a)⟩ : ParamInput F _))
      enc (encParamInput F _ ctx.encEvalWithIn) :=
    paramInput_mk hp (encProd_mk (hcap.of_enc_eq fun _ => rfl)
      (encProd_mk (hcut.of_enc_eq fun _ => rfl) (encProd_mk hinp hov)))
  have heval := (ctx.computable_evalPatternWith p).comp harg
  have htr := encProd_fst heval
  have hsym : ComputableInPolyTime
      (fun a => ctx.mapSym (param a)
        ((ctx.scheme (param a)).evalPatternWith p (inp a) (cap a) (cut a) (ov a)).2.1)
      enc encSymW :=
    (encProd_fst (encProd_snd heval)).of_enc_eq fun a => by
      simp only [encBits_apply, ctx.encSym_eq_mapSym]
  have hhh := ctx.sym_hh hsym
  have hsp := ctx.computable_splitOp hp (ctx.sym_ck hsym)
  exact (encProd_mk hc (encProd_mk htr (encProd_mk hhh hsp))).prod (htr.prod hhh)

private theorem isPPTOn_finishStage {α : Type} {enc : α ↪ List Bool}
    {Ctx : HandshakeParam F → Type} (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) {param : α → HandshakeParam F}
    {cap cut : α → ℕ}
    {inp : ∀ a, HandshakeDHInputs (F.Carrier (param a).groupParameters) (ctx.PSK (param a))}
    {ov : ∀ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a))}
    {cVal : ∀ a, Ctx (param a)}
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    (hp : ComputableInPolyTime param enc (encHandshakeParam F))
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
    refine IsPPTOn.dbind (ctx.isPPTOn_unifKK.preprocess hp) fun hsfst hkeys => ?_
    exact hA.preprocess (paramInput_mk (hp.comp hsfst)
      (encProd_mk (hc.comp hsfst)
        (encProd_mk (hcomp.snd'.fst'.comp hsfst)
          (encProd_mk (hcomp.snd'.snd'.comp hsfst) hkeys))))

/-! ### 4. Uniform suffix-engine and generic DH-anchor PPT certificates -/

private noncomputable def samplePreThEk (p : HandshakeParam F) (r : ℕ) :
    ProbComp (List (ctx.K p × ctx.D p × ctx.K p) × ctx.D p × ctx.K p) := do
  let pre ← sampleOverrides (K := ctx.K p) (D := ctx.D p) r
  let th ← $ᵗ ctx.D p
  let ek ← $ᵗ ctx.K p
  return (pre, th, ek)

private abbrev encPreThEk (p : HandshakeParam F) :=
  encProd (encList (ctx.encOverride p)) (encProd (ctx.encD p) (ctx.encK p))

private theorem isPPTOn_samplePreThEk :
    IsPPTOn (encProd (encHandshakeParam F) encUnary) encBits
      (fun x : HandshakeParam F × ℕ => ctx.encPreThEk x.1 <$> ctx.samplePreThEk x.1 x.2) := by
  have heq : (fun x : HandshakeParam F × ℕ => ctx.encPreThEk x.1 <$> ctx.samplePreThEk x.1 x.2) =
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
    {param : α → HandshakeParam F} (r : ℕ)
    (hp : ComputableInPolyTime param encIn (encHandshakeParam F))
    {cont : ∀ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) →
      ctx.D (param a) → ctx.K (param a) → ProbComp γ}
    (hcont : ComputableInPolyTime
        (Sigma.fst (β := fun a =>
          List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) ×
            ctx.D (param a) × ctx.K (param a)))
        (encSigma encIn (fun a => ctx.encPreThEk (param a))) encIn →
      ComputableInPolyTime
        (fun x : Σ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) ×
            ctx.D (param a) × ctx.K (param a) =>
          ctx.encPreThEk (param x.1) x.2)
        (encSigma encIn (fun a => ctx.encPreThEk (param a))) encBits →
      IsPPTOn (encSigma encIn (fun a => ctx.encPreThEk (param a))) encOut
        (fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    IsPPTOn encIn encOut (fun a => do
      let pre ← sampleOverrides (K := ctx.K (param a)) (D := ctx.D (param a)) r
      let th ← $ᵗ ctx.D (param a)
      let ek ← $ᵗ ctx.K (param a)
      cont a pre th ek) := by
  simpa only [samplePreThEk, bind_assoc, pure_bind] using
    IsPPTOn.dbind (encB := fun a => ctx.encPreThEk (param a))
      (second := fun a t => cont a t.1 t.2.1 t.2.2)
      (ctx.isPPTOn_samplePreThEk.preprocess (hp.prod (.const r))) hcont

private theorem isOraclePPTOn_bindPreThEk {Op α γ : Type} [DecidableEq Op]
    {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {param : α → HandshakeParam F} (r : ℕ)
    (hp : ComputableInPolyTime param encIn (encHandshakeParam F))
    {cont : ∀ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) →
      ctx.D (param a) → ctx.K (param a) → FunctionOracleComp Op γ}
    (hcont : ComputableInPolyTime
        (Sigma.fst (β := fun a =>
          List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) ×
            ctx.D (param a) × ctx.K (param a)))
        (encSigma encIn (fun a => ctx.encPreThEk (param a))) encIn →
      ComputableInPolyTime
        (fun x : Σ a, List (ctx.K (param a) × ctx.D (param a) × ctx.K (param a)) ×
            ctx.D (param a) × ctx.K (param a) =>
          ctx.encPreThEk (param x.1) x.2)
        (encSigma encIn (fun a => ctx.encPreThEk (param a))) encBits →
      IsOraclePPTOn (encSigma encIn (fun a => ctx.encPreThEk (param a))) encOut
        (fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    IsOraclePPTOn encIn encOut (fun a => do
      let pre ← ProbOracleComp.sample
        (sampleOverrides (K := ctx.K (param a)) (D := ctx.D (param a)) r)
      let th ← ProbOracleComp.sample ($ᵗ ctx.D (param a))
      let ek ← ProbOracleComp.sample ($ᵗ ctx.K (param a))
      cont a pre th ek) :=
  (IsOraclePPTOn.dsample (Op := Op) (encB := fun a => ctx.encPreThEk (param a))
    (second := fun a t => cont a t.1 t.2.1 t.2.2)
    (ctx.isPPTOn_samplePreThEk.preprocess (hp.prod (.const r))) hcont).congr
    fun _ _ _ _ => by
      simp only [samplePreThEk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]

private theorem computable_appendOverrides {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {pre suf : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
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

private theorem computable_appendOverrides_one {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {pre : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {t₁ : ∀ a, ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
    (hpre : ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a)) enc encBits)
    (ht₁ : ComputableInPolyTime (fun a => ctx.encOverride (p a) (t₁ a)) enc encBits) :
    ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a ++ [t₁ a]))
      enc encBits :=
  ctx.computable_appendOverrides hpre (suf := fun a => [t₁ a])
    ((ComputableInPolyTime.cons encBits).comp (ht₁.prod (.const [])))

private theorem computable_appendOverrides_two {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {pre : ∀ a, List (ctx.K (p a) × ctx.D (p a) × ctx.K (p a))}
    {t₁ t₂ : ∀ a, ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
    (hpre : ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a)) enc encBits)
    (ht₁ : ComputableInPolyTime (fun a => ctx.encOverride (p a) (t₁ a)) enc encBits)
    (ht₂ : ComputableInPolyTime (fun a => ctx.encOverride (p a) (t₂ a)) enc encBits) :
    ComputableInPolyTime (fun a => encList (ctx.encOverride (p a)) (pre a ++ [t₁ a, t₂ a]))
      enc encBits :=
  ctx.computable_appendOverrides hpre (suf := fun a => [t₁ a, t₂ a])
    ((ComputableInPolyTime.cons encBits).comp
      (ht₁.prod ((ComputableInPolyTime.cons encBits).comp (ht₂.prod (.const [])))))

private theorem computable_singletonOverride {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {t : ∀ a, ctx.K (p a) × ctx.D (p a) × ctx.K (p a)}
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
      (encTwoExpState F) (encParamInput F _ (encGroupPair F)) :=
  paramInput_mk (twoExpState_param (F := F))
    (encProd_mk
      (ctx.computable_schemeGenSmul (twoExpState_param (F := F)) (twoExpState_fst (F := F)))
      (ctx.computable_schemeGenSmul (twoExpState_param (F := F)) (twoExpState_snd (F := F))))

private theorem computable_twoExpDHInputsArgs {Ctx : HandshakeParam F → Type}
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
  have hA := ctx.computable_schemeGenSmul hp ((twoExpState_fst (F := F)).comp hsfst)
  have hB := ctx.computable_schemeGenSmul hp ((twoExpState_snd (F := F)).comp hsfst)
  have h0 : ComputableInPolyTime
      (fun x : Σ y : TwoExpState F, Ctx y.1.1 =>
        F.encodeEmbedding x.1.1.1.groupParameters 0) _ encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (param_desc.comp hp)
  have hc := ComputableInPolyTime.sigmaSnd (encI := encTwoExpState F)
    (enc := fun x : TwoExpState F => encCtx x.1.1)
  exact paramInput_mk hp (encProd_mk hA (encProd_mk hB (encProd_mk h0 hc)))

private theorem isOraclePPTOn_suffixStepCore {Ctx Q R : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool) (encQ : ∀ p, Q p ↪ List Bool) (encR : ∀ p, R p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ)
    (base : ∀ param : HandshakeParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    (qFn : ∀ param, HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) → Q param)
    (hqFn : ComputableInPolyTime (fun x : ParamInput F _ => encQ x.param (qFn x.param x.val))
      (encParamInput F _ ctx.encInp) encBits)
    (mkOv : ∀ param, R param → ctx.K param × ctx.D param × ctx.K param)
    (hMkOv : ComputableInPolyTime
      (fun x : ParamInput F R => ctx.encOverride x.param (mkOv x.param x.val))
      (encParamInput F R encR) encBits)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F, OracleCodec Op (Q param) fun _ => R param)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decR : ∀ param : HandshakeParam F, List Bool → R param)
    (hDecR : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => encR x.1 (decR x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param => do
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
  refine IsOraclePPTOn.dsample hBase fun hf01 hb1 => ?_
  refine ctx.isOraclePPTOn_bindPreThEk r hf01 fun hf12 htri2 => ?_
  have hp2 := hf01.comp hf12
  have hbase2 := hb1.comp hf12
  refine isOraclePPTOn_bindQueryWord opEncoding c hp2
    (hqFn.comp (paramInput_mk hp2 (encProd_fst hbase2))) hEncQ hReplyCap hDecR fun hsfst hrep3 => ?_
  have hp3 := hp2.comp hsfst
  have hbase3 := hbase2.comp hsfst
  have htri3 := htri2.comp hsfst
  have ht1 := encProd_mk (ctx.hInitCK.comp hp3)
    (encProd_mk (encProd_fst (encProd_snd htri3)) (encProd_snd (encProd_snd htri3)))
  have ht2 := hMkOv.comp (paramInput_mk hp3 hrep3)
  have hov3 := ctx.computable_appendOverrides_two (encProd_fst htri3) ht1 ht2
  exact (ctx.isPPTOn_finishStage encCtx p A hA ideal hp3 (.const k) (.const k)
    (encProd_fst hbase3) hov3 (encProd_snd hbase3)).isOraclePPTOn

/-- **Classical uniform strict oracle-PPT certificate for `suffixStepPRF2`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_suffixStepPRF2 {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ) (evJ : MixEvent)
    (base : ∀ param : HandshakeParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F,
      OracleCodec Op (F.Carrier param.groupParameters) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F (fun param => F.Carrier param.groupParameters) =>
        (c x.param).encodeQuery x.val)
      (encParamInput F _ fun p => F.encodeEmbedding p.groupParameters) (encProd opEncoding encBits))
    (decKK : ∀ param : HandshakeParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).suffixStepPRF2 p k r evJ (base param) (A param) ideal)) := by
  simp only [suffixStepPRF2, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  have hqFn := ctx.computable_mixGroupInputW
    ((paramInput_val (F := F) (encV := ctx.encInp)).of_enc_eq (encD := encInpW)
      (g := fun x => ctx.mapInp x.param x.val) fun x => by
        simp only [encBits_apply, ctx.encInp_eq_mapInp]) evJ
  have hMkOv : ComputableInPolyTime
      (fun x : ParamInput F (fun param => ctx.K param × ctx.K param) =>
        ctx.encOverride x.param (x.val.1, (ctx.scheme x.param).initHash, x.val.2))
      (encParamInput F _ ctx.encKeyPair) encBits :=
    encProd_mk (encProd_fst (paramInput_val (F := F) (encV := ctx.encKeyPair)))
      (encProd_mk (ctx.hInitHash.comp paramInput_param)
        (encProd_snd (paramInput_val (F := F) (encV := ctx.encKeyPair))))
  exact ctx.isOraclePPTOn_suffixStepCore encCtx (fun p => F.encodeEmbedding p.groupParameters)
    ctx.encKeyPair p k r base hBase A hA ideal (fun _ inp => inp.mixGroupInput evJ) hqFn
    (fun param kk => (kk.1, (ctx.scheme param).initHash, kk.2)) hMkOv
    opEncoding c hEncQ decKK hDecKK replyCap hReplyCap

/-- **Classical uniform strict oracle-PPT certificate for `suffixStepPRF3`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_suffixStepPRF3 {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ)
    (base : ∀ param : HandshakeParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F,
      OracleCodec Op (ctx.PSK param) fun _ => ctx.K param × ctx.D param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.PSK => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encPSK) (encProd opEncoding encBits))
    (decKDK : ∀ param : HandshakeParam F, List Bool → ctx.K param × ctx.D param × ctx.K param)
    (hDecKDK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encOverride x.1 (decKDK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKDK param)
        ((ctx.scheme param).suffixStepPRF3 p k r (base param) (A param) ideal)) := by
  simp only [suffixStepPRF3, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  have hqFn : ComputableInPolyTime
      (fun x : ParamInput F
          (fun param => HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param)) =>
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
theorem isPPTOn_suffixSplitKDF {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (base : ∀ param : HandshakeParam F,
      ProbComp (HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param) × Ctx param))
    (hBase : IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$> base param))
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ ctx.encKeyPair) encBool
      (fun x => (ctx.scheme x.param).suffixSplitKDF p k (base x.param) (A x.param) x.val) := by
  unfold suffixSplitKDF
  refine IsPPTOn.dbind (hBase.preprocess paramInput_param) fun hf01 hb1 => ?_
  refine ctx.isPPTOn_bindPreThEk (p.mixSchedule.length - 1 - k)
    ((paramInput_param (F := F)).comp hf01) fun hf12 htri2 => ?_
  have hs0 := hf01.comp hf12
  have hp2 := (paramInput_param (F := F)).comp hs0
  have hkeys2 := (paramInput_val (F := F)).comp hs0
  have hbase2 := hb1.comp hf12
  have ht1 := encProd_mk (ctx.hInitCK.comp hp2)
    (encProd_mk (encProd_fst (encProd_snd htri2)) (encProd_snd (encProd_snd htri2)))
  have hov2 := ctx.computable_appendOverrides_one (encProd_fst htri2) ht1
  have hcomp := ctx.computable_evalWith_split_view encCtx p hp2 (.const k) (.const k)
    (encProd_fst hbase2) hov2 (encProd_snd hbase2)
  exact hA.preprocess (paramInput_mk hp2
    (encProd_mk (encProd_snd hbase2)
      (encProd_mk hcomp.snd'.fst' (encProd_mk hcomp.snd'.snd' hkeys2))))

/-- **Uniform strict-PPT certificate for `dhAnchorBase`** over `(1^n, d)`. -/
theorem isPPTOn_dhAnchorBase {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (sampleCtx : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters →
      F.Carrier param.groupParameters →
      Ctx param → HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits) :
    IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encCtx param) <$>
        (ctx.scheme param).dhAnchorBase (F.familySampleExp param.secParam param.groupParameters)
          (sampleCtx param) (mkInputs param)) := by
  simp only [dhAnchorBase, map_bind, map_pure]
  refine isPPTOn_bind2Exp <|
    IsPPTOn.dbind (hSampleCtx.preprocess ctx.computable_twoExpGenPair) fun _ hc3 => ?_
  exact (encProd_mk (hMk.comp (ctx.computable_twoExpDHInputsArgs encCtx)) hc3).isPPTOn

/-- Uniform family DDH distinguisher wrapping `NoiseCompilerScheme.dhAnchorToDDH` for a
`PrimeOrderGroupFamily` `F`. -/
@[expose] noncomputable def dhAnchorToDDHFamily {Ctx : HandshakeParam F → Type}
    (p : HandshakePattern)
    (sampleCtx : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters → ProbComp (Ctx param))
    (mkInputs : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters →
      F.Carrier param.groupParameters →
      Ctx param → HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param))
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (ideal : Bool) : F.DDHDistinguisher :=
  fun n d X Y Z =>
    let param : HandshakeParam F := ⟨n, d⟩
    (ctx.scheme param).dhAnchorToDDH p (sampleCtx param) (mkInputs param) (A param) ideal X Y Z

/-- **Uniform strict-PPT DDH distinguisher certificate for `dhAnchorToDDH`**: directly discharges
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT` (one uniform machine on `F.encDDHInput`). -/
theorem isPPT_dhAnchorToDDH {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern)
    (sampleCtx : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters →
      F.Carrier param.groupParameters →
      Ctx param → HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits)
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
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
  have hX := ddhInput_left F
  have hY := ddhInput_right F
  have hZ := ddhInput_cand F
  refine IsPPTOn.dbind (hSampleCtx.preprocess (paramInput_mk hp (encProd_mk hX hY)))
    fun hsfst hc => ?_
  have hinp := hMk.comp (paramInput_mk (hp.comp hsfst)
    (encProd_mk (hX.comp hsfst) (encProd_mk (hY.comp hsfst) (encProd_mk (hZ.comp hsfst) hc))))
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

/-- **Classical uniform strict oracle-PPT certificate for `dhAnchorToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_dhAnchorToDualPRF {Ctx : HandshakeParam F → Type}
    (encCtx : ∀ p, Ctx p ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (sampleCtx : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters → ProbComp (Ctx param))
    (hSampleCtx : IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => encCtx x.param <$> sampleCtx x.param x.val.1 x.val.2))
    (mkInputs : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters →
      F.Carrier param.groupParameters →
      Ctx param → HandshakeDHInputs (F.Carrier param.groupParameters) (ctx.PSK param))
    (hMk : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters × Ctx param) =>
        ctx.encInp x.param (mkInputs x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F encCtx)) encBits)
    (A : ∀ param : HandshakeParam F,
      Ctx param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hA : IsPPTOn (encParamInput F _ (ctx.encStageView encCtx)) encBool
      (fun x => A x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F,
      OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKK : ∀ param : HandshakeParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).dhAnchorToDualPRF
          (F.familySampleExp param.secParam param.groupParameters)
          p k (sampleCtx param) (mkInputs param) (A param) ideal)) := by
  simp only [dhAnchorToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  refine isOraclePPTOn_bind2Exp <|
    IsOraclePPTOn.dsample (hSampleCtx.preprocess ctx.computable_twoExpGenPair) fun hsfst3 hc3 => ?_
  have hp3 := (twoExpState_param (F := F)).comp hsfst3
  have hinp3 := hMk.comp (ctx.computable_twoExpDHInputsArgs encCtx)
  refine isOraclePPTOn_bindQueryWord opEncoding c hp3
    (ctx.computable_evalPatternWith_captureCK p k hp3 hinp3) hEncQ hReplyCap hDecKK
    fun hsfst4 hrep4 => ?_
  have hp4 := hp3.comp hsfst4
  have ht := encProd_mk (encProd_fst hrep4)
    (encProd_mk (ctx.hInitHash.comp hp4) (encProd_snd hrep4))
  exact (ctx.isPPTOn_finishStage encCtx p A hA ideal hp4 (.const k) (.const k)
    (hinp3.comp hsfst4) (ctx.computable_singletonOverride ht) (hc3.comp hsfst4)).isOraclePPTOn

/-! ### 5. Instantiated FS, PSK, KCI, identity-hiding, and counterexample PPT certificates -/

/-- **Uniform strict-PPT certificate for `fsCtxSampler`** over `(1^n, d, X, Y)`. -/
theorem isPPTOn_fsCtxSampler :
    IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => ctx.encFSCtx x.param <$>
        fsCtxSampler (G := F.Carrier x.param.groupParameters) (PSK := ctx.PSK x.param)
          (F.familySampleExp x.param.secParam x.param.groupParameters) x.val.1 x.val.2) := by
  have heq : (fun x : ParamInput F (fun param =>
        F.Carrier param.groupParameters × F.Carrier param.groupParameters) =>
      ctx.encFSCtx x.param <$>
        fsCtxSampler (G := F.Carrier x.param.groupParameters) (PSK := ctx.PSK x.param)
          (F.familySampleExp x.param.secParam x.param.groupParameters) x.val.1 x.val.2) =
      (fun x => do
        let sI ← F.encScalar x.param.groupParameters <$>
          F.familySampleExp x.param.secParam x.param.groupParameters
        let sR ← F.encScalar x.param.groupParameters <$>
          F.familySampleExp x.param.secParam x.param.groupParameters
        let psk ← ctx.encPSK x.param <$> ($ᵗ ctx.PSK x.param)
        return encProd encBits (encProd encBits encBits) (sI, sR, psk)) := by
    funext x
    simp only [fsCtxSampler, map_bind, bind_map_left]
    rfl
  rw [heq]
  have := isPPTOn_paramSampleExp (F := F)
  have := ctx.hUnifPSK
  realize_ppt

/-- **Uniform poly-time certificate for `fsMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_fsMkInputs :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters ×
            (ZMod (F.order param.groupParameters) × ZMod (F.order param.groupParameters) ×
              ctx.PSK param)) =>
        ctx.encInp x.param
          ((ctx.scheme x.param).fsMkInputs x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F ctx.encFSCtx)) encBits := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (encDHInputsArgs F ctx.encFSCtx)) (encHandshakeParam F) := paramInput_param
  have hv := paramInput_val (F := F) (encV := encDHInputsArgs F ctx.encFSCtx)
  have hX := encProd_fst hv
  have hY := encProd_fst (encProd_snd hv)
  have hZ := encProd_fst (encProd_snd (encProd_snd hv))
  have hc := encProd_snd (encProd_snd (encProd_snd hv))
  have hsI_sc := encProd_fst hc
  have hsR_sc := encProd_fst (encProd_snd hc)
  have hpsk := encProd_snd (encProd_snd hc)
  have hd := param_desc.comp hp
  have hsI := ctx.computable_schemeGenSmul hp hsI_sc
  have hsR := ctx.computable_schemeGenSmul hp hsR_sc
  have hes := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd hsR_sc hX
  have hse := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd hsI_sc hY
  have hss := ctx.computable_schemeGenSmul hp (computable_familyMulExp hp hsI_sc hsR_sc)
  exact (encProd_mk hsI (encProd_mk hsR (encProd_mk hX (encProd_mk hY (encProd_mk hZ
    (encProd_mk hes (encProd_mk hse (encProd_mk hss hpsk)))))))).of_enc_eq fun _ => rfl

/-- **Uniform strict-PPT certificate for `fsViewAdapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_fsViewAdapter
    (A : ∀ param : HandshakeParam F,
      NoiseFSAdversary (F.Carrier param.groupParameters) (F.order param.groupParameters)
        (ctx.K param) (ctx.D param) (ctx.PSK param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encFSView) encBool (fun x => A x.param x.val)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView ctx.encFSCtx)) encBool
      (fun x => fsViewAdapter (A x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (ctx.encStageView ctx.encFSCtx)) (encHandshakeParam F) := paramInput_param
  have hv := paramInput_val (F := F) (encV := ctx.encStageView ctx.encFSCtx)
  have hctx := encProd_fst hv
  have hout := encProd_snd hv
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.groupParameters) × ZMod (F.order param.groupParameters) ×
              ctx.PSK param) ×
            List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
              (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        (⟨x.param, ⟨x.val.1.1, x.val.1.2.1, x.val.1.2.2, x.val.2.1, x.val.2.2.1, x.val.2.2.2⟩⟩ :
          ParamInput F _))
      (encParamInput F _ (ctx.encStageView ctx.encFSCtx)) (encParamInput F _ ctx.encFSView) :=
    paramInput_mk hp
      ((encProd_mk (encProd_fst hctx)
        (encProd_mk (encProd_fst (encProd_snd hctx))
          (encProd_mk (encProd_snd (encProd_snd hctx)) hout))).of_enc_eq fun _ => rfl)
  exact hA.preprocess harg

private theorem computable_ofScalars {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR eI eR : ∀ a, ZMod (F.order (p a).groupParameters)} {psk : ∀ a, ctx.PSK (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (eI a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (eR a)) enc encBits)
    (hpsk : ComputableInPolyTime (fun a => ctx.encPSK (p a) (psk a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encInp (p a)
        (HandshakeDHInputs.ofScalars (ctx.scheme (p a)).g ⟨sI a, sR a, eI a, eR a, psk a⟩))
      enc encBits :=
  (encProd_mk (ctx.computable_schemeGenSmul hp hsI)
    (encProd_mk (ctx.computable_schemeGenSmul hp hsR)
      (encProd_mk (ctx.computable_schemeGenSmul hp heI)
        (encProd_mk (ctx.computable_schemeGenSmul hp heR)
          (encProd_mk (ctx.computable_schemeGenSmul hp (computable_familyMulExp hp heI heR))
            (encProd_mk (ctx.computable_schemeGenSmul hp (computable_familyMulExp hp heI hsR))
              (encProd_mk (ctx.computable_schemeGenSmul hp (computable_familyMulExp hp hsI heR))
                (encProd_mk (ctx.computable_schemeGenSmul hp (computable_familyMulExp hp hsI hsR))
                  hpsk)))))))).of_enc_eq fun _ => rfl

private theorem computable_fourExpInp (psk₀ : ∀ param : HandshakeParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encHandshakeParam F) encBits) :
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
  encProd_mk (fourExpState_sI (F := F))
    (encProd_mk (fourExpState_sR (F := F))
      (encProd_mk (fourExpState_eI (F := F)) (fourExpState_eR (F := F))))

/-- **Uniform strict-PPT certificate for `pskBase`** over `(1^n, d)` for any uniformly
polynomial-time dummy PSK family `psk₀`. -/
theorem isPPTOn_pskBase (psk₀ : ∀ param : HandshakeParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encHandshakeParam F) encBits) :
    IsPPTOn (encHandshakeParam F) encBits (fun param =>
      encProd (ctx.encInp param) (encFourExp F param) <$>
        (ctx.scheme param).pskBase
          (F.familySampleExp param.secParam param.groupParameters) (psk₀ param)) := by
  simp only [pskBase, map_bind, map_pure]
  exact isPPTOn_bind4Exp
    (encProd_mk (ctx.computable_fourExpInp psk₀ hPsk0) (fourExpState_tuple (F := F))).isPPTOn

/-- **Uniform strict-PPT certificate for `pskViewAdapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_pskViewAdapter
    (A : ∀ param : HandshakeParam F,
      NoisePSKAdversary (F.Carrier param.groupParameters) (F.order param.groupParameters)
        (ctx.K param) (ctx.D param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encPSKView) encBool (fun x => A x.param x.val)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView (encFourExp F))) encBool
      (fun x => pskViewAdapter (A x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (ctx.encStageView (encFourExp F))) (encHandshakeParam F) :=
    paramInput_param
  have hv := paramInput_val (F := F) (encV := ctx.encStageView (encFourExp F))
  have hctx := encProd_fst hv
  have hout := encProd_snd hv
  have harg : ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          (ZMod (F.order param.groupParameters) × ZMod (F.order param.groupParameters) ×
            ZMod (F.order param.groupParameters) × ZMod (F.order param.groupParameters)) ×
            List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
              (ctx.CTEmpty param)) ×
            ctx.D param × (ctx.K param × ctx.K param)) =>
        (⟨x.param, ⟨x.val.1.1, x.val.1.2.1, x.val.1.2.2.1, x.val.1.2.2.2,
          x.val.2.1, x.val.2.2.1, x.val.2.2.2⟩⟩ : ParamInput F _))
      (encParamInput F _ (ctx.encStageView (encFourExp F))) (encParamInput F _ ctx.encPSKView) :=
    paramInput_mk hp
      ((encProd_mk (encProd_fst hctx)
        (encProd_mk (encProd_fst (encProd_snd hctx))
          (encProd_mk (encProd_fst (encProd_snd (encProd_snd hctx)))
            (encProd_mk (encProd_snd (encProd_snd (encProd_snd hctx))) hout)))).of_enc_eq
        fun _ => rfl)
  exact hA.preprocess harg

/-- **Classical uniform strict oracle-PPT certificate for `pskToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. Certifies classical uniform strict oracle-PPT (not QPT) for the DH-assumption-free
PSK confidentiality reduction. -/
theorem isOraclePPTOn_pskToDualPRF (psk₀ : ∀ param : HandshakeParam F, ctx.PSK param)
    (hPsk0 : ComputableInPolyTime (fun param => ctx.encPSK param (psk₀ param))
      (encHandshakeParam F) encBits)
    (p : HandshakePattern) (k : ℕ)
    (A : ∀ param : HandshakeParam F,
      NoisePSKAdversary (F.Carrier param.groupParameters) (F.order param.groupParameters)
        (ctx.K param) (ctx.D param) (ctx.CTStatic param) (ctx.CTEmpty param))
    (hA : IsPPTOn (encParamInput F _ ctx.encPSKView) encBool (fun x => A x.param x.val))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F,
      OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.D param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKDK : ∀ param : HandshakeParam F, List Bool → ctx.K param × ctx.D param × ctx.K param)
    (hDecKDK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encOverride x.1 (decKDK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKDK param)
        ((ctx.scheme param).pskToDualPRF
          (F.familySampleExp param.secParam param.groupParameters) (psk₀ param) p k
          (A param) ideal)) := by
  simp only [pskToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ← ProbOracleComp.sample_bind]
  refine isOraclePPTOn_bind4Exp ?_
  have hp4 := fourExpState_param (F := F)
  have hinp4 := ctx.computable_fourExpInp psk₀ hPsk0
  refine isOraclePPTOn_bindQueryWord opEncoding c hp4
    (ctx.computable_evalPatternWith_captureCK p k hp4 hinp4) hEncQ hReplyCap hDecKDK
    fun hsfst hov => ?_
  exact (ctx.isPPTOn_finishStage (encFourExp F) p (fun param => pskViewAdapter (A param))
    (ctx.isPPTOn_pskViewAdapter A hA) ideal (hp4.comp hsfst) (.const k) (.const k)
    (hinp4.comp hsfst) (ctx.computable_singletonOverride hov)
    ((fourExpState_tuple (F := F)).comp hsfst)).isOraclePPTOn

/-- **Uniform strict-PPT certificate for `kciCtxSampler`** over `(1^n, d, X, Y)`. -/
theorem isPPTOn_kciCtxSampler {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (phase1 : ∀ param : HandshakeParam F,
      F.Carrier param.groupParameters → F.Carrier param.groupParameters →
      ZMod (F.order param.groupParameters) → ctx.PSK param →
      ProbComp (ZMod (F.order param.groupParameters) × St₁ param))
    (hP1 : IsPPTOn (encParamInput F _ ctx.encKCIPhase1In) encBits
      (fun x => encKCIPhase1Out F encSt₁ x.param <$>
        phase1 x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ (encGroupPair F)) encBits
      (fun x => ctx.encKCICtx encSt₁ x.param <$>
        kciCtxSampler (F.familySampleExp x.param.secParam x.param.groupParameters)
          (phase1 x.param) x.val.1 x.val.2) := by
  simp only [kciCtxSampler, map_bind, map_pure]
  refine IsPPTOn.dbind ((isPPTOn_paramSampleExp (F := F)).preprocess paramInput_param)
    fun hf01 hsComp1 => ?_
  refine IsPPTOn.dbind (ctx.hUnifPSK.preprocess ((paramInput_param (F := F)).comp hf01))
    fun hf12 hpsk2 => ?_
  have hs0 := hf01.comp hf12
  have hp2 := (paramInput_param (F := F)).comp hs0
  have hxy2 := (paramInput_val (F := F) (encV := encGroupPair F)).comp hs0
  have hsComp2 := hsComp1.comp hf12
  have hp1Arg := paramInput_mk (encV := ctx.encKCIPhase1In) hp2
    ((encProd_mk (encProd_fst hxy2)
      (encProd_mk (encProd_snd hxy2) (encProd_mk hsComp2 hpsk2))).of_enc_eq fun _ => rfl)
  refine IsPPTOn.dbind (hP1.preprocess hp1Arg) fun hsfst hres3 => ?_
  exact (encProd_mk (hsComp2.comp hsfst) (encProd_mk (hpsk2.comp hsfst) hres3)).isPPTOn

private theorem computable_kciMkInputs {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) (isResp : Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters ×
            (ZMod (F.order param.groupParameters) × ctx.PSK param ×
              ZMod (F.order param.groupParameters) × St₁ param)) =>
        ctx.encInp x.param (if isResp then
            (ctx.scheme x.param).respKCIMkInputs (St₁ := St₁ x.param)
              x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2
          else
            (ctx.scheme x.param).initKCIMkInputs (St₁ := St₁ x.param)
              x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) (encHandshakeParam F) :=
    paramInput_param
  have hv := paramInput_val (F := F) (encV := encDHInputsArgs F (ctx.encKCICtx encSt₁))
  have hX := encProd_fst hv
  have hY := encProd_fst (encProd_snd hv)
  have hZ := encProd_fst (encProd_snd (encProd_snd hv))
  have hc := encProd_snd (encProd_snd (encProd_snd hv))
  have hsComp_sc := encProd_fst hc
  have hpsk := encProd_fst (encProd_snd hc)
  have heA_sc := encProd_fst (encProd_snd (encProd_snd hc))
  have hd := param_desc.comp hp
  have hsComp := ctx.computable_schemeGenSmul hp hsComp_sc
  have heA := ctx.computable_schemeGenSmul hp heA_sc
  have hee := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd heA_sc hY
  have hss := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd hsComp_sc hX
  cases isResp with
  | true =>
    have hes := ctx.computable_schemeGenSmul hp (computable_familyMulExp hp heA_sc hsComp_sc)
    exact (encProd_mk hX (encProd_mk hsComp (encProd_mk heA (encProd_mk hY
      (encProd_mk hee (encProd_mk hes (encProd_mk hZ (encProd_mk hss hpsk)))))))).of_enc_eq
      fun _ => rfl
  | false =>
    have hse := ctx.computable_schemeGenSmul hp (computable_familyMulExp hp hsComp_sc heA_sc)
    exact (encProd_mk hsComp (encProd_mk hX (encProd_mk hY (encProd_mk heA
      (encProd_mk hee (encProd_mk hZ (encProd_mk hse (encProd_mk hss hpsk)))))))).of_enc_eq
      fun _ => rfl

/-- **Uniform poly-time certificate for `respKCIMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_respKCIMkInputs {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters ×
            (ZMod (F.order param.groupParameters) × ctx.PSK param ×
              ZMod (F.order param.groupParameters) × St₁ param)) =>
        ctx.encInp x.param ((ctx.scheme x.param).respKCIMkInputs (St₁ := St₁ x.param)
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits :=
  ctx.computable_kciMkInputs encSt₁ true

/-- **Uniform poly-time certificate for `initKCIMkInputs`** over `(1^n, d, X, Y, Z, ctx)`. -/
theorem computable_initKCIMkInputs {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters ×
            F.Carrier param.groupParameters ×
            (ZMod (F.order param.groupParameters) × ctx.PSK param ×
              ZMod (F.order param.groupParameters) × St₁ param)) =>
        ctx.encInp x.param ((ctx.scheme x.param).initKCIMkInputs (St₁ := St₁ x.param)
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput F _ (encDHInputsArgs F (ctx.encKCICtx encSt₁))) encBits :=
  ctx.computable_kciMkInputs encSt₁ false

/-- **Uniform strict-PPT certificate for `kciPhase2Adapter`** over `(1^n, d, view)`. -/
theorem isPPTOn_kciPhase2Adapter {St₁ : HandshakeParam F → Type}
    (encSt₁ : ∀ p, St₁ p ↪ List Bool)
    (phase2 : ∀ param : HandshakeParam F,
      St₁ param → List (CompiledMessage (F.Carrier param.groupParameters) (ctx.CTStatic param)
        (ctx.CTEmpty param)) → ctx.D param → ctx.K param × ctx.K param → Experiment)
    (hP2 : IsPPTOn (encParamInput F _ (ctx.encStageView encSt₁)) encBool
      (fun x => phase2 x.param x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2)) :
    IsPPTOn (encParamInput F _ (ctx.encStageView (ctx.encKCICtx encSt₁))) encBool
      (fun x => kciPhase2Adapter (phase2 x.param) x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2) := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (ctx.encStageView (ctx.encKCICtx encSt₁))) (encHandshakeParam F) :=
    paramInput_param
  have hv := paramInput_val (F := F) (encV := ctx.encStageView (ctx.encKCICtx encSt₁))
  have hst₁ := encProd_snd (encProd_snd (encProd_snd (encProd_fst hv)))
  exact hP2.preprocess (paramInput_mk hp (encProd_mk hst₁ (encProd_snd hv)))

private theorem computable_ikPreESState (isPSK : Bool) :
    ComputableInPolyTime
      (fun x : ParamInput F (fun param =>
          F.Carrier param.groupParameters × F.Carrier param.groupParameters) =>
        ctx.mapSym x.param ((ctx.scheme x.param).ikPreESState isPSK x.val.1 x.val.2))
      (encParamInput F _ (encGroupPair F)) encSymW := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (encGroupPair F)) (encHandshakeParam F) := paramInput_param
  have hv := paramInput_val (F := F) (encV := encGroupPair F)
  have hck0 := ctx.hInitCK.comp hp
  have hh1 := ctx.computable_mixHashG hp (ctx.hInitHash.comp hp) (encProd_fst hv)
  have hh2 := ctx.computable_mixHashG hp hh1 (encProd_snd hv)
  cases isPSK with
  | false =>
    exact sym_mk hck0 hh2 (ComputableInPolyTime.const none) (ComputableInPolyTime.const 0)
  | true =>
    have h2 := ctx.computable_hkdf2 hp hck0 (encProd_snd hv)
    exact sym_mk (encProd_fst h2) hh2
      ((ComputableInPolyTime.optionSome encBits).comp (encProd_snd h2))
      (ComputableInPolyTime.const 0)

/-- Uniform family DDH distinguisher wrapping `NoiseCompilerScheme.ikInitStaticToDDH` for a
`PrimeOrderGroupFamily` `F`. -/
@[expose] noncomputable def ikInitStaticToDDHFamily {St : HandshakeParam F → Type}
    (isPSK : Bool)
    (A : ∀ param : HandshakeParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.groupParameters) (ctx.CTStatic param) (St param))
    (b : Bool) : F.DDHDistinguisher :=
  fun n d X Y Z =>
    (ctx.scheme ⟨n, d⟩).ikInitStaticToDDH isPSK (A ⟨n, d⟩) b X Y Z

/-- **Uniform strict-PPT DDH distinguisher certificate for `ikInitStaticToDDH`**: directly
discharges `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_ikInitStaticToDDH {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : HandshakeParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.groupParameters) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ fun p => F.encodeEmbedding p.groupParameters) encBits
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
  have hX := ddhInput_left F
  have hY := ddhInput_right F
  have hZ := ddhInput_cand F
  refine IsPPTOn.dbind (hChoose.preprocess (paramInput_mk hp hY)) fun hsfst hch => ?_
  have hp1 := hp.comp hsfst
  have hX1 := hX.comp hsfst
  have hpre := (ctx.computable_ikPreESState isPSK).comp
    (paramInput_mk hp1 (encProd_mk (hY.comp hsfst) hX1))
  have hkES := encProd_snd (ctx.computable_hkdf2 hp1 (ctx.sym_ck hpre) (hZ.comp hsfst))
  have hpt : ComputableInPolyTime
      (fun x : Σ y : F.DDHInput, F.Carrier y.groupParameters × F.Carrier y.groupParameters ×
          St ⟨y.secParam, y.groupParameters⟩ =>
        F.encodeEmbedding x.1.groupParameters (if b then x.2.2.1 else x.2.1))
      (encSigma F.encDDHInput fun x => encIKChooseOut F encSt ⟨x.secParam, x.groupParameters⟩)
      encBits := by
    cases b with
    | false => exact encProd_fst hch
    | true => exact encProd_fst (encProd_snd hch)
  have hct := ctx.computable_encStatic hp1 hkES hpt (ctx.sym_hh hpre) (.const 0)
  exact hGuess.preprocess (paramInput_mk hp1
    (encProd_mk (encProd_snd (encProd_snd hch)) (encProd_mk hX1 hct)))

private theorem computable_ikTwoExpPreESState {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool) :
    ComputableInPolyTime
      (fun x : Σ y : TwoExpState F,
          F.Carrier y.1.1.groupParameters × F.Carrier y.1.1.groupParameters × St y.1.1 =>
        ctx.mapSym x.1.1.1 ((ctx.scheme x.1.1.1).ikPreESState isPSK
          (x.1.2 • (ctx.scheme x.1.1.1).g) (x.1.1.2 • (ctx.scheme x.1.1.1).g)))
      (encSigma (encTwoExpState F) (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1))
      encSymW := by
  have hsfst := ComputableInPolyTime.sigmaFst (encTwoExpState F)
    (fun x : TwoExpState F => encIKChooseOut F encSt x.1.1)
  have hp := (twoExpState_param (F := F)).comp hsfst
  have hEI := ctx.computable_schemeGenSmul hp ((twoExpState_fst (F := F)).comp hsfst)
  have hSR := ctx.computable_schemeGenSmul hp ((twoExpState_snd (F := F)).comp hsfst)
  exact (ctx.computable_ikPreESState isPSK).comp (paramInput_mk hp (encProd_mk hSR hEI))

/-- **Classical uniform strict oracle-PPT certificate for `ikInitStaticToDualPRF`** via
`Cslib.OracleCodec.toWord`, parameterized uniformly over `(1^n, d)` with a unary-polynomial reply
cap `replyCap`. -/
theorem isOraclePPTOn_ikInitStaticToDualPRF {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : HandshakeParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.groupParameters) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ fun p => F.encodeEmbedding p.groupParameters) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2))
    (b : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ param : HandshakeParam F,
      OracleCodec Op (ctx.K param) fun _ => ctx.K param × ctx.K param)
    (hEncQ : ComputableInPolyTime
      (fun x : ParamInput F ctx.K => (c x.param).encodeQuery x.val)
      (encParamInput F _ ctx.encK) (encProd opEncoding encBits))
    (decKK : ∀ param : HandshakeParam F, List Bool → ctx.K param × ctx.K param)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (replyCap : HandshakeParam F → ℕ)
    (hReplyCap : ComputableInPolyTime replyCap (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun param =>
      (c param).toWord (fun _ => replyCap param) (fun _ => decKK param)
        ((ctx.scheme param).ikInitStaticToDualPRF
          (F.familySampleExp param.secParam param.groupParameters) isPSK (A param) b)) := by
  simp only [ikInitStaticToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query]
  refine isOraclePPTOn_bind2Exp ?_
  have hp2 := twoExpState_param (F := F)
  have hSR2 := ctx.computable_schemeGenSmul hp2 (twoExpState_snd (F := F))
  refine IsOraclePPTOn.dsample (hChoose.preprocess (paramInput_mk hp2 hSR2)) fun hsfst3 hch3 => ?_
  have hp3 := hp2.comp hsfst3
  have hpre3 := ctx.computable_ikTwoExpPreESState encSt isPSK
  refine isOraclePPTOn_bindQueryWord opEncoding c hp3 (ctx.sym_ck hpre3) hEncQ hReplyCap hDecKK
    fun hsfst4 hk4 => ?_
  have hp4 := hp3.comp hsfst4
  have hEI4 := ctx.computable_schemeGenSmul hp4
    ((twoExpState_fst (F := F)).comp (hsfst3.comp hsfst4))
  have hch4 := hch3.comp hsfst4
  cases b with
  | false =>
    have hct := ctx.computable_encStatic hp4 (encProd_snd hk4) (encProd_fst hch4)
      ((ctx.sym_hh hpre3).comp hsfst4) (.const 0)
    exact (hGuess.preprocess (paramInput_mk hp4
      (encProd_mk (encProd_snd (encProd_snd hch4)) (encProd_mk hEI4 hct)))).isOraclePPTOn
  | true =>
    have hct := ctx.computable_encStatic hp4 (encProd_snd hk4) (encProd_fst (encProd_snd hch4))
      ((ctx.sym_hh hpre3).comp hsfst4) (.const 0)
    exact (hGuess.preprocess (paramInput_mk hp4
      (encProd_mk (encProd_snd (encProd_snd hch4)) (encProd_mk hEI4 hct)))).isOraclePPTOn

/-- **Uniform strict-PPT certificate for `ikInitStaticToAEADChoose`** over `(1^n, d)`. -/
theorem isPPTOn_ikInitStaticToAEADChoose {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool) (isPSK : Bool)
    (A : ∀ param : HandshakeParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.groupParameters) (ctx.CTStatic param) (St param))
    (hChoose : IsPPTOn (encParamInput F _ fun p => F.encodeEmbedding p.groupParameters) encBits
      (fun x => encIKChooseOut F encSt x.param <$> (A x.param).choose x.val)) :
    IsPPTOn (encHandshakeParam F) encBits (fun param =>
      ctx.encIKAEADChooseOut encSt param <$>
        (ctx.scheme param).ikInitStaticToAEADChoose
          (F.familySampleExp param.secParam param.groupParameters) isPSK (A param)) := by
  simp only [ikInitStaticToAEADChoose, map_bind, map_pure]
  refine isPPTOn_bind2Exp ?_
  have hp2 := twoExpState_param (F := F)
  have hSR2 := ctx.computable_schemeGenSmul hp2 (twoExpState_snd (F := F))
  refine IsPPTOn.dbind (hChoose.preprocess (paramInput_mk hp2 hSR2)) fun hsfst hch3 => ?_
  have hEI3 := ctx.computable_schemeGenSmul (hp2.comp hsfst) ((twoExpState_fst (F := F)).comp hsfst)
  have hhh3 := ctx.sym_hh (ctx.computable_ikTwoExpPreESState encSt isPSK)
  exact (encProd_mk (encProd_fst hch3) (encProd_mk (encProd_fst (encProd_snd hch3))
    (encProd_mk hhh3 (encProd_mk (encProd_snd (encProd_snd hch3)) hEI3)))).isPPTOn

/-- **Uniform strict-PPT certificate for `ikInitStaticToAEADGuess`** over `(1^n, d, stE, ctS)`. -/
theorem isPPTOn_ikInitStaticToAEADGuess {St : HandshakeParam F → Type}
    (encSt : ∀ p, St p ↪ List Bool)
    (A : ∀ param : HandshakeParam F,
      NoiseInitStaticIndAdversary (F.Carrier param.groupParameters) (ctx.CTStatic param) (St param))
    (hGuess : IsPPTOn (encParamInput F _ (ctx.encIKGuessIn encSt)) encBool
      (fun x => (A x.param).guess x.val.1 x.val.2.1 x.val.2.2)) :
    IsPPTOn (encParamInput F _ (ctx.encIKAEADGuessIn encSt)) encBool
      (fun x => ikInitStaticToAEADGuess (A x.param) x.val.1 x.val.2) := by
  have hp : ComputableInPolyTime ParamInput.param
      (encParamInput F _ (ctx.encIKAEADGuessIn encSt)) (encHandshakeParam F) := paramInput_param
  have hv := paramInput_val (F := F) (encV := ctx.encIKAEADGuessIn encSt)
  exact hGuess.preprocess (paramInput_mk hp
    (encProd_mk (encProd_fst (encProd_fst hv))
      (encProd_mk (encProd_snd (encProd_fst hv)) (encProd_snd hv))))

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

private theorem parseIKTwoMsgEphem?_mapMsg (p : HandshakeParam F)
    (tr : List (CompiledMessage (F.Carrier p.groupParameters) (ctx.CTStatic p) (ctx.CTEmpty p))) :
    parseIKTwoMsgEphem? (tr.map (ctx.mapMsg p)) =
      (parseIKTwoMsgEphem? tr).map
        (Prod.map (F.encode p.groupParameters) (F.encode p.groupParameters)) := by
  rcases tr with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩
  · rfl
  · rfl
  · rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
      (try cases w1) <;> (try cases u1) <;> rfl
  · rfl

private theorem computable_parseIKTwoMsgEphem? :
    ComputableInPolyTime
      (parseIKTwoMsgEphem? (G := List Bool) (CTStatic := List Bool) (CTEmpty := List Bool))
      encTrW (encOption (encProd encBits encBits)) := by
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
  have hval := (ComputableInPolyTime.optionSome (encProd encBits encBits)).comp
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

private def ikNoEEInputs (p : HandshakeParam F)
    (v : NoiseFSView (F.Carrier p.groupParameters) (F.order p.groupParameters) (ctx.K p) (ctx.D p)
      (ctx.PSK p) (ctx.CTStatic p) (ctx.CTEmpty p))
    (pr : F.Carrier p.groupParameters × F.Carrier p.groupParameters) :
    HandshakeDHInputs (F.Carrier p.groupParameters) (ctx.PSK p) :=
  ⟨v.initStaticPriv • (ctx.scheme p).g, v.respStaticPriv • (ctx.scheme p).g, pr.1, pr.2, 0,
   v.respStaticPriv • pr.1, v.initStaticPriv • pr.2,
   (v.initStaticPriv * v.respStaticPriv) • (ctx.scheme p).g, v.psk⟩

private def ikNoEEBit (p : HandshakeParam F)
    (v : NoiseFSView (F.Carrier p.groupParameters) (F.order p.groupParameters) (ctx.K p) (ctx.D p)
      (ctx.PSK p) (ctx.CTStatic p) (ctx.CTEmpty p)) : Bool :=
  match parseIKTwoMsgEphem? v.transcript with
  | none => false
  | some pr => decide (v.challengeKeys = (ctx.scheme p).split
      ((ctx.scheme p).evalPattern noisePatternIKNoEE (ctx.ikNoEEInputs p v pr)).2)

private theorem computable_ikNoEEInputs {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {v : ∀ a, NoiseFSView (F.Carrier (p a).groupParameters) (F.order (p a).groupParameters)
      (ctx.K (p a)) (ctx.D (p a)) (ctx.PSK (p a)) (ctx.CTStatic (p a)) (ctx.CTEmpty (p a))}
    {pr : ∀ a, F.Carrier (p a).groupParameters × F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (v a).initStaticPriv)
      enc encBits)
    (hsR : ComputableInPolyTime (fun a => F.encScalar (p a).groupParameters (v a).respStaticPriv)
      enc encBits)
    (hpsk : ComputableInPolyTime (fun a => ctx.encPSK (p a) (v a).psk) enc encBits)
    (he1 : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (pr a).1)
      enc encBits)
    (he2 : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters (pr a).2)
      enc encBits) :
    ComputableInPolyTime (fun a => ctx.encInp (p a) (ctx.ikNoEEInputs (p a) (v a) (pr a)))
      enc encBits := by
  have hd := param_desc.comp hp
  have h0 : ComputableInPolyTime (fun a => F.encodeEmbedding (p a).groupParameters 0) enc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hss := ctx.computable_schemeGenSmul hp (computable_familyMulExp hp hsI hsR)
  exact (encProd_mk (ctx.computable_schemeGenSmul hp hsI)
    (encProd_mk (ctx.computable_schemeGenSmul hp hsR)
      (encProd_mk he1 (encProd_mk he2 (encProd_mk h0
        (encProd_mk (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd hsR he1)
          (encProd_mk (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul hd hsI he2)
            (encProd_mk hss hpsk)))))))).of_enc_eq fun _ => rfl

/-- **Uniform strict-PPT certificate for the defensive counterexample attacker `ikNoEEFSAttack`**:
proves the passive Forward-Secrecy attack against `noisePatternIKNoEE` runs in uniform strict-PPT
over `(1^n, d)` and the encoded `NoiseFSView` across the entire `PrimeOrderGroupFamily` `F`. -/
theorem isPPTOn_ikNoEEFSAttack :
    IsPPTOn (encParamInput F _ ctx.encFSView) encBool
      (fun x => (ctx.scheme x.param).ikNoEEFSAttack x.val) := by
  let encIn := encParamInput F _ ctx.encFSView
  have hp : ComputableInPolyTime ParamInput.param encIn (encHandshakeParam F) := paramInput_param
  have hv := (paramInput_val (F := F) (encV := ctx.encFSView)).of_enc_eq
    (g := fun x => encProd (F.encScalar x.param.groupParameters)
      (encProd (F.encScalar x.param.groupParameters) (encProd (ctx.encPSK x.param)
        (encProd (ctx.encTranscript x.param) (encProd (ctx.encD x.param)
          (ctx.encKeyPair x.param)))))
      (x.val.initStaticPriv, x.val.respStaticPriv, x.val.psk, x.val.transcript,
        x.val.handshakeHash, x.val.challengeKeys)) fun _ => rfl
  have htr : ComputableInPolyTime
      (fun x => x.val.transcript.map (ctx.mapMsg x.param)) encIn encTrW :=
    (encProd_fst (encProd_snd (encProd_snd (encProd_snd hv)))).of_enc_eq fun x => by
      simp only [encBits_apply, ctx.encTranscript_eq_mapMsg]
  have hck := encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd hv))))
  have hparse := (computable_parseIKTwoMsgEphem?.comp htr).of_enc_eq
    (encD := encOption (encProd encBits encBits))
    (g := fun x => (parseIKTwoMsgEphem? x.val.transcript).map
      (Prod.map (F.encode x.param.groupParameters) (F.encode x.param.groupParameters))) fun x => by
        simp only [Function.comp_apply, ctx.parseIKTwoMsgEphem?_mapMsg]
  have hisSome : ComputableInPolyTime (fun x => (parseIKTwoMsgEphem? x.val.transcript).isSome)
      encIn encBool := by
    simpa only [Option.isSome_map] using ComputableInPolyTime.optionIsSome hparse
  have h0 : ComputableInPolyTime
      (fun x : ParamInput F _ => F.encodeEmbedding x.param.groupParameters 0) encIn encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (param_desc.comp hp)
  have hpairG := (ComputableInPolyTime.optionGetDWithInput hparse (h0.prod h0)).of_enc_eq
    (encD := encBits) (g := fun x =>
      encGroupPair F x.param ((parseIKTwoMsgEphem? x.val.transcript).getD (0, 0))) fun x => by
        cases parseIKTwoMsgEphem? x.val.transcript <;> rfl
  have hinp := ctx.computable_ikNoEEInputs hp (encProd_fst hv) (encProd_fst (encProd_snd hv))
    (encProd_fst (encProd_snd (encProd_snd hv))) (encProd_fst hpairG) (encProd_snd hpairG)
  have hsym : ComputableInPolyTime (fun x => ctx.mapSym x.param
      ((ctx.scheme x.param).evalPattern noisePatternIKNoEE
        (ctx.ikNoEEInputs x.param x.val ((parseIKTwoMsgEphem? x.val.transcript).getD (0, 0)))).2)
      encIn encSymW :=
    (encProd_snd ((ctx.computable_evalPattern noisePatternIKNoEE).comp (paramInput_mk hp hinp)))
      |>.of_enc_eq fun x => by simp only [encBits_apply, ctx.encSym_eq_mapSym]
  have hbit := (ComputableInPolyTime.ite' hisSome
    (ComputableInPolyTime.decide_eq_of_enc hck (ctx.computable_splitOp hp (ctx.sym_ck hsym)))
    (.const false)).of_enc_eq
    (encD := encBool) (g := fun x => ctx.ikNoEEBit x.param x.val) fun x => by
      cases h : parseIKTwoMsgEphem? x.val.transcript with
      | none => simp [ikNoEEBit, h]
      | some pr =>
        simp only [ikNoEEBit, h, Option.isSome_some, Option.getD_some, ↓reduceIte]
        rfl
  refine hbit.isPPTOn.congr fun x => ?_
  unfold ikNoEEFSAttack ikNoEEBit parseIKTwoMsgEphem? ikNoEEInputs
  rcases x.val.transcript with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩ <;> try rfl
  rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
    (try cases w1) <;> (try cases u1) <;> rfl

end EvaluatorCerts

end NoiseCompilerFamilyCtx

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
