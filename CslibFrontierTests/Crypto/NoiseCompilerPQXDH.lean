/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Efficiency
import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Spec
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Parametric Noise Pattern Compiler and Signal PQXDH Kernel-Checked Tests

Kernel-checked (`decide` / `decide +kernel` / `rfl`, zero `native_decide`) test suite covering:

1. **Noise Pattern Compiler (`XX`, `IK`, `NK`, `IKpsk2`)**:
   * Executable `runPattern` initiator/responder agreement across `XX`, `IK`, `NK`, and `IKpsk2`
     on a concrete `ZMod 7` test scheme.
   * Concrete executable parity between `NoiseCompilerScheme.ofNoiseXXScheme` + `runPattern` and
     `NoiseXXScheme.honestExec`.
   * Concrete `NK` initiator-key independence (`peerStatic = none`) and concrete interactive
     `writeMessage`/`readMessage` omitted-`MixHash` transcript-binding separation on `Noise_XX`.
2. **Signal PQXDH (`Spec`)**:
   * Canonical framing lengths (`pqxdhCurve25519Prefix`, `pqxdhDefaultSalt`, `pqxdhDefaultInfo`,
     `pqxdhAD`, 160-byte 3-DH and 192-byte 4-DH `pqxdhKeyMaterial`).
   * Exact 32-byte `HKDF-SHA-256` Signal PQXDH shared-secret test vectors (`pqxdhDeriveSK`) for
     both 3-DH and 4-DH modes verified directly in the Lean kernel (`decide +kernel`), plus
     AD identity separation and 1-bit tamper sensitivity on both classical (`OPK_B`) and
     post-quantum (`SS_PQ`) inputs.

3. **Growing-parameter `schnorrGroups` Noise compiler efficiency & boundary witnesses**:
   * Instantiates `NoiseCompilerFamilyCtx schnorrGroups` (zero `ComputableInPolyTime.of_finite`)
     and certifies uniform `evalPattern`, unary-count `sampleOverrides`, `DDHDistinguisher.IsPPT`
     for `dhAnchorToDDHFamily` (with `schnorrGroups.DDH` scoped strictly to the `Negligible`
     consequence), classical `IsOraclePPTOn` for `dhAnchorToDualPRF` and `pskToDualPRF`, uniform
     `ikNoEEFSAttack`, and concrete `IKpsk2` FS and PSK bounds with explicit
     `δ = 1 / 2 ^ p.secParam` using input-reading PPT adversaries.
   * Negative boundary witnesses: constant-group `¬ schnorrGroups.DDH` refutation via
     `PrimeOrderGroupFixture.not_ddh_const`, and fixed-group `IsPPTOn` brute-force collapse on
     `noisePatternIK`.

Concrete odd-prime (`G = ZMod 7`) non-vacuity instantiations of the PQXDH security reductions and
strict-PPT certificates live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`.
-/

-- This test module exports no public declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NoiseCompilerPQXDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler
open Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme
open Cslib.Crypto.Protocols.Handshake.PQXDH

/-! ### 1. Noise Pattern Compiler: concrete executable transcripts and parity checks -/

private def testNoiseXXScheme :
    NoiseXXScheme (ZMod 7) 7 Bool Bool (ZMod 7 × Bool) Bool where
  g := 1
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck (decide (dh = 1)), ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad n =>
        (pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if n = 1 then 4 else 0), ad)
      decrypt := fun k ct ad n =>
        if ct.2 = ad then
          some (ct.1 - (if k then 1 else 0) - (if ad then 2 else 0) - (if n = 1 then 4 else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  encodeCTStatic c := [⟨c.1.val, lt_trans c.1.val_lt (by decide)⟩, if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private def testNoiseScheme :
    NoiseCompilerScheme (ZMod 7) 7 Bool Bool Bool (ZMod 7 × Bool) Bool :=
  { NoiseCompilerScheme.ofNoiseXXScheme testNoiseXXScheme with
    hkdf3 := fun ck psk => (xor ck psk, psk, ck)
    encodeDigest := fun d => [if d then 1 else 0] }

theorem noise_runPattern_agreement_concrete :
    let keys : HandshakeKeyBundle 7 Bool := ⟨2, 3, 4, 5, true⟩
    let check (p : HandshakePattern) : Bool :=
      let out := testNoiseScheme.runPattern p keys
      match out.initSession, out.respSession with
      | some sI, some sR =>
        decide (sI.transportKeys = sR.transportKeys ∧ sI.handshakeHash = sR.handshakeHash)
      | _, _ => false
    check noisePatternXX = true ∧
    check noisePatternIK = true ∧
    check noisePatternNK = true ∧
    check noisePatternIKpsk2 = true := by
  decide

theorem noise_xx_compiler_parity_concrete :
    let comp := (NoiseCompilerScheme.ofNoiseXXScheme testNoiseXXScheme).runPattern noisePatternXX
      ⟨2, 3, 4, 5, ()⟩
    let orig := testNoiseXXScheme.honestExec 2 3 4 5
    (match comp.initSession, comp.respSession, orig.initSession, orig.respSession with
    | some cI, some cR, some oI, some oR =>
      decide (cI.peerStatic = some oI.peerStatic ∧
        cR.peerStatic = some oR.peerStatic ∧
        cI.handshakeHash = oI.handshakeHash ∧
        cI.transportKeys = oI.transportKeys)
    | _, _, _, _ => false) = true := by
  decide

theorem noise_nk_unauth_concrete :
    let out1 := testNoiseScheme.runPattern noisePatternNK ⟨1, 3, 4, 5, false⟩
    let out2 := testNoiseScheme.runPattern noisePatternNK ⟨6, 3, 4, 5, false⟩
    out1 = out2 ∧ (out1.respSession.map CompiledSession.peerStatic = some none) :=
  ⟨rfl, rfl⟩

theorem noise_omitted_mixHash_interactive_concrete :
    let SNoMix : NoiseCompilerScheme (ZMod 7) 7 Bool Bool Bool (ZMod 7 × Bool) Bool :=
      { testNoiseScheme with mixHashOp := fun h _ => h }
    let f1 : MessagePattern := ⟨.initiator, [.e]⟩
    let f2 : MessagePattern := ⟨.responder, [.e, .ee, .s, .es]⟩
    let f3 : MessagePattern := ⟨.initiator, [.s, .se]⟩
    let ksI₀ : PartyKeyState (ZMod 7) 7 := ⟨3, 1, none, none⟩
    let ksR₀ : PartyKeyState (ZMod 7) 7 := ⟨0, 0, none, none⟩
    let m₁' : CompiledMessage (ZMod 7) (ZMod 7 × Bool) Bool := ⟨[.ephemeral 2], none⟩
    let noMixAccepts : Bool :=
      match SNoMix.writeMessage false false f1 ksI₀ SNoMix.initState,
            SNoMix.readMessage false false f1 ksR₀ SNoMix.initState m₁' with
      | some (m₁, stI₁), some (ksR₁, stR₁) =>
        match SNoMix.writeMessage false false f2 ksR₁ stR₁ with
        | some (m₂, stR₂) =>
          match SNoMix.readMessage false false f2 ksI₀ stI₁ m₂ with
          | some (ksI₂, stI₂) =>
            match SNoMix.writeMessage false false f3 ksI₂ stI₂ with
            | some (m₃, stI₃) =>
              match SNoMix.readMessage false false f3 ksR₁ stR₂ m₃ with
              | some (_, stR₃) =>
                let m1Ne : Bool := match m₁.wireTokens with
                  | [.ephemeral pk] => decide (pk ≠ (2 : ZMod 7))
                  | _ => false
                m1Ne &&
                  decide (stI₃.core.handshakeHash = stR₃.core.handshakeHash ∧
                    SNoMix.split stI₃ = SNoMix.split stR₃)
              | none => false
            | none => false
          | none => false
        | none => false
      | _, _ => false
    let realRejects : Bool :=
      match testNoiseScheme.writeMessage false false f1 ksI₀ testNoiseScheme.initState,
            testNoiseScheme.readMessage false false f1 ksR₀ testNoiseScheme.initState m₁' with
      | some (_, stI₁), some (ksR₁, stR₁) =>
        match testNoiseScheme.writeMessage false false f2 ksR₁ stR₁ with
        | some (m₂, _) => (testNoiseScheme.readMessage false false f2 ksI₀ stI₁ m₂).isNone
        | none => false
      | _, _ => false
    noMixAccepts = true ∧ realRejects = true := by
  decide

/-- Rev 34 §9.2 pre-message `e` PSK witnesses: `XXfallback+psk0` mixes pre-message `e_i` into
`ck` before flight 1, `preE-s` initializes a cipher key so flight-1 `s` emits `.staticCipher`
(while `securityProfile` keeps `respStaticEncrypted = false`), and non-PSK `XXfallback` leaves
`cipherKey = none` and `ck = initChainingKey`. -/
theorem noise_premessage_e_psk_concrete :
    let xxFallbackPsk0 : HandshakePattern :=
      ⟨"XXfallback+psk0", [.e], [],
        [⟨.responder, [.psk, .e, .ee, .s, .es]⟩, ⟨.initiator, [.s, .se]⟩], true⟩
    let preES : HandshakePattern :=
      ⟨"preE-s", [.e], [], [⟨.responder, [.s, .e, .ee, .psk]⟩], true⟩
    let xxFallback : HandshakePattern :=
      ⟨"XXfallback", [.e], [],
        [⟨.responder, [.e, .ee, .s, .es]⟩, ⟨.initiator, [.s, .se]⟩], false⟩
    let keys : HandshakeKeyBundle 7 Bool := ⟨2, 3, 1, 5, true⟩
    let inp := HandshakeDHInputs.ofScalars testNoiseScheme.g keys
    let stPsk0 := testNoiseScheme.initPreMessagesState xxFallbackPsk0 inp
    let stNoPsk := testNoiseScheme.initPreMessagesState xxFallback inp
    let outPsk0 := testNoiseScheme.runPattern xxFallbackPsk0 keys
    let outPreES := testNoiseScheme.runPattern preES keys
    let outNoPsk := testNoiseScheme.runPattern xxFallback keys
    let preESFlight1IsCipher : Bool :=
      match outPreES.transcript with
      | msg1 :: _ =>
        match msg1.wireTokens with
        | .staticCipher _ :: _ => true
        | _ => false
      | [] => false
    let agreed (out : CompiledRunOutcome (ZMod 7) Bool Bool (ZMod 7 × Bool) Bool) : Bool :=
      match out.initSession, out.respSession with
      | some sI, some sR =>
        decide (sI.transportKeys = sR.transportKeys ∧ sI.handshakeHash = sR.handshakeHash)
      | _, _ => false
    xxFallbackPsk0.validHandshake = true ∧
    preES.validHandshake = true ∧
    xxFallback.validHandshake = true ∧
    stPsk0.core.chainingKey = true ∧
    stPsk0.cipherKey = some false ∧
    stNoPsk.core.chainingKey = testNoiseScheme.initChainingKey ∧
    stNoPsk.cipherKey = none ∧
    preESFlight1IsCipher = true ∧
    agreed outPsk0 = true ∧
    agreed outPreES = true ∧
    agreed outNoPsk = true := by
  decide

/-- Security-profile boundary witnesses: `IKpsk2` has `initStaticEncrypted = true`, whereas PSK
patterns `INpsk1` / `INpsk2` (and `preE-s`) keep static encryption `false` because only public
ephemeral keys were mixed via `MixKey(e)`, and invalid `p_bad` returns `none`. -/
theorem noise_securityProfile_boundaries_concrete :
    let inPsk1 : HandshakePattern :=
      ⟨"INpsk1", [], [], [⟨.initiator, [.e, .s, .psk]⟩, ⟨.responder, [.e, .ee, .se]⟩], true⟩
    let inPsk2 : HandshakePattern :=
      ⟨"INpsk2", [], [], [⟨.initiator, [.e, .s]⟩, ⟨.responder, [.e, .ee, .se, .psk]⟩], true⟩
    let preES : HandshakePattern :=
      ⟨"preE-s", [.e], [], [⟨.responder, [.s, .e, .ee, .psk]⟩], true⟩
    let pBad : HandshakePattern :=
      ⟨"bad", [], [], [⟨.initiator, [.ee, .es, .se, .psk]⟩], false⟩
    inPsk1.validHandshake = true ∧
    inPsk2.validHandshake = true ∧
    pBad.validHandshake = false ∧
    (noisePatternIKpsk2.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some true ∧
    (inPsk1.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some false ∧
    (inPsk2.securityProfile.map NoiseSecurityProfile.initStaticEncrypted) = some false ∧
    (preES.securityProfile.map NoiseSecurityProfile.respStaticEncrypted) = some false ∧
    pBad.securityProfile = none := by
  decide

/-! ### 2. Signal PQXDH: framing, RFC 7748 / RFC 5869 HKDF-SHA-256 kernel vectors -/

private def byteRange (start count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i) % 256, Nat.mod_lt _ (by decide)⟩

private def vecDH1 : List Byte :=
  [0x4a, 0x5d, 0x9d, 0x5b, 0xa4, 0xce, 0x2d, 0xe1,
    0x72, 0x8e, 0x3b, 0xf4, 0x80, 0x35, 0x0f, 0x25,
    0xe0, 0x7e, 0x21, 0xc9, 0x47, 0xd1, 0x9e, 0x33,
    0x76, 0xf0, 0x9b, 0x3c, 0x1e, 0x16, 0x17, 0x42]

private def vecDH2 : List Byte :=
  [0xc3, 0xda, 0x55, 0x37, 0x9d, 0xe9, 0xc6, 0x90,
    0x8e, 0x94, 0xea, 0x4d, 0xf2, 0x8d, 0x08, 0x4f,
    0x32, 0xec, 0xcf, 0x03, 0x49, 0x1c, 0x71, 0xf7,
    0x54, 0xb4, 0x07, 0x55, 0x77, 0xa2, 0x85, 0x52]

private def vecDH3 : List Byte :=
  [0x95, 0xcb, 0xde, 0x94, 0x76, 0xe8, 0x90, 0x7d,
    0x7a, 0xad, 0xe4, 0x5c, 0xb4, 0xb8, 0x73, 0xf8,
    0x8b, 0x59, 0x5a, 0x68, 0x79, 0x9f, 0xa1, 0x52,
    0xe6, 0xf8, 0xf7, 0x64, 0x7a, 0xac, 0x79, 0x57]

private def vecDH4 : List Byte := byteRange 0x10 32
private def vecSSPQ : List Byte := byteRange 0x40 32
private def vecSSPQFlipped : List Byte :=
  match vecSSPQ with
  | b :: rest => ⟨(b.val + 1) % 256, Nat.mod_lt _ (by decide)⟩ :: rest
  | [] => []

private def expectedPQXDHSK3DH : List Byte :=
  [0x47, 0xa8, 0xbb, 0x87, 0xf4, 0x32, 0x3a, 0x1a,
    0xca, 0xd8, 0x9c, 0xa7, 0x16, 0xe6, 0xca, 0xc7,
    0x9b, 0x70, 0x7a, 0xf6, 0x3b, 0xaf, 0xed, 0x08,
    0x9d, 0x65, 0x7d, 0x44, 0xd0, 0x69, 0xab, 0x8d]

private def expectedPQXDHSK4DH : List Byte :=
  [0x2e, 0x91, 0x3d, 0x7c, 0x41, 0xf0, 0xe1, 0x94,
    0x1d, 0x89, 0xf0, 0x9d, 0x67, 0xef, 0x85, 0xbb,
    0xbf, 0x0b, 0x51, 0xc1, 0x6b, 0x4a, 0xcc, 0x93,
    0x23, 0x6c, 0x51, 0xa3, 0x86, 0x98, 0xf1, 0x9d]

theorem pqxdh_framing_lengths_kernel :
    pqxdhCurve25519Prefix.length = 32 ∧
    pqxdhDefaultSalt.length = 32 ∧
    pqxdhDefaultInfo.length = 49 ∧
    (pqxdhAD vecDH1 vecDH2).length = 66 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 none vecSSPQ).length = 160 ∧
    (pqxdhKeyMaterial vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ).length = 192 := by
  decide +kernel

theorem pqxdh_ad_separates_identities_kernel :
    pqxdhAD vecDH1 vecDH2 ≠ pqxdhAD vecDH3 vecDH2 := by
  decide

/-- Kernel-checked Signal PQXDH 3-DH (`OPK_B = none`, 160-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_3dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQ pqxdhDefaultInfo = expectedPQXDHSK3DH := by
  decide +kernel

/-- Kernel-checked Signal PQXDH 4-DH (`OPK_B = some`, 192-byte IKM) HKDF-SHA-256 vector. -/
theorem pqxdh_deriveSK_4dh_vector :
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 (some vecDH4) vecSSPQ pqxdhDefaultInfo =
      expectedPQXDHSK4DH := by
  decide +kernel

/-- Kernel-checked domain separation and PQ-input sensitivity: omitting `OPK_B` or flipping one
byte of `SS_PQ` strictly changes the derived 32-byte `SK`. -/
theorem pqxdh_deriveSK_tamper_sensitivity :
    expectedPQXDHSK3DH ≠ expectedPQXDHSK4DH ∧
    pqxdhDeriveSK vecDH1 vecDH2 vecDH3 none vecSSPQFlipped pqxdhDefaultInfo ≠
      expectedPQXDHSK3DH := by
  decide +kernel

/-! ### 3. Growing-parameter `schnorrGroups` Noise compiler witnesses -/

section SchnorrNoiseWitness

open Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (encProd_mk encProd_fst encProd_snd)
open scoped NNReal ENNReal

private abbrev SchnorrParam := HandshakeParam schnorrGroups

private noncomputable def schnorrNoiseScheme (p : SchnorrParam) :
    NoiseCompilerScheme (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool where
  g := schnorrGroups.generator p.groupParameters
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck ((schnorrGroups.encode p.groupParameters dh).headD false), ck)
  hkdf3 ck psk := (xor ck psk, psk, ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad _ =>
        (pt + (if k then schnorrGroups.generator p.groupParameters else 0), ad)
      decrypt := fun k ct ad _ =>
        if ct.2 = ad then
          some (ct.1 - (if k then schnorrGroups.generator p.groupParameters else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [(if (schnorrGroups.encode p.groupParameters x).headD false then 1 else 0)]
  encodeDigest d := [if d then 1 else 0]
  encodeCTStatic c := [if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private theorem schnorrNoise_aeadStatic_correct (p : SchnorrParam) :
    (schnorrNoiseScheme p).aeadStatic.Correct := by
  intro k pt ad n
  simp [schnorrNoiseScheme]

private theorem schnorrNoise_aeadEmpty_correct (p : SchnorrParam) :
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
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      (encProd encBool encBits) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBool_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool) => x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBool :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_paramBoolPair_val :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) => x.val)
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool)
      (encProd encBool encBool) :=
  (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem schnorr_computable_mixHashBool :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1 [if x.val.2 then 1 else 0]))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits := by
  have hval := schnorr_paramBoolPair_val
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encBool (xor x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits).of_enc_eq
    fun x => by
      simp only [schnorrNoiseScheme, List.headD_cons]
      cases x.val.2 <;> rfl

private theorem schnorr_hHkdf2 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encProd encBool encBool ((schnorrNoiseScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters)) encBits := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_decode
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        ((schnorrNoiseScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      (encProd encBool encBool)).of_enc_eq fun _ => rfl

private theorem schnorr_hHkdf3 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        encProd encBool (encProd encBool encBool)
          ((schnorrNoiseScheme x.param).hkdf3 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool) encBits := by
  have hval := schnorr_paramBoolPair_val
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool) =>
        (schnorrNoiseScheme x.param).hkdf3 x.val.1 x.val.2)
      (encParamInput schnorrGroups _ fun _ => encProd encBool encBool)
      (encProd encBool (encProd encBool encBool))).of_enc_eq fun _ => rfl

private theorem schnorr_hSplitOp :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        encProd encBool encBool ((schnorrNoiseScheme x.param).splitOp x.val))
      (encParamInput schnorrGroups _ (fun _ => encBool)) encBits := by
  have hval := schnorr_paramBool_val
  exact (by unfold schnorrNoiseScheme; realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) =>
        (schnorrNoiseScheme x.param).splitOp x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool))
      (encProd encBool encBool)).of_enc_eq fun _ => rfl

private theorem schnorr_hMixHashG :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeGroup x.val.2)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters)) encBits := by
  have h1 := schnorr_paramPairBoolG_val.fst'
  have h2 := schnorr_paramPairBoolG_val.snd'
  have := computable_encBool_head
  have := computable_encBool_decode
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters) =>
        encBool (xor x.val.1 ((schnorrGroups.encode x.param.groupParameters x.val.2).headD false)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (schnorrGroups.encodeEmbedding p.groupParameters))
      encBits).of_enc_eq fun x => by
    simp only [schnorrNoiseScheme, List.headD_cons]
    cases (schnorrGroups.encode x.param.groupParameters x.val.2).headD false <;> rfl

private theorem schnorr_hMixHashS :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
        encBool ((schnorrNoiseScheme x.param).mixHashOp x.val.1
          ((schnorrNoiseScheme x.param).encodeCTStatic x.val.2)))
      (encParamInput schnorrGroups _ fun p =>
        encProd encBool (encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool))
      encBits := by
  let encIn := encParamInput schnorrGroups _ fun p =>
    encProd encBool (encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool)
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2.1, x.val.2.2))
      encIn (encProd encBool (encProd encBits encBool)) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have h1 := hval.fst'
  have h2 := hval.snd'.snd'
  have := computable_encBool_head
  refine (by realize_ppt : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × (schnorrGroups.Carrier p.groupParameters × Bool)) =>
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
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        encProd (schnorrGroups.encodeEmbedding x.param.groupParameters) encBool
          ((schnorrNoiseScheme x.param).aeadStatic.encrypt
            x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2))
      (encParamInput schnorrGroups _ fun p =>
        encAEADNonceIn encBool (schnorrGroups.encodeEmbedding p.groupParameters) encBool)
      encBits := by
  let encIn := encParamInput schnorrGroups _ fun p =>
    encAEADNonceIn encBool (schnorrGroups.encodeEmbedding p.groupParameters) encBool
  have hd := encHandshakeParam_groupParameters_polyTime schnorrGroups
    (encParamInput_param_polyTime schnorrGroups _ _ (ComputableInPolyTime.id' (encIn := encIn)))
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        (x.val.1, schnorrGroups.encode x.param.groupParameters x.val.2.1, x.val.2.2.1, x.val.2.2.2))
      encIn (encProd encBool (encProd encBits (encProd encBool encNat))) :=
    (encParamInput_val_polyTime schnorrGroups _ _ ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun p => Bool × schnorrGroups.Carrier p.groupParameters × Bool × ℕ) =>
        schnorrGroups.encode x.param.groupParameters
          (if x.val.1 then schnorrGroups.generator x.param.groupParameters else 0))
      encIn encBits :=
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
      (encParamInput schnorrGroups _ fun _ => encProd encBool (encProd encBool encNat))
      encBits := by
  have hval : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool × Bool × ℕ) => x.val)
      (encParamInput schnorrGroups _ fun _ => encProd encBool (encProd encBool encNat))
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
  CTStatic p := schnorrGroups.Carrier p.groupParameters × Bool
  CTEmpty _ := Bool
  scheme := schnorrNoiseScheme
  generator_eq _ := rfl
  encK _ := encBool
  encD _ := encBool
  encPSK _ := encBool
  encS p := encProd (schnorrGroups.encodeEmbedding p.groupParameters) encBool
  encE _ := encBool
  hInitCK := ComputableInPolyTime.const (encBool false)
  hInitHash := ComputableInPolyTime.const (encBool false)
  hHashEmptyFlag := ComputableInPolyTime.const true
  hUnifK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
  hUnifD := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
  hUnifPSK := isPPTOn_iff_encoded.mp (isPPTOn_uniform_bool (encHandshakeParam schnorrGroups))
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

private def boolTripleCodec : OracleCodec Unit Bool fun _ => Bool × Bool × Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [eq_comm]
  encodeReply _ := ⟨fun p => [p.1, p.2.1, p.2.2], fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; simpa using h⟩

private def decBoolTripleNC (w : List Bool) : Bool × Bool × Bool :=
  (w.getD 0 false, w.getD 1 false, w.getD 2 false)

private def schnorrD23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

private noncomputable def schnorrFSAdv (p : SchnorrParam) :
    NoiseFSAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool :=
  fun v => pure (decide (v.challengeKeys.2 = !v.challengeKeys.1))

private noncomputable def schnorrPSKAdv (p : SchnorrParam) :
    NoisePSKAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool :=
  fun v => pure (decide (v.challengeKeys.2 = !v.challengeKeys.1))

private theorem isPPTOn_schnorrFSAdv :
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun x => schnorrFSAdv x.param x.val) := by
  have hv := (encParamInput_val_polyTime schnorrGroups _ schnorrNoiseCtx.encFSView .id').of_enc_eq
    (g := fun x => encProd (schnorrGroups.encScalar x.param.groupParameters)
      (encProd (schnorrGroups.encScalar x.param.groupParameters) (encProd encBool
        (encProd (schnorrNoiseCtx.encTranscript x.param) (encProd encBool
          (encProd encBool encBool)))))
      (x.val.initStaticPriv, x.val.respStaticPriv, x.val.psk, x.val.transcript,
        x.val.handshakeHash, x.val.challengeKeys)) fun _ => rfl
  have hk : ComputableInPolyTime (fun x => x.val.challengeKeys)
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) (encProd encBool encBool) :=
    (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd hv))))).of_enc_eq fun _ => rfl
  have hnot := (ComputableInPolyTime.ite' hk.fst'
      (ComputableInPolyTime.const (encOut := encBool) false)
      (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq
    (encD := encBool) (g := fun x => !x.val.challengeKeys.1) fun x => by
      cases x.val.challengeKeys.1 <;> rfl
  exact (ComputableInPolyTime.decide_eq' hk.snd' hnot).isPPTOn

private theorem isPPTOn_schnorrPSKAdv :
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encPSKView) encBool
      (fun x => schnorrPSKAdv x.param x.val) := by
  have hv := (encParamInput_val_polyTime schnorrGroups _ schnorrNoiseCtx.encPSKView .id').of_enc_eq
    (g := fun x => encProd (schnorrGroups.encScalar x.param.groupParameters)
      (encProd (schnorrGroups.encScalar x.param.groupParameters)
        (encProd (schnorrGroups.encScalar x.param.groupParameters)
          (encProd (schnorrGroups.encScalar x.param.groupParameters)
            (encProd (schnorrNoiseCtx.encTranscript x.param) (encProd encBool
              (encProd encBool encBool))))))
      (x.val.initStaticPriv, x.val.respStaticPriv, x.val.initEphemPriv, x.val.respEphemPriv,
        x.val.transcript, x.val.handshakeHash, x.val.challengeKeys)) fun _ => rfl
  have hk : ComputableInPolyTime (fun x => x.val.challengeKeys)
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encPSKView) (encProd encBool encBool) :=
    (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd (encProd_snd hv))))))
      |>.of_enc_eq fun _ => rfl
  have hnot := (ComputableInPolyTime.ite' hk.fst'
      (ComputableInPolyTime.const (encOut := encBool) false)
      (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq
    (encD := encBool) (g := fun x => !x.val.challengeKeys.1) fun x => by
      cases x.val.challengeKeys.1 <;> rfl
  exact (ComputableInPolyTime.decide_eq' hk.snd' hnot).isPPTOn

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
unconditionally certifies uniform `evalPattern`, unary-count `sampleOverrides`,
`DDHDistinguisher.IsPPT` for `dhAnchorToDDHFamily`, classical `IsOraclePPTOn` for
`dhAnchorToDualPRF` and `pskToDualPRF` with unary-polynomial reply caps, uniform `ikNoEEFSAttack`,
and concrete `IKpsk2` FS and PSK bounds with explicit `δ = 1 / 2 ^ p.secParam` using input-reading
PPT adversaries (`schnorrFSAdv` and `schnorrPSKAdv`), scoping `schnorrGroups.DDH` strictly to the
asymptotic `Negligible` consequence. -/
theorem schnorrGroups_noiseCompiler_nonvacuity :
    (∀ p : SchnorrParam,
      let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
        Fintype.ofEquiv _
          (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (schnorrFSAdv p) false)
        ((schnorrNoiseScheme p).noiseFSInteractiveExperiment noisePatternIKpsk2
          (schnorrFSAdv p) true) ≤
        (schnorrNoiseScheme p).noiseFSBound
          (schnorrGroups.familySampleExp p.secParam p.groupParameters)
          (1 / 2 ^ p.secParam : ℝ≥0) noisePatternIKpsk2 4 (schnorrFSAdv p)) ∧
    (∀ p : SchnorrParam,
      let samp := schnorrGroups.familySampleExp p.secParam p.groupParameters
      Experiment.advantage
        ((schnorrNoiseScheme p).noisePSKInteractiveExperiment noisePatternIKpsk2
          (schnorrPSKAdv p) false)
        ((schnorrNoiseScheme p).noisePSKInteractiveExperiment noisePatternIKpsk2
          (schnorrPSKAdv p) true) ≤
        PRF.advantage (fun psk ck => (schnorrNoiseScheme p).hkdf3 ck psk)
          ((schnorrNoiseScheme p).pskToDualPRF samp false noisePatternIKpsk2 6
            (schnorrPSKAdv p) false) +
        KeyDerivation.advantage (PMF.uniformOfFintype Bool) (fun _ => ())
          (schnorrNoiseScheme p).splitOp (PMF.uniformOfFintype (Bool × Bool))
          (fun _ keys => ProbComp.eval
            ((schnorrNoiseScheme p).suffixSplitKDF noisePatternIKpsk2 6
              ((schnorrNoiseScheme p).pskBase samp false)
              (pskViewAdapter (schnorrPSKAdv p)) keys)) +
        PRF.advantage (fun psk ck => (schnorrNoiseScheme p).hkdf3 ck psk)
          ((schnorrNoiseScheme p).pskToDualPRF samp false noisePatternIKpsk2 6
            (schnorrPSKAdv p) true) +
        8 * (1 / 2 ^ p.secParam : ℝ≥0)) ∧
    (∀ p : SchnorrParam,
      Experiment.advantage
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack false)
        ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIKNoEE
          (schnorrNoiseScheme p).ikNoEEFSAttack true) =
        1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹) ∧
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups
          (fun param => HandshakeDHInputs (schnorrGroups.Carrier param.groupParameters) Bool) =>
        schnorrNoiseCtx.encEvalOut x.param
          ((schnorrNoiseScheme x.param).evalPattern noisePatternIKpsk2 x.val))
      (encParamInput schnorrGroups _ schnorrNoiseCtx.encInp) encBits ∧
    IsPPTOn (encProd (encHandshakeParam schnorrGroups) encUnary) encBits
      (fun x : SchnorrParam × ℕ =>
        encList (schnorrNoiseCtx.encOverride x.1) <$>
          sampleOverrides (K := Bool) (D := Bool) x.2) ∧
    (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
      (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
      (fun p => (schnorrNoiseScheme p).fsMkInputs)
      (fun p => fsViewAdapter (schnorrFSAdv p)) false).IsPPT ∧
    (∀ (setup : ℕ → PMF schnorrGroups.Desc), schnorrGroups.DDH setup →
      Negligible (fun n => Game.advantage
        (schnorrGroups.ddhRealGame setup
          (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
            (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
            (fun p => (schnorrNoiseScheme p).fsMkInputs)
            (fun p => fsViewAdapter (schnorrFSAdv p)) false) n)
        (schnorrGroups.ddhRandomGame setup
          (schnorrNoiseCtx.dhAnchorToDDHFamily noisePatternIKpsk2
            (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
            (fun p => (schnorrNoiseScheme p).fsMkInputs)
            (fun p => fsViewAdapter (schnorrFSAdv p)) false) n))) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun p =>
      boolPairCodec.toWord (fun _ => p.secParam + 2) (fun _ => decBoolPairNC)
        ((schnorrNoiseScheme p).dhAnchorToDualPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters)
          noisePatternIKpsk2 4
          (fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
          (schnorrNoiseScheme p).fsMkInputs (fsViewAdapter (schnorrFSAdv p)) false)) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun p =>
      boolTripleCodec.toWord (fun _ => p.secParam + 3) (fun _ => decBoolTripleNC)
        ((schnorrNoiseScheme p).pskToDualPRF
          (schnorrGroups.familySampleExp p.secParam p.groupParameters) false
          noisePatternIKpsk2 6 (schnorrPSKAdv p) false)) ∧
    IsPPTOn (encParamInput schnorrGroups _ schnorrNoiseCtx.encFSView) encBool
      (fun x => (schnorrNoiseScheme x.param).ikNoEEFSAttack x.val) := by
  have hEncQPair : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => boolPairCodec.encodeQuery x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) (encProd encUnit encBits) := by
    have hval := schnorr_paramBool_val
    unfold boolPairCodec; realize_ppt
  have hEncQTriple : ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Bool) => boolTripleCodec.encodeQuery x.val)
      (encParamInput schnorrGroups _ (fun _ => encBool)) (encProd encUnit encBits) := by
    have hval := schnorr_paramBool_val
    unfold boolTripleCodec; realize_ppt
  have hDecPair : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => schnorrNoiseCtx.encKeyPair x.1 (decBoolPairNC x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    (by unfold decBoolPairNC; realize_ppt :
      ComputableInPolyTime (fun x : SchnorrParam × List Bool => decBoolPairNC x.2)
        (encProd (encHandshakeParam schnorrGroups) encBits) (encProd encBool encBool)).of_enc_eq
      fun _ => rfl
  have hDecTriple : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool => schnorrNoiseCtx.encOverride x.1 (decBoolTripleNC x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits :=
    (by unfold decBoolTripleNC; realize_ppt :
      ComputableInPolyTime (fun x : SchnorrParam × List Bool => decBoolTripleNC x.2)
        (encProd (encHandshakeParam schnorrGroups) encBits)
        (encProd encBool (encProd encBool encBool))).of_enc_eq fun _ => rfl
  have hCap2 : ComputableInPolyTime (fun p : SchnorrParam => p.secParam + 2)
      (encHandshakeParam schnorrGroups) encUnary :=
    (encHandshakeParam_secParam_polyTime schnorrGroups .id').unary_add' (.const 2)
  have hCap3 : ComputableInPolyTime (fun p : SchnorrParam => p.secParam + 3)
      (encHandshakeParam schnorrGroups) encUnary :=
    (encHandshakeParam_secParam_polyTime schnorrGroups .id').unary_add' (.const 3)
  have hAdapt := schnorrNoiseCtx.isPPTOn_fsViewAdapter schnorrFSAdv isPPTOn_schnorrFSAdv
  have hDDHPPT := schnorrNoiseCtx.isPPT_dhAnchorToDDH schnorrNoiseCtx.encFSCtx noisePatternIKpsk2
    (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
    schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
    schnorrNoiseCtx.computable_fsMkInputs (fun p => fsViewAdapter (schnorrFSAdv p)) hAdapt false
  refine ⟨fun p => ?_, fun p => ?_,
    fun p => (schnorrNoiseScheme p).noiseIKNoEE_breaks_forwardSecrecy_counterexample,
    schnorrNoiseCtx.computable_evalPattern noisePatternIKpsk2,
    schnorrNoiseCtx.isPPTOn_sampleOverrides, hDDHPPT, fun _ hDDH => hDDH _ hDDHPPT,
    schnorrNoiseCtx.isOraclePPTOn_dhAnchorToDualPRF schnorrNoiseCtx.encFSCtx noisePatternIKpsk2 4
      (fun p => fsCtxSampler (schnorrGroups.familySampleExp p.secParam p.groupParameters))
      schnorrNoiseCtx.isPPTOn_fsCtxSampler (fun p => (schnorrNoiseScheme p).fsMkInputs)
      schnorrNoiseCtx.computable_fsMkInputs (fun p => fsViewAdapter (schnorrFSAdv p)) hAdapt false
      encUnit (fun _ => boolPairCodec) hEncQPair (fun _ => decBoolPairNC) hDecPair
      (fun p => p.secParam + 2) hCap2,
    schnorrNoiseCtx.isOraclePPTOn_pskToDualPRF (fun _ => false) (.const (encBool false))
      noisePatternIKpsk2 6 schnorrPSKAdv isPPTOn_schnorrPSKAdv false
      encUnit (fun _ => boolTripleCodec) hEncQTriple (fun _ => decBoolTripleNC) hDecTriple
      (fun p => p.secParam + 3) hCap3,
    schnorrNoiseCtx.isPPTOn_ikNoEEFSAttack⟩
  · let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofEquiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    exact (schnorrNoiseScheme p).noiseIKpsk2_compiler_forwardSecrecy_adv_le
      (schnorrNoise_aeadStatic_correct p) (schnorrNoise_aeadEmpty_correct p)
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters) (schnorrFSAdv p)
  · have : Finite (schnorrGroups.Carrier p.groupParameters) :=
      Finite.of_equiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    exact (schnorrNoiseScheme p).noiseIKpsk2_psk_confidentiality_adv_le
      (schnorrNoise_aeadStatic_correct p) (schnorrNoise_aeadEmpty_correct p)
      (schnorrGroups.familySampleExp p.secParam p.groupParameters)
      (schnorrGroups.closeTo_uniform_familySampleExp p.secParam p.groupParameters)
      false (schnorrPSKAdv p)

/-- Negative witness 1: any constant finite Schnorr group setup (`schnorrD23`, order `11` mod `23`)
fails `PrimeOrderGroupFamily.DDH`, confirming that `DDH` genuinely requires growing group orders. -/
theorem not_schnorrGroups_ddh_const_d23 :
    ¬ schnorrGroups.DDH (fun _ => PMF.pure (schnorrD23 : schnorrGroups.Desc)) :=
  PrimeOrderGroupFixture.not_ddh_const schnorrGroups schnorrD23

private def extractEphem? {G CTStatic : Type} (wt : WireToken G CTStatic) : Option G :=
  match wireTokenToSum wt with
  | Sum.inl pk => some pk
  | Sum.inr _ => none

private def parseIKEphem? {G CTStatic CTEmpty : Type}
    (tr : List (CompiledMessage G CTStatic CTEmpty)) : Option (G × G) :=
  match tr with
  | [m1, m2] =>
    match m1.wireTokens, m2.wireTokens with
    | [.ephemeral eIPub, _], [.ephemeral eRPub] => some (eIPub, eRPub)
    | _, _ => none
  | _ => none

private theorem computable_parseIKEphem? (p : SchnorrParam) :
    let encG := schnorrGroups.encodeEmbedding p.groupParameters
    ComputableInPolyTime
      (parseIKEphem? (G := schnorrGroups.Carrier p.groupParameters)
        (CTStatic := schnorrGroups.Carrier p.groupParameters × Bool) (CTEmpty := Bool))
      (schnorrNoiseCtx.encTranscript p) (encOption (encProd encG encG)) := by
  let encG := schnorrGroups.encodeEmbedding p.groupParameters
  let encS := schnorrNoiseCtx.encS p
  let encWT := encWireToken encG encS
  let encMsg := encCompiledMessage encG encS encBool
  let encTr := schnorrNoiseCtx.encTranscript p
  have hExt : ComputableInPolyTime
      (extractEphem? (G := schnorrGroups.Carrier p.groupParameters)
        (CTStatic := schnorrGroups.Carrier p.groupParameters × Bool))
      encWT (encOption encG) := by
    have := computable_wireTokenToSum encG encS
    unfold extractEphem?; realize_ppt
  have hm1 := ComputableInPolyTime.listHeadDWithInput (encIn := encTr) (encA := encMsg)
    ComputableInPolyTime.id' (ComputableInPolyTime.const ⟨[], none⟩)
  have hm2 := ComputableInPolyTime.listHeadDWithInput (encIn := encTr) (encA := encMsg)
    (ComputableInPolyTime.listTail encMsg) (ComputableInPolyTime.const ⟨[], none⟩)
  have hwt1 := encCompiledMessage_wireTokens_polyTime encG encS encBool hm1
  have hwt2 := encCompiledMessage_wireTokens_polyTime encG encS encBool hm2
  have he1 := hExt.comp (ComputableInPolyTime.listHeadDWithInput hwt1
    (ComputableInPolyTime.const (.ephemeral 0)))
  have he2 := hExt.comp (ComputableInPolyTime.listHeadDWithInput hwt2
    (ComputableInPolyTime.const (.ephemeral 0)))
  have hlen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_list encMsg) (ComputableInPolyTime.const 2)
  have hl1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length_list encWT).comp hwt1) (ComputableInPolyTime.const 2)
  have hl2 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length_list encWT).comp hwt2) (ComputableInPolyTime.const 1)
  have hcond := ComputableInPolyTime.bool_and' hlen
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hl1 hl2)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome he1)
        (ComputableInPolyTime.optionIsSome he2)))
  have hval := (ComputableInPolyTime.optionSome (encProd encG encG)).comp
    ((ComputableInPolyTime.optionGetDWithInput he1 (ComputableInPolyTime.const 0)).prod
      (ComputableInPolyTime.optionGetDWithInput he2 (ComputableInPolyTime.const 0)))
  refine (ComputableInPolyTime.ite' hcond hval (ComputableInPolyTime.const none)).of_enc_eq
    fun tr => ?_
  rcases tr with _ | ⟨⟨wt1, _⟩, _ | ⟨⟨wt2, _⟩, _ | _⟩⟩
  · rfl
  · rfl
  · rcases wt1 with _ | ⟨w1, _ | ⟨_, _ | _⟩⟩ <;> rcases wt2 with _ | ⟨u1, _ | _⟩ <;>
      (try cases w1) <;> (try cases u1) <;> rfl
  · rfl

private noncomputable def fixedGroupIKBruteForceCore (p : SchnorrParam)
    (x : ZMod (schnorrGroups.order p.groupParameters) ×
      ZMod (schnorrGroups.order p.groupParameters) ×
      Option (schnorrGroups.Carrier p.groupParameters × schnorrGroups.Carrier p.groupParameters) ×
      Bool × (Bool × Bool)) : Bool :=
  match x.2.2.1 with
  | none => false
  | some (e1, e2) =>
    let eI := ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective e1).choose
    let S := schnorrNoiseScheme p
    let inp : HandshakeDHInputs (schnorrGroups.Carrier p.groupParameters) Bool :=
      ⟨x.1 • S.g, x.2.1 • S.g, e1, e2, eI • e2, x.2.1 • e1, x.1 • e2,
       (x.1 * x.2.1) • S.g, x.2.2.2.1⟩
    decide (x.2.2.2.2 = S.split (S.evalPattern noisePatternIK inp).2)

private noncomputable def fixedGroupIKBruteForceBit (p : SchnorrParam)
    (v : NoiseFSView (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) Bool Bool Bool
      (schnorrGroups.Carrier p.groupParameters × Bool) Bool) : Bool :=
  fixedGroupIKBruteForceCore p
    (v.initStaticPriv, v.respStaticPriv, parseIKEphem? v.transcript, v.psk, v.challengeKeys)

/-- Negative witness 2 (fixed-group `IsPPTOn` collapse): at any fixed `p : SchnorrParam`, a
brute-force discrete-log attacker against the forward-secret `noisePatternIK` (which includes `ee`)
still satisfies fixed-group `IsPPTOn (schnorrNoiseCtx.encFSView p) encBool` via
`ComputableInPolyTime.of_finite` and achieves exact distinguishing advantage
`1 - |Bool × Bool|⁻¹`, demonstrating why fixed-group `IsPPTOn` does not separate
`noisePatternIKNoEE` from `noisePatternIK`. -/
theorem fixedGroup_ik_bruteForce_collapse (p : SchnorrParam) :
    let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofEquiv _
        (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
    IsPPTOn (schnorrNoiseCtx.encFSView p) encBool (fun v => pure (fixedGroupIKBruteForceBit p v)) ∧
    Experiment.advantage
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) false)
      ((schnorrNoiseScheme p).noiseFSExperiment noisePatternIK
        (fun v => pure (fixedGroupIKBruteForceBit p v)) true) =
      1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ := by
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofEquiv _
      (Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters))
  have hparse := (computable_parseIKEphem? p).comp
    (encNoiseFSView_transcript_polyTime _ _ _ _ _ _ _
      (ComputableInPolyTime.id' (encIn := schnorrNoiseCtx.encFSView p)))
  have hbit : IsPPTOn (schnorrNoiseCtx.encFSView p) encBool
      (fun v => pure (fixedGroupIKBruteForceBit p v)) :=
    ((ComputableInPolyTime.of_finite (fixedGroupIKBruteForceCore p)).comp
      ((encNoiseFSView_initStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
      ((encNoiseFSView_respStaticPriv_polyTime _ _ _ _ _ _ _ .id').prod
        (hparse.prod ((encNoiseFSView_psk_polyTime _ _ _ _ _ _ _ .id').prod
          (encNoiseFSView_challengeKeys_polyTime _ _ _ _ _ _ _ .id')))))).isPPTOn
  refine ⟨hbit, ?_⟩
  have hRecomp : ∀ (sI sR eI eR : ZMod (schnorrGroups.order p.groupParameters)) (psk : Bool)
      (keys : Bool × Bool),
      let (tr, stF) := (schnorrNoiseScheme p).evalPattern noisePatternIK
        (HandshakeDHInputs.ofScalars (schnorrNoiseScheme p).g ⟨sI, sR, eI, eR, psk⟩)
      fixedGroupIKBruteForceBit p ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩ =
        decide (keys = (schnorrNoiseScheme p).split stF) := by
    intro sI sR eI eR psk keys
    have heI : ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective
        (eI • (schnorrNoiseScheme p).g)).choose = eI :=
      (schnorrGroups.smul_generator_bijective p.groupParameters).injective
        ((schnorrGroups.smul_generator_bijective p.groupParameters).surjective _).choose_spec
    have hTr : parseIKEphem?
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

end SchnorrNoiseWitness

end CslibFrontierTests.Crypto.NoiseCompilerPQXDH
