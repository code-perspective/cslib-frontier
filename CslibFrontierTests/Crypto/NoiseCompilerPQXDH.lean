/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Compiler
import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Spec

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

Concrete odd-prime (`G = ZMod 7`) non-vacuity instantiations of the security reductions and
strict-PPT certificates live directly in
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Efficiency` and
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

end CslibFrontierTests.Crypto.NoiseCompilerPQXDH
