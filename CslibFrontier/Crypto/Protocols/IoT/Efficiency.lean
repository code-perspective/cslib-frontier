/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.ROBitString
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime
public import CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCEfficiency
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for `AuthKEM-EDHOC` and Group OSCORE Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord` and `Cslib.Probability.PolyCodec`) efficiency
certificates for every explicit security reduction defined across:

* `CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity` (15 `AuthKEM-EDHOC` reductions and view
  samplers), and
* `CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity` (cross-mode PRF, Group Mode insider
  countersignature forger, 6 Pairwise Mode insider reductions, and 6 stateful EDHOC /
  `AuthKEM-EDHOC` → Group OSCORE exporter-composition reductions).

Shared exporter-tail and RFC 9528 EDHOC SIGMA-I certificates are publicly re-exported from
`CslibFrontier.Crypto.Protocols.IoT.EDHOCEfficiency`. The multi-sender Group OSCORE AEAD reductions
(`kdfCPAReduction`, `hybridCPAReduction`, `kdfIntCtxtReduction`, `slotIntCtxtReduction`) already
carry direct `IsOraclePPTOn` certificates in
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.AuthKEMEncCtx`: fixed-parameter encoding and primitive-PPT context
  for `AuthKEM-EDHOC` reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive-PPT context for RFC 10021 Group OSCORE reductions and EDHOC exporter compositions.

## Main results

* `AuthKEM-EDHOC` certificates: `isPPTOn_authKEMRunFromPRK3e2m`,
  `isOraclePPTOn_authKEMPRK3e2mToPRF`, `isPPTOn_authKEMPRK4e3mToKDF`,
  `isOraclePPTOn_authKEMPRK4e3mToPRF`, `isPPTOn_authKEMExporterToKeyInd`,
  `isPPTOn_authKEMFSToKemE`, `isPPTOn_authKEMFSToPRK2eKDF`, `isOraclePPTOn_authKEMFSToPRK2ePRF`,
  `isPPTOn_authKEMFSViewSample`, `isPPTOn_authKEMRespAuthToKemR`,
  `isPPTOn_authKEMRespAuthViewSample`, `isPPTOn_authKEMInitAuthToKemI`,
  `isPPTOn_authKEMInitAuthExtract`, `isPPTOn_authKEMInitAuthToPRK4e3mKDF`,
  `isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF`.
* RFC 10021 Group OSCORE & exporter-composition certificates:
  `isOraclePPTOn_groupOSCORECrossModeToPRF`, `isOraclePPTOn_groupOSCOREToCounterSigForger`,
  `isPPTOn_groupOSCOREPairwiseCPAToDDH`, `isPPTOn_groupOSCOREPairwiseCPAToKDF`,
  `isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD`, `isPPTOn_groupOSCOREPairwiseIntCtxtToDDH`,
  `isPPTOn_groupOSCOREPairwiseIntCtxtToKDF`, `isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD`,
  `isPPTOn_edhocSigmaOSCOREToFSCPA`, `isOraclePPTOn_edhocSigmaOSCOREToMultiSenderCPA`,
  `isPPTOn_edhocSigmaOSCOREToFSIntCtxt`, `isOraclePPTOn_edhocSigmaOSCOREToMultiSenderIntCtxt`,
  `isPPTOn_authKEMOSCOREToFSCPA`, `isOraclePPTOn_authKEMOSCOREToMultiSenderCPA`.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability Turing.MultiTapeTM
open scoped NonceCipher Cslib.Crypto.ROBitString

/-! ### 1. `AuthKEM-EDHOC` and Group OSCORE Encodings and Word-Oracle Helpers -/

section Encodings

variable {G MK K D CID Cred EAD PK Sig CT3 PKE SKE CTE PKR SKR CTR PKI SKI CTI SS
  M C N SID GID PT2 : Type}

/-- Polynomial-time encoding of `GroupOSCOREMode`. -/
abbrev encGroupOSCOREMode : GroupOSCOREMode ↪ List Bool :=
  encFinEnum GroupOSCOREMode

/-- Polynomial-time encoding of `AuthKEMMsg1`. -/
enc_structure encAuthKEMMsg1 (encPKE : PKE ↪ List Bool) (encCID : CID ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : AuthKEMMsg1 PKE CID EAD where
  method : encNat, suite : encNat, pkE : encPKE, cI : encCID, ead1 : encEAD

/-- Polynomial-time encoding of `AuthKEMPlaintext2`. -/
enc_structure encAuthKEMPlaintext2 (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encCTI : CTI ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    AuthKEMPlaintext2 CID Cred CTI EAD where
  cR : encCID, idCredR : encCred, ctI : encCTI, ead2 : encEAD

/-- Polynomial-time encoding of `AuthKEMMsg2`. -/
enc_structure encAuthKEMMsg2 (encCTE : CTE ↪ List Bool) (encPT2 : PT2 ↪ List Bool) :
    AuthKEMMsg2 CTE PT2 where
  ctE : encCTE, ciphertext2 : encPT2

/-- Polynomial-time encoding of `AuthKEMPlaintext3`. -/
enc_structure encAuthKEMPlaintext3 (encCred : Cred ↪ List Bool) (encK : K ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : AuthKEMPlaintext3 Cred K EAD where
  idCredI : encCred, mac3 : encK, ead3 : encEAD

/-- Polynomial-time encoding of `AuthKEMMsg3`. -/
enc_structure encAuthKEMMsg3 (encCTR : CTR ↪ List Bool) (encCT3 : CT3 ↪ List Bool) :
    AuthKEMMsg3 CTR CT3 where
  ctR : encCTR, ciphertext3 : encCT3

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.AuthKEMFSView`. -/
enc_structure encAuthKEMFSView (encPKE : PKE ↪ List Bool) (encCTE : CTE ↪ List Bool)
    (encCTR : CTR ↪ List Bool) (encCTI : CTI ↪ List Bool) (encPKR : PKR ↪ List Bool)
    (encSKR : SKR ↪ List Bool) (encPKI : PKI ↪ List Bool) (encSKI : SKI ↪ List Bool)
    (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encCT3 : CT3 ↪ List Bool) :
    AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 where
  pkI : encPKI, skI : encSKI, pkR : encPKR, skR : encSKR,
  msg1 : (encAuthKEMMsg1 encPKE encCID encEAD),
  msg2 : (encAuthKEMMsg2 encCTE (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)),
  msg3 : (encAuthKEMMsg3 encCTR encCT3)

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.AuthKEMRespAuthView`. -/
enc_structure encAuthKEMRespAuthView (encPKE : PKE ↪ List Bool) (encSKE : SKE ↪ List Bool)
    (encCTE : CTE ↪ List Bool) (encCTR : CTR ↪ List Bool) (encCTI : CTI ↪ List Bool)
    (encPKR : PKR ↪ List Bool) (encPKI : PKI ↪ List Bool) (encSKI : SKI ↪ List Bool)
    (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encCT3 : CT3 ↪ List Bool) :
    AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 where
  pkE : encPKE, skE : encSKE, pkI : encPKI, skI : encSKI, pkR : encPKR,
  msg1 : (encAuthKEMMsg1 encPKE encCID encEAD),
  msg2 : (encAuthKEMMsg2 encCTE (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)),
  msg3 : (encAuthKEMMsg3 encCTR encCT3)

/-- Polynomial-time encoding of `GroupOSCOREGroupPacket`. -/
enc_structure encGroupOSCOREGroupPacket (encC : C ↪ List Bool) (encSig : Sig ↪ List Bool) :
    GroupOSCOREGroupPacket C Sig where
  ciphertext : encC, counterSig : encSig

/-- Framed encoding of an optional multi-sender Group OSCORE forgery over `SID × N`. -/
abbrev encOptMultiForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encSID : SID ↪ List Bool) (encN : N ↪ List Bool) :
    Option (NonceCipher.Forgery C D (SID × N)) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery encC encD (encProd encSID encN))

/-- Framed encoding of a Group Mode protection query `(msg, ad, piv)`. -/
abbrev encGroupProtectQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) :
    (M × D × ℕ) ↪ List Bool :=
  encProd encM (encProd encD encNat)

/-- Framed encoding of a Group Mode countersignature payload `(ct, ad, nonce)`. -/
abbrev encCounterSigPayload (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : (C × D × N) ↪ List Bool :=
  encProd encC (encProd encD encN)

/-- Framed encoding of a Group Mode insider-authentication adversary output `(piv, ad, pkt)`. -/
abbrev encGroupAuthOutput (encD : D ↪ List Bool) (encC : C ↪ List Bool)
    (encSig : Sig ↪ List Bool) : (ℕ × D × GroupOSCOREGroupPacket C Sig) ↪ List Bool :=
  encProd encNat (encProd encD (encGroupOSCOREGroupPacket encC encSig))

/-- Framed encoding of an AuthKEM post-`PRK_3e2m` prefix `(view, th3, ssI, idCredI, ead3)`. -/
abbrev encAuthKEMTailPref {V : Type} (encV : V ↪ List Bool) (encD : D ↪ List Bool)
    (encSS : SS ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    (V × D × SS × Cred × EAD) ↪ List Bool :=
  encProd encV (encProd encD (encProd encSS (encProd encCred encEAD)))

/-- Framed encoding of `deriveSenderKey` input `(mk, gid, sid)`. -/
abbrev encSenderKeyIn (encMK : MK ↪ List Bool) (encGID : GID ↪ List Bool)
    (encSID : SID ↪ List Bool) : (MK × GID × SID) ↪ List Bool :=
  encProd encMK (encProd encGID encSID)

/-- Framed encoding of `derivePairwiseKey` input
`(baseKey, credS, credR, dhShared, gid, sid)`. -/
abbrev encPairwiseKeyIn (encK : K ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encG : G ↪ List Bool) (encGID : GID ↪ List Bool) (encSID : SID ↪ List Bool) :
    (K × Cred × Cred × G × GID × SID) ↪ List Bool :=
  encProd encK (encProd encCred (encProd encCred (encProd encG (encProd encGID encSID))))

/-- Framed encoding of an AuthKEM post-`PRK_3e2m` continuation input `(view, ct3, prkOut)`. -/
abbrev encAuthKEMTailContIn {V : Type} (encV : V ↪ List Bool) (encCT3 : CT3 ↪ List Bool)
    (encK : K ↪ List Bool) : (V × CT3 × K) ↪ List Bool :=
  encProd encV (encProd encCT3 encK)

end Encodings

private theorem isOraclePPTOn_toWord_adapt {Q R α Out : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encSrc : α ↪ List Bool} {encOut : Out ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) (AWord : α → FunctionOracleComp Unit Out)
    (hA : IsOraclePPTOn encSrc encOut AWord) :
    IsOraclePPTOn encSrc encOut fun a =>
      pc.codec.toWord pc.replyCap pc.decodeReply (pc.codec.adapt (AWord a)) := by
  have hQuery := IsOraclePPTOn.queryWord pc.codec pc.hEncodeQuery pc.hReplyCap pc.hDecodeReply
  have hSim := isOraclePPTOn_toWord_simulate_adapt pc pc hA (.id' (encIn := encSrc))
    (typed := fun (_ : α) q => ProbOracleComp.query q) (by
      have heq : (fun p : α × Q =>
          pc.codec.toWord pc.replyCap pc.decodeReply
            (ProbOracleComp.query (spec := fun _ => R) p.2)) =
          fun p => pc.codec.queryWord pc.replyCap pc.decodeReply p.2 := rfl
      rw [heq]
      realize_ppt)
  exact hSim.of_eq fun a => by simp only [ProbOracleComp.simulate_query_self]

/-! ### 2. Fixed-Parameter `AuthKEM-EDHOC` PPT Certificates -/

/-- Fixed-parameter encoding and primitive-PPT context for an `AuthKEMEDHOCScheme`. -/
structure AuthKEMEncCtx
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 : Type}
    [Fintype K] [Nonempty K]
    (S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3) where
  /-- Encoding of ephemeral KEM public keys. -/
  encPKE : PKE ↪ List Bool
  /-- Encoding of ephemeral KEM secret keys. -/
  encSKE : SKE ↪ List Bool
  /-- Encoding of ephemeral KEM ciphertexts. -/
  encCTE : CTE ↪ List Bool
  /-- Encoding of responder static KEM public keys. -/
  encPKR : PKR ↪ List Bool
  /-- Encoding of responder static KEM secret keys. -/
  encSKR : SKR ↪ List Bool
  /-- Encoding of responder static KEM ciphertexts. -/
  encCTR : CTR ↪ List Bool
  /-- Encoding of initiator static KEM public keys. -/
  encPKI : PKI ↪ List Bool
  /-- Encoding of initiator static KEM secret keys. -/
  encSKI : SKI ↪ List Bool
  /-- Encoding of initiator static KEM ciphertexts. -/
  encCTI : CTI ↪ List Bool
  /-- Encoding of KEM shared secrets. -/
  encSS : SS ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of connection identifiers. -/
  encCID : CID ↪ List Bool
  /-- Encoding of credential identifiers. -/
  encCred : Cred ↪ List Bool
  /-- Encoding of external authorization data. -/
  encEAD : EAD ↪ List Bool
  /-- Encoding of `message_3` ciphertexts. -/
  encCT3 : CT3 ↪ List Bool
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Strict-PPT `kemE.keyGen`. -/
  hKemEKeyGen : IsPPTOn encUnit (encProd encPKE encSKE) fun _ => S.kemE.keyGen
  /-- Strict-PPT `kemE.encaps`. -/
  hKemEEncaps : IsPPTOn encPKE (encProd encCTE encSS) S.kemE.encaps
  /-- Strict-PPT `kemR.keyGen`. -/
  hKemRKeyGen : IsPPTOn encUnit (encProd encPKR encSKR) fun _ => S.kemR.keyGen
  /-- Strict-PPT `kemR.encaps`. -/
  hKemREncaps : IsPPTOn encPKR (encProd encCTR encSS) S.kemR.encaps
  /-- Poly-time `kemR.decaps`. -/
  hKemRDecaps : ComputableInPolyTime (fun (skR, ctR) => S.kemR.decaps skR ctR)
    (encProd encSKR encCTR) (encSilentOption encSS)
  /-- Strict-PPT `kemI.keyGen`. -/
  hKemIKeyGen : IsPPTOn encUnit (encProd encPKI encSKI) fun _ => S.kemI.keyGen
  /-- Strict-PPT `kemI.encaps`. -/
  hKemIEncaps : IsPPTOn encPKI (encProd encCTI encSS) S.kemI.encaps
  /-- Poly-time `hashTH2`. -/
  hHashTH2 : ComputableInPolyTime (fun (ctE, m1) => S.hashTH2 ctE m1)
    (encProd encCTE (encAuthKEMMsg1 encPKE encCID encEAD)) encD
  /-- Poly-time `hashTH3`. -/
  hHashTH3 : ComputableInPolyTime (fun (th2, pt2, ctR) => S.hashTH3 th2 pt2 ctR)
    (encProd encD (encProd (encAuthKEMPlaintext2 encCID encCred encCTI encEAD) encCTR)) encD
  /-- Poly-time `hashCtx3`. -/
  hHashCtx3 : ComputableInPolyTime (fun (idI, th3, ead3) => S.hashCtx3 idI th3 ead3)
    (encHashCtx3In encCred encD encEAD) encD
  /-- Poly-time `hashTH4`. -/
  hHashTH4 : ComputableInPolyTime (fun (th3, pt3) => S.hashTH4 th3 pt3)
    (encProd encD (encAuthKEMPlaintext3 encCred encK encEAD)) encD
  /-- Poly-time `extract2e`. -/
  hExtract2e : ComputableInPolyTime (fun (th2, ssE) => S.extract2e th2 ssE)
    (encProd encD encSS) encK
  /-- Poly-time `extractNext`. -/
  hExtractNext : ComputableInPolyTime (fun (salt, ss) => S.extractNext salt ss)
    (encProd encK encSS) encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encEDHOCLabel encD)) encK
  /-- Poly-time `exportKey`. -/
  hExportKey : ComputableInPolyTime (fun (k, b) => S.exportKey k b) (encProd encK encBool) encK
  /-- Poly-time `mask2`. -/
  hMask2 : ComputableInPolyTime (fun (ks, pt2) => S.mask2 ks pt2)
    (encProd encK (encAuthKEMPlaintext2 encCID encCred encCTI encEAD))
    (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)
  /-- Poly-time `aead3.encrypt`. -/
  hAead3Enc : ComputableInPolyTime
    (fun (k, pt3, ad, iv) => S.aead3.encrypt k pt3 ad iv)
    (encNonceCipherInput encK (encAuthKEMPlaintext3 encCred encK encEAD) encD encK) encCT3
  /-- Poly-time `aead3.decrypt`. -/
  hAead3Dec : ComputableInPolyTime
    (fun (k, ct3, ad, iv) => S.aead3.decrypt k ct3 ad iv)
    (encNonceCipherInput encK encCT3 encD encK)
    (encSilentOption (encAuthKEMPlaintext3 encCred encK encEAD))

section AuthKEMCerts

variable {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 V : Type}

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.RespState` (file-local). -/
private enc_structure encAuthKEMRespState (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encCTI : CTI ↪ List Bool) (encSS : SS ↪ List Bool) (encK : K ↪ List Bool)
    (encD : D ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    AuthKEMEDHOCScheme.RespState CID Cred CTI SS K D EAD where
  th2 : encD, pt2 : (encAuthKEMPlaintext2 encCID encCred encCTI encEAD), salt3e2m : encK,
  ssI : encSS

variable [Fintype K] [Nonempty K]
  {S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3}
  (ctx : AuthKEMEncCtx S)

/-- `AuthKEMMsg1` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM1 := encAuthKEMMsg1 ctx.encPKE ctx.encCID ctx.encEAD
/-- `AuthKEMPlaintext2` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encPT2 := encAuthKEMPlaintext2 ctx.encCID ctx.encCred ctx.encCTI ctx.encEAD
/-- `AuthKEMMsg2` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM2 := encAuthKEMMsg2 ctx.encCTE ctx.encPT2
/-- `AuthKEMMsg3` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM3 := encAuthKEMMsg3 ctx.encCTR ctx.encCT3
/-- `AuthKEMFSView` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encFSView :=
  encAuthKEMFSView ctx.encPKE ctx.encCTE ctx.encCTR ctx.encCTI ctx.encPKR ctx.encSKR ctx.encPKI
    ctx.encSKI ctx.encCID ctx.encCred ctx.encEAD ctx.encCT3
/-- `AuthKEMRespAuthView` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encRAView :=
  encAuthKEMRespAuthView ctx.encPKE ctx.encSKE ctx.encCTE ctx.encCTR ctx.encCTI ctx.encPKR
    ctx.encPKI ctx.encSKI ctx.encCID ctx.encCred ctx.encEAD ctx.encCT3
/-- `AuthKEMFSPref` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encFSPref :
    AuthKEMEDHOCScheme.AuthKEMFSPref PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD ↪ List Bool :=
  encProd ctx.encPKI (encProd ctx.encSKI (encProd ctx.encPKR (encProd ctx.encSKR
    (encProd ctx.encM1 (encProd ctx.encM2 ctx.encCTR)))))
/-- `AuthKEMRespAuthPref` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encRAPref :
    AuthKEMEDHOCScheme.AuthKEMRespAuthPref PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD ↪
      List Bool :=
  encProd ctx.encPKE (encProd ctx.encSKE (encProd ctx.encPKI (encProd ctx.encSKI
    (encProd ctx.encPKR (encProd ctx.encM1 (encProd ctx.encM2 ctx.encCTR))))))
/-- Forward-secrecy adversary input encoding `(view, prkOut)`. -/
abbrev AuthKEMEncCtx.encFSAdvIn := encProd ctx.encFSView ctx.encK
/-- Responder-auth adversary input encoding `(view, prkOut)`. -/
abbrev AuthKEMEncCtx.encRAAdvIn := encProd ctx.encRAView ctx.encK
/-- Active KCI phase-1 input encoding `(pkI, pkR, skR)`. -/
abbrev AuthKEMEncCtx.encInitP1In := encProd ctx.encPKI (encProd ctx.encPKR ctx.encSKR)
/-- Active KCI phase-2 input encoding `(st, msg2, encE)`. -/
abbrev AuthKEMEncCtx.encInitP2In {St : Type} (encSt : St ↪ List Bool) :=
  encProd encSt (encProd ctx.encM2 (encProd ctx.encCTE ctx.encSS))
/-- Active KCI extracted-triple option encoding `Option (K × D × K)`. -/
abbrev AuthKEMEncCtx.encInitExtractOut :=
  encSilentOption (encProd ctx.encK (encProd ctx.encD ctx.encK))

/-- **Strict-PPT certificate for `authKEMRunFromPRK3e2m`**. -/
theorem isPPTOn_authKEMRunFromPRK3e2m
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk3e2m) => S.authKEMRunFromPRK3e2m ideal cont pref prk3e2m := by
  have := ctx.hExpand
  have := ctx.hExtractNext
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hUnifK
  have := ctx.hHashTH4
  unfold AuthKEMEDHOCScheme.authKEMRunFromPRK3e2m
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMPRK3e2mToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMPRK3e2mToPRF
    {encV : V ↪ List Bool} (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (hPref : IsPPTOn encUnit
      (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) fun _ => samplePref)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.authKEMPRK3e2mToPRF ideal samplePref cont) := by
  have := ctx.hExtractNext
  have := ctx.hHashCtx3
  have := ctx.hExpand
  have := ctx.hAead3Enc
  have := ctx.hUnifK
  have := ctx.hHashTH4
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMPRK3e2mToPRF ideal samplePref cont)) = (fun _ => do
        let (view, th3, ssI, idCredI, ead3) ← ProbOracleComp.sample samplePref
        let k3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.k3, th3)
        let iv3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.iv3, th3)
        let salt4e3m ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.salt4e3m, th3)
        let prk4e3m := S.extractNext salt4e3m ssI
        let ctx3 := S.hashCtx3 idCredI th3 ead3
        let mac3 := S.expand prk4e3m .mac3 ctx3
        let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (cont view ct3 uOut)
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut := S.expand prk4e3m .prkOut th4
          ProbOracleComp.sample (cont view ct3 prkOut)) := by
    funext _
    cases ideal <;> simp [AuthKEMEDHOCScheme.authKEMPRK3e2mToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `authKEMPRK4e3mToKDF`**. -/
theorem isPPTOn_authKEMPRK4e3mToKDF
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk4e3m) => S.authKEMPRK4e3mToKDF ideal cont pref prk4e3m := by
  have := ctx.hUnifK
  have := ctx.hHashCtx3
  have := ctx.hExpand
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  unfold AuthKEMEDHOCScheme.authKEMPRK4e3mToKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMPRK4e3mToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMPRK4e3mToPRF
    {encV : V ↪ List Bool} (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (hPref : IsPPTOn encUnit
      (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) fun _ => samplePref)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.authKEMPRK4e3mToPRF ideal samplePref cont) := by
  have := ctx.hUnifK
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMPRK4e3mToPRF ideal samplePref cont)) = (fun _ => do
        let (view, th3, _, idCredI, ead3) ← ProbOracleComp.sample samplePref
        let k3 ← ProbOracleComp.sample ($ᵗ K)
        let iv3 ← ProbOracleComp.sample ($ᵗ K)
        let ctx3 := S.hashCtx3 idCredI th3 ead3
        let mac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
        let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (cont view ct3 uOut)
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.prkOut, th4)
          ProbOracleComp.sample (cont view ct3 prkOut)) := by
    funext _
    cases ideal <;> simp [AuthKEMEDHOCScheme.authKEMPRK4e3mToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

private theorem computable_authKEM_resp1Det (p : EDHOCSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (msg1, encE, encI) => S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI)
      (encProd ctx.encM1 (encProd (encProd ctx.encCTE ctx.encSS) (encProd ctx.encCTI ctx.encSS)))
      (encProd ctx.encM2
        (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
          ctx.encEAD)) := by
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  unfold AuthKEMEDHOCScheme.resp1Det
  dsimp only
  realize_ppt

private theorem computable_authKEM_resp2 [DecidableEq K] :
    ComputableInPolyTime
      (fun (skR, st, msg3) => S.resp2 skR st msg3)
      (encProd ctx.encSKR
        (encProd
          (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
            ctx.encEAD)
          ctx.encM3))
      (encSilentOption (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)) := by
  have := ctx.hKemRDecaps
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hAead3Dec
  have := ctx.hHashCtx3
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.resp2
  dsimp only
  realize_ppt

private theorem isPPTOn_authKEMFSCont
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, k) => A v k) :
    IsPPTOn (encAuthKEMTailContIn ctx.encFSPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => AuthKEMEDHOCScheme.authKEMFSCont A v ct3 kOut := by
  unfold AuthKEMEDHOCScheme.authKEMFSCont
  realize_ppt

private theorem isPPTOn_authKEMRespAuthCont
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, k) => A v k) :
    IsPPTOn (encAuthKEMTailContIn ctx.encRAPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => AuthKEMEDHOCScheme.authKEMRespAuthCont A v ct3 kOut := by
  unfold AuthKEMEDHOCScheme.authKEMRespAuthCont
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSToKemE`**. -/
theorem isPPTOn_authKEMFSToKemE
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, k) => A v k) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKE ctx.encCTE ctx.encSS) encBool
      (S.authKEMFSToKemE ideal p A) := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := computable_authKEM_resp1Det ctx p
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToKemE
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSToPRK2eKDF`**. -/
theorem isPPTOn_authKEMFSToPRK2eKDF
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, k) => A v k) :
    IsPPTOn (encProd (encProd ctx.encPKE ctx.encCTE) ctx.encK) encBool
      fun (pkct, prk2e) => S.authKEMFSToPRK2eKDF ideal p A pkct prk2e := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToPRK2eKDF
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMFSToPRK2ePRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMFSToPRK2ePRF
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, k) => A v k)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.authKEMFSToPRK2ePRF ideal p A) := by
  have := ctx.hKemEKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMFSToPRK2ePRF ideal p A)) = (fun _ => do
        let (pkE, _) ← ProbOracleComp.sample S.kemE.keyGen
        let (ctE, _) ← ProbOracleComp.sample (S.kemE.encaps pkE)
        let (pkI, skI) ← ProbOracleComp.sample S.kemI.keyGen
        let (pkR, skR) ← ProbOracleComp.sample S.kemR.keyGen
        let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
        let encI ← ProbOracleComp.sample (S.kemI.encaps pkI)
        let encR ← ProbOracleComp.sample (S.kemR.encaps pkR)
        let th2 := S.hashTH2 ctE msg1
        let ks2 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.keystream2, th2)
        let salt3e2m ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.salt3e2m, th2)
        let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨p.cR, p.idCredR, encI.1, p.ead2⟩
        let msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) := ⟨ctE, S.mask2 ks2 pt2⟩
        let prk3e2m := S.extractNext salt3e2m encR.2
        let th3 := S.hashTH3 th2 pt2 encR.1
        ProbOracleComp.sample (S.authKEMRunFromPRK3e2m ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
          ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m)) := by
    funext _
    simp only [AuthKEMEDHOCScheme.authKEMFSToPRK2ePRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMRespAuthToKemR`**. -/
theorem isPPTOn_authKEMRespAuthToKemR
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, k) => A v k) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKR ctx.encCTR ctx.encSS) encBool
      (S.authKEMRespAuthToKemR ideal p A) := by
  have := ctx.hKemEKeyGen
  have := ctx.hKemIKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIEncaps
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := computable_authKEM_resp1Det ctx p
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMRespAuthCont A)
    (isPPTOn_authKEMRespAuthCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMRespAuthToKemR
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMInitAuthToKemI`**. -/
theorem isPPTOn_authKEMInitAuthToKemI [DecidableEq K]
    {St : Type} (encSt : St ↪ List Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKI ctx.encCTI ctx.encSS) encBool
      (S.authKEMInitAuthToKemI p A) := by
  have := ctx.hKemRKeyGen
  have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p
  have := computable_authKEM_resp2 ctx
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToKemI
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMInitAuthExtract`**. -/
theorem isPPTOn_authKEMInitAuthExtract
    {St : Type} (encSt : St ↪ List Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn encUnit ctx.encInitExtractOut fun _ => S.authKEMInitAuthExtract p A := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemRKeyGen
  have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p
  have := ctx.hKemRDecaps
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hAead3Dec
  have := ctx.hHashCtx3
  unfold AuthKEMEDHOCScheme.authKEMInitAuthExtract
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMInitAuthToPRK4e3mKDF`**. -/
theorem isPPTOn_authKEMInitAuthToPRK4e3mKDF [DecidableEq K] :
    IsPPTOn (encProd ctx.encInitExtractOut ctx.encK) encBool
      fun (info, prk4e3m) => S.authKEMInitAuthToPRK4e3mKDF info prk4e3m := by
  have := ctx.hExpand
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToPRK4e3mKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMInitAuthToPRK4e3mPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF [DecidableEq K]
    {St : Type} (encSt : St ↪ List Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.authKEMInitAuthToPRK4e3mPRF p A) := by
  have := isPPTOn_authKEMInitAuthExtract ctx encSt p A hP1 hP2
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMInitAuthToPRK4e3mPRF p A)) = (fun _ => do
        match ← ProbOracleComp.sample (S.authKEMInitAuthExtract p A) with
        | none => return false
        | some (_, ctx3, mac3) =>
          let expectedMac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
          return decide (mac3 = expectedMac3)) := by
    funext _
    simp only [AuthKEMEDHOCScheme.authKEMInitAuthToPRK4e3mPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `authKEMExporterToKeyInd`**. -/
theorem isPPTOn_authKEMExporterToKeyInd
    {encV : V ↪ List Bool}
    (A : V → K × K → ProbComp Bool)
    (hA : IsPPTOn (encExporterContIn encV ctx.encK) encBool fun (v, keys) => A v keys) :
    IsPPTOn (encProd encV ctx.encK) encBool fun (v, prkOut) =>
      S.authKEMExporterToKeyInd A v prkOut := by
  have := ctx.hExpand
  have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.authKEMExporterToKeyInd
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSViewSample`**. -/
theorem isPPTOn_authKEMFSViewSample {Caller : Type} {encCaller : Caller ↪ List Bool}
    (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn encCaller ctx.encFSView fun _ => S.authKEMFSViewSample p := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemEKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := computable_authKEM_resp1Det ctx p
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  unfold AuthKEMEDHOCScheme.authKEMFSViewSample
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMRespAuthViewSample`**. -/
theorem isPPTOn_authKEMRespAuthViewSample {Caller : Type} {encCaller : Caller ↪ List Bool}
    (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn encCaller ctx.encRAView fun _ => S.authKEMRespAuthViewSample p := by
  have := ctx.hKemRKeyGen
  have := ctx.hKemREncaps
  have := ctx.hKemEKeyGen
  have := ctx.hKemIKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIEncaps
  have := computable_authKEM_resp1Det ctx p
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  unfold AuthKEMEDHOCScheme.authKEMRespAuthViewSample
  dsimp only
  realize_ppt

end AuthKEMCerts

/-! ### 3. Fixed-Parameter RFC 10021 Group OSCORE & Exporter Composition Certificates -/

/-- **Strict oracle-PPT certificate for `groupOSCORECrossModeToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_groupOSCORECrossModeToPRF {K : Type} {encK : K ↪ List Bool}
    (A : K × K → ProbComp Bool) (hA : IsPPTOn (encProd encK encK) encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op GroupOSCOREMode fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery encGroupOSCOREMode (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (groupOSCORECrossModeToPRF A) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (groupOSCORECrossModeToPRF A)) = (fun _ => do
        let kGroup ← c.queryWord (fun _ => maxReply) (fun _ => decK) GroupOSCOREMode.groupMode
        let kPair ← c.queryWord (fun _ => maxReply) (fun _ => decK) GroupOSCOREMode.pairwiseMode
        ProbOracleComp.sample (A (kGroup, kPair))) := by
    funext _
    simp only [groupOSCORECrossModeToPRF, OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a
`GroupOSCOREScheme`. -/
structure GroupOSCOREEncCtx {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)
    (sampleExp : ProbComp (ZMod q)) where
  /-- Encoding of DH group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of group master keys. -/
  encMK : MK ↪ List Bool
  /-- Encoding of AEAD keys. -/
  encK : K ↪ List Bool
  /-- Encoding of AEAD plaintexts. -/
  encM : M ↪ List Bool
  /-- Encoding of associated data. -/
  encD : D ↪ List Bool
  /-- Encoding of AEAD ciphertexts. -/
  encCT : CT ↪ List Bool
  /-- Encoding of AEAD nonces. -/
  encN : N ↪ List Bool
  /-- Encoding of sender identifiers. -/
  encSID : SID ↪ List Bool
  /-- Encoding of group identifiers. -/
  encGID : GID ↪ List Bool
  /-- Encoding of peer credentials. -/
  encCred : Cred ↪ List Bool
  /-- Encoding of countersignature verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of countersignatures. -/
  encSig : Sig ↪ List Bool
  /-- Strict-PPT scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time `deriveCommonIV`. -/
  hDeriveCommonIV : ComputableInPolyTime (fun (mkey, gid) => S.deriveCommonIV mkey gid)
    (encProd encMK encGID) encN
  /-- Poly-time `deriveSenderKey`. -/
  hDeriveSenderKey : ComputableInPolyTime (fun (mkey, gid, sid) => S.deriveSenderKey mkey gid sid)
    (encSenderKeyIn encMK encGID encSID) encK
  /-- Poly-time `derivePairwiseKey`. -/
  hDerivePairwiseKey : ComputableInPolyTime
    (fun (baseKey, credS, credR, dhShared, gid, sid) =>
      S.derivePairwiseKey baseKey credS credR dhShared gid sid)
    (encPairwiseKeyIn encK encCred encG encGID encSID) encK
  /-- Poly-time `mkNonce`. -/
  hMkNonce : ComputableInPolyTime (fun (civ, sid, piv) => S.mkNonce civ sid piv)
    (encProd encN (encProd encSID encNat)) encN
  /-- Poly-time single-user `aead.encrypt`. -/
  hAeadEnc : ComputableInPolyTime (fun (k, m, ad, n) => S.aead.encrypt k m ad n)
    (encNonceCipherInput encK encM encD encN) encCT
  /-- Poly-time single-user `aead.decrypt`. -/
  hAeadDec : ComputableInPolyTime (fun (k, c, ad, n) => S.aead.decrypt k c ad n)
    (encNonceCipherInput encK encCT encD encN) (encSilentOption encM)

section GroupOSCORECerts

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G]
  {S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig}
  {sampleExp : ProbComp (ZMod q)} (ctx : GroupOSCOREEncCtx S sampleExp)

/-- Single-user CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encCPAQuery := encSingleCPAQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender Group OSCORE CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiCPAQuery := encExtCPAQuery ctx.encM ctx.encD ctx.encSID ctx.encN
/-- Single-user INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encEncQ := NonceCipher.encEncQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender Group OSCORE INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiEncQ :=
  NonceCipher.encEncQuery ctx.encM ctx.encD (encProd ctx.encSID ctx.encN)
/-- Group Mode packet encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encGroupPkt := encGroupOSCOREGroupPacket ctx.encCT ctx.encSig

/-- **Strict oracle-PPT certificate for `groupOSCOREToCounterSigForger`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREToCounterSigForger
    (mk : MK) (gid : GID) (sid : SID)
    (pcIn : PolyCodec (M × D × ℕ) (GroupOSCOREGroupPacket CT Sig)
      (encGroupProtectQuery ctx.encM ctx.encD) ctx.encGroupPkt)
    (pcOut : PolyCodec (CT × D × N) Sig
      (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig)
    (AWord : PK → FunctionOracleComp Unit (ℕ × D × GroupOSCOREGroupPacket CT Sig))
    (hA : IsOraclePPTOn ctx.encPK (encGroupAuthOutput ctx.encD ctx.encCT ctx.encSig) AWord) :
    IsOraclePPTOn ctx.encPK
      (encProd (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig) fun pkS =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREToCounterSigForger mk gid sid
            (fun pk => pcIn.codec.adapt (AWord pk)) pkS) := by
  have := ctx.hDeriveCommonIV
  have := ctx.hDeriveSenderKey
  have := ctx.hMkNonce
  have := ctx.hAeadEnc
  have hQueryOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped : IsOraclePPTOn (encProd ctx.encPK (encGroupProtectQuery ctx.encM ctx.encD))
      ctx.encGroupPkt fun p =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREProtectHandler mk gid sid p.2) := by
    have heq : (fun p : PK × (M × D × ℕ) => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREProtectHandler mk gid sid p.2)) = (fun p => do
          let (msg, ad, piv) := p.2
          let key := S.deriveSenderKey mk gid sid
          let nonce := S.mkNonce (S.deriveCommonIV mk gid) sid piv
          let ct := S.aead.encrypt key msg ad nonce
          let sig ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (ct, ad, nonce)
          return ⟨ct, sig⟩) := by
      funext ⟨_, msg, ad, piv⟩
      simp only [GroupOSCOREScheme.groupOSCOREProtectHandler, OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure]
    rw [heq]
    realize_ppt
  have hSim := isOraclePPTOn_toWord_simulate_adapt pcIn pcOut hA
    (.id' (encIn := ctx.encPK)) (typed := fun _ => S.groupOSCOREProtectHandler mk gid sid) hTyped
  refine (hSim.map
    (f := fun p : ℕ × D × GroupOSCOREGroupPacket CT Sig =>
      ((p.2.2.ciphertext, p.2.1, S.mkNonce (S.deriveCommonIV mk gid) sid p.1),
        p.2.2.counterSig))
    (by realize_ppt)).of_eq fun pkS => ?_
  simp only [GroupOSCOREScheme.groupOSCOREToCounterSigForger, OracleCodec.toWord_bind,
    OracleCodec.toWord_pure, map_eq_bind_pure_comp]
  rfl

/-- **Strict-PPT certificate for `groupOSCOREPairwiseCPAToDDH`**. -/
theorem isPPTOn_groupOSCOREPairwiseCPAToDDH [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN
        (fun a b => pc.codec.adapt (AWord a b)) bit pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey
  have := ctx.hDerivePairwiseKey
  exact isPPTOn_nonceCipher_cpaExperiment pc S.aead valid validN bit ctx.hAeadEnc hValid hValidN
    (keyOf := fun (p : G × G × G) =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt)
    (prepare := fun (p : G × G × G) => (p.1, p.2.1)) (by realize_ppt) hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseCPAToKDF`**. -/
theorem isPPTOn_groupOSCOREPairwiseCPAToKDF [DecidableEq N]
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseCPAToKDF valid validN (fun a b => pc.codec.adapt (AWord a b)) bit
        pks pwKey :=
  isPPTOn_nonceCipher_cpaExperiment pc S.aead valid validN bit ctx.hAeadEnc hValid hValidN
    (keyOf := fun (p : (G × G) × K) => p.2) (by realize_ppt)
    (prepare := fun (p : (G × G) × K) => p.1) (by realize_ppt) hA

private theorem isOraclePPTOn_pairwiseToAEAD_aux {Q R Out : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encOut : Out ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) (AWord : G → G → FunctionOracleComp Unit Out)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encOut fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit encOut fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply (do
        let a ← ProbOracleComp.sample sampleExp
        let b ← ProbOracleComp.sample sampleExp
        pc.codec.adapt (AWord (a • S.g) (b • S.g))) := by
  have := ctx.hSampleExp
  have := ctx.hSmul
  have hAdapt := isOraclePPTOn_toWord_adapt pc (fun (pkS, pkR) => AWord pkS pkR) hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply (do
      let a ← ProbOracleComp.sample sampleExp
      let b ← ProbOracleComp.sample sampleExp
      pc.codec.adapt (AWord (a • S.g) (b • S.g)))) =
      (fun _ => do
        let a ← ProbOracleComp.sample sampleExp
        let b ← ProbOracleComp.sample sampleExp
        pc.codec.toWord pc.replyCap pc.decodeReply
          (pc.codec.adapt (AWord (a • S.g) (b • S.g)))) := by
    funext _
    simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `groupOSCOREPairwiseCPAToAEAD`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp fun a b => pc.codec.adapt (AWord a b)) :=
  isOraclePPTOn_pairwiseToAEAD_aux ctx pc AWord hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseIntCtxtToDDH`**. -/
theorem isPPTOn_groupOSCOREPairwiseIntCtxtToDDH [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseIntCtxtToDDH mk gid sid credS credR validMsg validN
        (fun a b => pc.codec.adapt (AWord a b)) pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey
  have := ctx.hDerivePairwiseKey
  exact isPPTOn_nonceCipher_intCtxtExperiment pc S.aead validMsg validN ctx.hAeadEnc ctx.hAeadDec
    hValidMsg hValidN
    (keyOf := fun (p : G × G × G) =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt)
    (prepare := fun (p : G × G × G) => (p.1, p.2.1)) (by realize_ppt) hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseIntCtxtToKDF`**. -/
theorem isPPTOn_groupOSCOREPairwiseIntCtxtToKDF [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseIntCtxtToKDF validMsg validN (fun a b => pc.codec.adapt (AWord a b))
        pks pwKey :=
  isPPTOn_nonceCipher_intCtxtExperiment pc S.aead validMsg validN ctx.hAeadEnc ctx.hAeadDec
    hValidMsg hValidN
    (keyOf := fun (p : (G × G) × K) => p.2) (by realize_ppt)
    (prepare := fun (p : (G × G) × K) => p.1) (by realize_ppt) hA

/-- **Strict oracle-PPT certificate for `groupOSCOREPairwiseIntCtxtToAEAD`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit (encOptForgery ctx.encCT ctx.encD ctx.encN) fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp fun a b => pc.codec.adapt (AWord a b)) :=
  isOraclePPTOn_pairwiseToAEAD_aux ctx pc AWord hA

end GroupOSCORECerts

/-! ### 4. End-to-End EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition Certificates -/

section CompositionCerts

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃
  G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q q' : ℕ}
  [NeZero q'] [AddCommGroup G'] [Module (ZMod q') G']
  {SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig'}
  {sampleExpO : ProbComp (ZMod q')} (ctxO : GroupOSCOREEncCtx SO sampleExpO)

private theorem computable_groupOSCORE_deriveSenderKey (gid : GID) :
    ComputableInPolyTime (fun p : K × SID => SO.deriveSenderKey p.1 gid p.2)
      (encProd ctxO.encMK ctxO.encSID) ctxO.encK := by
  have := ctxO.hDeriveSenderKey
  realize_ppt

private theorem computable_groupOSCOREExtended_encrypt (gid : GID) :
    ComputableInPolyTime
      (fun p : K × M × D' × (SID × N) =>
        (SO.groupOSCOREExtendedCipher gid).encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput ctxO.encMK ctxO.encM ctxO.encD (encProd ctxO.encSID ctxO.encN))
      ctxO.encCT := by
  have := ctxO.hAeadEnc
  have := computable_groupOSCORE_deriveSenderKey ctxO gid
  unfold GroupOSCOREScheme.groupOSCOREExtendedCipher extendNonceCipher
  realize_ppt

private theorem computable_validNoncePair_iot (validSID : SID → Bool) (validN : N → Bool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool) :
    ComputableInPolyTime (validNoncePair validSID validN)
      (encProd ctxO.encSID ctxO.encN) encBool := by
  unfold validNoncePair
  realize_ppt

private theorem isPPTOn_multiSender_cpa_of_stateKey {α : Type} [DecidableEq SID] [DecidableEq N]
    {encSrc : α ↪ List Bool}
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : α → FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encSrc encBool AWord) :
    IsPPTOn (encProd encSrc ctxO.encMK) encBool fun (a, ms) =>
      (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure ms) valid
        (validNoncePair validSID validN) (pc.codec.adapt (AWord a)) bit :=
  isPPTOn_nonceCipher_cpaExperiment pc (SO.groupOSCOREExtendedCipher gid) valid
    (validNoncePair validSID validN) bit (computable_groupOSCOREExtended_encrypt ctxO gid)
    hValid (computable_validNoncePair_iot ctxO validSID validN hValidSID hValidN)
    (keyOf := Prod.snd) (.snd encSrc ctxO.encMK)
    (prepare := Prod.fst) (.fst encSrc ctxO.encMK) hA

private theorem isPPTOn_multiSender_intCtxt_of_stateKey {α : Type}
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    {encSrc : α ↪ List Bool}
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × N)) (Option CT)
      ctxO.encMultiEncQ (encSilentOption ctxO.encCT))
    (AWord : α → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D' (SID × N))))
    (hA : IsOraclePPTOn encSrc (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN)
      AWord) :
    IsPPTOn (encProd encSrc ctxO.encMK) encBool fun (a, ms) =>
      (SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (pure ms) validMsg
        (validNoncePair validSID validN) (pc.codec.adapt (AWord a)) := by
  have := ctxO.hAeadDec
  have := computable_groupOSCORE_deriveSenderKey ctxO gid
  have hExtDec : ComputableInPolyTime
      (fun p : K × CT × D' × (SID × N) =>
        (SO.groupOSCOREExtendedCipher gid).decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput ctxO.encMK ctxO.encCT ctxO.encD (encProd ctxO.encSID ctxO.encN))
      (encSilentOption ctxO.encM) := by
    unfold GroupOSCOREScheme.groupOSCOREExtendedCipher extendNonceCipher
    realize_ppt
  exact isPPTOn_nonceCipher_intCtxtExperiment pc (SO.groupOSCOREExtendedCipher gid) validMsg
    (validNoncePair validSID validN) (computable_groupOSCOREExtended_encrypt ctxO gid)
    hExtDec hValidMsg (computable_validNoncePair_iot ctxO validSID validN hValidSID hValidN)
    (keyOf := Prod.snd) (.snd encSrc ctxO.encMK)
    (prepare := Prod.fst) (.fst encSrc ctxO.encMK) hA

/-- **Strict-PPT certificate for `(edhocSigmaOSCOREToFSCPA ...).guess`**. -/
theorem isPPTOn_edhocSigmaOSCOREToFSCPA [DecidableEq SID] [DecidableEq N]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : St₃ → SK → SK → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd encSt₃ (encProd encSK encSK)) encBool
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsPPTOn
      (encProd encSt₃
        (encProd encSK (encProd encSK (encSilentOption (encProd ctxO.encMK ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv
          (fun s a b => pc.codec.adapt (AWord s a b)) bit).guess st₃ skI skR optKeys := by
  have := isPPTOn_multiSender_cpa_of_stateKey ctxO gid valid validSID validN bit
    hValid hValidSID hValidN pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  unfold edhocSigmaOSCOREToFSCPA
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaOSCOREToMultiSenderCPA`** via `PolyCodec`. -/
theorem isOraclePPTOn_edhocSigmaOSCOREToMultiSenderCPA
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    {SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3}
    {sampleExpE : ProbComp (ZMod q)} (ctxE : EDHOCSigmaEncCtx SE sampleExpE St₁ St₂ St₃)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctxE.encP1In ctxE.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctxE.encP2In ctxE.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctxE.encP3In ctxE.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : St₃ → SK → SK → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctxE.encSt₃ (encProd ctxE.encSK ctxE.encSK)) encBool
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (edhocSigmaOSCOREToMultiSenderCPA SE sampleExpE p Madv
          (fun s a b => pc.codec.adapt (AWord s a b))) := by
  have := isPPTOn_edhocSigmaHandshakeSample ctxE p Madv hP1 hP2 hP3
  have := isOraclePPTOn_toWord_adapt pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (edhocSigmaOSCOREToMultiSenderCPA SE sampleExpE p Madv
        (fun s a b => pc.codec.adapt (AWord s a b)))) = (fun _ => do
          match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExpE p Madv) with
          | none => return false
          | some (st₃, skI, skR) =>
            pc.codec.toWord pc.replyCap pc.decodeReply
              (pc.codec.adapt (AWord st₃ skI skR))) := by
    funext _
    simp only [edhocSigmaOSCOREToMultiSenderCPA, OracleCodec.toWord_bind, OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_pure]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `(edhocSigmaOSCOREToFSIntCtxt ...).guess`**. -/
theorem isPPTOn_edhocSigmaOSCOREToFSIntCtxt
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × N)) (Option CT)
      ctxO.encMultiEncQ (encSilentOption ctxO.encCT))
    (AWord : St₃ → SK → SK →
      FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D' (SID × N))))
    (hA : IsOraclePPTOn (encProd encSt₃ (encProd encSK encSK))
      (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN)
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsPPTOn
      (encProd encSt₃
        (encProd encSK (encProd encSK (encSilentOption (encProd ctxO.encMK ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv
          (fun s a b => pc.codec.adapt (AWord s a b))).guess st₃ skI skR optKeys := by
  have := isPPTOn_multiSender_intCtxt_of_stateKey ctxO gid validMsg validSID validN
    hValidMsg hValidSID hValidN pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  unfold edhocSigmaOSCOREToFSIntCtxt
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaOSCOREToMultiSenderIntCtxt`** via `PolyCodec`. -/
theorem isOraclePPTOn_edhocSigmaOSCOREToMultiSenderIntCtxt
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    {SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3}
    {sampleExpE : ProbComp (ZMod q)} (ctxE : EDHOCSigmaEncCtx SE sampleExpE St₁ St₂ St₃)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctxE.encP1In ctxE.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctxE.encP2In ctxE.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctxE.encP3In ctxE.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × N)) (Option CT)
      ctxO.encMultiEncQ (encSilentOption ctxO.encCT))
    (AWord : St₃ → SK → SK →
      FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D' (SID × N))))
    (hA : IsOraclePPTOn (encProd ctxE.encSt₃ (encProd ctxE.encSK ctxE.encSK))
      (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN)
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsOraclePPTOn encUnit (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN) fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExpE p Madv
          (fun s a b => pc.codec.adapt (AWord s a b))) := by
  have := isPPTOn_edhocSigmaHandshakeSample ctxE p Madv hP1 hP2 hP3
  have := isOraclePPTOn_toWord_adapt pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExpE p Madv
        (fun s a b => pc.codec.adapt (AWord s a b)))) = (fun _ => do
          match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExpE p Madv) with
          | none => return none
          | some (st₃, skI, skR) =>
            pc.codec.toWord pc.replyCap pc.decodeReply
              (pc.codec.adapt (AWord st₃ skI skR))) := by
    funext _
    simp only [edhocSigmaOSCOREToMultiSenderIntCtxt, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_pure]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `authKEMOSCOREToFSCPA`**. -/
theorem isPPTOn_authKEMOSCOREToFSCPA [DecidableEq SID] [DecidableEq N]
    {PKE CTE PKR SKR CTR PKI SKI CTI : Type}
    {encFSView :
      AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 ↪
        List Bool}
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encFSView encBool AWord) :
    IsPPTOn (encProd encFSView (encProd ctxO.encMK ctxO.encMK)) encBool fun (v, keys) =>
      authKEMOSCOREToFSCPA SO gid valid validSID validN (fun view => pc.codec.adapt (AWord view))
        bit v keys := by
  have := isPPTOn_multiSender_cpa_of_stateKey ctxO gid valid validSID validN bit
    hValid hValidSID hValidN pc AWord hA
  unfold authKEMOSCOREToFSCPA
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMOSCOREToMultiSenderCPA`** via `PolyCodec`. -/
theorem isOraclePPTOn_authKEMOSCOREToMultiSenderCPA [Fintype K] [Nonempty K]
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS : Type}
    {SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3}
    (ctxA : AuthKEMEncCtx SA) (p : EDHOCSessionParams CID Cred EAD)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn ctxA.encFSView encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (authKEMOSCOREToMultiSenderCPA SA p fun view => pc.codec.adapt (AWord view)) := by
  have := isPPTOn_authKEMFSViewSample (encCaller := encUnit) ctxA p
  have := isOraclePPTOn_toWord_adapt pc AWord hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (authKEMOSCOREToMultiSenderCPA SA p fun view => pc.codec.adapt (AWord view))) = (fun _ => do
        let view ← ProbOracleComp.sample (SA.authKEMFSViewSample p)
        pc.codec.toWord pc.replyCap pc.decodeReply (pc.codec.adapt (AWord view))) := by
    funext _
    simp only [authKEMOSCOREToMultiSenderCPA, OracleCodec.toWord_bind, OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

end CompositionCerts

end Cslib.Crypto.Protocols.IoT
