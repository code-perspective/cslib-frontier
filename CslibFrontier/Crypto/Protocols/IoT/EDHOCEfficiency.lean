/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for RFC 9528 EDHOC SIGMA-I Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for the shared exporter-tail
reductions and every explicit RFC 9528 EDHOC SIGMA-I reduction in
`CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity`.

Companion `AuthKEM-EDHOC`, RFC 10021 Group OSCORE, and end-to-end exporter-composition certificates
live in `CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive-PPT context for RFC 9528 EDHOC SIGMA-I reductions.

## Main results

* Shared exporter-tail certificates: `isPPTOn_edhocExporterKDFDist`,
  `isOraclePPTOn_edhocExporterToPRF`.
* RFC 9528 EDHOC SIGMA-I certificates: `isOraclePPTOn_edhocSigmaToRespSigForger`,
  `isOraclePPTOn_edhocSigmaToInitSigForger`, `isPPTOn_edhocSigmaToMsg2CRHF`,
  `isPPTOn_edhocSigmaToMsg3CRHF`, `isPPTOn_edhocSigmaToDDH`, `isPPTOn_edhocSigmaToDDHIdeal`,
  `isPPTOn_edhocSigmaToPRK2eKDF`, `isPPTOn_edhocSigmaToPRK2eKDFIdeal`,
  `isOraclePPTOn_edhocSigmaToPRK2ePRFAux`, `isOraclePPTOn_edhocSigmaToPRK2ePRF`,
  `isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal`, `isPPTOn_edhocSigmaExporterToKeyInd`,
  `isPPTOn_edhocSigmaExporterPostCont`, `isPPTOn_edhocSigmaHandshakeView`,
  `isPPTOn_edhocSigmaHandshakeSample`.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Shared and EDHOC SIGMA-I Structure Encodings -/

section EDHOCEncodings

variable {G K D CID Cred EAD Sig CT3 PT2 : Type} {q : ℕ}

/-- Polynomial-time encoding of `EDHOCLabel`. -/
abbrev encEDHOCLabel : EDHOCLabel ↪ List Bool :=
  encFinEnum EDHOCLabel

/-- Polynomial-time encoding of `EDHOCRole`. -/
abbrev encEDHOCRole : EDHOCRole ↪ List Bool :=
  encFinEnum EDHOCRole

/-- Framed triple encoding of a DDH challenge `(X, Y, Z)`. -/
abbrev encIoTDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Polynomial-time encoding of `EDHOCMsg1`. -/
enc_structure encEDHOCMsg1 (encG : G ↪ List Bool) (encCID : CID ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCMsg1 G CID EAD where
  method : encNat, suite : encNat, gX : encG, cI : encCID, ead1 : encEAD

/-- Polynomial-time encoding of `EDHOCPlaintext2`. -/
enc_structure encEDHOCPlaintext2 (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCPlaintext2 CID Cred Sig EAD where
  cR : encCID, idCredR : encCred, sig2 : encSig, ead2 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg2`. -/
enc_structure encEDHOCMsg2 (encG : G ↪ List Bool) (encPT2 : PT2 ↪ List Bool) :
    EDHOCMsg2 G PT2 where
  gY : encG, ciphertext2 : encPT2

/-- Polynomial-time encoding of `EDHOCPlaintext3`. -/
enc_structure encEDHOCPlaintext3 (encCred : Cred ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCPlaintext3 Cred Sig EAD where
  idCredI : encCred, sig3 : encSig, ead3 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg3`. -/
enc_structure encEDHOCMsg3 (encCT3 : CT3 ↪ List Bool) : EDHOCMsg3 CT3 where
  ciphertext3 : encCT3

/-- Polynomial-time encoding of `EDHOCSignMsg`. -/
enc_structure encEDHOCSignMsg (encD : D ↪ List Bool) (encK : K ↪ List Bool) :
    EDHOCSignMsg D K where
  role : encEDHOCRole, contextDigest : encD, macTag : encK

/-- Polynomial-time encoding of `EDHOCMsg2Binding`. -/
enc_structure encEDHOCMsg2Binding (encG : G ↪ List Bool) (encCID : CID ↪ List Bool)
    (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCMsg2Binding G CID Cred EAD where
  gY : encG, msg1 : (encEDHOCMsg1 encG encCID encEAD), cR : encCID, idCredR : encCred,
  ead2 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg3Binding`. -/
enc_structure encEDHOCMsg3Binding (encD : D ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCMsg3Binding D Cred EAD where
  idCredI : encCred, th3 : encD, ead3 : encEAD

/-- Framed encoding of an exporter-tail continuation input `(v, ms, salt)`. -/
abbrev encExporterContIn {V : Type} (encV : V ↪ List Bool) (encK : K ↪ List Bool) :
    (V × K × K) ↪ List Bool :=
  encProd encV (encProd encK encK)

/-- Framed encoding of a DH public-key pair with a derived key `((X, Y), k)`. -/
abbrev encGroupPairKey (encG : G ↪ List Bool) (encK : K ↪ List Bool) :
    ((G × G) × K) ↪ List Bool :=
  encProd (encProd encG encG) encK

/-- Framed encoding of `hashCtx2` input `(cR, idCredR, th2, ead2)`. -/
abbrev encHashCtx2In (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encD : D ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    (CID × Cred × D × EAD) ↪ List Bool :=
  encProd encCID (encProd encCred (encProd encD encEAD))

/-- Framed encoding of `hashCtx3` input `(idCredI, th3, ead3)`. -/
abbrev encHashCtx3In (encCred : Cred ↪ List Bool) (encD : D ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : (Cred × D × EAD) ↪ List Bool :=
  encProd encCred (encProd encD encEAD)

/-- Polynomial-time encoding of `EDHOCSession`. -/
enc_structure encEDHOCSession (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) : EDHOCSession Cred EAD K D where
  peerIdCred : encCred, ead2 : encEAD, ead3 : encEAD, th2 : encD, th3 : encD, th4 : encD,
  prkOut : encK, prkExporter : encK, oscoreMasterSecret : encK, oscoreMasterSalt : encK

end EDHOCEncodings

/-! ### 2. Shared EDHOC Exporter-Tail Certificates -/

section ExporterTailCerts

variable {V K : Type}

/-- **Strict-PPT certificate for `edhocExporterKDFDist`**. -/
theorem isPPTOn_edhocExporterKDFDist
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (exportKey : K → Bool → K)
    (hExport : ComputableInPolyTime (fun p : K × Bool => exportKey p.1 p.2)
      (encProd encK encBool) encK)
    (sampleV : ProbComp V) (hSampleV : IsPPTOn encUnit encV fun _ => sampleV)
    (cont : V → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encExporterContIn encV encK) encBool
      fun (v, ms, salt) => cont v ms salt) :
    IsPPTOn (encProd encUnit encK) encBool
      fun (u, prkExp) => edhocExporterKDFDist exportKey sampleV cont u prkExp := by
  unfold edhocExporterKDFDist
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocExporterToPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocExporterToPRF
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (sampleV : ProbComp V) (hSampleV : IsPPTOn encUnit encV fun _ => sampleV)
    (cont : V → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encExporterContIn encV encK) encBool
      fun (v, ms, salt) => cont v ms salt)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op Bool fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery encBool (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (edhocExporterToPRF sampleV cont) := by
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (edhocExporterToPRF sampleV cont)) = (fun _ => do
        let v ← ProbOracleComp.sample sampleV
        let ms ← c.queryWord (fun _ => maxReply) (fun _ => decK) false
        let salt ← c.queryWord (fun _ => maxReply) (fun _ => decK) true
        ProbOracleComp.sample (cont v ms salt)) := by
    funext _
    simp only [edhocExporterToPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

end ExporterTailCerts

/-! ### 3. Fixed-Parameter RFC 9528 EDHOC SIGMA-I PPT Certificates -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for an
`EDHOCSigmaScheme`. -/
structure EDHOCSigmaEncCtx {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    (S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (St₁ St₂ St₃ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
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
  /-- Encoding of signature verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of signature signing keys. -/
  encSK : SK ↪ List Bool
  /-- Encoding of signatures. -/
  encSig : Sig ↪ List Bool
  /-- Encoding of `message_3` ciphertexts. -/
  encCT3 : CT3 ↪ List Bool
  /-- Encoding of MITM phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Encoding of MITM phase-2 state. -/
  encSt₂ : St₂ ↪ List Bool
  /-- Encoding of MITM phase-3 state. -/
  encSt₃ : St₃ ↪ List Bool
  /-- Strict-PPT scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Strict-PPT signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) fun _ => S.sigScheme.keyGen
  /-- Strict-PPT signing algorithm. -/
  hSigSign : IsPPTOn (encProd encSK (encEDHOCSignMsg encD encK)) encSig
    fun (sk, m) => S.sigScheme.sign sk m
  /-- Poly-time signature verification. -/
  hSigVerify : ComputableInPolyTime
    (fun (pk, m, σ) => S.sigScheme.verify pk m σ)
    (encProd encPK (encProd (encEDHOCSignMsg encD encK) encSig)) encBool
  /-- Poly-time `hashTH2`. -/
  hHashTH2 : ComputableInPolyTime (fun (gY, m1) => S.hashTH2 gY m1)
    (encProd encG (encEDHOCMsg1 encG encCID encEAD)) encD
  /-- Poly-time `hashCtx2`. -/
  hHashCtx2 : ComputableInPolyTime (fun (cR, idR, th2, ead2) => S.hashCtx2 cR idR th2 ead2)
    (encHashCtx2In encCID encCred encD encEAD) encD
  /-- Poly-time `hashTH3`. -/
  hHashTH3 : ComputableInPolyTime (fun (th2, pt2) => S.hashTH3 th2 pt2)
    (encProd encD (encEDHOCPlaintext2 encCID encCred encSig encEAD)) encD
  /-- Poly-time `hashCtx3`. -/
  hHashCtx3 : ComputableInPolyTime (fun (idI, th3, ead3) => S.hashCtx3 idI th3 ead3)
    (encHashCtx3In encCred encD encEAD) encD
  /-- Poly-time `hashTH4`. -/
  hHashTH4 : ComputableInPolyTime (fun (th3, pt3) => S.hashTH4 th3 pt3)
    (encProd encD (encEDHOCPlaintext3 encCred encSig encEAD)) encD
  /-- Poly-time `extractDH`. -/
  hExtractDH : ComputableInPolyTime (fun (th2, z) => S.extractDH th2 z) (encProd encD encG) encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encEDHOCLabel encD)) encK
  /-- Poly-time `exportKey`. -/
  hExportKey : ComputableInPolyTime (fun (k, b) => S.exportKey k b) (encProd encK encBool) encK
  /-- Poly-time `mask2`. -/
  hMask2 : ComputableInPolyTime (fun (ks, pt2) => S.mask2 ks pt2)
    (encProd encK (encEDHOCPlaintext2 encCID encCred encSig encEAD))
    (encEDHOCPlaintext2 encCID encCred encSig encEAD)
  /-- Poly-time `aead3.encrypt`. -/
  hAead3Enc : ComputableInPolyTime
    (fun (k, pt3, ad, iv) => S.aead3.encrypt k pt3 ad iv)
    (encNonceCipherInput encK (encEDHOCPlaintext3 encCred encSig encEAD) encD encK) encCT3
  /-- Poly-time `aead3.decrypt`. -/
  hAead3Dec : ComputableInPolyTime
    (fun (k, ct3, ad, iv) => S.aead3.decrypt k ct3 ad iv)
    (encNonceCipherInput encK encCT3 encD encK)
    (encSilentOption (encEDHOCPlaintext3 encCred encSig encEAD))

section EDHOCSigmaCerts

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type}

private structure EDHOCSigmaStageArgs (G K PK SK : Type) where
  pkI : PK
  skI : SK
  pkR : PK
  skR : SK
  X : G
  Y : G
  prk2e : K
  optOverride : Option K

private enc_structure encEDHOCSigmaStageArgs (encG : G ↪ List Bool) (encK : K ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    EDHOCSigmaStageArgs G K PK SK where
  pkI : encPK, skI : encSK, pkR : encPK, skR : encSK, X : encG, Y : encG, prk2e : encK,
  optOverride : (encSilentOption encK)

variable {q : ℕ}

/-- Polynomial-time encoding of `EDHOCSigmaScheme.RespState` (file-local). -/
private enc_structure encEDHOCSigmaRespState (encExp : ZMod q ↪ List Bool)
    (encG : G ↪ List Bool) (encK : K ↪ List Bool) (encD : D ↪ List Bool)
    (encCID : CID ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCSigmaScheme.RespState (q := q) G K D CID Cred EAD where
  y : encExp, msg1 : (encEDHOCMsg1 encG encCID encEAD), th2 : encD, th3 : encD, ead2 : encEAD,
  prk3e2m : encK, k3 : encK, iv3 : encK

variable [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
  {S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3} {sampleExp : ProbComp (ZMod q)}
  (ctx : EDHOCSigmaEncCtx S sampleExp St₁ St₂ St₃)

/-- `EDHOCMsg1` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM1 := encEDHOCMsg1 ctx.encG ctx.encCID ctx.encEAD
/-- `EDHOCPlaintext2` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encPT2 := encEDHOCPlaintext2 ctx.encCID ctx.encCred ctx.encSig ctx.encEAD
/-- `EDHOCMsg2` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM2 := encEDHOCMsg2 ctx.encG ctx.encPT2
/-- `EDHOCMsg3` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM3 := encEDHOCMsg3 ctx.encCT3
/-- `EDHOCSignMsg` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encSMsg := encEDHOCSignMsg ctx.encD ctx.encK
/-- MITM phase-1 input encoding `(pkI, pkR, msg1)`. -/
abbrev EDHOCSigmaEncCtx.encP1In := encProd ctx.encPK (encProd ctx.encPK ctx.encM1)
/-- MITM phase-1 output encoding `(msg1, st₁)`. -/
abbrev EDHOCSigmaEncCtx.encP1Out := encProd ctx.encM1 ctx.encSt₁
/-- MITM phase-2 input encoding `(st₁, msg2)`. -/
abbrev EDHOCSigmaEncCtx.encP2In := encProd ctx.encSt₁ ctx.encM2
/-- MITM phase-2 output encoding `(msg2, st₂)`. -/
abbrev EDHOCSigmaEncCtx.encP2Out := encProd ctx.encM2 ctx.encSt₂
/-- MITM phase-3 input encoding `(st₂, optMsg3)`. -/
abbrev EDHOCSigmaEncCtx.encP3In := encProd ctx.encSt₂ (encSilentOption ctx.encM3)
/-- MITM phase-3 output encoding `(optMsg3, st₃)`. -/
abbrev EDHOCSigmaEncCtx.encP3Out := encProd (encSilentOption ctx.encM3) ctx.encSt₃
/-- Forward-secrecy `guess` input encoding `(st₃, skI, skR, optPrkOut)`. -/
abbrev EDHOCSigmaEncCtx.encGuessIn :=
  encProd ctx.encSt₃ (encProd ctx.encSK (encProd ctx.encSK (encSilentOption ctx.encK)))
/-- Forward-secrecy exporter `guess` input encoding `(st₃, skI, skR, optExporterKeys)`. -/
abbrev EDHOCSigmaEncCtx.encExporterGuessIn :=
  encProd ctx.encSt₃
    (encProd ctx.encSK (encProd ctx.encSK (encSilentOption (encProd ctx.encK ctx.encK))))
/-- Active-handshake view encoding `(st₃, skI, skR, accepted)`. -/
abbrev EDHOCSigmaEncCtx.encHandshakeView :=
  encProd ctx.encSt₃ (encProd ctx.encSK (encProd ctx.encSK encBool))
/-- `EDHOCMsg2Binding` pair encoding. -/
abbrev EDHOCSigmaEncCtx.encM2BindPair :=
  encProd (encEDHOCMsg2Binding ctx.encG ctx.encCID ctx.encCred ctx.encEAD)
    (encEDHOCMsg2Binding ctx.encG ctx.encCID ctx.encCred ctx.encEAD)
/-- `EDHOCMsg3Binding` pair encoding. -/
abbrev EDHOCSigmaEncCtx.encM3BindPair :=
  encProd (encEDHOCMsg3Binding ctx.encD ctx.encCred ctx.encEAD)
    (encEDHOCMsg3Binding ctx.encD ctx.encCred ctx.encEAD)

private theorem computable_edhocSigma_resp1WithSig
    (p : EDHOCSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (y, msg1, sig2) => S.resp1WithSig y p.cR p.idCredR p.ead2 msg1 sig2)
      (encProd ctx.encExp (encProd ctx.encM1 ctx.encSig))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD)) := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  unfold EDHOCSigmaScheme.resp1WithSig
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigma_resp1 (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encExp ctx.encM1))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD))
      fun (skR, y, msg1) => S.resp1 skR y p.cR p.idCredR p.ead2 msg1 := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hSigSign
  have := computable_edhocSigma_resp1WithSig ctx p
  unfold EDHOCSigmaScheme.resp1
  dsimp only
  realize_ppt

private theorem computable_edhocSigma_init2WithSig
    (p : EDHOCSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (pkR, x, msg1, msg2, sig3) =>
        S.init2WithSig pkR x p.idCredI p.ead3 msg1 msg2 sig3)
      (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 (encProd ctx.encM2 ctx.encSig))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD))) := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold EDHOCSigmaScheme.init2WithSig
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigma_init2 (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn
      (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)))
      fun (pkR, skI, x, msg1, msg2) => S.init2 pkR skI x p.idCredI p.ead3 msg1 msg2 := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hSigSign
  have := computable_edhocSigma_init2WithSig ctx p
  unfold EDHOCSigmaScheme.init2
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToRespSigForger`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToRespSigForger
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCSignMsg D K) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encSMsg (encProd opEncoding encBits))
    (decSig : List Bool → Sig) (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig)
    (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd ctx.encSMsg ctx.encSig) fun pkR =>
      c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.edhocSigmaToRespSigForger sampleExp p M pkR) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  have := computable_edhocSigma_resp1WithSig ctx p
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pkR => c.toWord (fun _ => maxReply) (fun _ => decSig)
      (S.edhocSigmaToRespSigForger sampleExp p M pkR)) = (fun pkR => do
        let (pkI, _) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let msg1I := S.init1 p.method p.suite x p.cI p.ead1
        let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
        let gY := y • S.g
        let th2R := S.hashTH2 gY msg1R
        let prk2eR := S.extractDH th2R (y • msg1R.gX)
        let ctx2R := S.hashCtx2 p.cR p.idCredR th2R p.ead2
        let mac2R := S.expand prk2eR .mac2 ctx2R
        let sig2 ← c.queryWord (fun _ => maxReply) (fun _ => decSig) ⟨.responder, ctx2R, mac2R⟩
        let (msg2R, _) := S.resp1WithSig y p.cR p.idCredR p.ead2 msg1R sig2
        let (msg2I, _) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
        let th2I := S.hashTH2 msg2I.gY msg1I
        let prk2eI := S.extractDH th2I (x • msg2I.gY)
        let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
        let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
        let mac2I := S.expand prk2eI .mac2 ctx2I
        return (⟨.responder, ctx2I, mac2I⟩, pt2I.sig2)) := by
    funext pkR
    simp only [EDHOCSigmaScheme.edhocSigmaToRespSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToInitSigForger`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToInitSigForger [Inhabited Sig]
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCSignMsg D K) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encSMsg (encProd opEncoding encBits))
    (decSig : List Bool → Sig) (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig)
    (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd ctx.encSMsg ctx.encSig) fun pkI =>
      c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.edhocSigmaToInitSigForger sampleExp p M pkI) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hAead3Dec
  have := ctx.hHashTH4
  have := ctx.hExportKey
  have := computable_edhocSigma_init2WithSig ctx p
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  let step : PK × ZMod q × EDHOCMsg1 G CID EAD ×
      EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) →
      FunctionOracleComp Op (Option (EDHOCMsg3 CT3)) := fun (pkR, x, msg1I, msg2I) =>
    let th2I := S.hashTH2 msg2I.gY msg1I
    let prk2eI := S.extractDH th2I (x • msg2I.gY)
    let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
    let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
    let mac2I := S.expand prk2eI .mac2 ctx2I
    if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then do
      let th3I := S.hashTH3 th2I pt2I
      let ctx3I := S.hashCtx3 p.idCredI th3I p.ead3
      let mac3I := S.expand prk2eI .mac3 ctx3I
      let sig3 ← c.queryWord (fun _ => maxReply) (fun _ => decSig) ⟨.initiator, ctx3I, mac3I⟩
      pure ((S.init2WithSig pkR x p.idCredI p.ead3 msg1I msg2I sig3).map Prod.fst)
    else pure none
  have hStep : IsOraclePPTOn
      (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2)))
      (encSilentOption ctx.encM3) step := by
    dsimp only [step]
    realize_ppt
  have heq : (fun pkI => c.toWord (fun _ => maxReply) (fun _ => decSig)
      (S.edhocSigmaToInitSigForger sampleExp p M pkI)) = (fun pkI => do
        let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let msg1I := S.init1 p.method p.suite x p.cI p.ead1
        let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
        let (msg2R, stR) ← ProbOracleComp.sample (S.resp1 skR y p.cR p.idCredR p.ead2 msg1R)
        let (msg2I, st₂) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
        let optMsg3I ← step (pkR, x, msg1I, msg2I)
        let (optMsg3R, _) ← ProbOracleComp.sample (M.phase3 st₂ optMsg3I)
        match optMsg3R with
        | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
        | some msg3R =>
          match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
          | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
          | some pt3R =>
            let ctx3R := S.hashCtx3 pt3R.idCredI stR.th3 pt3R.ead3
            let mac3R := S.expand stR.prk3e2m .mac3 ctx3R
            return (⟨.initiator, ctx3R, mac3R⟩, pt3R.sig3)) := by
    funext pkI
    simp only [EDHOCSigmaScheme.edhocSigmaToInitSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, step]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))))
    split_ifs
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample,
        bind_assoc, pure_bind]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun p₃ => ?_))
      rcases p₃ with ⟨_ | m3, _⟩
      · rfl
      · dsimp only
        cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, pure_bind]
      refine congrArg (Bind.bind _) (funext fun p₃ => ?_)
      rcases p₃ with ⟨_ | m3, _⟩
      · rfl
      · dsimp only
        cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl
  rw [heq]
  unfold EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToMsg2CRHF`**. -/
theorem isPPTOn_edhocSigmaToMsg2CRHF
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2) :
    IsPPTOn encUnit ctx.encM2BindPair fun _ => S.edhocSigmaToMsg2CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  unfold EDHOCSigmaScheme.edhocSigmaToMsg2CRHF EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToMsg3CRHF`**. -/
theorem isPPTOn_edhocSigmaToMsg3CRHF
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3) :
    IsPPTOn encUnit ctx.encM3BindPair fun _ => S.edhocSigmaToMsg3CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := isPPTOn_edhocSigma_init2 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  have := ctx.hAead3Dec
  unfold EDHOCSigmaScheme.edhocSigmaToMsg3CRHF EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigmaMatchedRunner_expand
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encEDHOCSigmaStageArgs ctx.encG ctx.encK ctx.encPK ctx.encSK) encBool
      fun a => S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride := by
  have := ctx.hHashTH2
  have := ctx.hExpand
  have := ctx.hHashCtx2
  have := ctx.hSigSign
  have := ctx.hMask2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  unfold EDHOCSigmaScheme.edhocSigmaMatchedRunner
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToDDH`**. -/
theorem isPPTOn_edhocSigmaToDDH
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z := by
  have := ctx.hSigKeyGen
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, X, Y, prk2e, none⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToDDHIdeal`**. -/
theorem isPPTOn_edhocSigmaToDDHIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z := by
  have := ctx.hSigKeyGen
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let uOut ← $ᵗ K
      let a : EDHOCSigmaStageArgs G K PK SK :=
        ⟨pkI, skI, pkR, skR, X, Y, prk2e, some uOut⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToPRK2eKDF`**. -/
theorem isPPTOn_edhocSigmaToPRK2eKDF
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool
      fun (xy, prk2e) => S.edhocSigmaToPRK2eKDF p A xy prk2e := by
  have := ctx.hSigKeyGen
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDF p A xy prk2e) = (fun (xy, prk2e) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, none⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToPRK2eKDFIdeal`**. -/
theorem isPPTOn_edhocSigmaToPRK2eKDFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool
      fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e) =
      (fun (xy, prk2e) => do
        let (pkI, skI) ← S.sigScheme.keyGen
        let (pkR, skR) ← S.sigScheme.keyGen
        let uOut ← $ᵗ K
        let a : EDHOCSigmaStageArgs G K PK SK :=
          ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, some uOut⟩
        S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
          (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRFAux`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRFAux
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hUnifK
  have := ctx.hHashTH2
  have := ctx.hHashCtx2
  have := ctx.hSigSign
  have := ctx.hMask2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A)) = (fun _ => do
        let (pkI, skI) ← ProbOracleComp.sample S.sigScheme.keyGen
        let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let X := x • S.g
        let Y := y • S.g
        let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
        let (msg1R, st₁) ← ProbOracleComp.sample (A.phase1 pkI pkR msg1I)
        if msg1R ≠ msg1I then return false
        else
          let th2 := S.hashTH2 Y msg1I
          let ks2 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.keystream2, th2)
          let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
          let mac2R ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2R)
          let sig2 ← ProbOracleComp.sample (S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩)
          let pt2R : EDHOCPlaintext2 CID Cred Sig EAD := ⟨p.cR, p.idCredR, sig2, p.ead2⟩
          let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) := ⟨Y, S.mask2 ks2 pt2R⟩
          let (msg2I, st₂) ← ProbOracleComp.sample (A.phase2 st₁ msg2R)
          if msg2I.gY ≠ Y then return false
          else
            let pt2I := S.mask2 ks2 msg2I.ciphertext2
            let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
            let mac2I ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2I)
            if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
              let th3 := S.hashTH3 th2 pt2I
              let k3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.k3, th3)
              let iv3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.iv3, th3)
              let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
              let mac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
              let sig3 ← ProbOracleComp.sample (S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩)
              let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
              let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
              let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ (some ⟨ct3⟩))
              if ideal then
                let uOut ← ProbOracleComp.sample ($ᵗ K)
                ProbOracleComp.sample (A.guess st₃ skI skR (some uOut))
              else
                let th4 := S.hashTH4 th3 pt3
                let prkOut ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.prkOut, th4)
                ProbOracleComp.sample (A.guess st₃ skI skR (some prkOut))
            else
              let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ none)
              ProbOracleComp.sample (A.guess st₃ skI skR none)) := by
    funext _
    cases ideal <;>
    · simp only [EDHOCSigmaScheme.edhocSigmaToPRK2ePRFAux, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => ?_)))))
      split_ifs
      · rfl
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample]
        refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))
        split_ifs
        · rfl
        · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query]
          refine congrArg (Bind.bind _) (funext fun _ => ?_)
          split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
            OracleCodec.toWord_sample]
  rw [heq]
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRF
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.edhocSigmaToPRK2ePRF sampleExp p A) :=
  isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx false p A hP1 hP2 hP3 hGuess opEncoding c hEncQ
    decK hDecK maxReply

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRFIdeal`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A) :=
  isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx true p A hP1 hP2 hP3 hGuess opEncoding c hEncQ
    decK hDecK maxReply

/-- **Strict-PPT certificate for `(edhocSigmaExporterToKeyInd A).guess`**. -/
theorem isPPTOn_edhocSigmaExporterToKeyInd
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encExporterGuessIn encBool
      fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) =>
      (S.edhocSigmaExporterToKeyInd A).guess st₃ skI skR o := by
  have := ctx.hExpand
  have := ctx.hExportKey
  unfold EDHOCSigmaScheme.edhocSigmaExporterToKeyInd
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaExporterPostCont`**. -/
theorem isPPTOn_edhocSigmaExporterPostCont
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encExporterGuessIn encBool
      fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encExporterContIn ctx.encHandshakeView ctx.encK) encBool
      fun (view, ms, salt) => EDHOCSigmaScheme.edhocSigmaExporterPostCont A view ms salt := by
  unfold EDHOCSigmaScheme.edhocSigmaExporterPostCont
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaHandshakeView`**. -/
theorem isPPTOn_edhocSigmaHandshakeView
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3) :
    IsPPTOn encCaller ctx.encHandshakeView fun _ =>
      S.edhocSigmaHandshakeView sampleExp p Madv := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := isPPTOn_edhocSigma_init2 ctx p
  unfold EDHOCSigmaScheme.edhocSigmaHandshakeView EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaHandshakeSample`** used in stateful EDHOC SIGMA-I →
Group OSCORE exporter composition. -/
theorem isPPTOn_edhocSigmaHandshakeSample
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3) :
    IsPPTOn encUnit (encSilentOption (encProd ctx.encSt₃ (encProd ctx.encSK ctx.encSK)))
      fun _ => edhocSigmaHandshakeSample S sampleExp p Madv := by
  have := isPPTOn_edhocSigmaHandshakeView (encCaller := encUnit) ctx p Madv hP1 hP2 hP3
  unfold edhocSigmaHandshakeSample
  realize_ppt

end EDHOCSigmaCerts

end Cslib.Crypto.Protocols.IoT
