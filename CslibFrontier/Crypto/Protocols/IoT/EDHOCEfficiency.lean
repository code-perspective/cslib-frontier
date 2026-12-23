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
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
import CslibFrontier.Tactic.RealizePPT

/-!
# Realizability Helpers and Uniform Family PPT Certificates for RFC 9528 EDHOC SIGMA-I

This module provides two distinct layers of efficiency statements for
`CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity`:

1. **Fixed-parameter realizability helpers** (`fixedParam_isPPTOn_*`,
   `fixedParam_isOraclePPTOn_*`, over `EDHOCSigmaEncCtx`): hold for a single fixed scheme, group,
   key space, digest space, session parameters `p`, adversary, and constant `maxReply`. They do
   **not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|`, and on `encUnit` or
   finite input domains collapse to a constant clock certifying fair-coin realizability only.
2. **Uniform security-parameter-indexed family PPT certificates**
   (`isPPT_edhocExporterKDFDist_family`, `isOraclePPTOn_edhocExporterToPRF_family`,
   `EDHOCSigmaFamilyEncCtx`, `isPPT_edhocSigmaToDDH_family`,
   `isPPT_edhocSigmaToPRK2eKDF_family`, `isPPT_edhocSigmaToMsg2CRHF_family`): index scheme, group
   (`F : PrimeOrderGroupFamily`), session parameters, exponent sampler (`F.sampleExp n d`),
   adversary, and reply bound by the unary security parameter `1^n` (`encUnary`) and group
   description (`F.encDesc`) so a single uniform strict-PPT machine covers all `n`, matching
   `KeyDerivation.Distinguisher.IsPPT` and `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`.

Companion `AuthKEM-EDHOC`, RFC 10021 Group OSCORE, and exporter-composition helpers live in
`CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive realizability context for `EDHOCSigmaScheme`.
* `Cslib.Crypto.Protocols.IoT.edhocExporterKDFDistFamily`,
  `Cslib.Crypto.Protocols.IoT.edhocExporterToPRFFamily`: security-parameter-indexed exporter-tail
  reduction families.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFamilyEncCtx`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaGroupPair`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFamilyMsg2BindPair`: uniform `PrimeOrderGroupFamily`-indexed
  EDHOC SIGMA-I context and dependent input/output encodings.

## Main results

* Fixed-parameter exporter-tail realizability helpers: `fixedParam_isPPTOn_edhocExporterKDFDist`,
  `fixedParam_isOraclePPTOn_edhocExporterToPRF`.
* Fixed-parameter EDHOC SIGMA-I realizability helpers:
  `fixedParam_isOraclePPTOn_edhocSigmaToRespSigForger`,
  `fixedParam_isOraclePPTOn_edhocSigmaToInitSigForger`,
  `fixedParam_isPPTOn_edhocSigmaToMsg2CRHF`, `fixedParam_isPPTOn_edhocSigmaToMsg3CRHF`,
  `fixedParam_isPPTOn_edhocSigmaToDDH`, `fixedParam_isPPTOn_edhocSigmaToDDHIdeal`,
  `fixedParam_isPPTOn_edhocSigmaToPRK2eKDF`, `fixedParam_isPPTOn_edhocSigmaToPRK2eKDFIdeal`,
  `fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux`,
  `fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRF`,
  `fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal`,
  `fixedParam_isPPTOn_edhocSigmaExporterToKeyInd`, `fixedParam_isPPTOn_edhocSigmaHandshakeView`,
  `fixedParam_isPPTOn_edhocSigmaExporterPostCont`, `fixedParam_isPPTOn_edhocSigmaHandshakeSample`.
* Uniform `encUnary`-indexed family PPT certificates: `isPPT_edhocExporterKDFDist_family`,
  `isOraclePPTOn_edhocExporterToPRF_family`, `isPPT_edhocSigmaToDDH_family`,
  `isPPT_edhocSigmaToPRK2eKDF_family`, `isPPT_edhocSigmaToMsg2CRHF_family`.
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

/-- Framed pair encoding of exported OSCORE keys `(ms, salt)` (without `PRK_out`). -/
abbrev encKeyPair (encK : K ↪ List Bool) : (K × K) ↪ List Bool :=
  encProd encK encK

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

/-- Framed encoding of an exporter-tail continuation input `(v, ms, salt)` (without `PRK_out`). -/
abbrev encExporterContIn {V : Type} (encV : V ↪ List Bool) (encK : K ↪ List Bool) :
    (V × K × K) ↪ List Bool :=
  encProd encV (encKeyPair encK)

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

/-- Polynomial-time encoding of `EDHOCSessionParams`. -/
enc_structure encEDHOCSessionParams (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCSessionParams CID Cred EAD where
  method : encNat, suite : encNat, cI : encCID, cR : encCID, idCredI : encCred, idCredR : encCred,
  ead1 : encEAD, ead2 : encEAD, ead3 : encEAD

end EDHOCEncodings

/-! ### 2. Fixed-Parameter Exporter-Tail Realizability Helpers -/

section ExporterTailCerts

variable {V K : Type}

/-- Fixed-parameter realizability helper for `edhocExporterKDFDist` (with `info := fun _ => ()`).
Holds for fixed `exportKey`, `sampleV`, `cont`, and `K`; does **not** bound runtime uniformly in
`log |K|` (use `isPPT_edhocExporterKDFDist_family` for a uniform `encUnary`-indexed certificate). -/
theorem fixedParam_isPPTOn_edhocExporterKDFDist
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

/-- Fixed-parameter realizability helper for `edhocExporterToPRF` via `OracleCodec.toWord`.
Holds for fixed `sampleV`, `cont`, `K`, and constant `maxReply`; on `encUnit` it collapses to a
constant clock and does **not** bound runtime uniformly in `log |K|` or `maxReply` (use
`isOraclePPTOn_edhocExporterToPRF_family` for a uniform `encUnary`-indexed certificate). -/
theorem fixedParam_isOraclePPTOn_edhocExporterToPRF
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

/-! ### 3. Fixed-Parameter RFC 9528 EDHOC SIGMA-I Realizability Helpers -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive realizability context for a single
fixed `EDHOCSigmaScheme`. Does **not** parameterize runtime uniformly in `log q`, `log |K|`,
`log |D|`, or session parameters (see `EDHOCSigmaFamilyEncCtx` for uniform `encUnary`-indexed
families). -/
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
  /-- Fixed-parameter fair-coin realizability of `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Fixed-parameter fair-coin realizability of uniform key sampling. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Fixed-parameter fair-coin realizability of signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) fun _ => S.sigScheme.keyGen
  /-- Poly-time signing algorithm for fixed scheme parameters. -/
  hSigSign : IsPPTOn (encProd encSK (encEDHOCSignMsg encD encK)) encSig
    fun (sk, m) => S.sigScheme.sign sk m
  /-- Poly-time signature verification for fixed scheme parameters. -/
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
/-- Forward-secrecy `PRK_out` `guess` input encoding `(st₃, skI, skR, optPrkOut)`. -/
abbrev EDHOCSigmaEncCtx.encGuessIn :=
  encProd ctx.encSt₃ (encProd ctx.encSK (encProd ctx.encSK (encSilentOption ctx.encK)))
/-- Forward-secrecy exporter `guess` input encoding `(st₃, skI, skR, optExporterKeys)`. -/
abbrev EDHOCSigmaEncCtx.encExporterGuessIn :=
  encProd ctx.encSt₃
    (encProd ctx.encSK (encProd ctx.encSK (encSilentOption (encKeyPair ctx.encK))))
/-- Handshake view encoding `(st₃, skI, skR, accepted)`. -/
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
  have := ctx.hSmul; have := ctx.hHashTH2; have := ctx.hExtractDH
  have := ctx.hExpand; have := ctx.hMask2; have := ctx.hHashTH3
  unfold EDHOCSigmaScheme.resp1WithSig; dsimp only; realize_ppt

private theorem isPPTOn_edhocSigma_resp1 (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encExp ctx.encM1))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD))
      fun (skR, y, msg1) => S.resp1 skR y p.cR p.idCredR p.ead2 msg1 := by
  have := ctx.hSmul; have := ctx.hHashTH2; have := ctx.hExtractDH
  have := ctx.hHashCtx2; have := ctx.hExpand; have := ctx.hSigSign
  have := computable_edhocSigma_resp1WithSig ctx p
  unfold EDHOCSigmaScheme.resp1; dsimp only; realize_ppt

private theorem computable_edhocSigma_init2WithSig
    (p : EDHOCSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (pkR, x, msg1, msg2, sig3) =>
        S.init2WithSig pkR x p.idCredI p.ead3 msg1 msg2 sig3)
      (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 (encProd ctx.encM2 ctx.encSig))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD))) := by
  have := ctx.hSmul; have := ctx.hHashTH2; have := ctx.hExtractDH
  have := ctx.hExpand; have := ctx.hMask2; have := ctx.hHashCtx2
  have := ctx.hSigVerify; have := ctx.hHashTH3; have := ctx.hAead3Enc
  have := ctx.hHashTH4; have := ctx.hExportKey
  unfold EDHOCSigmaScheme.init2WithSig; dsimp only; realize_ppt

private theorem isPPTOn_edhocSigma_init2 (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn
      (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)))
      fun (pkR, skI, x, msg1, msg2) => S.init2 pkR skI x p.idCredI p.ead3 msg1 msg2 := by
  have := ctx.hSmul; have := ctx.hHashTH2; have := ctx.hExtractDH
  have := ctx.hExpand; have := ctx.hMask2; have := ctx.hHashCtx2
  have := ctx.hSigVerify; have := ctx.hHashTH3; have := ctx.hHashCtx3
  have := ctx.hSigSign; have := computable_edhocSigma_init2WithSig ctx p
  unfold EDHOCSigmaScheme.init2; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToRespSigForger` via
`OracleCodec.toWord`. Does **not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, `|p|`,
or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToRespSigForger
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
  have ⟨_, _, _, _, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hSigKeyGen, ctx.hSampleExp, ctx.hSmul, ctx.hHashTH2, ctx.hExtractDH, ctx.hHashCtx2,
      ctx.hExpand, ctx.hMask2, ctx.hHashTH3⟩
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

/-- Fixed-parameter realizability helper for `edhocSigmaToInitSigForger` via
`OracleCodec.toWord`. Does **not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, `|p|`,
or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToInitSigForger [Inhabited Sig]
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
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hSigKeyGen, ctx.hSampleExp, ctx.hSmul, ctx.hHashTH2, ctx.hExtractDH, ctx.hExpand,
      ctx.hMask2, ctx.hHashCtx2, ctx.hSigVerify, ctx.hHashTH3, ctx.hHashCtx3, ctx.hAead3Enc,
      ctx.hAead3Dec, ctx.hHashTH4, ctx.hExportKey⟩
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := computable_edhocSigma_init2WithSig ctx p
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  let step : PK × ZMod q × EDHOCMsg1 G CID EAD × EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) →
      FunctionOracleComp Op (Option (EDHOCMsg3 CT3)) := fun (pkR, x, msg1I, msg2I) =>
    let th2I := S.hashTH2 msg2I.gY msg1I
    let prk2eI := S.extractDH th2I (x • msg2I.gY)
    let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
    let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
    if S.sigScheme.verify pkR ⟨.responder, ctx2I, S.expand prk2eI .mac2 ctx2I⟩ pt2I.sig2 then do
      let th3I := S.hashTH3 th2I pt2I
      let ctx3I := S.hashCtx3 p.idCredI th3I p.ead3
      let sig3 ← c.queryWord (fun _ => maxReply) (fun _ => decSig)
        ⟨.initiator, ctx3I, S.expand prk2eI .mac3 ctx3I⟩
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
            return (⟨.initiator, ctx3R, S.expand stR.prk3e2m .mac3 ctx3R⟩, pt3R.sig3)) := by
    funext pkI
    simp only [EDHOCSigmaScheme.edhocSigmaToInitSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, step]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))))
    split_ifs
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample,
        bind_assoc, pure_bind]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun
        | ⟨none, _⟩ => rfl
        | ⟨some m3, _⟩ => by
            dsimp only
            cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl))
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, pure_bind]
      refine congrArg (Bind.bind _) (funext fun
        | ⟨none, _⟩ => rfl
        | ⟨some m3, _⟩ => by
            dsimp only
            cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl)
  rw [heq]
  unfold EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToMsg2CRHF`. On `encUnit` this certifies
finite-support fair-coin realizability only (constant clock) and does **not** bound runtime
uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see `isPPT_edhocSigmaToMsg2CRHF_family`). -/
theorem fixedParam_isPPTOn_edhocSigmaToMsg2CRHF
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2) :
    IsPPTOn encUnit ctx.encM2BindPair fun _ => S.edhocSigmaToMsg2CRHF sampleExp p M := by
  have := ctx.hSigKeyGen; have := ctx.hSampleExp; have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := ctx.hHashTH2; have := ctx.hExtractDH; have := ctx.hExpand; have := ctx.hMask2
  unfold EDHOCSigmaScheme.edhocSigmaToMsg2CRHF EDHOCSigmaScheme.init1; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToMsg3CRHF`. On `encUnit` this certifies
finite-support fair-coin realizability only (constant clock) and does **not** bound runtime
uniformly in `log q`, `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_edhocSigmaToMsg3CRHF
    (p : EDHOCSessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3) :
    IsPPTOn encUnit ctx.encM3BindPair fun _ => S.edhocSigmaToMsg3CRHF sampleExp p M := by
  have := ctx.hSigKeyGen; have := ctx.hSampleExp; have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p; have := isPPTOn_edhocSigma_init2 ctx p
  have := ctx.hHashTH2; have := ctx.hExtractDH; have := ctx.hExpand
  have := ctx.hMask2; have := ctx.hHashTH3; have := ctx.hAead3Dec
  unfold EDHOCSigmaScheme.edhocSigmaToMsg3CRHF EDHOCSigmaScheme.init1; dsimp only; realize_ppt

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
  have := ctx.hHashTH2; have := ctx.hExpand; have := ctx.hHashCtx2
  have := ctx.hSigSign; have := ctx.hMask2; have := ctx.hSigVerify
  have := ctx.hHashTH3; have := ctx.hHashCtx3; have := ctx.hAead3Enc
  have := ctx.hHashTH4
  unfold EDHOCSigmaScheme.edhocSigmaMatchedRunner; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToDDH` (`PRK_out` game). Does **not** bound
runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see `isPPT_edhocSigmaToDDH_family`
for the uniform `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT` certificate). -/
theorem fixedParam_isPPTOn_edhocSigmaToDDH
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z := by
  have := ctx.hSigKeyGen; have := ctx.hHashTH2; have := ctx.hExtractDH
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, X, Y, prk2e, none⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToDDHIdeal` (`PRK_out` game). Does **not**
bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_edhocSigmaToDDHIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z := by
  have := ctx.hSigKeyGen; have := ctx.hHashTH2; have := ctx.hExtractDH; have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let uOut ← $ᵗ K
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, X, Y, prk2e, some uOut⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2eKDF` (`PRK_out` game). Does **not**
bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see
`isPPT_edhocSigmaToPRK2eKDF_family` for a uniform `KeyDerivation.Distinguisher.IsPPT` certificate).
-/
theorem fixedParam_isPPTOn_edhocSigmaToPRK2eKDF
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
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2eKDFIdeal` (`PRK_out` game). Does
**not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_edhocSigmaToPRK2eKDFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool
      fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e := by
  have := ctx.hSigKeyGen; have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e) =
      (fun (xy, prk2e) => do
        let (pkI, skI) ← S.sigScheme.keyGen
        let (pkR, skR) ← S.sigScheme.keyGen
        let uOut ← $ᵗ K
        let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, some uOut⟩
        S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
          (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRFAux` via `OracleCodec.toWord`.
On `encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in
`log q`, `log |K|`, `log |D|`, `|p|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux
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
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hSigKeyGen, ctx.hSampleExp, ctx.hSmul, ctx.hUnifK, ctx.hHashTH2, ctx.hHashCtx2,
      ctx.hSigSign, ctx.hMask2, ctx.hSigVerify, ctx.hHashTH3, ctx.hHashCtx3, ctx.hAead3Enc,
      ctx.hHashTH4⟩
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A)) = (fun _ => do
        let (pkI, skI) ← ProbOracleComp.sample S.sigScheme.keyGen
        let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, x • S.g, p.cI, p.ead1⟩
        let (msg1R, st₁) ← ProbOracleComp.sample (A.phase1 pkI pkR msg1I)
        if msg1R ≠ msg1I then return false else
          let Y := y • S.g
          let th2 := S.hashTH2 Y msg1I
          let ks2 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.keystream2, th2)
          let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
          let mac2R ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2R)
          let sig2 ← ProbOracleComp.sample (S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩)
          let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) :=
            ⟨Y, S.mask2 ks2 ⟨p.cR, p.idCredR, sig2, p.ead2⟩⟩
          let (msg2I, st₂) ← ProbOracleComp.sample (A.phase2 st₁ msg2R)
          if msg2I.gY ≠ Y then return false else
            let pt2I := S.mask2 ks2 msg2I.ciphertext2
            let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
            let mac2I ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2I)
            if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
              let th3 := S.hashTH3 th2 pt2I
              let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
              let k3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.k3, th3)
              let iv3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.iv3, th3)
              let mac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
              let sig3 ← ProbOracleComp.sample (S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩)
              let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
              let (_, st₃) ← ProbOracleComp.sample
                (A.phase3 st₂ (some ⟨S.aead3.encrypt k3 pt3 th3 iv3⟩))
              if ideal then
                ProbOracleComp.sample ($ᵗ K) >>= fun uOut =>
                  ProbOracleComp.sample (A.guess st₃ skI skR (some uOut))
              else
                c.queryWord (fun _ => maxReply) (fun _ => decK) (.prkOut, S.hashTH4 th3 pt3) >>=
                  fun prkOut => ProbOracleComp.sample (A.guess st₃ skI skR (some prkOut))
            else
              ProbOracleComp.sample (A.phase3 st₂ none) >>= fun (_, st₃) =>
                ProbOracleComp.sample (A.guess st₃ skI skR none)) := by
    funext _
    cases ideal <;>
    · simp only [EDHOCSigmaScheme.edhocSigmaToPRK2ePRFAux, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => by
            split_ifs
            · rfl
            simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
              OracleCodec.toWord_sample]
            refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
              congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => by
                split_ifs
                · rfl
                simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query]
                exact congrArg (Bind.bind _) (funext fun _ => by
                  split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
                    OracleCodec.toWord_sample]))))))))))
  rw [heq]
  dsimp only
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRF` via `OracleCodec.toWord`.
On `encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in
`log q`, `log |K|`, `log |D|`, `|p|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRF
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
  fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx false p A hP1 hP2 hP3 hGuess opEncoding c
    hEncQ decK hDecK maxReply

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRFIdeal` via `OracleCodec.toWord`.
On `encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in
`log q`, `log |K|`, `log |D|`, `|p|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal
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
  fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx true p A hP1 hP2 hP3 hGuess opEncoding c
    hEncQ decK hDecK maxReply

/-- Fixed-parameter realizability helper for `(edhocSigmaExporterToKeyInd A).guess`. Does **not**
bound runtime uniformly in `log |K|` or `log |D|`. -/
theorem fixedParam_isPPTOn_edhocSigmaExporterToKeyInd
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encExporterGuessIn encBool
      fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) =>
      (S.edhocSigmaExporterToKeyInd A).guess st₃ skI skR o := by
  have := ctx.hExpand; have := ctx.hExportKey
  unfold EDHOCSigmaScheme.edhocSigmaExporterToKeyInd; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaHandshakeView`. On `encUnit` this collapses
to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or
`|p|`. -/
theorem fixedParam_isPPTOn_edhocSigmaHandshakeView
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3) :
    IsPPTOn encUnit ctx.encHandshakeView fun _ => S.edhocSigmaHandshakeView sampleExp p Madv := by
  have := ctx.hSigKeyGen; have := ctx.hSampleExp; have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p; have := isPPTOn_edhocSigma_init2 ctx p
  unfold EDHOCSigmaScheme.edhocSigmaHandshakeView EDHOCSigmaScheme.init1; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaExporterPostCont`. Does **not** bound
runtime uniformly in `log |K|`. -/
theorem fixedParam_isPPTOn_edhocSigmaExporterPostCont
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encExporterGuessIn encBool
      fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encExporterContIn ctx.encHandshakeView ctx.encK) encBool
      fun (view, ms, salt) => EDHOCSigmaScheme.edhocSigmaExporterPostCont A view ms salt := by
  unfold EDHOCSigmaScheme.edhocSigmaExporterPostCont; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaHandshakeSample`. On `encUnit` this
collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`,
`log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_edhocSigmaHandshakeSample
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3) :
    IsPPTOn encUnit (encSilentOption (encProd ctx.encSt₃ (encProd ctx.encSK ctx.encSK)))
      fun _ => edhocSigmaHandshakeSample S sampleExp p Madv := by
  have := ctx.hSigKeyGen; have := ctx.hSampleExp; have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p; have := isPPTOn_edhocSigma_init2 ctx p
  unfold edhocSigmaHandshakeSample EDHOCSigmaScheme.init1; dsimp only; realize_ppt

end EDHOCSigmaCerts

/-! ### 4. Uniform Security-Parameter-Indexed Family PPT Certificates -/

section UniformExporterFamilyCerts

variable {V K : Type}

/-- Security-parameter-indexed exporter-tail KDF distinguisher family (`info := fun _ => ()`),
matching `KeyDerivation.Distinguisher Unit K`. -/
@[expose] def edhocExporterKDFDistFamily (exportKey : ℕ → K → Bool → K)
    (sampleV : ℕ → ProbComp V) (cont : ℕ → V → K → K → ProbComp Bool) :
    KeyDerivation.Distinguisher Unit K :=
  fun n u prkExp => edhocExporterKDFDist (exportKey n) (sampleV n) (cont n) u prkExp

/-- Security-parameter-indexed exporter-tail 2-query PRF distinguisher family. -/
@[expose] def edhocExporterToPRFFamily (sampleV : ℕ → ProbComp V)
    (cont : ℕ → V → K → K → ProbComp Bool) (n : ℕ) :
    PRF.Adversary Bool K :=
  edhocExporterToPRF (sampleV n) (cont n)

/-- **Uniform strict-PPT certificate for `edhocExporterKDFDistFamily`:** one uniform strict-PPT
machine taking `(1^n, (), prkExp)` via `encUnary` certifies `KeyDerivation.Distinguisher.IsPPT`,
allowing key lengths and view samplers to grow polynomially in `n`. -/
theorem isPPT_edhocExporterKDFDist_family
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (exportKey : ℕ → K → Bool → K)
    (hExport : ComputableInPolyTime (fun p : ℕ × K × Bool => exportKey p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encK encBool)) encK)
    (sampleV : ℕ → ProbComp V) (hSampleV : IsPPTOn encUnary encV sampleV)
    (cont : ℕ → V → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encProd encUnary (encExporterContIn encV encK)) encBool
      fun (n, v, ms, salt) => cont n v ms salt) :
    KeyDerivation.Distinguisher.IsPPT encUnit encK
      (edhocExporterKDFDistFamily exportKey sampleV cont) := by
  unfold KeyDerivation.Distinguisher.IsPPT edhocExporterKDFDistFamily edhocExporterKDFDist
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `edhocExporterToPRFFamily`:** one uniform strict
oracle-PPT machine taking `1^n` via `encUnary` covers all security parameters `n` with
polynomially growing `maxReply n` and `decK n`. -/
theorem isOraclePPTOn_edhocExporterToPRF_family
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (sampleV : ℕ → ProbComp V) (hSampleV : IsPPTOn encUnary encV sampleV)
    (cont : ℕ → V → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encProd encUnary (encExporterContIn encV encK)) encBool
      fun (n, v, ms, salt) => cont n v ms salt)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op Bool fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery encBool (encProd opEncoding encBits))
    (decK : ℕ → List Bool → K)
    (hDecK : ComputableInPolyTime (fun p : ℕ × List Bool => decK p.1 p.2)
      (encProd encUnary encBits) encK)
    (maxReply : ℕ → ℕ) (hMaxReply : ComputableInPolyTime maxReply encUnary encUnary) :
    IsOraclePPTOn encUnary encBool fun n =>
      c.toWord (fun _ => maxReply n) (fun _ => decK n)
        (edhocExporterToPRFFamily sampleV cont n) := by
  have hQ : IsOraclePPTOn (encProd encUnary encBool) encK fun p =>
      c.queryWord (fun _ => maxReply p.1) (fun _ => decK p.1) p.2 :=
    (IsOraclePPTOn.query_take_with
      (hEncQ.comp (.snd encUnary encBool)).fst'
      (hEncQ.comp (.snd encUnary encBool)).snd'
      (hMaxReply.comp (.fst encUnary encBool))).map_with
      (f := fun (p : ℕ × Bool) w => decK p.1 w) (by realize_ppt)
  have heq : (fun n : ℕ => c.toWord (fun _ => maxReply n) (fun _ => decK n)
      (edhocExporterToPRFFamily sampleV cont n)) = (fun n => do
        let v ← ProbOracleComp.sample (sampleV n)
        let ms ← c.queryWord (fun _ => maxReply n) (fun _ => decK n) false
        let salt ← c.queryWord (fun _ => maxReply n) (fun _ => decK n) true
        ProbOracleComp.sample (cont n v ms salt)) := by
    funext n
    simp only [edhocExporterToPRFFamily, edhocExporterToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]; realize_ppt

end UniformExporterFamilyCerts

section UniformEDHOCSigmaFamily

/-- Group-descriptor-tagged pair `(d, X, Y)` over `F : PrimeOrderGroupFamily`, serving as the
public side-information type for uniform `KeyDerivation.Distinguisher.IsPPT` over `PRK_2e`. -/
structure EDHOCSigmaGroupPair (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  desc : F.Desc
  /-- Initiator ephemeral public key `X = x • g`. -/
  leftPublic : F.Carrier desc
  /-- Responder ephemeral public key `Y = y • g`. -/
  rightPublic : F.Carrier desc

/-- Uniform encoding of `EDHOCSigmaGroupPair F` via `F.encDesc` and `F.encode`. -/
enc_structure encEDHOCSigmaGroupPair (F : PrimeOrderGroupFamily) : EDHOCSigmaGroupPair F where
  desc : F.encDesc,
  leftPublic : (F.encode desc) using (F.encode_injective desc),
  rightPublic : (F.encode desc) using (F.encode_injective desc)

/-- Word-level encoding of `EDHOCMsg1` over a group family element. -/
@[expose] def encodeFamilyMsg1 (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : EDHOCMsg1 (F.Carrier d) (List Bool) (List Bool)) :
    EDHOCMsg1 (List Bool) (List Bool) (List Bool) :=
  ⟨m.method, m.suite, F.encode d m.gX, m.cI, m.ead1⟩

/-- Word-level encoding of `EDHOCMsg2` over a group family element. -/
@[expose] def encodeFamilyMsg2 (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : EDHOCMsg2 (F.Carrier d)
      (EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool))) :
    EDHOCMsg2 (List Bool) (EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool)) :=
  ⟨F.encode d m.gY, m.ciphertext2⟩

/-- Word-level encoding of `EDHOCMsg2Binding` over a group family element. -/
@[expose] def encodeFamilyMsg2Binding (F : PrimeOrderGroupFamily) (d : F.Desc)
    (b : EDHOCMsg2Binding (F.Carrier d) (List Bool) (List Bool) (List Bool)) :
    EDHOCMsg2Binding (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨F.encode d b.gY, encodeFamilyMsg1 F d b.msg1, b.cR, b.idCredR, b.ead2⟩

theorem encodeFamilyMsg1_injective (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Function.Injective (encodeFamilyMsg1 F d) := by
  rintro ⟨m1, s1, g1, c1, e1⟩ ⟨m2, s2, g2, c2, e2⟩ h
  simp only [encodeFamilyMsg1, EDHOCMsg1.mk.injEq] at h
  obtain ⟨rfl, rfl, hg, rfl, rfl⟩ := h
  exact congrArg (EDHOCMsg1.mk _ _ · _ _) (F.encode_injective d hg)

theorem encodeFamilyMsg2Binding_injective (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Function.Injective (encodeFamilyMsg2Binding F d) := by
  rintro ⟨y1, m1, c1, id1, e1⟩ ⟨y2, m2, c2, id2, e2⟩ h
  simp only [encodeFamilyMsg2Binding, EDHOCMsg2Binding.mk.injEq] at h
  obtain ⟨hy, hm, rfl, rfl, rfl⟩ := h
  rw [F.encode_injective d hy, encodeFamilyMsg1_injective F d hm]

/-- Group-descriptor-tagged pair of `EDHOCMsg2Binding` values over `F : PrimeOrderGroupFamily`,
serving as the output type of the uniform CRHF collision-finder reduction. -/
structure EDHOCSigmaFamilyMsg2BindPair (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  desc : F.Desc
  /-- First binding tuple (Initiator view). -/
  left : EDHOCMsg2Binding (F.Carrier desc) (List Bool) (List Bool) (List Bool)
  /-- Second binding tuple (Responder view). -/
  right : EDHOCMsg2Binding (F.Carrier desc) (List Bool) (List Bool) (List Bool)

/-- Bitstring encoding of `EDHOCMsg2Binding` over a group family element. -/
@[expose] def encodeFamilyMsg2BindingWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (b : EDHOCMsg2Binding (F.Carrier d) (List Bool) (List Bool) (List Bool)) : List Bool :=
  encEDHOCMsg2Binding encBits encBits encBits encBits (encodeFamilyMsg2Binding F d b)

theorem encodeFamilyMsg2BindingWord_injective (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Function.Injective (encodeFamilyMsg2BindingWord F d) :=
  fun _ _ h => encodeFamilyMsg2Binding_injective F d
    ((encEDHOCMsg2Binding encBits encBits encBits encBits).injective h)

/-- Uniform encoding of `EDHOCSigmaFamilyMsg2BindPair F`. -/
enc_structure encEDHOCSigmaFamilyMsg2BindPair (F : PrimeOrderGroupFamily) :
    EDHOCSigmaFamilyMsg2BindPair F where
  desc : F.encDesc,
  left : (encodeFamilyMsg2BindingWord F desc) using (encodeFamilyMsg2BindingWord_injective F desc),
  right : (encodeFamilyMsg2BindingWord F desc) using (encodeFamilyMsg2BindingWord_injective F desc)

/-- Uniform `encUnary`- and `PrimeOrderGroupFamily`-indexed EDHOC SIGMA-I context.
Every primitive takes `(1^n, d, ...)` encoded via `encProd encUnary F.encDesc`, with all byte/bit
objects (`K`, `D`, `CID`, `Cred`, `EAD`, `PK`, `SK`, `Sig`, `CT3`) living in `List Bool` so key,
digest, and group sizes can grow polynomially with the security parameter `n`. -/
structure EDHOCSigmaFamilyEncCtx (F : PrimeOrderGroupFamily)
    (S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)) where
  /-- Each scheme uses the family's generator `F.generator d`. -/
  hg : ∀ n d, (S n d).g = F.generator d
  /-- Session parameters are computable uniformly in `(1^n, d)`. -/
  hParams : ComputableInPolyTime (fun x : ℕ × F.Desc => p x.1 x.2)
    (encProd encUnary F.encDesc) (encEDHOCSessionParams encBits encBits encBits)
  /-- Uniform strict-PPT signature key generation in `(1^n, d)`. -/
  hSigKeyGen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
    fun x => (S x.1 x.2).sigScheme.keyGen
  /-- Uniform strict-PPT signing in `(1^n, d, sk, m)`. -/
  hSigSign : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encProd encBits (encEDHOCSignMsg encBits encBits)))
    encBits fun (nd, sk, m) => (S nd.1 nd.2).sigScheme.sign sk m
  /-- Uniform poly-time signature verification in `(1^n, d, pk, m, σ)`. -/
  hSigVerify : ComputableInPolyTime
    (fun (nd, pk, m, σ) => (S nd.1 nd.2).sigScheme.verify pk m σ)
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encProd (encEDHOCSignMsg encBits encBits) encBits)))
    encBool
  /-- Word-level `hashTH2` realization matching `(S n d).hashTH2` on `F.encode d`. -/
  hashTH2W : ℕ → F.Desc → List Bool → EDHOCMsg1 (List Bool) (List Bool) (List Bool) → List Bool
  /-- Agreement of `hashTH2W` with `(S n d).hashTH2`. -/
  hHashTH2Eq : ∀ n d gY m1,
    (S n d).hashTH2 gY m1 = hashTH2W n d (F.encode d gY) (encodeFamilyMsg1 F d m1)
  /-- Uniform poly-time `hashTH2W`. -/
  hHashTH2 : ComputableInPolyTime
    (fun (nd, gYw, m1w) => hashTH2W nd.1 nd.2 gYw m1w)
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCMsg1 encBits encBits encBits)))
    encBits
  /-- Uniform poly-time `hashCtx2`. -/
  hHashCtx2 : ComputableInPolyTime
    (fun (nd, cR, idR, th2, ead2) => (S nd.1 nd.2).hashCtx2 cR idR th2 ead2)
    (encProd (encProd encUnary F.encDesc) (encHashCtx2In encBits encBits encBits encBits))
    encBits
  /-- Uniform poly-time `hashTH3`. -/
  hHashTH3 : ComputableInPolyTime
    (fun (nd, th2, pt2) => (S nd.1 nd.2).hashTH3 th2 pt2)
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits)))
    encBits
  /-- Uniform poly-time `hashCtx3`. -/
  hHashCtx3 : ComputableInPolyTime
    (fun (nd, idI, th3, ead3) => (S nd.1 nd.2).hashCtx3 idI th3 ead3)
    (encProd (encProd encUnary F.encDesc) (encHashCtx3In encBits encBits encBits))
    encBits
  /-- Uniform poly-time `hashTH4`. -/
  hHashTH4 : ComputableInPolyTime
    (fun (nd, th3, pt3) => (S nd.1 nd.2).hashTH4 th3 pt3)
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext3 encBits encBits encBits)))
    encBits
  /-- Word-level `extractDH` realization matching `(S n d).extractDH` on `F.encode d`. -/
  extractDHW : ℕ → F.Desc → List Bool → List Bool → List Bool
  /-- Agreement of `extractDHW` with `(S n d).extractDH`. -/
  hExtractDHEq : ∀ n d th2 z, (S n d).extractDH th2 z = extractDHW n d th2 (F.encode d z)
  /-- Uniform poly-time `extractDHW`. -/
  hExtractDH : ComputableInPolyTime
    (fun (nd, th2, zw) => extractDHW nd.1 nd.2 th2 zw)
    (encProd (encProd encUnary F.encDesc) (encProd encBits encBits))
    encBits
  /-- Uniform poly-time `expand`. -/
  hExpand : ComputableInPolyTime
    (fun (nd, k, lbl, dg) => (S nd.1 nd.2).expand k lbl dg)
    (encProd (encProd encUnary F.encDesc) (encProd encBits (encProd encEDHOCLabel encBits)))
    encBits
  /-- Uniform poly-time `mask2`. -/
  hMask2 : ComputableInPolyTime
    (fun (nd, ks, pt2) => (S nd.1 nd.2).mask2 ks pt2)
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits)))
    (encEDHOCPlaintext2 encBits encBits encBits encBits)
  /-- Uniform poly-time `aead3.encrypt`. -/
  hAead3Enc : ComputableInPolyTime
    (fun (nd, k, pt3, ad, iv) => (S nd.1 nd.2).aead3.encrypt k pt3 ad iv)
    (encProd (encProd encUnary F.encDesc)
      (encNonceCipherInput encBits (encEDHOCPlaintext3 encBits encBits encBits) encBits encBits))
    encBits

/-- Uniform word-level PPT adversary witness for a family of `EDHOCSigmaMitm` adversaries over
`F : PrimeOrderGroupFamily`. -/
structure EDHOCSigmaFamilyMitmPPT (F : PrimeOrderGroupFamily)
    (M : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaMitm (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool)) where
  /-- Word-level realization of `phase1`. -/
  phase1W : ℕ → F.Desc → List Bool → List Bool →
    EDHOCMsg1 (List Bool) (List Bool) (List Bool) →
    ProbComp (EDHOCMsg1 (List Bool) (List Bool) (List Bool) × List Bool)
  /-- `phase1W` agrees with `(M n d).phase1` under `encodeFamilyMsg1`. -/
  hPhase1Eq : ∀ n d pkI pkR m1,
    (ProbComp.eval ((M n d).phase1 pkI pkR m1)).map (fun (m, st) => (encodeFamilyMsg1 F d m, st)) =
      ProbComp.eval (phase1W n d pkI pkR (encodeFamilyMsg1 F d m1))
  /-- Uniform strict-PPT `phase1W`. -/
  hPhase1 : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encProd encBits (encEDHOCMsg1 encBits encBits encBits))))
    (encProd (encEDHOCMsg1 encBits encBits encBits) encBits)
    fun (nd, pkI, pkR, m1) => phase1W nd.1 nd.2 pkI pkR m1
  /-- Word-level realization of `phase2`. -/
  phase2W : ℕ → F.Desc → List Bool →
    EDHOCMsg2 (List Bool) (EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool)) →
    ProbComp (EDHOCMsg2 (List Bool)
      (EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool)) × List Bool)
  /-- `phase2W` agrees with `(M n d).phase2` under `encodeFamilyMsg2`. -/
  hPhase2Eq : ∀ n d st₁ m2,
    (ProbComp.eval ((M n d).phase2 st₁ m2)).map (fun (m, st) => (encodeFamilyMsg2 F d m, st)) =
      ProbComp.eval (phase2W n d st₁ (encodeFamilyMsg2 F d m2))
  /-- Uniform strict-PPT `phase2W`. -/
  hPhase2 : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits
        (encEDHOCMsg2 encBits (encEDHOCPlaintext2 encBits encBits encBits encBits))))
    (encProd (encEDHOCMsg2 encBits (encEDHOCPlaintext2 encBits encBits encBits encBits)) encBits)
    fun (nd, st₁, m2) => phase2W nd.1 nd.2 st₁ m2
  /-- Uniform strict-PPT `phase3`. -/
  hPhase3 : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encSilentOption (encEDHOCMsg3 encBits))))
    (encProd (encSilentOption (encEDHOCMsg3 encBits)) encBits)
    fun (nd, st₂, om3) => (M nd.1 nd.2).phase3 st₂ om3

private def familyMatchedRunnerW {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (n : ℕ) (d : F.Desc) (xw yw prk2e : List Bool) : ProbComp Bool := do
  let (pkI, skI) ← (S n d).sigScheme.keyGen
  let (pkR, skR) ← (S n d).sigScheme.keyGen
  let ps := p n d
  let msg1I : EDHOCMsg1 (List Bool) (List Bool) (List Bool) :=
    ⟨ps.method, ps.suite, xw, ps.cI, ps.ead1⟩
  let (msg1R, st₁) ← hM.phase1W n d pkI pkR msg1I
  if msg1R ≠ msg1I then return false
  else
    let th2 := ctx.hashTH2W n d yw msg1I
    let ks2 := (S n d).expand prk2e .keystream2 th2
    let ctx2R := (S n d).hashCtx2 ps.cR ps.idCredR th2 ps.ead2
    let mac2R := (S n d).expand prk2e .mac2 ctx2R
    let sig2 ← (S n d).sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
    let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨ps.cR, ps.idCredR, sig2, ps.ead2⟩
    let msg2R : EDHOCMsg2 (List Bool) _ := ⟨yw, (S n d).mask2 ks2 pt2R⟩
    let (msg2I, st₂) ← hM.phase2W n d st₁ msg2R
    if msg2I.gY ≠ yw then return false
    else
      let pt2I := (S n d).mask2 ks2 msg2I.ciphertext2
      let ctx2I := (S n d).hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
      let mac2I := (S n d).expand prk2e .mac2 ctx2I
      if (S n d).sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
        let th3 := (S n d).hashTH3 th2 pt2I
        let k3 := (S n d).expand prk2e .k3 th3
        let iv3 := (S n d).expand prk2e .iv3 th3
        let ctx3 := (S n d).hashCtx3 ps.idCredI th3 ps.ead3
        let mac3 := (S n d).expand prk2e .mac3 ctx3
        let sig3 ← (S n d).sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩
        let pt3 : EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) := ⟨ps.idCredI, sig3, ps.ead3⟩
        let ct3 := (S n d).aead3.encrypt k3 pt3 th3 iv3
        let (_, st₃) ← (A n d).phase3 st₂ (some ⟨ct3⟩)
        let th4 := (S n d).hashTH4 th3 pt3
        (A n d).guess st₃ skI skR (some ((S n d).expand prk2e .prkOut th4))
      else
        let (_, st₃) ← (A n d).phase3 st₂ none
        (A n d).guess st₃ skI skR none

private theorem eval_edhocSigmaToPRK2eKDF_eq_familyMatchedRunnerW {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (n : ℕ) (d : F.Desc) (X Y : F.Carrier d) (prk2e : List Bool) :
    ProbComp.eval ((S n d).edhocSigmaToPRK2eKDF (p n d) (A n d) (X, Y) prk2e) =
      ProbComp.eval (familyMatchedRunnerW ctx hM n d (F.encode d X) (F.encode d Y) prk2e) := by
  simp only [EDHOCSigmaScheme.edhocSigmaToPRK2eKDF, EDHOCSigmaScheme.edhocSigmaMatchedRunner,
    familyMatchedRunnerW, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keysI => congrArg (PMF.bind _) (funext fun keysR => ?_))
  have hp1 := hM.hPhase1Eq n d keysI.1 keysR.1 ⟨(p n d).method, (p n d).suite, X, (p n d).cI,
    (p n d).ead1⟩
  simp only [encodeFamilyMsg1] at hp1
  rw [← hp1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg1R, st₁⟩ => ?_)
  dsimp only [Function.comp_def]
  have hne1 : (msg1R ≠ ⟨(p n d).method, (p n d).suite, X, (p n d).cI, (p n d).ead1⟩) ↔
      (encodeFamilyMsg1 F d msg1R ≠ encodeFamilyMsg1 F d
        ⟨(p n d).method, (p n d).suite, X, (p n d).cI, (p n d).ead1⟩) :=
    (encodeFamilyMsg1_injective F d).ne_iff.symm
  by_cases h1 : msg1R = ⟨(p n d).method, (p n d).suite, X, (p n d).cI, (p n d).ead1⟩
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, ctx.hHashTH2Eq, encodeFamilyMsg1,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun sig2 => ?_)
    let th2 := ctx.hashTH2W n d (F.encode d Y)
      ⟨(p n d).method, (p n d).suite, F.encode d X, (p n d).cI, (p n d).ead1⟩
    let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨(p n d).cR, (p n d).idCredR, sig2, (p n d).ead2⟩
    have hp2 := hM.hPhase2Eq n d st₁ ⟨Y, (S n d).mask2 ((S n d).expand prk2e .keystream2 th2) pt2R⟩
    simp only [encodeFamilyMsg2, th2, pt2R] at hp2
    rw [← hp2, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨msg2I, st₂⟩ => ?_)
    dsimp only [Function.comp_def]
    have hne2 : (msg2I.gY ≠ Y) ↔ (F.encode d msg2I.gY ≠ F.encode d Y) :=
      (F.encode_injective d).ne_iff.symm
    by_cases h2 : msg2I.gY = Y
    · simp only [h2, not_true_eq_false, ↓reduceIte]
    · simp only [h2, not_false_eq_true, ↓reduceIte, hne2.mp h2]
  · simp only [encodeFamilyMsg1] at hne1
    simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, hne1.mp h1]

private theorem isPPTOn_familyMatchedRunnerW {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encProd (encProd encUnary F.encDesc)
        (encProd encBits (encProd encBits (encProd encBits (encSilentOption encBits)))))
      encBool fun (nd, st₃, skI, skR, o) => (A nd.1 nd.2).guess st₃ skI skR o) :
    IsPPTOn
      (encProd encUnary (encProd (encProd F.encDesc (encProd encBits encBits)) encBits))
      encBool fun (n, (d, xw, yw), prk2e) => familyMatchedRunnerW ctx hM n d xw yw prk2e := by
  have := ctx.hParams; have := ctx.hSigKeyGen; have := ctx.hSigSign; have := ctx.hSigVerify
  have := ctx.hHashTH2; have := ctx.hHashCtx2; have := ctx.hHashTH3; have := ctx.hHashCtx3
  have := ctx.hHashTH4; have := ctx.hExpand; have := ctx.hMask2; have := ctx.hAead3Enc
  have := hM.hPhase1; have := hM.hPhase2; have := hM.hPhase3
  unfold familyMatchedRunnerW; dsimp only; realize_ppt

/-- **Uniform strict-PPT certificate for `edhocSigmaToPRK2eKDF` over a `PrimeOrderGroupFamily`:**
one uniform strict-PPT machine reading `(1^n, (d, X, Y), prk2e)` certifies
`KeyDerivation.Distinguisher.IsPPT (encEDHOCSigmaGroupPair F) encBits`. -/
theorem isPPT_edhocSigmaToPRK2eKDF_family {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encProd (encProd encUnary F.encDesc)
        (encProd encBits (encProd encBits (encProd encBits (encSilentOption encBits)))))
      encBool fun (nd, st₃, skI, skR, o) => (A nd.1 nd.2).guess st₃ skI skR o) :
    KeyDerivation.Distinguisher.IsPPT (encEDHOCSigmaGroupPair F) encBits
      fun n gp prk2e =>
        (S n gp.desc).edhocSigmaToPRK2eKDF (p n gp.desc) (A n gp.desc)
          (gp.leftPublic, gp.rightPublic) prk2e := by
  refine (isPPTOn_familyMatchedRunnerW ctx hM hGuess).congr_enc
    (fun q => (q.1, (q.2.1.desc, F.encode q.2.1.desc q.2.1.leftPublic,
      F.encode q.2.1.desc q.2.1.rightPublic), q.2.2))
    (fun ⟨n, gp, prk2e⟩ => by simp only [encProd_apply, encEDHOCSigmaGroupPair_apply])
    (fun ⟨n, gp, prk2e⟩ => congrArg (PMF.map encBool)
      (eval_edhocSigmaToPRK2eKDF_eq_familyMatchedRunnerW ctx hM n gp.desc
        gp.leftPublic gp.rightPublic prk2e))

/-- **Uniform strict-PPT certificate for `edhocSigmaToDDH` over a `PrimeOrderGroupFamily`:** one
uniform strict-PPT machine reading `F.encDDHInput` certifies
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`, plugging directly into `F.DDH setup`. -/
theorem isPPT_edhocSigmaToDDH_family {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encProd (encProd encUnary F.encDesc)
        (encProd encBits (encProd encBits (encProd encBits (encSilentOption encBits)))))
      encBool fun (nd, st₃, skI, skR, o) => (A nd.1 nd.2).guess st₃ skI skR o) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d X Y Z => (S n d).edhocSigmaToDDH (p n d) (A n d) X Y Z := by
  have := ctx.hParams; have := ctx.hHashTH2; have := ctx.hExtractDH
  have hRunner := isPPTOn_familyMatchedRunnerW ctx hM hGuess
  have hWord : IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) encBool
      fun (n, d, xw, yw, zw) =>
        let ps := p n d
        let th2 := ctx.hashTH2W n d yw ⟨ps.method, ps.suite, xw, ps.cI, ps.ead1⟩
        familyMatchedRunnerW ctx hM n d xw yw (ctx.extractDHW n d th2 zw) := by
    realize_ppt
  refine hWord.congr_enc
    (fun x => (x.secParam, x.groupParameters,
      F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic,
      F.encode x.groupParameters x.candidateShared))
    (fun x => F.encDDHInput_apply x)
    (fun x => congrArg (PMF.map encBool) ?_)
  dsimp only
  have hth := ctx.hHashTH2Eq x.secParam x.groupParameters x.rightPublic
    ⟨(p x.secParam x.groupParameters).method, (p x.secParam x.groupParameters).suite,
      x.leftPublic, (p x.secParam x.groupParameters).cI, (p x.secParam x.groupParameters).ead1⟩
  simp only [encodeFamilyMsg1] at hth
  rw [← hth, ← ctx.hExtractDHEq]
  exact eval_edhocSigmaToPRK2eKDF_eq_familyMatchedRunnerW ctx hM x.secParam x.groupParameters
    x.leftPublic x.rightPublic _

private noncomputable def familyMsg2CRHFW {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {M : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaMitm (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F M) (n : ℕ) (d : F.Desc) :
    ProbComp (F.Desc ×
      EDHOCMsg2Binding (List Bool) (List Bool) (List Bool) (List Bool) ×
      EDHOCMsg2Binding (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let (pkI, _) ← (S n d).sigScheme.keyGen
  let (pkR, skR) ← (S n d).sigScheme.keyGen
  let x ← F.sampleExp n d
  let y ← F.sampleExp n d
  let ps := p n d
  let gW := F.encode d (F.generator d)
  let msg1I : EDHOCMsg1 (List Bool) (List Bool) (List Bool) :=
    ⟨ps.method, ps.suite, F.smul (d, x, gW), ps.cI, ps.ead1⟩
  let (msg1R, st₁) ← hM.phase1W n d pkI pkR msg1I
  let gYR := F.smul (d, y, gW)
  let th2R := ctx.hashTH2W n d gYR msg1R
  let prk2eR := ctx.extractDHW n d th2R (F.smul (d, y, msg1R.gX))
  let ctx2R := (S n d).hashCtx2 ps.cR ps.idCredR th2R ps.ead2
  let mac2R := (S n d).expand prk2eR .mac2 ctx2R
  let sig2 ← (S n d).sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩
  let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨ps.cR, ps.idCredR, sig2, ps.ead2⟩
  let ks2R := (S n d).expand prk2eR .keystream2 th2R
  let msg2R : EDHOCMsg2 (List Bool) _ := ⟨gYR, (S n d).mask2 ks2R pt2R⟩
  let (msg2I, _) ← hM.phase2W n d st₁ msg2R
  let th2I := ctx.hashTH2W n d msg2I.gY msg1I
  let prk2eI := ctx.extractDHW n d th2I (F.smul (d, x, msg2I.gY))
  let pt2I := (S n d).mask2 ((S n d).expand prk2eI .keystream2 th2I) msg2I.ciphertext2
  return (d, ⟨msg2I.gY, msg1I, pt2I.cR, pt2I.idCredR, pt2I.ead2⟩,
    ⟨gYR, msg1R, ps.cR, ps.idCredR, ps.ead2⟩)

/-- **Uniform strict-PPT certificate for `edhocSigmaToMsg2CRHF` over a `PrimeOrderGroupFamily`:**
one uniform strict-PPT machine reading `(1^n, d)` and drawing exponents from `F.sampleExp n d`
(within statistical distance `1 / 2^n` of exact uniform on `ZMod (F.order d)`) outputs the
encoded pair of `EDHOCMsg2Binding` values across all security parameters `n` and groups `d`. -/
theorem isPPT_edhocSigmaToMsg2CRHF_family {F : PrimeOrderGroupFamily}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F S p)
    {M : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaMitm (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F M) :
    IsPPTOn (encProd encUnary F.encDesc) (encEDHOCSigmaFamilyMsg2BindPair F) fun nd =>
      (fun b => ⟨nd.2, b.1, b.2⟩) <$>
        (S nd.1 nd.2).edhocSigmaToMsg2CRHF
          ((Nat.cast : ℕ → ZMod (F.order nd.2)) <$> F.sampleExp nd.1 nd.2)
          (p nd.1 nd.2) (M nd.1 nd.2) := by
  have ⟨_, _, _, _, _, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hParams, ctx.hSigKeyGen, ctx.hSigSign, ctx.hHashTH2, ctx.hHashCtx2, ctx.hExtractDH,
      ctx.hExpand, ctx.hMask2, hM.hPhase1, hM.hPhase2⟩
  have hWord : IsPPTOn (encProd encUnary F.encDesc)
      (encProd F.encDesc
        (encProd (encEDHOCMsg2Binding encBits encBits encBits encBits)
          (encEDHOCMsg2Binding encBits encBits encBits encBits)))
      fun nd => familyMsg2CRHFW ctx hM nd.1 nd.2 := by
    unfold familyMsg2CRHFW
    dsimp only
    realize_ppt
  refine hWord.congr_enc id (fun _ => rfl) fun ⟨n, d⟩ => ?_
  simp only [id_eq, EDHOCSigmaScheme.edhocSigmaToMsg2CRHF, EDHOCSigmaScheme.init1,
    EDHOCSigmaScheme.resp1, EDHOCSigmaScheme.resp1WithSig, familyMsg2CRHFW, ctx.hg n d,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
    pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun keysI => congrArg (PMF.bind _) (funext fun keysR =>
    congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y => ?_))))
  have hp1 := hM.hPhase1Eq n d keysI.1 keysR.1
    ⟨(p n d).method, (p n d).suite, (x : ZMod (F.order d)) • F.generator d, (p n d).cI,
      (p n d).ead1⟩
  simp only [encodeFamilyMsg1, ← F.smul_encode d x (F.generator d)] at hp1
  rw [← hp1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg1R, st₁⟩ => ?_)
  simp only [ctx.hHashTH2Eq, ctx.hExtractDHEq, ← F.smul_encode, encodeFamilyMsg1,
    PMF.bind_bind, PMF.pure_bind, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun sig2 => ?_)
  let gYR := F.smul (d, y, F.encode d (F.generator d))
  let th2R := ctx.hashTH2W n d gYR ⟨msg1R.method, msg1R.suite, F.encode d msg1R.gX, msg1R.cI,
    msg1R.ead1⟩
  let prk2eR := ctx.extractDHW n d th2R (F.smul (d, y, F.encode d msg1R.gX))
  let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨(p n d).cR, (p n d).idCredR, sig2, (p n d).ead2⟩
  have hp2 := hM.hPhase2Eq n d st₁
    ⟨(y : ZMod (F.order d)) • F.generator d,
      (S n d).mask2 ((S n d).expand prk2eR .keystream2 th2R) pt2R⟩
  simp only [encodeFamilyMsg2, ← F.smul_encode d y (F.generator d), gYR, th2R, prk2eR, pt2R] at hp2
  rw [← hp2, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg2I, st₂⟩ => ?_)
  simp only [PMF.pure_map, ← F.smul_encode, encodeFamilyMsg1, encodeFamilyMsg2Binding,
    encodeFamilyMsg2BindingWord, encEDHOCSigmaFamilyMsg2BindPair_apply, encProd_apply,
    encBits_apply, Function.comp_def]

end UniformEDHOCSigmaFamily

end Cslib.Crypto.Protocols.IoT
