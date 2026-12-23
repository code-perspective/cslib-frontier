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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.RealizePPT

/-!
# Realizability Helpers and Uniform Family PPT Certificates for RFC 9528 EDHOC SIGMA-I

This module provides two distinct layers of efficiency statements for
`CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity`:

1. **Fixed-parameter realizability helpers** (`fixedParam_isPPTOn_*`,
   `fixedParam_isOraclePPTOn_*`, over `EDHOCSigmaEncCtx`): hold for a single fixed scheme, group,
   key space, digest space, adversary, and constant `maxReply` (with session-parameter-varying
   reductions taking `encEDHOCSessionParams` rather than `encUnit`). They do **not** bound runtime
   uniformly in `log q`, `log |K|`, or `log |D|`; uniformization of the remaining fixed-parameter
   reductions (`edhocSigmaToPRK2ePRF*`, `edhocSigmaToRespSigForger`, `edhocSigmaToInitSigForger`,
   `edhocSigmaToMsg3CRHF`, `edhocSigmaExporterToKeyInd`, `edhocSigmaHandshakeView`,
   `edhocSigmaExporterPostCont`) is tracked under
   [#18413](https://github.com/cslib-community/cslib-frontier/issues/18413) and
   [#5293](https://github.com/cslib-community/cslib-frontier/issues/5293).
2. **Uniform security-parameter-indexed family PPT certificates**
   (`keyDerivation_advantage_eq_of_enc`, `exists_keyDerivation_distinguisher_of_sigma`,
   `isPPT_edhocExporterKDFDist_family`, `isOraclePPTOn_edhocExporterToPRF_family`,
   `EDHOCSigmaFamilyEncCtx`, `isPPT_edhocSigmaToPRK2eKDF_family`,
   `isPPT_edhocSigmaToPRK2eKDFIdeal_family`, `isPPT_edhocSigmaToDDH_family`,
   `isPPT_edhocSigmaToDDHIdeal_family`, `isPPT_edhocSigmaToMsg2CRHF_family`): index scheme, group
   (`F : PrimeOrderGroupFamily`), growing per-parameter key/digest types `K D : ℕ → Type` (such as
   `BitString (n + 1)` with `[Fintype]` and `[Nonempty]`), session parameters, exponent sampler
   (`F.sampleExp n d`), adversary, and reply bound by the unary security parameter `1^n`
   (`encUnary` + `encSigma`) and group description (`F.encDesc`). Because `K n` and `D n` can be
   finite families of growing width, these certificates apply directly to the exact same schemes
   accepted by `edhocExporterTail_adv_le`, `edhocSigma_keyInd_adv_le`,
   `edhocSigma_exporterInd_adv_le`, and `edhocSigma_transcriptConsistency_adv_le`, bridging
   zero-loss into `KeyDerivation.Distinguisher.IsPPT` and
   `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`.

Companion `AuthKEM-EDHOC`, RFC 10021 Group OSCORE, and exporter-composition helpers live in
`CslibFrontier.Crypto.Protocols.IoT.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive realizability context for `EDHOCSigmaScheme`.
* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFamilyEncCtx`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFamilyMitmPPT`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaGroupPair`,
  `Cslib.Crypto.Protocols.IoT.EDHOCSigmaFamilyMsg2BindPair`: uniform `PrimeOrderGroupFamily`- and
  dependent-`(K n, D n)`-indexed EDHOC SIGMA-I context and dependent input/output encodings.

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
  `fixedParam_isPPTOn_edhocSigmaExporterPostCont`.
* Dependent-key KDF bridge and uniform `encUnary`/`encSigma`-indexed family PPT certificates:
  `keyDerivation_advantage_eq_of_enc`, `exists_keyDerivation_distinguisher_of_sigma`,
  `isPPT_edhocExporterKDFDist_family`, `isOraclePPTOn_edhocExporterToPRF_family`,
  `isPPT_edhocSigmaToPRK2eKDF_family`, `isPPT_edhocSigmaToPRK2eKDFIdeal_family`,
  `isPPT_edhocSigmaToDDH_family`, `isPPT_edhocSigmaToDDHIdeal_family`,
  `isPPT_edhocSigmaToMsg2CRHF_family`.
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
`log |K|` (use `isPPT_edhocExporterKDFDist_family` for a uniform dependent-family certificate;
remaining fixed-parameter uniformization is tracked under `#18413` and `#5293`). -/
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
`isOraclePPTOn_edhocExporterToPRF_family` for a uniform dependent-family certificate). -/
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
fixed `EDHOCSigmaScheme`. Does **not** parameterize runtime uniformly in `log q`, `log |K|`, or
`log |D|` (see `EDHOCSigmaFamilyEncCtx` for uniform `encUnary`/`encSigma`-indexed families;
remaining uniformization is tracked under `#18413` and `#5293`). -/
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

private theorem toWord_ite {Op Q α : Type} {spec : OracleSpec Q} (c : OracleCodec Op Q spec)
    (r : Q → ℕ) (d : (q : Q) → List Bool → spec q) (P : Prop) [Decidable P]
    (p q : ProbOracleComp spec α) :
    c.toWord r d (if P then p else q) = if P then c.toWord r d p else c.toWord r d q := by
  split_ifs <;> rfl

private theorem toWord_option_elim {Op Q α β : Type} {spec : OracleSpec Q}
    (c : OracleCodec Op Q spec) (r : Q → ℕ) (d : (q : Q) → List Bool → spec q) (o : Option β)
    (p : ProbOracleComp spec α) (q : β → ProbOracleComp spec α) :
    c.toWord r d (o.elim p q) = o.elim (c.toWord r d p) (fun b => c.toWord r d (q b)) := by
  cases o <;> rfl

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

/-- `EDHOCSessionParams` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encParams := encEDHOCSessionParams ctx.encCID ctx.encCred ctx.encEAD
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

private theorem computable_edhocSigma_resp1WithSig :
    ComputableInPolyTime
      (fun (p, y, msg1, sig2) => S.resp1WithSig y p.cR p.idCredR p.ead2 msg1 sig2)
      (encProd ctx.encParams (encProd ctx.encExp (encProd ctx.encM1 ctx.encSig)))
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

private theorem isPPTOn_edhocSigma_resp1 :
    IsPPTOn (encProd ctx.encParams (encProd ctx.encSK (encProd ctx.encExp ctx.encM1)))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD))
      fun (p, skR, y, msg1) => S.resp1 skR y p.cR p.idCredR p.ead2 msg1 := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hSigSign
  have := computable_edhocSigma_resp1WithSig ctx
  unfold EDHOCSigmaScheme.resp1
  dsimp only
  realize_ppt

private theorem computable_edhocSigma_init2WithSig :
    ComputableInPolyTime
      (fun (p, pkR, x, msg1, msg2, sig3) =>
        S.init2WithSig pkR x p.idCredI p.ead3 msg1 msg2 sig3)
      (encProd ctx.encParams
        (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 (encProd ctx.encM2 ctx.encSig)))))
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

private theorem isPPTOn_edhocSigma_init2 :
    IsPPTOn
      (encProd ctx.encParams
        (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2)))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)))
      fun (p, pkR, skI, x, msg1, msg2) => S.init2 pkR skI x p.idCredI p.ead3 msg1 msg2 := by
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
  have := computable_edhocSigma_init2WithSig ctx
  unfold EDHOCSigmaScheme.init2
  dsimp only
  realize_ppt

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
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  have := computable_edhocSigma_resp1WithSig ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  unfold EDHOCSigmaScheme.edhocSigmaToRespSigForger EDHOCSigmaScheme.init1
  simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure]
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
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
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
  have := isPPTOn_edhocSigma_resp1 ctx
  have := computable_edhocSigma_init2WithSig ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  unfold EDHOCSigmaScheme.edhocSigmaToInitSigForger EDHOCSigmaScheme.init1
  option_match_to_elim
  simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure, toWord_ite, toWord_option_elim, pure_bind]
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToMsg2CRHF`, parameterized over session
parameters `p` via `encEDHOCSessionParams`. Does **not** bound runtime uniformly in `log q`,
`log |K|`, or `log |D|` (see `isPPT_edhocSigmaToMsg2CRHF_family`). -/
theorem fixedParam_isPPTOn_edhocSigmaToMsg2CRHF
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2) :
    IsPPTOn ctx.encParams ctx.encM2BindPair fun p => S.edhocSigmaToMsg2CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  unfold EDHOCSigmaScheme.edhocSigmaToMsg2CRHF EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToMsg3CRHF`, parameterized over session
parameters `p` via `encEDHOCSessionParams`. Does **not** bound runtime uniformly in `log q`,
`log |K|`, or `log |D|`. -/
theorem fixedParam_isPPTOn_edhocSigmaToMsg3CRHF
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3) :
    IsPPTOn ctx.encParams ctx.encM3BindPair fun p => S.edhocSigmaToMsg3CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx
  have := isPPTOn_edhocSigma_init2 ctx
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

/-- Fixed-parameter realizability helper for `edhocSigmaToDDHIdeal` (`PRK_out` game). Does **not**
bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see
`isPPT_edhocSigmaToDDHIdeal_family` for the uniform certificate). -/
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
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, X, Y, prk2e, some uOut⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2eKDF` (`PRK_out` game). Does **not**
bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see
`isPPT_edhocSigmaToPRK2eKDF_family` for the uniform dependent-family certificate). -/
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
  rw [heq]
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2eKDFIdeal` (`PRK_out` game). Does
**not** bound runtime uniformly in `log q`, `log |K|`, `log |D|`, or `|p|` (see
`isPPT_edhocSigmaToPRK2eKDFIdeal_family` for the uniform dependent-family certificate). -/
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
  have := ctx.hSigKeyGen
  have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e) =
      (fun (xy, prk2e) => do
        let (pkI, skI) ← S.sigScheme.keyGen
        let (pkR, skR) ← S.sigScheme.keyGen
        let uOut ← $ᵗ K
        let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, some uOut⟩
        S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
          (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRFAux` via `OracleCodec.toWord`,
parameterized over session parameters `p` via `encEDHOCSessionParams`. Does **not** bound runtime
uniformly in `log q`, `log |K|`, `log |D|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (ideal : Bool)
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
    IsOraclePPTOn ctx.encParams encBool fun p =>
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
  unfold EDHOCSigmaScheme.edhocSigmaToPRK2ePRFAux
  simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure, toWord_ite]
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRF` via `OracleCodec.toWord`,
parameterized over session parameters `p` via `encEDHOCSessionParams`. Does **not** bound runtime
uniformly in `log q`, `log |K|`, `log |D|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRF
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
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
    IsOraclePPTOn ctx.encParams encBool fun p =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.edhocSigmaToPRK2ePRF sampleExp p A) :=
  fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx false A hP1 hP2 hP3 hGuess opEncoding c
    hEncQ decK hDecK maxReply

/-- Fixed-parameter realizability helper for `edhocSigmaToPRK2ePRFIdeal` via `OracleCodec.toWord`,
parameterized over session parameters `p` via `encEDHOCSessionParams`. Does **not** bound runtime
uniformly in `log q`, `log |K|`, `log |D|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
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
    IsOraclePPTOn ctx.encParams encBool fun p =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A) :=
  fixedParam_isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx true A hP1 hP2 hP3 hGuess opEncoding c
    hEncQ decK hDecK maxReply

/-- Fixed-parameter realizability helper for `(edhocSigmaExporterToKeyInd A).guess`. Does **not**
bound runtime uniformly in `log |K|` or `log |D|`. -/
theorem fixedParam_isPPTOn_edhocSigmaExporterToKeyInd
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

/-- Fixed-parameter realizability helper for `edhocSigmaHandshakeView`, parameterized over session
parameters `p` via `encEDHOCSessionParams` (no `encUnit` collapse). Does **not** bound runtime
uniformly in `log q`, `log |K|`, or `log |D|`. -/
theorem fixedParam_isPPTOn_edhocSigmaHandshakeView
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3) :
    IsPPTOn ctx.encParams ctx.encHandshakeView fun p =>
      S.edhocSigmaHandshakeView sampleExp p Madv := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx
  have := isPPTOn_edhocSigma_init2 ctx
  unfold EDHOCSigmaScheme.edhocSigmaHandshakeView EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- Fixed-parameter realizability helper for `edhocSigmaExporterPostCont`. Does **not** bound
runtime uniformly in `log |K|`. -/
theorem fixedParam_isPPTOn_edhocSigmaExporterPostCont
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 (K × K) St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encExporterGuessIn encBool
      fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encExporterContIn ctx.encHandshakeView ctx.encK) encBool
      fun (view, ms, salt) => EDHOCSigmaScheme.edhocSigmaExporterPostCont A view ms salt := by
  unfold EDHOCSigmaScheme.edhocSigmaExporterPostCont
  dsimp only
  realize_ppt

end EDHOCSigmaCerts

/-! ### 4. Dependent-Key Bridge and Uniform Security-Parameter-Indexed Family PPT Certificates -/

section UniformExporterFamilyCerts

private theorem exists_factor_sigma {ι γ δ : Type} {β : ι → Type}
    {encI : ι ↪ List Bool} {encB : ∀ i, β i ↪ List Bool}
    {encG : γ ↪ List Bool} {encOut : δ ↪ List Bool}
    {toWords : ∀ i, β i → γ} (hW : ∀ i b, encB i b = encG (toWords i b))
    {f : (Σ i, β i) → ProbComp δ} (hf : IsPPTOn (encSigma encI encB) encOut f)
    (D : Decoder encOut) :
    ∃ W : ι × γ → ProbComp δ,
      IsPPTOn (encProd encI encG) encOut W ∧ ∀ i b, f ⟨i, b⟩ = W (i, toWords i b) := by
  have h := hf.exists_factor (words := encProd encI encG)
    (toWords := fun x => (x.1, toWords x.1 x.2))
    (fun ⟨i, b⟩ => by simp only [encSigma_apply, encProd_apply, hW])
    D.computableInPolyTime D.decode_enc
  rcases h with ⟨W, hWPPT, hEq⟩
  exact ⟨W, hWPPT, fun i b => hEq ⟨i, b⟩⟩

private def decEDHOCPlaintext2 :
    Decoder (encEDHOCPlaintext2 encBits encBits encBits encBits) :=
  (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))).map
    (fun (cR, idR, s2, e2) => ⟨cR, idR, s2, e2⟩) (fun p => (p.cR, p.idCredR, p.sig2, p.ead2))
    (fun _ => rfl) fun _ => by simp only [encEDHOCPlaintext2_apply, encProd_apply, encBits_apply]

/-- Transport `KeyDerivation.advantage` along a word-level distinguisher `W` agreeing with `D` on
`encK`-encoded keys, with zero loss and no decoder required. Bridges `[Fintype (K n)]` security
bounds to word-level `KeyDerivation.SecureAgainstTarget ... encBits`. -/
theorem keyDerivation_advantage_eq_of_enc {S X K : Type} (sample : PMF S) (info : S → X)
    (derive : S → K) (key : PMF K) (encK : K ↪ List Bool)
    (D : X → K → PMF Bool) (W : X → List Bool → PMF Bool)
    (hW : ∀ x k, D x k = W x (encK k)) :
    KeyDerivation.advantage sample info derive key D =
      KeyDerivation.advantage sample info (fun s => encK (derive s)) (key.map encK) W := by
  simp only [KeyDerivation.advantage, KeyDerivation.realOutput, KeyDerivation.idealOutput,
    PMF.bind_map, Function.comp_def, hW]

/-- Any uniform strict-PPT distinguisher over a security-parameter-indexed key family
`K : ℕ → Type` (such as `BitString (n + 1)`) factors literally into a
`KeyDerivation.Distinguisher.IsPPT encX encBits` distinguisher agreeing on every `encK n k`.
Together with `keyDerivation_advantage_eq_of_enc`, this connects finite per-parameter
`KeyDerivation.advantage` terms in security reductions directly to
`KeyDerivation.SecureAgainstTarget encX encBits`. -/
theorem exists_keyDerivation_distinguisher_of_sigma {X : Type} {K : ℕ → Type}
    {encX : X ↪ List Bool} {encK : ∀ n, K n ↪ List Bool}
    {D : ∀ n, X → K n → ProbComp Bool}
    (hD : IsPPTOn (encSigma encUnary fun n => encProd encX (encK n)) encBool
      fun p => D p.1 p.2.1 p.2.2) :
    ∃ W : KeyDerivation.Distinguisher X (List Bool),
      KeyDerivation.Distinguisher.IsPPT encX encBits W ∧
      ∀ n x k, D n x k = W n x (encK n k) := by
  obtain ⟨W', hW', hEq⟩ := exists_factor_sigma
    (encG := encProd encX encBits) (toWords := fun n p => (p.1, encK n p.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) hD Decoder.bool
  exact ⟨fun n x w => W' (n, x, w), hW', fun n x k => hEq n (x, k)⟩

/-- **Uniform strict-PPT certificate for `edhocExporterKDFDist` over growing `V n` and `K n`:**
one uniform strict-PPT machine reading `⟨n, (), prkExp⟩` via
`encSigma encUnary fun n => encProd encUnit (encK n)` covers all security parameters `n` where
`K n` can be a finite key space (e.g. `BitString (n + 1)`) accepted directly by
`edhocExporterTail_adv_le`. Combine with `exists_keyDerivation_distinguisher_of_sigma` and
`keyDerivation_advantage_eq_of_enc` to plug into
`KeyDerivation.SecureAgainstTarget encUnit encBits`. -/
theorem isPPT_edhocExporterKDFDist_family {V K : ℕ → Type}
    {encV : ∀ n, V n ↪ List Bool} {encK : ∀ n, K n ↪ List Bool}
    (exportKey : ∀ n, K n → Bool → K n)
    (hExport : ComputableInPolyTime
      (fun x : Σ n, K n × Bool => encK x.1 (exportKey x.1 x.2.1 x.2.2))
      (encSigma encUnary fun n => encProd (encK n) encBool) encBits)
    (sampleV : ∀ n, ProbComp (V n))
    (hSampleV : IsPPTOn encUnary encBits fun n => encV n <$> sampleV n)
    (cont : ∀ n, V n → K n → K n → ProbComp Bool)
    (hCont : IsPPTOn (encSigma encUnary fun n => encExporterContIn (encV n) (encK n)) encBool
      fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2) :
    IsPPTOn (encSigma encUnary fun n => encProd encUnit (encK n)) encBool
      fun x => edhocExporterKDFDist (exportKey x.1) (sampleV x.1) (cont x.1) x.2.1 x.2.2 := by
  obtain ⟨exportW, hExportW, hExportEq⟩ := exists_factor_sigma
    (encG := encProd encBits encBool) (toWords := fun n p => (encK n p.1, p.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) hExport.isPPTOn Decoder.bits
  obtain ⟨contW, hContW, hContEq⟩ := exists_factor_sigma
    (encG := encProd encBits (encProd encBits encBits))
    (toWords := fun n p => (encV n p.1, encK n p.2.1, encK n p.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) hCont Decoder.bool
  have hWord : IsPPTOn (encProd encUnary (encProd encUnit encBits)) encBool
      (fun (n, _, kw) => do
        let vw ← encV n <$> sampleV n
        let msw ← exportW (n, kw, false)
        let saltw ← exportW (n, kw, true)
        contW (n, vw, msw, saltw)) := by
    realize_ppt
  refine hWord.congr_enc (fun x => (x.1, x.2.1, encK x.1 x.2.2))
    (fun ⟨_, _, _⟩ => by simp only [encSigma_apply, encProd_apply, encBits_apply])
    fun ⟨n, u, k⟩ => ?_
  refine congrArg (PMF.map encBool) ?_
  dsimp only [edhocExporterKDFDist]
  rw [← hExportEq n (k, false), ← hExportEq n (k, true)]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  rw [← hContEq n (v, exportKey n k false, exportKey n k true)]

/-- **Uniform strict oracle-PPT certificate for `edhocExporterToPRF` over growing `V n` and
`K n`:** one uniform strict oracle-PPT machine taking `1^n` via `encUnary` covers all security
parameters `n` where `K n` can be a finite key space (e.g. `BitString (n + 1)`) accepted directly
by `edhocExporterTail_adv_le`, with polynomially growing `maxReply n` and `decK n`. -/
theorem isOraclePPTOn_edhocExporterToPRF_family {V K : ℕ → Type}
    {encV : ∀ n, V n ↪ List Bool} {encK : ∀ n, K n ↪ List Bool}
    (sampleV : ∀ n, ProbComp (V n))
    (hSampleV : IsPPTOn encUnary encBits fun n => encV n <$> sampleV n)
    (cont : ∀ n, V n → K n → K n → ProbComp Bool)
    (hCont : IsPPTOn (encSigma encUnary fun n => encExporterContIn (encV n) (encK n)) encBool
      fun x => cont x.1 x.2.1 x.2.2.1 x.2.2.2)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ n, OracleCodec Op Bool fun _ => K n)
    (hEncQ : ComputableInPolyTime (fun p : ℕ × Bool => (c p.1).encodeQuery p.2)
      (encProd encUnary encBool) (encProd opEncoding encBits))
    (decK : ∀ n, List Bool → K n)
    (hDecK : ComputableInPolyTime (fun p : ℕ × List Bool => encK p.1 (decK p.1 p.2))
      (encProd encUnary encBits) encBits)
    (maxReply : ℕ → ℕ) (hMaxReply : ComputableInPolyTime maxReply encUnary encUnary) :
    IsOraclePPTOn encUnary encBool fun n =>
      (c n).toWord (fun _ => maxReply n) (fun _ => decK n)
        (edhocExporterToPRF (sampleV n) (cont n)) := by
  obtain ⟨contW, hContW, hContEq⟩ := exists_factor_sigma
    (encG := encProd encBits (encProd encBits encBits))
    (toWords := fun n p => (encV n p.1, encK n p.2.1, encK n p.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) hCont Decoder.bool
  have hQ : IsOraclePPTOn (encProd encUnary encBool) encBits fun p =>
      encK p.1 <$> (c p.1).queryWord (fun _ => maxReply p.1) (fun _ => decK p.1) p.2 := by
    have hRaw : IsOraclePPTOn (encProd encUnary encBool) encBits fun p =>
        (fun w => encK p.1 (decK p.1 w)) <$>
          (List.take (maxReply p.1) <$> ProbOracleComp.query ((c p.1).encodeQuery p.2)) :=
      (IsOraclePPTOn.query_take_with hEncQ.fst' hEncQ.snd'
        (hMaxReply.comp (.fst encUnary encBool))).map_with
        (f := fun (p : ℕ × Bool) w => encK p.1 (decK p.1 w)) (by realize_ppt)
    exact hRaw.congr fun p State oracle s => by
      simp only [OracleCodec.queryWord, ProbOracleComp.runWith_map, PMF.map_comp,
        Function.comp_def]
      congr 1
  have hWord : IsOraclePPTOn encUnary encBool
      (fun n => do
        let vw ← ProbOracleComp.sample (encV n <$> sampleV n)
        let msw ← encK n <$> (c n).queryWord (fun _ => maxReply n) (fun _ => decK n) false
        let saltw ← encK n <$> (c n).queryWord (fun _ => maxReply n) (fun _ => decK n) true
        ProbOracleComp.sample (contW (n, vw, msw, saltw))) := by
    realize_ppt
  refine hWord.congr fun n State oracle s => ?_
  simp only [edhocExporterToPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun v => congrArg (PMF.bind _) (funext fun ⟨ms, s₁⟩ =>
    congrArg (PMF.bind _) (funext fun ⟨salt, s₂⟩ => ?_)))
  dsimp only [Prod.map, id_eq]
  rw [← hContEq n (v, ms, salt)]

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

/-- Group-descriptor-tagged pair of `EDHOCMsg2Binding` values over `F : PrimeOrderGroupFamily`,
serving as the output type of the uniform CRHF collision-finder reduction. -/
structure EDHOCSigmaFamilyMsg2BindPair (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  desc : F.Desc
  /-- First binding tuple (Initiator view). -/
  left : EDHOCMsg2Binding (F.Carrier desc) (List Bool) (List Bool) (List Bool)
  /-- Second binding tuple (Responder view). -/
  right : EDHOCMsg2Binding (F.Carrier desc) (List Bool) (List Bool) (List Bool)

/-- Uniform encoding of `EDHOCSigmaFamilyMsg2BindPair F`, reusing `encEDHOCMsg2Binding`. -/
enc_structure encEDHOCSigmaFamilyMsg2BindPair (F : PrimeOrderGroupFamily) :
    EDHOCSigmaFamilyMsg2BindPair F where
  desc : F.encDesc,
  left : (encEDHOCMsg2Binding ⟨F.encode desc, F.encode_injective desc⟩ encBits encBits encBits)
    using (encEDHOCMsg2Binding ⟨F.encode desc, F.encode_injective desc⟩
      encBits encBits encBits).injective,
  right : (encEDHOCMsg2Binding ⟨F.encode desc, F.encode_injective desc⟩ encBits encBits encBits)
    using (encEDHOCMsg2Binding ⟨F.encode desc, F.encode_injective desc⟩
      encBits encBits encBits).injective

/-- Dependent encoding for a `(1^n, d)`-indexed family input `Σ nd : ℕ × F.Desc, α nd`
over `F : PrimeOrderGroupFamily`. -/
abbrev encEDHOCFamilyIndexed (F : PrimeOrderGroupFamily) {α : ℕ × F.Desc → Type}
    (encBody : ∀ nd, α nd ↪ List Bool) : (Σ nd : ℕ × F.Desc, α nd) ↪ List Bool :=
  encSigma (encProd encUnary F.encDesc) encBody

/-- Framed encoding of the `(st₃, skI, skR, challenge)` input to an EDHOC SIGMA-I
forward-secrecy adversary's `guess` procedure. -/
abbrev encEDHOCSigmaGuessInput {K : Type} (encK : K ↪ List Bool) :
    (List Bool × List Bool × List Bool × Option K) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits (encSilentOption encK)))

/-- Uniform `encUnary`-, `PrimeOrderGroupFamily`-, and dependent-`(K n, D n)`-indexed EDHOC
SIGMA-I context. Every primitive takes `⟨(n, d), ...⟩` encoded via `encEDHOCFamilyIndexed F ...`
with per-parameter embeddings `encK n : K n ↪ List Bool` and `encD n : D n ↪ List Bool`, so `K n`
and `D n` can be finite growing-width types (e.g. `BitString (n + 1)`) accepted directly by
`edhocSigma_keyInd_adv_le`, `edhocSigma_exporterInd_adv_le`, and
`edhocSigma_transcriptConsistency_adv_le`. -/
structure EDHOCSigmaFamilyEncCtx (F : PrimeOrderGroupFamily) {K D : ℕ → Type}
    (encK : ∀ n, K n ↪ List Bool) (encD : ∀ n, D n ↪ List Bool)
    (S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)) : Prop where
  /-- Each scheme uses the family's generator `F.generator d`. -/
  hg : ∀ n d, (S n d).g = F.generator d
  /-- Session parameters are computable uniformly in `(1^n, d)`. -/
  hParams : ComputableInPolyTime (fun x : ℕ × F.Desc => p x.1 x.2)
    (encProd encUnary F.encDesc) (encEDHOCSessionParams encBits encBits encBits)
  /-- Uniform strict-PPT signature key generation in `(1^n, d)`. -/
  hSigKeyGen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
    fun x => (S x.1 x.2).sigScheme.keyGen
  /-- Uniform strict-PPT signing in `⟨(1^n, d), sk, m⟩`. -/
  hSigSign : IsPPTOn
    (encEDHOCFamilyIndexed F
      fun nd => encProd encBits (encEDHOCSignMsg (encD nd.1) (encK nd.1)))
    encBits fun x => (S x.1.1 x.1.2).sigScheme.sign x.2.1 x.2.2
  /-- Uniform poly-time signature verification in `⟨(1^n, d), pk, m, σ⟩`. -/
  hSigVerify : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc, List Bool × EDHOCSignMsg (D nd.1) (K nd.1) × List Bool =>
      (S x.1.1 x.1.2).sigScheme.verify x.2.1 x.2.2.1 x.2.2.2)
    (encEDHOCFamilyIndexed F
      fun nd => encProd encBits (encProd (encEDHOCSignMsg (encD nd.1) (encK nd.1)) encBits))
    encBool
  /-- Uniform poly-time `hashTH2` in `⟨(1^n, d), gY, m1⟩`. -/
  hHashTH2 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc,
        F.Carrier nd.2 × EDHOCMsg1 (F.Carrier nd.2) (List Bool) (List Bool) =>
      encD x.1.1 ((S x.1.1 x.1.2).hashTH2 x.2.1 x.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encProd ⟨F.encode nd.2, F.encode_injective nd.2⟩
        (encEDHOCMsg1 ⟨F.encode nd.2, F.encode_injective nd.2⟩ encBits encBits))
    encBits
  /-- Uniform poly-time `hashCtx2` in `⟨(1^n, d), cR, idR, th2, ead2⟩`. -/
  hHashCtx2 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc, List Bool × List Bool × D nd.1 × List Bool =>
      encD x.1.1 ((S x.1.1 x.1.2).hashCtx2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encHashCtx2In encBits encBits (encD nd.1) encBits)
    encBits
  /-- Uniform poly-time `hashTH3` in `⟨(1^n, d), th2, pt2⟩`. -/
  hHashTH3 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc,
        D nd.1 × EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) =>
      encD x.1.1 ((S x.1.1 x.1.2).hashTH3 x.2.1 x.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encProd (encD nd.1) (encEDHOCPlaintext2 encBits encBits encBits encBits))
    encBits
  /-- Uniform poly-time `hashCtx3` in `⟨(1^n, d), idI, th3, ead3⟩`. -/
  hHashCtx3 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc, List Bool × D nd.1 × List Bool =>
      encD x.1.1 ((S x.1.1 x.1.2).hashCtx3 x.2.1 x.2.2.1 x.2.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encHashCtx3In encBits (encD nd.1) encBits)
    encBits
  /-- Uniform poly-time `hashTH4` in `⟨(1^n, d), th3, pt3⟩`. -/
  hHashTH4 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc,
        D nd.1 × EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) =>
      encD x.1.1 ((S x.1.1 x.1.2).hashTH4 x.2.1 x.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encProd (encD nd.1) (encEDHOCPlaintext3 encBits encBits encBits))
    encBits
  /-- Uniform poly-time `extractDH` in `⟨(1^n, d), th2, z⟩`. -/
  hExtractDH : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc, D nd.1 × F.Carrier nd.2 =>
      encK x.1.1 ((S x.1.1 x.1.2).extractDH x.2.1 x.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encProd (encD nd.1) ⟨F.encode nd.2, F.encode_injective nd.2⟩)
    encBits
  /-- Uniform poly-time `expand` in `⟨(1^n, d), k, lbl, dg⟩`. -/
  hExpand : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc, K nd.1 × EDHOCLabel × D nd.1 =>
      encK x.1.1 ((S x.1.1 x.1.2).expand x.2.1 x.2.2.1 x.2.2.2))
    (encEDHOCFamilyIndexed F
      fun nd => encProd (encK nd.1) (encProd encEDHOCLabel (encD nd.1)))
    encBits
  /-- Uniform poly-time `mask2` in `⟨(1^n, d), ks, pt2⟩`. -/
  hMask2 : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc,
        K nd.1 × EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) =>
      (S x.1.1 x.1.2).mask2 x.2.1 x.2.2)
    (encEDHOCFamilyIndexed F
      fun nd => encProd (encK nd.1) (encEDHOCPlaintext2 encBits encBits encBits encBits))
    (encEDHOCPlaintext2 encBits encBits encBits encBits)
  /-- Uniform poly-time `aead3.encrypt` in `⟨(1^n, d), k, pt3, ad, iv⟩`. -/
  hAead3Enc : ComputableInPolyTime
    (fun x : Σ nd : ℕ × F.Desc,
        K nd.1 × EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) × D nd.1 × K nd.1 =>
      (S x.1.1 x.1.2).aead3.encrypt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encEDHOCFamilyIndexed F
      fun nd => encNonceCipherInput (encK nd.1)
        (encEDHOCPlaintext3 encBits encBits encBits) (encD nd.1) (encK nd.1))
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

private structure EDHOCSigmaFamilyWordOps (F : PrimeOrderGroupFamily) (K D : ℕ → Type)
    (S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encK : ∀ n, K n ↪ List Bool) (encD : ∀ n, D n ↪ List Bool) where
  sigSignW : (ℕ × F.Desc) × List Bool × EDHOCSignMsg (List Bool) (List Bool) → ProbComp (List Bool)
  hSigSignW : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encProd encBits (encEDHOCSignMsg encBits encBits)))
    encBits sigSignW
  hSigSignEq : ∀ n d sk role dg mac,
    (S n d).sigScheme.sign sk ⟨role, dg, mac⟩ =
      sigSignW ((n, d), sk, ⟨role, encD n dg, encK n mac⟩)
  sigVerifyW : (ℕ × F.Desc) × List Bool × EDHOCSignMsg (List Bool) (List Bool) × List Bool →
    ProbComp Bool
  hSigVerifyW : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encProd (encEDHOCSignMsg encBits encBits) encBits)))
    encBool sigVerifyW
  hSigVerifyEq : ∀ n d pk role dg mac σ,
    pure ((S n d).sigScheme.verify pk ⟨role, dg, mac⟩ σ) =
      sigVerifyW ((n, d), pk, ⟨role, encD n dg, encK n mac⟩, σ)
  hashTH2W : (ℕ × F.Desc) × List Bool × EDHOCMsg1 (List Bool) (List Bool) (List Bool) →
    ProbComp (List Bool)
  hHashTH2W : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCMsg1 encBits encBits encBits)))
    encBits hashTH2W
  hHashTH2Eq : ∀ n d gY m1,
    pure (encD n ((S n d).hashTH2 gY m1)) =
      hashTH2W ((n, d), F.encode d gY, encodeFamilyMsg1 F d m1)
  hashCtx2W : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool → ProbComp (List Bool)
  hHashCtx2W : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encHashCtx2In encBits encBits encBits encBits))
    encBits hashCtx2W
  hHashCtx2Eq : ∀ n d cR idR th2 ead2,
    pure (encD n ((S n d).hashCtx2 cR idR th2 ead2)) =
      hashCtx2W ((n, d), cR, idR, encD n th2, ead2)
  hashTH3W : (ℕ × F.Desc) × List Bool ×
      EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) →
    ProbComp (List Bool)
  hHashTH3W : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits)))
    encBits hashTH3W
  hHashTH3Eq : ∀ n d th2 pt2,
    pure (encD n ((S n d).hashTH3 th2 pt2)) = hashTH3W ((n, d), encD n th2, pt2)
  hashCtx3W : (ℕ × F.Desc) × List Bool × List Bool × List Bool → ProbComp (List Bool)
  hHashCtx3W : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encHashCtx3In encBits encBits encBits))
    encBits hashCtx3W
  hHashCtx3Eq : ∀ n d idI th3 ead3,
    pure (encD n ((S n d).hashCtx3 idI th3 ead3)) = hashCtx3W ((n, d), idI, encD n th3, ead3)
  hashTH4W : (ℕ × F.Desc) × List Bool × EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) →
    ProbComp (List Bool)
  hHashTH4W : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext3 encBits encBits encBits)))
    encBits hashTH4W
  hHashTH4Eq : ∀ n d th3 pt3,
    pure (encD n ((S n d).hashTH4 th3 pt3)) = hashTH4W ((n, d), encD n th3, pt3)
  extractDHW : (ℕ × F.Desc) × List Bool × List Bool → ProbComp (List Bool)
  hExtractDHW : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encProd encBits encBits)) encBits extractDHW
  hExtractDHEq : ∀ n d th2 z,
    pure (encK n ((S n d).extractDH th2 z)) = extractDHW ((n, d), encD n th2, F.encode d z)
  expandW : (ℕ × F.Desc) × List Bool × EDHOCLabel × List Bool → ProbComp (List Bool)
  hExpandW : IsPPTOn
    (encProd (encProd encUnary F.encDesc) (encProd encBits (encProd encEDHOCLabel encBits)))
    encBits expandW
  hExpandEq : ∀ n d k lbl dg,
    pure (encK n ((S n d).expand k lbl dg)) = expandW ((n, d), encK n k, lbl, encD n dg)
  mask2W : (ℕ × F.Desc) × List Bool ×
      EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) →
    ProbComp (EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool))
  hMask2W : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits)))
    (encEDHOCPlaintext2 encBits encBits encBits encBits) mask2W
  hMask2Eq : ∀ n d ks pt2,
    ProbComp.eval (mask2W ((n, d), encK n ks, pt2)) = PMF.pure ((S n d).mask2 ks pt2)
  aead3EncW : (ℕ × F.Desc) × List Bool ×
      EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) × List Bool × List Bool →
    ProbComp (List Bool)
  hAead3EncW : IsPPTOn
    (encProd (encProd encUnary F.encDesc)
      (encNonceCipherInput encBits (encEDHOCPlaintext3 encBits encBits encBits) encBits encBits))
    encBits aead3EncW
  hAead3EncEq : ∀ n d k pt3 ad iv,
    pure ((S n d).aead3.encrypt k pt3 ad iv) =
      aead3EncW ((n, d), encK n k, pt3, encD n ad, encK n iv)

private theorem EDHOCSigmaFamilyEncCtx.exists_wordOps {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p) :
    Nonempty (EDHOCSigmaFamilyWordOps F K D S encK encD) := by
  have h1 := exists_factor_sigma (encG := encProd encBits (encEDHOCSignMsg encBits encBits))
    (toWords := fun nd x =>
      (x.1, ⟨x.2.role, encD nd.1 x.2.contextDigest, encK nd.1 x.2.macTag⟩))
    (fun _ _ => by simp only [encProd_apply, encEDHOCSignMsg_apply, encBits_apply])
    ctx.hSigSign Decoder.bits
  have h2 := exists_factor_sigma
    (encG := encProd encBits (encProd (encEDHOCSignMsg encBits encBits) encBits))
    (toWords := fun nd x =>
      (x.1, ⟨x.2.1.role, encD nd.1 x.2.1.contextDigest, encK nd.1 x.2.1.macTag⟩, x.2.2))
    (fun _ _ => by simp only [encProd_apply, encEDHOCSignMsg_apply, encBits_apply])
    ctx.hSigVerify.isPPTOn Decoder.bool
  have h3 := exists_factor_sigma (encG := encProd encBits (encEDHOCMsg1 encBits encBits encBits))
    (toWords := fun nd x => (F.encode nd.2 x.1, encodeFamilyMsg1 F nd.2 x.2))
    (fun _ _ => by simp only [encProd_apply, encEDHOCMsg1_apply, encodeFamilyMsg1, encBits_apply,
      Function.Embedding.coeFn_mk]) ctx.hHashTH2.isPPTOn Decoder.bits
  have h4 := exists_factor_sigma (encG := encHashCtx2In encBits encBits encBits encBits)
    (toWords := fun nd x => (x.1, x.2.1, encD nd.1 x.2.2.1, x.2.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hHashCtx2.isPPTOn Decoder.bits
  have h5 := exists_factor_sigma
    (encG := encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits))
    (toWords := fun nd x => (encD nd.1 x.1, x.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hHashTH3.isPPTOn Decoder.bits
  have h6 := exists_factor_sigma (encG := encHashCtx3In encBits encBits encBits)
    (toWords := fun nd x => (x.1, encD nd.1 x.2.1, x.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hHashCtx3.isPPTOn Decoder.bits
  have h7 := exists_factor_sigma
    (encG := encProd encBits (encEDHOCPlaintext3 encBits encBits encBits))
    (toWords := fun nd x => (encD nd.1 x.1, x.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hHashTH4.isPPTOn Decoder.bits
  have h8 := exists_factor_sigma (encG := encProd encBits encBits)
    (toWords := fun nd x => (encD nd.1 x.1, F.encode nd.2 x.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply, Function.Embedding.coeFn_mk])
    ctx.hExtractDH.isPPTOn Decoder.bits
  have h9 := exists_factor_sigma (encG := encProd encBits (encProd encEDHOCLabel encBits))
    (toWords := fun nd x => (encK nd.1 x.1, x.2.1, encD nd.1 x.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hExpand.isPPTOn Decoder.bits
  have h10 := exists_factor_sigma
    (encG := encProd encBits (encEDHOCPlaintext2 encBits encBits encBits encBits))
    (toWords := fun nd x => (encK nd.1 x.1, x.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply])
    ctx.hMask2.isPPTOn decEDHOCPlaintext2
  have h11 := exists_factor_sigma
    (encG := encNonceCipherInput encBits (encEDHOCPlaintext3 encBits encBits encBits) encBits
      encBits)
    (toWords := fun nd x =>
      (encK nd.1 x.1, x.2.1, encD nd.1 x.2.2.1, encK nd.1 x.2.2.2))
    (fun _ _ => by simp only [encProd_apply, encBits_apply]) ctx.hAead3Enc.isPPTOn Decoder.bits
  rcases h1 with ⟨w1, hw1, he1⟩
  rcases h2 with ⟨w2, hw2, he2⟩
  rcases h3 with ⟨w3, hw3, he3⟩
  rcases h4 with ⟨w4, hw4, he4⟩
  rcases h5 with ⟨w5, hw5, he5⟩
  rcases h6 with ⟨w6, hw6, he6⟩
  rcases h7 with ⟨w7, hw7, he7⟩
  rcases h8 with ⟨w8, hw8, he8⟩
  rcases h9 with ⟨w9, hw9, he9⟩
  rcases h10 with ⟨w10, hw10, he10⟩
  rcases h11 with ⟨w11, hw11, he11⟩
  exact ⟨⟨w1, hw1, fun n d sk role dg mac => he1 (n, d) (sk, ⟨role, dg, mac⟩),
    w2, hw2, fun n d pk role dg mac σ => he2 (n, d) (pk, ⟨role, dg, mac⟩, σ),
    w3, hw3, fun n d gY m1 => he3 (n, d) (gY, m1),
    w4, hw4, fun n d cR idR th2 ead2 => he4 (n, d) (cR, idR, th2, ead2),
    w5, hw5, fun n d th2 pt2 => he5 (n, d) (th2, pt2),
    w6, hw6, fun n d idI th3 ead3 => he6 (n, d) (idI, th3, ead3),
    w7, hw7, fun n d th3 pt3 => he7 (n, d) (th3, pt3),
    w8, hw8, fun n d th2 z => he8 (n, d) (th2, z),
    w9, hw9, fun n d k lbl dg => he9 (n, d) (k, lbl, dg),
    w10, hw10, fun n d ks pt2 => by rw [← he10 (n, d) (ks, pt2), ProbComp.eval_pure],
    w11, hw11, fun n d k pt3 ad iv => he11 (n, d) (k, pt3, ad, iv)⟩⟩

private def familyMatchedRunnerW {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ops : EDHOCSigmaFamilyWordOps F K D S encK encD)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (guessW : (ℕ × F.Desc) × List Bool × List Bool × List Bool × Option (List Bool) →
      ProbComp Bool)
    (n : ℕ) (d : F.Desc) (xw yw prk2ew : List Bool) (optOverrideW : Option (List Bool)) :
    ProbComp Bool := do
  let (pkI, skI) ← (S n d).sigScheme.keyGen
  let (pkR, skR) ← (S n d).sigScheme.keyGen
  let ps := p n d
  let msg1I : EDHOCMsg1 (List Bool) (List Bool) (List Bool) :=
    ⟨ps.method, ps.suite, xw, ps.cI, ps.ead1⟩
  let (msg1R, st₁) ← hM.phase1W n d pkI pkR msg1I
  if msg1R ≠ msg1I then return false
  else
    let th2 ← ops.hashTH2W ((n, d), yw, msg1I)
    let ks2 ← ops.expandW ((n, d), prk2ew, .keystream2, th2)
    let ctx2R ← ops.hashCtx2W ((n, d), ps.cR, ps.idCredR, th2, ps.ead2)
    let mac2R ← ops.expandW ((n, d), prk2ew, .mac2, ctx2R)
    let sig2 ← ops.sigSignW ((n, d), skR, ⟨.responder, ctx2R, mac2R⟩)
    let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨ps.cR, ps.idCredR, sig2, ps.ead2⟩
    let ct2R ← ops.mask2W ((n, d), ks2, pt2R)
    let (msg2I, st₂) ← hM.phase2W n d st₁ ⟨yw, ct2R⟩
    if msg2I.gY ≠ yw then return false
    else
      let pt2I ← ops.mask2W ((n, d), ks2, msg2I.ciphertext2)
      let ctx2I ← ops.hashCtx2W ((n, d), pt2I.cR, pt2I.idCredR, th2, pt2I.ead2)
      let mac2I ← ops.expandW ((n, d), prk2ew, .mac2, ctx2I)
      let verified ← ops.sigVerifyW ((n, d), pkR, ⟨.responder, ctx2I, mac2I⟩, pt2I.sig2)
      if verified then
        let th3 ← ops.hashTH3W ((n, d), th2, pt2I)
        let k3 ← ops.expandW ((n, d), prk2ew, .k3, th3)
        let iv3 ← ops.expandW ((n, d), prk2ew, .iv3, th3)
        let ctx3 ← ops.hashCtx3W ((n, d), ps.idCredI, th3, ps.ead3)
        let mac3 ← ops.expandW ((n, d), prk2ew, .mac3, ctx3)
        let sig3 ← ops.sigSignW ((n, d), skI, ⟨.initiator, ctx3, mac3⟩)
        let pt3 : EDHOCPlaintext3 (List Bool) (List Bool) (List Bool) := ⟨ps.idCredI, sig3, ps.ead3⟩
        let ct3 ← ops.aead3EncW ((n, d), k3, pt3, th3, iv3)
        let (_, st₃) ← (A n d).phase3 st₂ (some ⟨ct3⟩)
        match optOverrideW with
        | some uOutW => guessW ((n, d), st₃, skI, skR, some uOutW)
        | none =>
          let th4 ← ops.hashTH4W ((n, d), th3, pt3)
          let prkOut ← ops.expandW ((n, d), prk2ew, .prkOut, th4)
          guessW ((n, d), st₃, skI, skR, some prkOut)
      else
        let (_, st₃) ← (A n d).phase3 st₂ none
        guessW ((n, d), st₃, skI, skR, none)

private theorem eval_edhocSigmaMatchedRunner_eq_familyMatchedRunnerW
    {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ops : EDHOCSigmaFamilyWordOps F K D S encK encD)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    {guessW : (ℕ × F.Desc) × List Bool × List Bool × List Bool × Option (List Bool) →
      ProbComp Bool}
    (hGuessEq : ∀ n d st₃ skI skR o,
      (A n d).guess st₃ skI skR o = guessW ((n, d), st₃, skI, skR, o.map (encK n)))
    (n : ℕ) (d : F.Desc) (X Y : F.Carrier d) (prk2e : K n) (optOverride : Option (K n)) :
    ProbComp.eval (do
        let (pkI, skI) ← (S n d).sigScheme.keyGen
        let (pkR, skR) ← (S n d).sigScheme.keyGen
        (S n d).edhocSigmaMatchedRunner (p n d) (A n d) pkI skI pkR skR X Y
          (fun (lbl, dg) => (S n d).expand prk2e lbl dg) optOverride) =
      ProbComp.eval (familyMatchedRunnerW (p := p) ops hM guessW n d
        (F.encode d X) (F.encode d Y) (encK n prk2e) (optOverride.map (encK n))) := by
  simp only [EDHOCSigmaScheme.edhocSigmaMatchedRunner, familyMatchedRunnerW, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keysI => congrArg (PMF.bind _) (funext fun keysR => ?_))
  let m1I : EDHOCMsg1 (F.Carrier d) (List Bool) (List Bool) :=
    ⟨(p n d).method, (p n d).suite, X, (p n d).cI, (p n d).ead1⟩
  have hp1 := hM.hPhase1Eq n d keysI.1 keysR.1 m1I
  simp only [encodeFamilyMsg1, m1I] at hp1
  rw [← hp1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg1R, st₁⟩ => ?_)
  dsimp only [Function.comp_def]
  have hne1 : msg1R = m1I ↔ encodeFamilyMsg1 F d msg1R = encodeFamilyMsg1 F d m1I := by
    refine ⟨fun h => congrArg _ h, fun h => ?_⟩
    rcases msg1R with ⟨m, s, g, c, e⟩
    simp only [encodeFamilyMsg1, m1I, EDHOCMsg1.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, F.encode_injective d h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  by_cases h1 : msg1R = m1I
  · simp only [h1, m1I, ne_eq, not_true_eq_false, ↓reduceIte]
    have hTH2 := ops.hHashTH2Eq n d Y m1I
    simp only [encodeFamilyMsg1, m1I] at hTH2
    simp only [← hTH2, ← ops.hExpandEq, ← ops.hHashCtx2Eq, ← ops.hSigSignEq,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun sig2 => ?_)
    let th2 := (S n d).hashTH2 Y m1I
    let ks2 := (S n d).expand prk2e .keystream2 th2
    let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨(p n d).cR, (p n d).idCredR, sig2, (p n d).ead2⟩
    rw [ops.hMask2Eq, PMF.pure_bind]
    have hp2 := hM.hPhase2Eq n d st₁ ⟨Y, (S n d).mask2 ks2 pt2R⟩
    simp only [encodeFamilyMsg2, th2, ks2, pt2R, m1I] at hp2
    rw [← hp2, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨msg2I, st₂⟩ => ?_)
    dsimp only [Function.comp_def]
    by_cases h2 : msg2I.gY = Y
    · simp only [h2, not_true_eq_false, ↓reduceIte, ops.hMask2Eq, PMF.pure_bind,
        ← ops.hExpandEq, ← ops.hSigVerifyEq, ProbComp.eval_bind, ProbComp.eval_pure]
      split_ifs
      · simp only [← ops.hHashTH3Eq, ← ops.hExpandEq, ← ops.hHashCtx3Eq, ← ops.hSigSignEq,
          ← ops.hAead3EncEq, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun sig3 =>
          congrArg (PMF.bind _) (funext fun p3 => ?_))
        cases optOverride with
        | none =>
          simp only [Option.map_none, ← ops.hHashTH4Eq, ← ops.hExpandEq, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind, hGuessEq, Option.map_some]
        | some uOut => simp only [Option.map_some, hGuessEq]
      · simp only [ProbComp.eval_bind]
        refine congrArg (PMF.bind _) (funext fun p3 => ?_)
        simp only [hGuessEq, Option.map_none]
    · have h2w : F.encode d msg2I.gY ≠ F.encode d Y := (F.encode_injective d).ne h2
      simp only [h2, h2w, not_false_eq_true, ↓reduceIte]
  · have h1w : encodeFamilyMsg1 F d msg1R ≠ encodeFamilyMsg1 F d m1I := mt hne1.mpr h1
    simp only [m1I, encodeFamilyMsg1] at h1 h1w
    simp only [h1, h1w, ne_eq, not_false_eq_true, ↓reduceIte]

private theorem isPPTOn_familyMatchedRunnerW {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    (ops : EDHOCSigmaFamilyWordOps F K D S encK encD)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    {guessW : (ℕ × F.Desc) × List Bool × List Bool × List Bool × Option (List Bool) →
      ProbComp Bool}
    (hGuessW : IsPPTOn
      (encProd (encProd encUnary F.encDesc)
        (encProd encBits (encProd encBits (encProd encBits (encSilentOption encBits)))))
      encBool guessW) :
    IsPPTOn
      (encProd encUnary
        (encProd (encProd F.encDesc (encProd encBits encBits))
          (encProd encBits (encSilentOption encBits))))
      encBool fun (n, (d, xw, yw), prk2ew, optOverrideW) =>
        familyMatchedRunnerW (p := p) ops hM guessW n d xw yw prk2ew optOverrideW := by
  have := ctx.hParams
  have := ctx.hSigKeyGen
  have := ops.hSigSignW
  have := ops.hSigVerifyW
  have := ops.hHashTH2W
  have := ops.hHashCtx2W
  have := ops.hHashTH3W
  have := ops.hHashCtx3W
  have := ops.hHashTH4W
  have := ops.hExpandW
  have := ops.hMask2W
  have := ops.hAead3EncW
  have := hM.hPhase1
  have := hM.hPhase2
  have := hM.hPhase3
  unfold familyMatchedRunnerW
  dsimp only
  realize_ppt

private theorem exists_familyGuessW {F : PrimeOrderGroupFamily} {K : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool}
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hGuess : IsPPTOn
      (encEDHOCFamilyIndexed F fun nd => encEDHOCSigmaGuessInput (encK nd.1))
      encBool fun x => (A x.1.1 x.1.2).guess x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    ∃ guessW : (ℕ × F.Desc) × (List Bool × List Bool × List Bool × Option (List Bool)) →
        ProbComp Bool,
      IsPPTOn (encProd (encProd encUnary F.encDesc) (encEDHOCSigmaGuessInput encBits)) encBool
        guessW ∧
      ∀ n d st₃ skI skR o,
        (A n d).guess st₃ skI skR o = guessW ((n, d), st₃, skI, skR, o.map (encK n)) := by
  obtain ⟨guessW, hGuessW, hGuessEq⟩ := exists_factor_sigma
    (encG := encEDHOCSigmaGuessInput encBits)
    (toWords := fun nd x => (x.1, x.2.1, x.2.2.1, x.2.2.2.map (encK nd.1)))
    (fun _ ⟨_, _, _, o⟩ => by cases o <;> simp only [encEDHOCSigmaGuessInput, encProd_apply,
      encSilentOption, encBits_apply, Option.map_none, Option.map_some, Option.elim_none,
      Option.elim_some, Function.Embedding.coeFn_mk])
    hGuess Decoder.bool
  exact ⟨guessW, hGuessW, fun n d st₃ skI skR o => hGuessEq (n, d) (st₃, skI, skR, o)⟩

/-- **Uniform strict-PPT certificate for `edhocSigmaToPRK2eKDF` over a `PrimeOrderGroupFamily`
and growing `(K n, D n)`:** one uniform strict-PPT machine reading `⟨n, (d, X, Y), prk2e⟩` covers
all security parameters `n` where `K n` and `D n` can be finite growing-width types accepted
directly by `edhocSigma_keyInd_adv_le`. Combine with `exists_keyDerivation_distinguisher_of_sigma`
and `keyDerivation_advantage_eq_of_enc` to plug into
`KeyDerivation.SecureAgainstTarget (encEDHOCSigmaGroupPair F) encBits`. -/
theorem isPPT_edhocSigmaToPRK2eKDF_family {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encEDHOCFamilyIndexed F fun nd => encEDHOCSigmaGuessInput (encK nd.1))
      encBool fun x => (A x.1.1 x.1.2).guess x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    IsPPTOn (encSigma encUnary fun n => encProd (encEDHOCSigmaGroupPair F) (encK n)) encBool
      fun x =>
        (S x.1 x.2.1.desc).edhocSigmaToPRK2eKDF (p x.1 x.2.1.desc) (A x.1 x.2.1.desc)
          (x.2.1.leftPublic, x.2.1.rightPublic) x.2.2 := by
  obtain ⟨ops⟩ := ctx.exists_wordOps
  obtain ⟨guessW, hGuessW, hGuessEq⟩ := exists_familyGuessW hGuess
  have hRunner := isPPTOn_familyMatchedRunnerW ctx ops hM hGuessW
  have hWord : IsPPTOn
      (encProd encUnary (encProd (encProd F.encDesc (encProd encBits encBits)) encBits)) encBool
      fun (n, (d, xw, yw), prk2ew) =>
        familyMatchedRunnerW (p := p) ops hM guessW n d xw yw prk2ew none := by
    realize_ppt
  refine hWord.congr_enc
    (fun x => (x.1, (x.2.1.desc, F.encode x.2.1.desc x.2.1.leftPublic,
      F.encode x.2.1.desc x.2.1.rightPublic), encK x.1 x.2.2))
    (fun ⟨_, _, _⟩ => by
      simp only [encSigma_apply, encProd_apply, encEDHOCSigmaGroupPair_apply, encBits_apply])
    fun ⟨n, gp, prk2e⟩ => congrArg (PMF.map encBool)
      (eval_edhocSigmaMatchedRunner_eq_familyMatchedRunnerW ops hM hGuessEq
        n gp.desc gp.leftPublic gp.rightPublic prk2e none)

/-- **Uniform strict-PPT certificate for `edhocSigmaToPRK2eKDFIdeal` over a `PrimeOrderGroupFamily`
and growing finite `(K n, D n)`:** companion to `isPPT_edhocSigmaToPRK2eKDF_family` for the ideal
`PRK_out` branch, given a uniform strict-PPT sampler `hUnifK` for `ProbComp.uniform (K n)`. -/
theorem isPPT_edhocSigmaToPRK2eKDFIdeal_family {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    (hUnifK : IsPPTOn encUnary encBits fun n => encK n <$> ProbComp.uniform (K n))
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encEDHOCFamilyIndexed F fun nd => encEDHOCSigmaGuessInput (encK nd.1))
      encBool fun x => (A x.1.1 x.1.2).guess x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    IsPPTOn (encSigma encUnary fun n => encProd (encEDHOCSigmaGroupPair F) (encK n)) encBool
      fun x =>
        (S x.1 x.2.1.desc).edhocSigmaToPRK2eKDFIdeal (p x.1 x.2.1.desc) (A x.1 x.2.1.desc)
          (x.2.1.leftPublic, x.2.1.rightPublic) x.2.2 := by
  obtain ⟨ops⟩ := ctx.exists_wordOps
  obtain ⟨guessW, hGuessW, hGuessEq⟩ := exists_familyGuessW hGuess
  have hRunner := isPPTOn_familyMatchedRunnerW ctx ops hM hGuessW
  have hWord : IsPPTOn
      (encProd encUnary (encProd (encProd F.encDesc (encProd encBits encBits)) encBits)) encBool
      (fun (n, (d, xw, yw), prk2ew) => do
        let uOutW ← encK n <$> ProbComp.uniform (K n)
        familyMatchedRunnerW (p := p) ops hM guessW n d xw yw prk2ew (some uOutW)) := by
    realize_ppt
  refine hWord.congr_enc
    (fun x => (x.1, (x.2.1.desc, F.encode x.2.1.desc x.2.1.leftPublic,
      F.encode x.2.1.desc x.2.1.rightPublic), encK x.1 x.2.2))
    (fun ⟨_, _, _⟩ => by
      simp only [encSigma_apply, encProd_apply, encEDHOCSigmaGroupPair_apply, encBits_apply])
    fun ⟨n, gp, prk2e⟩ => congrArg (PMF.map encBool) ?_
  dsimp only [EDHOCSigmaScheme.edhocSigmaToPRK2eKDFIdeal]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  conv_lhs =>
    arg 2; ext keysI
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun uOut => ?_)
  simpa only [ProbComp.eval_bind, Option.map_some] using
    eval_edhocSigmaMatchedRunner_eq_familyMatchedRunnerW ops hM hGuessEq
      n gp.desc gp.leftPublic gp.rightPublic prk2e (some uOut)

private theorem isPPT_familyDDH_via_runner {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    (ops : EDHOCSigmaFamilyWordOps F K D S encK encD)
    (cont : (n : ℕ) → (d : F.Desc) → F.Carrier d → F.Carrier d → K n → ProbComp Bool)
    (contW : ℕ → F.Desc → List Bool → List Bool → List Bool → ProbComp Bool)
    (hContW : IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) encBool
      fun (n, d, xw, yw, prk2ew) => contW n d xw yw prk2ew)
    (hContEq : ∀ n d X Y prk2e,
      ProbComp.eval (cont n d X Y prk2e) =
        ProbComp.eval (contW n d (F.encode d X) (F.encode d Y) (encK n prk2e))) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F) fun n d X Y Z =>
      let ps := p n d
      let m1 : EDHOCMsg1 (F.Carrier d) (List Bool) (List Bool) :=
        ⟨ps.method, ps.suite, X, ps.cI, ps.ead1⟩
      cont n d X Y ((S n d).extractDH ((S n d).hashTH2 Y m1) Z) := by
  have := ctx.hParams
  have := ops.hHashTH2W
  have := ops.hExtractDHW
  have hWord : IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))) encBool
      (fun (n, d, xw, yw, zw) => do
        let ps := p n d
        let th2 ← ops.hashTH2W ((n, d), yw, ⟨ps.method, ps.suite, xw, ps.cI, ps.ead1⟩)
        let prk2e ← ops.extractDHW ((n, d), th2, zw)
        contW n d xw yw prk2e) := by
    realize_ppt
  refine hWord.congr_enc
    (fun x => (x.secParam, x.groupParameters,
      F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic,
      F.encode x.groupParameters x.candidateShared))
    (fun x => F.encDDHInput_apply x)
    (fun x => congrArg (PMF.map encBool) ?_)
  dsimp only
  let m1 : EDHOCMsg1 (F.Carrier x.groupParameters) (List Bool) (List Bool) :=
    ⟨(p x.secParam x.groupParameters).method, (p x.secParam x.groupParameters).suite,
      x.leftPublic, (p x.secParam x.groupParameters).cI, (p x.secParam x.groupParameters).ead1⟩
  have hth := ops.hHashTH2Eq x.secParam x.groupParameters x.rightPublic m1
  simp only [encodeFamilyMsg1, m1] at hth
  rw [ProbComp.eval_bind, ← hth, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_bind, ← ops.hExtractDHEq, ProbComp.eval_pure, PMF.pure_bind]
  exact hContEq x.secParam x.groupParameters x.leftPublic x.rightPublic _

/-- **Uniform strict-PPT certificate for `edhocSigmaToDDH` over a `PrimeOrderGroupFamily` and
growing `(K n, D n)`:** one uniform strict-PPT machine reading `F.encDDHInput` certifies
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`, plugging directly into `F.DDH setup` on the exact
same finite-key scheme accepted by `edhocSigma_keyInd_adv_le`. -/
theorem isPPT_edhocSigmaToDDH_family {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encEDHOCFamilyIndexed F fun nd => encEDHOCSigmaGuessInput (encK nd.1))
      encBool fun x => (A x.1.1 x.1.2).guess x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d X Y Z => (S n d).edhocSigmaToDDH (p n d) (A n d) X Y Z := by
  obtain ⟨ops⟩ := ctx.exists_wordOps
  obtain ⟨guessW, hGuessW, hGuessEq⟩ := exists_familyGuessW hGuess
  have hRunner := isPPTOn_familyMatchedRunnerW ctx ops hM hGuessW
  exact isPPT_familyDDH_via_runner ctx ops
    (fun n d X Y prk2e => (S n d).edhocSigmaToPRK2eKDF (p n d) (A n d) (X, Y) prk2e)
    (fun n d xw yw prk2ew => familyMatchedRunnerW (p := p) ops hM guessW n d xw yw prk2ew none)
    (by realize_ppt)
    fun n d X Y prk2e =>
      eval_edhocSigmaMatchedRunner_eq_familyMatchedRunnerW ops hM hGuessEq n d X Y prk2e none

/-- **Uniform strict-PPT certificate for `edhocSigmaToDDHIdeal` over a `PrimeOrderGroupFamily` and
growing finite `(K n, D n)`:** companion to `isPPT_edhocSigmaToDDH_family` for the ideal `PRK_out`
branch, given a uniform strict-PPT sampler `hUnifK` for `ProbComp.uniform (K n)`. -/
theorem isPPT_edhocSigmaToDDHIdeal_family {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    (hUnifK : IsPPTOn encUnary encBits fun n => encK n <$> ProbComp.uniform (K n))
    {A : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaFSAdversary (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (K n) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F fun n d => (A n d).toEDHOCSigmaMitm)
    (hGuess : IsPPTOn
      (encEDHOCFamilyIndexed F fun nd => encEDHOCSigmaGuessInput (encK nd.1))
      encBool fun x => (A x.1.1 x.1.2).guess x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := F)
      fun n d X Y Z => (S n d).edhocSigmaToDDHIdeal (p n d) (A n d) X Y Z := by
  obtain ⟨ops⟩ := ctx.exists_wordOps
  obtain ⟨guessW, hGuessW, hGuessEq⟩ := exists_familyGuessW hGuess
  have hRunner := isPPTOn_familyMatchedRunnerW ctx ops hM hGuessW
  exact isPPT_familyDDH_via_runner ctx ops
    (fun n d X Y prk2e => (S n d).edhocSigmaToPRK2eKDFIdeal (p n d) (A n d) (X, Y) prk2e)
    (fun n d xw yw prk2ew => do
      let uOutW ← encK n <$> ProbComp.uniform (K n)
      familyMatchedRunnerW (p := p) ops hM guessW n d xw yw prk2ew (some uOutW))
    (by realize_ppt)
    fun n d X Y prk2e => by
      dsimp only [EDHOCSigmaScheme.edhocSigmaToPRK2eKDFIdeal]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      conv_lhs =>
        arg 2; ext keysI
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun uOut => ?_)
      simpa only [ProbComp.eval_bind, Option.map_some] using
        eval_edhocSigmaMatchedRunner_eq_familyMatchedRunnerW ops hM hGuessEq
          n d X Y prk2e (some uOut)

private noncomputable def familyMsg2CRHFW {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ops : EDHOCSigmaFamilyWordOps F K D S encK encD)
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
  let th2R ← ops.hashTH2W ((n, d), gYR, msg1R)
  let prk2eR ← ops.extractDHW ((n, d), th2R, F.smul (d, y, msg1R.gX))
  let ctx2R ← ops.hashCtx2W ((n, d), ps.cR, ps.idCredR, th2R, ps.ead2)
  let mac2R ← ops.expandW ((n, d), prk2eR, .mac2, ctx2R)
  let sig2 ← ops.sigSignW ((n, d), skR, ⟨.responder, ctx2R, mac2R⟩)
  let pt2R : EDHOCPlaintext2 (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨ps.cR, ps.idCredR, sig2, ps.ead2⟩
  let ks2R ← ops.expandW ((n, d), prk2eR, .keystream2, th2R)
  let ct2R ← ops.mask2W ((n, d), ks2R, pt2R)
  let (msg2I, _) ← hM.phase2W n d st₁ ⟨gYR, ct2R⟩
  let th2I ← ops.hashTH2W ((n, d), msg2I.gY, msg1I)
  let prk2eI ← ops.extractDHW ((n, d), th2I, F.smul (d, x, msg2I.gY))
  let ks2I ← ops.expandW ((n, d), prk2eI, .keystream2, th2I)
  let pt2I ← ops.mask2W ((n, d), ks2I, msg2I.ciphertext2)
  return (d, ⟨msg2I.gY, msg1I, pt2I.cR, pt2I.idCredR, pt2I.ead2⟩,
    ⟨gYR, msg1R, ps.cR, ps.idCredR, ps.ead2⟩)

/-- **Uniform strict-PPT certificate for `edhocSigmaToMsg2CRHF` over a `PrimeOrderGroupFamily` and
growing `(K n, D n)`:** one uniform strict-PPT machine reading `(1^n, d)` and drawing exponents
from `F.sampleExp n d` (within statistical distance `1 / 2^n` of exact uniform on
`ZMod (F.order d)`) outputs the encoded pair of `EDHOCMsg2Binding` values across all security
parameters `n` and groups `d`. -/
theorem isPPT_edhocSigmaToMsg2CRHF_family {F : PrimeOrderGroupFamily} {K D : ℕ → Type}
    {encK : ∀ n, K n ↪ List Bool} {encD : ∀ n, D n ↪ List Bool}
    {S : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaScheme (F.Carrier d) (F.order d) (K n) (D n) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {p : ℕ → F.Desc → EDHOCSessionParams (List Bool) (List Bool) (List Bool)}
    (ctx : EDHOCSigmaFamilyEncCtx F encK encD S p)
    {M : (n : ℕ) → (d : F.Desc) →
      EDHOCSigmaMitm (F.Carrier d) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool)}
    (hM : EDHOCSigmaFamilyMitmPPT F M) :
    IsPPTOn (encProd encUnary F.encDesc) (encEDHOCSigmaFamilyMsg2BindPair F) fun nd =>
      (fun b => ⟨nd.2, b.1, b.2⟩) <$>
        (S nd.1 nd.2).edhocSigmaToMsg2CRHF
          ((Nat.cast : ℕ → ZMod (F.order nd.2)) <$> F.sampleExp nd.1 nd.2)
          (p nd.1 nd.2) (M nd.1 nd.2) := by
  obtain ⟨ops⟩ := ctx.exists_wordOps
  have := ctx.hParams
  have := ctx.hSigKeyGen
  have := ops.hSigSignW
  have := ops.hHashTH2W
  have := ops.hHashCtx2W
  have := ops.hExtractDHW
  have := ops.hExpandW
  have := ops.hMask2W
  have := hM.hPhase1
  have := hM.hPhase2
  have hWord : IsPPTOn (encProd encUnary F.encDesc)
      (encProd F.encDesc
        (encProd (encEDHOCMsg2Binding encBits encBits encBits encBits)
          (encEDHOCMsg2Binding encBits encBits encBits encBits)))
      fun nd => familyMsg2CRHFW (p := p) ops hM nd.1 nd.2 := by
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
  dsimp only [Function.comp_def]
  have hTH2R := ops.hHashTH2Eq n d ((y : ZMod (F.order d)) • F.generator d) msg1R
  simp only [encodeFamilyMsg1, ← F.smul_encode] at hTH2R
  rw [← hTH2R, ProbComp.eval_pure, PMF.pure_bind]
  have hExtR := ops.hExtractDHEq n d
    ((S n d).hashTH2 ((y : ZMod (F.order d)) • F.generator d) msg1R)
    ((y : ZMod (F.order d)) • msg1R.gX)
  simp only [← F.smul_encode] at hExtR
  rw [← hExtR, ProbComp.eval_pure, PMF.pure_bind, ← ops.hHashCtx2Eq, ProbComp.eval_pure,
    PMF.pure_bind, ← ops.hExpandEq, ProbComp.eval_pure, PMF.pure_bind, ← ops.hSigSignEq]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun sig2 => ?_)
  rw [← ops.hExpandEq, ProbComp.eval_pure, PMF.pure_bind, ops.hMask2Eq, PMF.pure_bind]
  have hp2 := hM.hPhase2Eq n d st₁
    ⟨(y : ZMod (F.order d)) • F.generator d,
      (S n d).mask2
        ((S n d).expand ((S n d).extractDH ((S n d).hashTH2 ((y : ZMod (F.order d)) • F.generator d)
          msg1R) ((y : ZMod (F.order d)) • msg1R.gX)) .keystream2
          ((S n d).hashTH2 ((y : ZMod (F.order d)) • F.generator d) msg1R))
        ⟨(p n d).cR, (p n d).idCredR, sig2, (p n d).ead2⟩⟩
  simp only [encodeFamilyMsg2, ← F.smul_encode d y (F.generator d)] at hp2
  rw [← hp2, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg2I, st₂⟩ => ?_)
  dsimp only [Function.comp_def]
  have hTH2I := ops.hHashTH2Eq n d msg2I.gY
    ⟨(p n d).method, (p n d).suite, (x : ZMod (F.order d)) • F.generator d, (p n d).cI,
      (p n d).ead1⟩
  simp only [encodeFamilyMsg1, ← F.smul_encode] at hTH2I
  rw [← hTH2I, ProbComp.eval_pure, PMF.pure_bind]
  have hExtI := ops.hExtractDHEq n d
    ((S n d).hashTH2 msg2I.gY ⟨(p n d).method, (p n d).suite,
      (x : ZMod (F.order d)) • F.generator d, (p n d).cI, (p n d).ead1⟩)
    ((x : ZMod (F.order d)) • msg2I.gY)
  simp only [← F.smul_encode] at hExtI
  rw [← hExtI, ProbComp.eval_pure, PMF.pure_bind, ← ops.hExpandEq, ProbComp.eval_pure,
    PMF.pure_bind, ops.hMask2Eq, PMF.pure_bind]
  simp only [PMF.pure_map, ← F.smul_encode, encEDHOCSigmaFamilyMsg2BindPair_apply,
    encEDHOCMsg2Binding_apply, encEDHOCMsg1_apply, encProd_apply, encBits_apply,
    Function.Embedding.coeFn_mk]

end UniformEDHOCSigmaFamily

end Cslib.Crypto.Protocols.IoT
