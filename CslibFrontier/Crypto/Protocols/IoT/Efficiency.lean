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
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Fixed-Parameter Realizability Helpers for `AuthKEM-EDHOC` and Group OSCORE Reductions

Fixed-parameter fair-coin realizability (`IsPPTOn`) and word-oracle realizability (`IsOraclePPTOn`,
lowered via `Cslib.OracleCodec.toWord` and `Cslib.Probability.PolyCodec`) helpers for every
explicit security reduction defined across:

* `CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity` (`AuthKEM-EDHOC` `PRK_out` and
  `prkOut`-free exporter reductions), and
* `CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity` (cross-mode PRF/DDH/KDF, packet-level
  multi-sender Group Mode CPA/INT-CTXT PRF and AEAD adapters, Group Mode insider countersignature
  forger, packet-level Pairwise Mode insider CPA/INT-CTXT adapters/DDH/KDF/AEAD, and modular
  `prkOut`-free EDHOC / `AuthKEM-EDHOC` → Group OSCORE exporter-composition reductions).

**Scope note:** every certificate in this module freezes the scheme, key/group/digest types,
session parameters, exponent sampler, and reply cap outside `IsPPTOn`/`IsOraclePPTOn`. On
`encUnit` or finite domains this certifies only finite-support realizability with a fixed
constant clock and does **not** establish uniform polynomial time in `log q`, `log |K|`, `log |D|`,
`|p|`, or `maxReply`. For uniform `encUnary`-indexed family certificates over
`PrimeOrderGroupFamily`, see `CslibFrontier.Crypto.Protocols.IoT.EDHOCEfficiency` (re-exported
here).

## Main definitions

* `Cslib.Crypto.Protocols.IoT.AuthKEMEncCtx`: fixed-parameter encoding and primitive-realizability
  context for `AuthKEM-EDHOC` reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive-realizability context for RFC 10021 Group OSCORE reductions and exporter compositions.

## Main results

* `AuthKEM-EDHOC` fixed-parameter helpers: `fixedParam_isPPTOn_authKEMRunFromPRK3e2m`,
  `fixedParam_isOraclePPTOn_authKEMPRK3e2mToPRF`, `fixedParam_isPPTOn_authKEMPRK4e3mToKDF`,
  `fixedParam_isOraclePPTOn_authKEMPRK4e3mToPRF`, `fixedParam_isPPTOn_authKEMFSViewSample`,
  `fixedParam_isPPTOn_authKEMExporterToKeyInd`, `fixedParam_isPPTOn_authKEMFSToKemE`,
  `fixedParam_isPPTOn_authKEMFSToPRK2eKDF`, `fixedParam_isOraclePPTOn_authKEMFSToPRK2ePRF`,
  `fixedParam_isPPTOn_authKEMRespAuthViewSample`,
  `fixedParam_isPPTOn_authKEMRespAuthExporterToKeyInd`, `fixedParam_isPPTOn_authKEMRespAuthToKemR`,
  `fixedParam_isPPTOn_authKEMInitAuthToKemI`, `fixedParam_isPPTOn_authKEMInitAuthExtract`,
  `fixedParam_isPPTOn_authKEMInitAuthToPRK4e3mKDF`,
  `fixedParam_isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF`.
* Group OSCORE & exporter-composition fixed-parameter helpers:
  `fixedParam_isOraclePPTOn_groupOSCORECrossModeToPRF`,
  `fixedParam_isPPTOn_groupOSCORECrossModeToDDH`, `fixedParam_isPPTOn_groupOSCORECrossModeToKDF`,
  `fixedParam_isOraclePPTOn_groupOSCOREMultiSenderCPAToPRF`,
  `fixedParam_isOraclePPTOn_groupOSCOREMultiSenderCPAAdapt`,
  `fixedParam_isOraclePPTOn_groupOSCOREMultiSenderIntCtxtToPRF`,
  `fixedParam_isOraclePPTOn_groupOSCOREMultiSenderIntCtxtAdapt`,
  `fixedParam_isOraclePPTOn_groupOSCOREToCounterSigForger`,
  `fixedParam_isOraclePPTOn_groupOSCOREPairwiseCPAAdapt`,
  `fixedParam_isPPTOn_groupOSCOREPairwiseCPAToDDH`,
  `fixedParam_isPPTOn_groupOSCOREPairwiseCPAToKDF`,
  `fixedParam_isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD`,
  `fixedParam_isOraclePPTOn_groupOSCOREPairwiseIntCtxtAdapt`,
  `fixedParam_isPPTOn_groupOSCOREPairwiseIntCtxtToDDH`,
  `fixedParam_isPPTOn_groupOSCOREPairwiseIntCtxtToKDF`,
  `fixedParam_isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD`,
  `fixedParam_isPPTOn_edhocSigmaOSCOREToExporterCPA`,
  `fixedParam_isOraclePPTOn_edhocSigmaOSCOREToMultiSenderCPA`,
  `fixedParam_isPPTOn_edhocSigmaOSCOREToExporterIntCtxt`,
  `fixedParam_isOraclePPTOn_edhocSigmaOSCOREToMultiSenderIntCtxt`,
  `fixedParam_isPPTOn_authKEMOSCOREToExporterCPA`,
  `fixedParam_isOraclePPTOn_authKEMOSCOREToMultiSenderCPA`.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability Turing.MultiTapeTM
open scoped NonceCipher Cslib.Crypto.ROBitString

/-! ### 1. `AuthKEM-EDHOC` and Group OSCORE Encodings and Word-Oracle Helpers -/

section Encodings

variable {G MK K D CID Cred EAD PK Sig CT3 PKE SKE CTE PKR SKR CTR PKI SKI CTI SS
  M C N SID GID PT2 : Type}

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

/-- Framed encoding of a packet-level multi-sender Group OSCORE CPA query
`(pair, ad, (sid, piv))`. -/
abbrev encMultiPivCPAQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encSID : SID ↪ List Bool) : (MessagePair M × D × (SID × ℕ)) ↪ List Bool :=
  encExtCPAQuery encM encD encSID encNat

/-- Framed encoding of a packet-level multi-sender Group OSCORE INT-CTXT encryption query
`⟨msg, ad, (sid, piv)⟩`. -/
abbrev encMultiPivEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encSID : SID ↪ List Bool) : NonceCipher.EncQuery M D (SID × ℕ) ↪ List Bool :=
  NonceCipher.encEncQuery encM encD (encProd encSID encNat)

/-- Framed encoding of an optional packet-level multi-sender Group OSCORE forgery. -/
abbrev encOptMultiPktForgery (encC : C ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encD : D ↪ List Bool) (encSID : SID ↪ List Bool) :
    Option (NonceCipher.Forgery (GroupOSCOREGroupPacket C Sig) D (SID × ℕ)) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery (encGroupOSCOREGroupPacket encC encSig) encD
    (encProd encSID encNat))

/-- Framed encoding of an optional multi-sender Group OSCORE AEAD forgery over `SID × N`. -/
abbrev encOptMultiForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encSID : SID ↪ List Bool) (encN : N ↪ List Bool) :
    Option (NonceCipher.Forgery C D (SID × N)) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery encC encD (encProd encSID encN))

/-- Framed encoding of a packet-level Pairwise Mode CPA query `(pair, ad, piv)`. -/
abbrev encPairwisePivCPAQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) :
    (MessagePair M × D × ℕ) ↪ List Bool :=
  encSingleCPAQuery encM encD encNat

/-- Framed encoding of a packet-level Pairwise Mode INT-CTXT encryption query `⟨msg, ad, piv⟩`. -/
abbrev encPairwisePivEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) :
    NonceCipher.EncQuery M D ℕ ↪ List Bool :=
  NonceCipher.encEncQuery encM encD encNat

/-- Framed encoding of an optional packet-level Pairwise Mode forgery over `piv : ℕ`. -/
abbrev encOptPivForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool) :
    Option (NonceCipher.Forgery C D ℕ) ↪ List Bool :=
  encOptForgery encC encD encNat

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

/-- Framed encoding of an AuthKEM post-`PRK_3e2m` `PRK_out` continuation input
`(view, ct3, prkOut)`. -/
abbrev encAuthKEMTailContIn {V : Type} (encV : V ↪ List Bool) (encCT3 : CT3 ↪ List Bool)
    (encK : K ↪ List Bool) : (V × CT3 × K) ↪ List Bool :=
  encProd encV (encProd encCT3 encK)

/-- Framed encoding of Cross-Mode KDF side information `(pkS, pkR, uGroup)`. -/
abbrev encCrossModeKDFInfo (encG : G ↪ List Bool) (encK : K ↪ List Bool) :
    (G × G × K) ↪ List Bool :=
  encProd encG (encProd encG encK)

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

/-- Shared open stateful `PolyCodec` helper: runs `AWord (prepare caller)` through a stateful
handler `handler caller` targeting an outer word oracle via `pcOut.codec.toWord`. -/
private theorem isOraclePPTOn_toWord_run_polyCodec_open
    {α Caller Q R Q' R' Out State : Type}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encQ' : Q' ↪ List Bool} {encR' : R' ↪ List Bool}
    {encOut : Out ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR) (pcOut : PolyCodec Q' R' encQ' encR')
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit Out} (hA : IsOraclePPTOn encSrc encOut AWord)
    (handler : Caller → Q → StateT State (ProbOracleComp fun _ : Q' => R') R)
    (hTyped : IsOraclePPTOn (encStatefulQuery encCaller encQ encSt) (encProd encR encSt)
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler p.1 p.2.1 p.2.2))
    (init : State) {growth : Caller → List Bool → ℕ}
    (hGrowth : PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      fun p => growth p.1 p.2)
    (hPreserve : ∀ caller q st res,
      res ∈ OracleComp.support
        (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler caller q st)) →
      (encSt res.2).length ≤ (encSt st).length + growth caller (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn encCaller (encProd encOut encSt) fun caller =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler caller))
          (pcIn.codec.adapt (AWord (prepare caller)))).run init) := by
  let typedW : Caller → Q → StateT State (FunctionOracleComp Unit) R :=
    fun c q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler c q st)
  have hHandler := IsOraclePPTOn.functionOracle_state (Caller := Caller) (input := encCaller)
    (opEncoding := encUnit) (typed := typedW)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply hTyped
  have hRun := hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encSt)
    (handler := fun c req st => pcIn.codec.functionOracle (typedW c) req st)
    hPrepare hHandler (.const init) (fun _ _ => True) (fun _ => trivial) (growth := growth) hGrowth
    fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      unfold OracleCodec.functionOracle at hres
      cases hd : pcIn.codec.decodeQuery req with
      | none =>
        simp only [hd] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact Nat.le_add_right _ _
      | some q =>
        simp only [hd] at hres
        change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typedW caller q).run st)
          at hres
        rw [StateT.run_map] at hres
        obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
        exact hreq ▸ hPreserve caller q st raw hraw
  refine hRun.of_eq fun caller => ?_
  have hsim := ProbOracleComp.simulate_simulateState
    (pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply)
    (handler caller) (pcIn.codec.adapt (AWord (prepare caller))) init
  dsimp only [ProbOracleComp.simulateState] at hsim
  simp only [OracleCodec.toWord, typedW]
  rw [hsim, OracleCodec.interpret_adapt]

/-- Shared closed stateful `PolyCodec` helper: runs `AWord (prepare caller)` through a closed
stateful `ProbComp` handler `typed caller` with bounded state growth. -/
private theorem isPPTOn_run_polyCodec_closed
    {α Caller Q R Out State : Type}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : Out ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR)
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit Out} (hA : IsOraclePPTOn encSrc encOut AWord)
    (typed : Caller → Q → StateT State ProbComp R)
    (hTyped : IsPPTOn (encProd encCaller (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.1 p.2.1 p.2.2)
    (init : State) {growth : Caller → List Bool → ℕ}
    (hGrowth : PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      fun p => growth p.1 p.2)
    (hPreserve : ∀ caller q st res, res ∈ (ProbComp.eval (typed caller q st)).support →
      (encSt res.2).length ≤ (encSt st).length + growth caller (pcIn.codec.encodeQuery q).2) :
    IsPPTOn encCaller (encProd encOut encSt) fun caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (typed caller))
        (pcIn.codec.adapt (AWord (prepare caller)))).run init := by
  have hHandler := isPPTOn_functionOracle_closed (typed := typed) pcIn hTyped
  have hRun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encSt)
    (handler := fun c req st => pcIn.codec.functionOracle (typed c) req st)
    hPrepare hHandler (.const init) (fun _ _ => True) (fun _ => trivial) (growth := growth) hGrowth
    fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      unfold OracleCodec.functionOracle at hres
      cases hd : pcIn.codec.decodeQuery req with
      | none =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval (pure ([], st))).support at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres; exact Nat.le_add_right _ _
      | some q =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval ((pcIn.codec.encodeReply q <$> typed caller q).run st)).support
          at hres
        rw [StateT.run_map, ProbComp.eval_map] at hres
        obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
        exact hreq ▸ hPreserve caller q st raw hraw
  exact hRun.congr fun caller => by simp only [OracleCodec.interpret_adapt]

/-- Specialization of `isOraclePPTOn_toWord_run_polyCodec_open` to `Bool × List Log` seen-list
handlers that only preserve `seen` or prepend `logOf q` (with `encLog (logOf q)` bounded by
`encQ q`). -/
private theorem isOraclePPTOn_toWord_run_seenLog
    {α Caller Q R Q' R' Out Log : Type}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encQ' : Q' ↪ List Bool} {encR' : R' ↪ List Bool}
    {encOut : Out ↪ List Bool} {encLog : Log ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR) (pcOut : PolyCodec Q' R' encQ' encR')
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit Out} (hA : IsOraclePPTOn encSrc encOut AWord)
    (handler : Caller → Q → StateT (Bool × List Log) (ProbOracleComp fun _ : Q' => R') R)
    (hTyped : IsOraclePPTOn (encStatefulQuery encCaller encQ (encProd encBool (encList encLog)))
      (encProd encR (encProd encBool (encList encLog)))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler p.1 p.2.1 p.2.2))
    (logOf : Q → Log) (hLogLen : ∀ q, (encLog (logOf q)).length ≤ (encQ q).length)
    (hStep : ∀ caller q st res,
      res ∈ OracleComp.support
        (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler caller q st)) →
      res.2.2 = st.2 ∨ res.2.2 = logOf q :: st.2) :
    IsOraclePPTOn encCaller (encProd encOut (encProd encBool (encList encLog))) fun caller =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler caller))
          (pcIn.codec.adapt (AWord (prepare caller)))).run (true, [])) := by
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  let growth (_ : Caller) (w : List Bool) : ℕ := 8 * (cq * (w.length + 1) ^ dq) + 16
  refine isOraclePPTOn_toWord_run_polyCodec_open pcIn pcOut hPrepare hA handler hTyped (true, [])
    (growth := growth) (by dsimp only [growth]; growth_poly) fun caller q st res hres => ?_
  rcases st with ⟨ok, seen⟩; rcases res with ⟨r, ok', seen'⟩
  have hL : (encLog (logOf q)).length ≤ cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq :=
    (hLogLen q).trans (hqLen q)
  rcases hStep caller q (ok, seen) (r, ok', seen') hres with rfl | rfl <;> enc_len [growth]

private theorem seenLog_support_optQuery {Q' ROut Log N CT Sig : Type}
    {encQ' : Q' ↪ List Bool} {encR' : Option CT ↪ List Bool}
    (pcOut : PolyCodec Q' (Option CT) encQ' encR')
    (optN : Option N) (cond : N → Bool) (qOut : N → Q') (samp : N → CT → ProbComp Sig)
    (mkOut : CT → Sig → ROut) (key : Log) (seen : List Log)
    (res : Option ROut × Bool × List Log)
    (hres : res ∈ OracleComp.support (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (match optN with
      | some n =>
        if cond n then do
          match ← ProbOracleComp.query (qOut n) with
          | some ct =>
            let sig ← ProbOracleComp.sample (samp n ct)
            pure (some (mkOut ct sig), (true, key :: seen))
          | none => pure (none, (false, seen))
        else pure (none, (false, seen))
      | none => pure (none, (false, seen))))) :
    res.2.2 = seen ∨ res.2.2 = key :: seen := by
  cases optN with
  | none =>
    simp only [OracleCodec.toWord_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inl rfl
  | some n =>
    dsimp only at hres; split_ifs at hres
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query] at hres
      obtain ⟨optCt, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      cases optCt with
      | none =>
        simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inl rfl
      | some ct =>
        simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample,
          OracleCodec.toWord_pure] at hres
        obtain ⟨_, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inr rfl
    · simp only [OracleCodec.toWord_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inl rfl

private theorem seenLog_support_directQuery {Q' R' Log N : Type}
    {encQ' : Q' ↪ List Bool} {encR' : R' ↪ List Bool}
    (pcOut : PolyCodec Q' R' encQ' encR')
    (optN : Option N) (cond : N → Bool) (qOut : N → Q') (dflt : R') (key : Log) (seen : List Log)
    (res : R' × Bool × List Log)
    (hres : res ∈ OracleComp.support (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (match optN with
      | some n =>
        if cond n then do
          let r ← ProbOracleComp.query (qOut n)
          pure (r, (true, key :: seen))
        else pure (dflt, (false, seen))
      | none => pure (dflt, (false, seen))))) :
    res.2.2 = seen ∨ res.2.2 = key :: seen := by
  cases optN with
  | none =>
    simp only [OracleCodec.toWord_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inl rfl
  | some n =>
    dsimp only at hres; split_ifs at hres
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_pure] at hres
      obtain ⟨_, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inr rfl
    · simp only [OracleCodec.toWord_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres; exact Or.inl rfl

private theorem encMultiPivEncQuery_parts_le {M D SID : Type}
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encSID : SID ↪ List Bool}
    {msg : M} {ad : D} {sid : SID} {piv Q : ℕ}
    (hQ : (encMultiPivEncQuery encM encD encSID ⟨msg, ad, (sid, piv)⟩).length ≤ Q) :
    (encM msg).length ≤ Q ∧ (encD ad).length ≤ Q ∧
      (encSID sid).length ≤ Q ∧ (encNat piv).length ≤ Q ∧
      (encProd encSID encNat (sid, piv)).length ≤ Q :=
  ⟨by enc_len [encMultiPivEncQuery, NonceCipher.encEncQuery_apply] at hQ ⊢,
   by enc_len [encMultiPivEncQuery, NonceCipher.encEncQuery_apply] at hQ ⊢,
   by enc_len [encMultiPivEncQuery, NonceCipher.encEncQuery_apply] at hQ ⊢,
   by enc_len [encMultiPivEncQuery, NonceCipher.encEncQuery_apply] at hQ ⊢,
   by enc_len [encMultiPivEncQuery, NonceCipher.encEncQuery_apply] at hQ ⊢⟩

/-! ### 2. Fixed-Parameter `AuthKEM-EDHOC` Realizability Helpers -/

/-- Fixed-parameter encoding and primitive-realizability context for an `AuthKEMEDHOCScheme`.
Freezing the scheme and key/digest types outside `IsPPTOn` certifies fixed-parameter realizability
and does **not** bound runtime uniformly in `log |K|` or `|p|`. -/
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
  /-- Fixed-parameter uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Fixed-parameter `kemE.keyGen`. -/
  hKemEKeyGen : IsPPTOn encUnit (encProd encPKE encSKE) fun _ => S.kemE.keyGen
  /-- Fixed-parameter `kemE.encaps`. -/
  hKemEEncaps : IsPPTOn encPKE (encProd encCTE encSS) S.kemE.encaps
  /-- Fixed-parameter `kemR.keyGen`. -/
  hKemRKeyGen : IsPPTOn encUnit (encProd encPKR encSKR) fun _ => S.kemR.keyGen
  /-- Fixed-parameter `kemR.encaps`. -/
  hKemREncaps : IsPPTOn encPKR (encProd encCTR encSS) S.kemR.encaps
  /-- Poly-time `kemR.decaps`. -/
  hKemRDecaps : ComputableInPolyTime (fun (skR, ctR) => S.kemR.decaps skR ctR)
    (encProd encSKR encCTR) (encSilentOption encSS)
  /-- Fixed-parameter `kemI.keyGen`. -/
  hKemIKeyGen : IsPPTOn encUnit (encProd encPKI encSKI) fun _ => S.kemI.keyGen
  /-- Fixed-parameter `kemI.encaps`. -/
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
/-- Forward-secrecy `PRK_out` adversary input encoding `(view, prkOut)`. -/
abbrev AuthKEMEncCtx.encFSAdvIn := encProd ctx.encFSView ctx.encK
/-- Forward-secrecy exporter adversary input encoding `(view, (ms, salt))`. -/
abbrev AuthKEMEncCtx.encFSExporterAdvIn := encProd ctx.encFSView (encKeyPair ctx.encK)
/-- Responder-auth `PRK_out` adversary input encoding `(view, prkOut)`. -/
abbrev AuthKEMEncCtx.encRAAdvIn := encProd ctx.encRAView ctx.encK
/-- Responder-auth exporter adversary input encoding `(view, (ms, salt))`. -/
abbrev AuthKEMEncCtx.encRAExporterAdvIn := encProd ctx.encRAView (encKeyPair ctx.encK)
/-- Active KCI phase-1 input encoding `(pkI, pkR, skR)`. -/
abbrev AuthKEMEncCtx.encInitP1In := encProd ctx.encPKI (encProd ctx.encPKR ctx.encSKR)
/-- Active KCI phase-2 input encoding `(st, msg2, encE)`. -/
abbrev AuthKEMEncCtx.encInitP2In {St : Type} (encSt : St ↪ List Bool) :=
  encProd encSt (encProd ctx.encM2 (encProd ctx.encCTE ctx.encSS))
/-- Active KCI extracted-triple option encoding `Option (K × D × K)`. -/
abbrev AuthKEMEncCtx.encInitExtractOut :=
  encSilentOption (encProd ctx.encK (encProd ctx.encD ctx.encK))

/-- Fixed-parameter realizability helper for `authKEMRunFromPRK3e2m`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or scheme parameters. -/
theorem fixedParam_isPPTOn_authKEMRunFromPRK3e2m
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk3e2m) => S.authKEMRunFromPRK3e2m ideal cont pref prk3e2m := by
  have := ctx.hExpand; have := ctx.hExtractNext; have := ctx.hHashCtx3
  have := ctx.hAead3Enc; have := ctx.hUnifK; have := ctx.hHashTH4
  unfold AuthKEMEDHOCScheme.authKEMRunFromPRK3e2m; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `authKEMPRK3e2mToPRF`. On `encUnit` this
collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`, or
`maxReply`. -/
theorem fixedParam_isOraclePPTOn_authKEMPRK3e2mToPRF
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
  have := ctx.hExtractNext; have := ctx.hHashCtx3; have := ctx.hExpand
  have := ctx.hAead3Enc; have := ctx.hUnifK; have := ctx.hHashTH4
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
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMPRK4e3mToKDF`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or scheme parameters. -/
theorem fixedParam_isPPTOn_authKEMPRK4e3mToKDF
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => cont v ct3 kOut) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk4e3m) => S.authKEMPRK4e3mToKDF ideal cont pref prk4e3m := by
  have := ctx.hUnifK; have := ctx.hHashCtx3; have := ctx.hExpand
  have := ctx.hAead3Enc; have := ctx.hHashTH4
  unfold AuthKEMEDHOCScheme.authKEMPRK4e3mToKDF; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `authKEMPRK4e3mToPRF`. On `encUnit` this
collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`, or
`maxReply`. -/
theorem fixedParam_isOraclePPTOn_authKEMPRK4e3mToPRF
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
  have := ctx.hUnifK; have := ctx.hHashCtx3; have := ctx.hAead3Enc; have := ctx.hHashTH4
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
  rw [heq]; realize_ppt

private theorem computable_authKEM_resp1Det (p : EDHOCSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (msg1, encE, encI) => S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI)
      (encProd ctx.encM1 (encProd (encProd ctx.encCTE ctx.encSS) (encProd ctx.encCTI ctx.encSS)))
      (encProd ctx.encM2
        (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
          ctx.encEAD)) := by
  have := ctx.hHashTH2; have := ctx.hExtract2e; have := ctx.hExpand; have := ctx.hMask2
  unfold AuthKEMEDHOCScheme.resp1Det; dsimp only; realize_ppt

private theorem computable_authKEM_resp2 [DecidableEq K] :
    ComputableInPolyTime
      (fun (skR, st, msg3) => S.resp2 skR st msg3)
      (encProd ctx.encSKR
        (encProd
          (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
            ctx.encEAD)
          ctx.encM3))
      (encSilentOption (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)) := by
  have := ctx.hKemRDecaps; have := ctx.hExtractNext; have := ctx.hHashTH3; have := ctx.hExpand
  have := ctx.hAead3Dec; have := ctx.hHashCtx3; have := ctx.hHashTH4; have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.resp2; dsimp only; realize_ppt

private theorem isPPTOn_authKEMFSCont
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, kOut) => A v kOut) :
    IsPPTOn (encAuthKEMTailContIn ctx.encFSPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => AuthKEMEDHOCScheme.authKEMFSCont A v ct3 kOut := by
  unfold AuthKEMEDHOCScheme.authKEMFSCont
  realize_ppt

private theorem isPPTOn_authKEMRespAuthCont
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, kOut) => A v kOut) :
    IsPPTOn (encAuthKEMTailContIn ctx.encRAPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut) => AuthKEMEDHOCScheme.authKEMRespAuthCont A v ct3 kOut := by
  unfold AuthKEMEDHOCScheme.authKEMRespAuthCont
  realize_ppt

/-- Fixed-parameter realizability helper for `authKEMFSViewSample`. On `encUnit` this collapses to
a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMFSViewSample (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn encUnit ctx.encFSView fun _ => S.authKEMFSViewSample p := by
  have := ctx.hKemIKeyGen; have := ctx.hKemRKeyGen; have := ctx.hKemEKeyGen
  have := ctx.hKemEEncaps; have := ctx.hKemIEncaps; have := ctx.hKemREncaps
  have := computable_authKEM_resp1Det ctx p; have := ctx.hExtractNext; have := ctx.hHashTH3
  have := ctx.hExpand; have := ctx.hHashCtx3; have := ctx.hAead3Enc
  unfold AuthKEMEDHOCScheme.authKEMFSViewSample; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMExporterToKeyInd`. Does **not** bound runtime
uniformly in `log |K|`. -/
theorem fixedParam_isPPTOn_authKEMExporterToKeyInd
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSExporterAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn ctx.encFSAdvIn encBool fun (v, prkOut) => S.authKEMExporterToKeyInd A v prkOut := by
  have := ctx.hExpand; have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.authKEMExporterToKeyInd; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMFSToKemE`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMFSToKemE
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, kOut) => A v kOut) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKE ctx.encCTE ctx.encSS) encBool
      (S.authKEMFSToKemE ideal p A) := by
  have := ctx.hKemIKeyGen; have := ctx.hKemRKeyGen; have := ctx.hKemIEncaps; have := ctx.hKemREncaps
  have := ctx.hExtractNext; have := ctx.hHashTH3; have := computable_authKEM_resp1Det ctx p
  have := fixedParam_isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToKemE; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMFSToPRK2eKDF`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMFSToPRK2eKDF
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, kOut) => A v kOut) :
    IsPPTOn (encProd (encProd ctx.encPKE ctx.encCTE) ctx.encK) encBool
      fun (pkct, prk2e) => S.authKEMFSToPRK2eKDF ideal p A pkct prk2e := by
  have := ctx.hKemIKeyGen; have := ctx.hKemRKeyGen; have := ctx.hKemIEncaps; have := ctx.hKemREncaps
  have := ctx.hHashTH2; have := ctx.hExpand; have := ctx.hMask2; have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := fixedParam_isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToPRK2eKDF; dsimp only; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `authKEMFSToPRK2ePRF`. On `encUnit` this
collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`,
`|p|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_authKEMFSToPRK2ePRF
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, kOut) => A v kOut)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.authKEMFSToPRK2ePRF ideal p A) := by
  have ⟨_, _, _, _, _, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hKemEKeyGen, ctx.hKemEEncaps, ctx.hKemIKeyGen, ctx.hKemRKeyGen, ctx.hKemIEncaps,
      ctx.hKemREncaps, ctx.hHashTH2, ctx.hMask2, ctx.hExtractNext, ctx.hHashTH3⟩
  have := fixedParam_isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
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
  rw [heq]; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMRespAuthViewSample`. On `encUnit` this
collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`, or
`|p|`. -/
theorem fixedParam_isPPTOn_authKEMRespAuthViewSample (p : EDHOCSessionParams CID Cred EAD) :
    IsPPTOn encUnit ctx.encRAView fun _ => S.authKEMRespAuthViewSample p := by
  have := ctx.hKemRKeyGen; have := ctx.hKemREncaps; have := ctx.hKemEKeyGen; have := ctx.hKemIKeyGen
  have := ctx.hKemEEncaps; have := ctx.hKemIEncaps; have := computable_authKEM_resp1Det ctx p
  have := ctx.hExtractNext; have := ctx.hHashTH3; have := ctx.hExpand; have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  unfold AuthKEMEDHOCScheme.authKEMRespAuthViewSample; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMRespAuthExporterToKeyInd`. Does **not** bound
runtime uniformly in `log |K|`. -/
theorem fixedParam_isPPTOn_authKEMRespAuthExporterToKeyInd
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAExporterAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn ctx.encRAAdvIn encBool fun (v, prkOut) =>
      S.authKEMRespAuthExporterToKeyInd A v prkOut := by
  have := ctx.hExpand; have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.authKEMRespAuthExporterToKeyInd; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMRespAuthToKemR`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMRespAuthToKemR
    (ideal : Bool) (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, kOut) => A v kOut) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKR ctx.encCTR ctx.encSS) encBool
      (S.authKEMRespAuthToKemR ideal p A) := by
  have := ctx.hKemEKeyGen; have := ctx.hKemIKeyGen; have := ctx.hKemEEncaps; have := ctx.hKemIEncaps
  have := ctx.hExtractNext; have := ctx.hHashTH3; have := computable_authKEM_resp1Det ctx p
  have := fixedParam_isPPTOn_authKEMRunFromPRK3e2m ctx ideal
    (AuthKEMEDHOCScheme.authKEMRespAuthCont A) (isPPTOn_authKEMRespAuthCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMRespAuthToKemR; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMInitAuthToKemI`. Does **not** bound runtime
uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMInitAuthToKemI [DecidableEq K]
    {St : Type} (encSt : St ↪ List Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn (ROBitString.encKemChallenge ctx.encPKI ctx.encCTI ctx.encSS) encBool
      (S.authKEMInitAuthToKemI p A) := by
  have := ctx.hKemRKeyGen; have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p; have := computable_authKEM_resp2 ctx
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToKemI; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMInitAuthExtract`. On `encUnit` this collapses
to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`, or `|p|`. -/
theorem fixedParam_isPPTOn_authKEMInitAuthExtract
    {St : Type} (encSt : St ↪ List Bool)
    (p : EDHOCSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn encUnit ctx.encInitExtractOut fun _ => S.authKEMInitAuthExtract p A := by
  have := ctx.hKemIKeyGen; have := ctx.hKemIEncaps; have := ctx.hKemRKeyGen; have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p; have := ctx.hKemRDecaps; have := ctx.hExtractNext
  have := ctx.hHashTH3; have := ctx.hExpand; have := ctx.hAead3Dec; have := ctx.hHashCtx3
  unfold AuthKEMEDHOCScheme.authKEMInitAuthExtract; dsimp only; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMInitAuthToPRK4e3mKDF`. Does **not** bound
runtime uniformly in `log |K|` or `log |D|`. -/
theorem fixedParam_isPPTOn_authKEMInitAuthToPRK4e3mKDF [DecidableEq K] :
    IsPPTOn (encProd ctx.encInitExtractOut ctx.encK) encBool
      fun (info, prk4e3m) => S.authKEMInitAuthToPRK4e3mKDF info prk4e3m := by
  have := ctx.hExpand
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToPRK4e3mKDF; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `authKEMInitAuthToPRK4e3mPRF`. On `encUnit`
this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`, `log |D|`,
`|p|`, or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF [DecidableEq K]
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
  have := fixedParam_isPPTOn_authKEMInitAuthExtract ctx encSt p A hP1 hP2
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
  rw [heq]; realize_ppt

end AuthKEMCerts

/-! ### 3. Fixed-Parameter RFC 10021 Group OSCORE Realizability Helpers -/

section GroupOSCOREAndComposition

variable {C₀ D₀ N₀ : Type}

/-- File-local polynomial-time encoding of `NonceCipher.IntCtxtState`. -/
private enc_structure encIoTIntCtxtState (encC : C₀ ↪ List Bool) (encD : D₀ ↪ List Bool)
    (encN : N₀ ↪ List Bool) : NonceCipher.IntCtxtState C₀ D₀ N₀ where
  ok : encBool, seen : (encList encN), log : (encList (NonceCipher.encForgery encC encD encN))

/-- Fixed-parameter encoding, exponent-sampler, and primitive-realizability context for a
`GroupOSCOREScheme`. Freezing `S`, `q`, `G`, `MK`, `K`, `N`, and `sampleExp` outside `IsPPTOn`
certifies fixed-parameter realizability and does **not** bound runtime uniformly in `log q`,
`log |MK|`, `log |K|`, or `log |N|`. -/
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
  /-- Encoding of countersignature signing keys. -/
  encSK : SK ↪ List Bool
  /-- Encoding of countersignatures. -/
  encSig : Sig ↪ List Bool
  /-- Fixed-parameter scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time scalar multiplication in `ZMod q`. -/
  hMulExp : ComputableInPolyTime (fun p : ZMod q × ZMod q => p.1 * p.2)
    (encProd encExp encExp) encExp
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
  /-- Poly-time `mkNonce` (returning `Option N`). -/
  hMkNonce : ComputableInPolyTime (fun (civ, sid, piv) => S.mkNonce civ sid piv)
    (encProd encN (encProd encSID encNat)) (encSilentOption encN)
  /-- Poly-time single-user `aead.encrypt`. -/
  hAeadEnc : ComputableInPolyTime (fun (k, m, ad, n) => S.aead.encrypt k m ad n)
    (encNonceCipherInput encK encM encD encN) encCT
  /-- Poly-time single-user `aead.decrypt`. -/
  hAeadDec : ComputableInPolyTime (fun (k, c, ad, n) => S.aead.decrypt k c ad n)
    (encNonceCipherInput encK encCT encD encN) (encSilentOption encM)
  /-- Fixed-parameter `counterSig.sign`. -/
  hSigSign : IsPPTOn (encProd encSK (encCounterSigPayload encCT encD encN)) encSig
    fun (skS, payload) => S.counterSig.sign skS payload
  /-- Poly-time `counterSig.verify`. -/
  hSigVerify : ComputableInPolyTime
    (fun (pkS, payload, sig) => S.counterSig.verify pkS payload sig)
    (encProd encPK (encProd (encCounterSigPayload encCT encD encN) encSig)) encBool

section GroupOSCORECerts

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G]
  {S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig}
  {sampleExp : ProbComp (ZMod q)} (ctx : GroupOSCOREEncCtx S sampleExp)

/-- Single-user CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encCPAQuery := encSingleCPAQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender AEAD CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiCPAQuery := encExtCPAQuery ctx.encM ctx.encD ctx.encSID ctx.encN
/-- Packet-level multi-sender CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiPivCPAQ := encMultiPivCPAQuery ctx.encM ctx.encD ctx.encSID
/-- Single-user INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encEncQ := NonceCipher.encEncQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender AEAD INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiEncQ :=
  NonceCipher.encEncQuery ctx.encM ctx.encD (encProd ctx.encSID ctx.encN)
/-- Packet-level multi-sender INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiPivEncQ := encMultiPivEncQuery ctx.encM ctx.encD ctx.encSID
/-- Packet-level Pairwise Mode CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encPairwisePivCPAQ := encPairwisePivCPAQuery ctx.encM ctx.encD
/-- Packet-level Pairwise Mode INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encPairwisePivEncQ := encPairwisePivEncQuery ctx.encM ctx.encD
/-- Group Mode packet encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encGroupPkt := encGroupOSCOREGroupPacket ctx.encCT ctx.encSig
/-- Optional packet-level multi-sender forgery encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encOptMultiPktForg :=
  encOptMultiPktForgery ctx.encCT ctx.encSig ctx.encD ctx.encSID
/-- Cross-mode adversary input encoding `(pkS, pkR, (kGroup, kPair))` shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encCrossModeIn :=
  encProd ctx.encG (encProd ctx.encG (encKeyPair ctx.encK))

private theorem computable_messagePair_select {M : Type} (encM : M ↪ List Bool) (b : Bool) :
    ComputableInPolyTime (fun p : MessagePair M => p.select b) (encMessagePair encM) encM := by
  cases b <;> (unfold MessagePair.select; dsimp only [cond]; realize_ppt)

private theorem mkNonce_enc_len_le {cn dn IVL SL PL : ℕ}
    (hnLen : ∀ p : N × SID × ℕ, (encSilentOption ctx.encN (S.mkNonce p.1 p.2.1 p.2.2)).length ≤
      cn * ((encProd ctx.encN (encProd ctx.encSID encNat) p).length + 1) ^ dn)
    {civ nonce : N} {sid : SID} {piv : ℕ} (hN : S.mkNonce civ sid piv = some nonce)
    (hIV : (ctx.encN civ).length ≤ IVL) (hS : (ctx.encSID sid).length ≤ SL)
    (hP : (encNat piv).length ≤ PL) :
    (ctx.encN nonce).length ≤ cn * (2 * IVL + 2 * SL + 2 * PL + 8) ^ dn := by
  have h0 := hnLen (civ, sid, piv)
  dsimp only at h0
  rw [hN] at h0
  have hNon : (ctx.encN nonce).length ≤ (encSilentOption ctx.encN (some nonce)).length := by enc_len
  exact hNon.trans (h0.trans (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left (by enc_len) dn)))

private theorem aeadEnc_enc_len_le {ce de KL ML DL NL : ℕ}
    (heLen : ∀ p : K × M × D × N, (ctx.encCT (S.aead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
      ce * ((encNonceCipherInput ctx.encK ctx.encM ctx.encD ctx.encN p).length + 1) ^ de)
    {k : K} {m : M} {ad : D} {n : N}
    (hK : (ctx.encK k).length ≤ KL) (hM : (ctx.encM m).length ≤ ML)
    (hD : (ctx.encD ad).length ≤ DL) (hN : (ctx.encN n).length ≤ NL) :
    (ctx.encCT (S.aead.encrypt k m ad n)).length ≤
      ce * (2 * KL + 2 * ML + 2 * DL + 2 * NL + 8) ^ de :=
  (heLen (k, m, ad, n)).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len) de))

private theorem encIoTIntCtxtState_fail_le {CT' D' N' : Type}
    (encCT' : CT' ↪ List Bool) (encD' : D' ↪ List Bool) (encN' : N' ↪ List Bool)
    (st : NonceCipher.IntCtxtState CT' D' N') (B : ℕ) :
    (encIoTIntCtxtState encCT' encD' encN' ⟨false, st.seen, st.log⟩).length ≤
      (encIoTIntCtxtState encCT' encD' encN' st).length + B := by
  enc_len [encIoTIntCtxtState_apply]

private theorem encIoTIntCtxtState_cons_le {CT' D' N' : Type}
    (encCT' : CT' ↪ List Bool) (encD' : D' ↪ List Bool) (encN' : N' ↪ List Bool)
    (st : NonceCipher.IntCtxtState CT' D' N') {ct : CT'} {ad : D'} {n : N'} {CL DL NL : ℕ}
    (hC : (encCT' ct).length ≤ CL) (hD : (encD' ad).length ≤ DL) (hN : (encN' n).length ≤ NL) :
    (encIoTIntCtxtState encCT' encD' encN' ⟨true, n :: st.seen, ⟨ct, ad, n⟩ :: st.log⟩).length ≤
      (encIoTIntCtxtState encCT' encD' encN' st).length + (16 * CL + 16 * DL + 32 * NL + 64) := by
  enc_len [encIoTIntCtxtState_apply, NonceCipher.encForgery_apply]

private theorem isOraclePPTOn_toWord_prf_sign_handler
    {Q St : Type} {encQ : Q ↪ List Bool} {encSt : St ↪ List Bool}
    (toIV : K → N) (sk : SID → SK)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (pcOut : PolyCodec (Option SID) K (encSilentOption ctx.encSID) ctx.encK)
    (getSID : Q → SID) (getPiv : Q → ℕ) (getM : Q → M) (getAD : Q → D)
    (hSID : ComputableInPolyTime getSID encQ ctx.encSID)
    (hPiv : ComputableInPolyTime getPiv encQ encNat)
    (hM : ComputableInPolyTime getM encQ ctx.encM)
    (hAD : ComputableInPolyTime getAD encQ ctx.encD)
    (guard : K → Q → St → N → Bool)
    (hGuard : ComputableInPolyTime (fun p : (K × Q × St) × N => guard p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encStatefulQuery ctx.encK encQ encSt) ctx.encN) encBool)
    (okSt : Q → St → CT → St) (failSt : St → St)
    (hOkSt : ComputableInPolyTime (fun p : Q × St × CT => okSt p.1 p.2.1 p.2.2)
      (encProd encQ (encProd encSt ctx.encCT)) encSt)
    (hFailSt : ComputableInPolyTime failSt encSt encSt)
    (handler : K → Q → StateT St (ProbOracleComp fun _ : Option SID => K)
      (Option (GroupOSCOREGroupPacket CT Sig)))
    (hEq : ∀ ivKey q st,
      handler ivKey q st =
        match S.mkNonce (toIV ivKey) (getSID q) (getPiv q) with
        | some nonce =>
          if guard ivKey q st nonce then do
            let key ← ProbOracleComp.query (spec := fun _ : Option SID => K) (some (getSID q))
            let ct := S.aead.encrypt key (getM q) (getAD q) nonce
            let sig ← ProbOracleComp.sample (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce))
            pure (some ⟨ct, sig⟩, okSt q st ct)
          else pure (none, failSt st)
        | none => pure (none, failSt st)) :
    IsOraclePPTOn (encStatefulQuery ctx.encK encQ encSt)
      (encProd (encSilentOption ctx.encGroupPkt) encSt)
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler p.1 p.2.1 p.2.2) := by
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨ctx.hMkNonce, ctx.hAeadEnc, ctx.hSigSign⟩
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hRun : IsOraclePPTOn (encStatefulQuery ctx.encK encQ encSt)
      (encProd (encSilentOption ctx.encGroupPkt) encSt) (fun p : K × Q × St =>
      match S.mkNonce (toIV p.1) (getSID p.2.1) (getPiv p.2.1) with
      | some nonce =>
        if guard p.1 p.2.1 p.2.2 nonce then do
          let key ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (some (getSID p.2.1))
          let ct := S.aead.encrypt key (getM p.2.1) (getAD p.2.1) nonce
          let sig ← ProbOracleComp.sample
            (S.counterSig.sign (sk (getSID p.2.1)) (ct, getAD p.2.1, nonce))
          pure (some ⟨ct, sig⟩, okSt p.2.1 p.2.2 ct)
        else pure (none, failSt p.2.2)
      | none => pure (none, failSt p.2.2)) := by realize_ppt
  refine hRun.of_eq fun ⟨ivKey, q, st⟩ => ?_
  rw [hEq]
  cases S.mkNonce (toIV ivKey) (getSID q) (getPiv q) with
  | none => simp only [OracleCodec.toWord_pure]
  | some nonce =>
    dsimp only
    split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_sample, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_toWord_optQuery_sign_handler
    {Q Q' : Type} {encQ : Q ↪ List Bool} {encQ' : Q' ↪ List Bool}
    (toIV : K → N) (sk : SID → SK)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (pcOut : PolyCodec Q' (Option CT) encQ' (encSilentOption ctx.encCT))
    (getSID : Q → SID) (getPiv : Q → ℕ) (getAD : Q → D)
    (hSID : ComputableInPolyTime getSID encQ ctx.encSID)
    (hPiv : ComputableInPolyTime getPiv encQ encNat)
    (hAD : ComputableInPolyTime getAD encQ ctx.encD)
    (guard : K → Q → Bool × List (SID × ℕ) → N → Bool)
    (hGuard : ComputableInPolyTime
      (fun p : (K × Q × Bool × List (SID × ℕ)) × N => guard p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd
        (encStatefulQuery ctx.encK encQ (encProd encBool (encList (encProd ctx.encSID encNat))))
        ctx.encN) encBool)
    (mapQ : Q → N → Q')
    (hMapQ : ComputableInPolyTime (fun p : Q × N => mapQ p.1 p.2) (encProd encQ ctx.encN) encQ')
    (handler : K → Q → StateT (Bool × List (SID × ℕ))
      (ProbOracleComp fun _ : Q' => Option CT) (Option (GroupOSCOREGroupPacket CT Sig)))
    (hEq : ∀ ivKey q ok seen,
      handler ivKey q (ok, seen) =
        match S.mkNonce (toIV ivKey) (getSID q) (getPiv q) with
        | some nonce =>
          if guard ivKey q (ok, seen) nonce then do
            match ← ProbOracleComp.query (mapQ q nonce) with
            | some ct =>
              let sig ← ProbOracleComp.sample
                (S.counterSig.sign (sk (getSID q)) (ct, getAD q, nonce))
              pure (some ⟨ct, sig⟩, (true, (getSID q, getPiv q) :: seen))
            | none => pure (none, (false, seen))
          else pure (none, (false, seen))
        | none => pure (none, (false, seen))) :
    IsOraclePPTOn
      (encStatefulQuery ctx.encK encQ (encProd encBool (encList (encProd ctx.encSID encNat))))
      (encProd (encSilentOption ctx.encGroupPkt)
        (encProd encBool (encList (encProd ctx.encSID encNat))))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (handler p.1 p.2.1 p.2.2) := by
  have ⟨_, _⟩ : _ ∧ _ := ⟨ctx.hMkNonce, ctx.hSigSign⟩
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hRun : IsOraclePPTOn
      (encStatefulQuery ctx.encK encQ (encProd encBool (encList (encProd ctx.encSID encNat))))
      (encProd (encSilentOption ctx.encGroupPkt)
        (encProd encBool (encList (encProd ctx.encSID encNat))))
      (fun p : K × Q × Bool × List (SID × ℕ) =>
      match S.mkNonce (toIV p.1) (getSID p.2.1) (getPiv p.2.1) with
      | some nonce =>
        if guard p.1 p.2.1 p.2.2 nonce then do
          match ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (mapQ p.2.1 nonce) with
          | some ct =>
            let sig ← ProbOracleComp.sample
              (S.counterSig.sign (sk (getSID p.2.1)) (ct, getAD p.2.1, nonce))
            pure (some ⟨ct, sig⟩, (true, (getSID p.2.1, getPiv p.2.1) :: p.2.2.2))
          | none => pure (none, (false, p.2.2.2))
        else pure (none, (false, p.2.2.2))
      | none => pure (none, (false, p.2.2.2))) := by realize_ppt
  refine hRun.of_eq fun ⟨ivKey, q, ok, seen⟩ => ?_
  rw [hEq]
  cases S.mkNonce (toIV ivKey) (getSID q) (getPiv q) with
  | none => simp only [OracleCodec.toWord_pure]
  | some nonce =>
    dsimp only
    split_ifs
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query]
      refine congrArg (Bind.bind _) (funext fun o => ?_)
      cases o <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample,
        OracleCodec.toWord_pure]
    · simp only [OracleCodec.toWord_pure]

private theorem isPPTOn_pairwise_fused_handler
    {Caller Q Q' St₂ : Type}
    {encCaller : Caller ↪ List Bool} {encQ : Q ↪ List Bool} {encSt₂ : St₂ ↪ List Bool}
    (commonIV : N) (sid : SID)
    (getPiv : Q → ℕ) (hPiv : ComputableInPolyTime getPiv encQ encNat)
    (g₁ : Q → Bool × List ℕ → N → Bool)
    (hG₁ : ComputableInPolyTime (fun p : (Q × Bool × List ℕ) × N => g₁ p.1.1 p.1.2 p.2)
      (encProd (encProd encQ (encProd encBool (encList encNat))) ctx.encN) encBool)
    (g₂ : Q → St₂ → N → Bool)
    (hG₂ : ComputableInPolyTime (fun p : (Q × St₂) × N => g₂ p.1.1 p.1.2 p.2)
      (encProd (encProd encQ encSt₂) ctx.encN) encBool)
    (mkCT : Caller → Q → N → CT)
    (hCT : ComputableInPolyTime (fun p : (Caller × Q) × N => mkCT p.1.1 p.1.2 p.2)
      (encProd (encProd encCaller encQ) ctx.encN) ctx.encCT)
    (okSt₂ : Q → N → CT → St₂ → St₂) (failSt₂ : St₂ → St₂)
    (hOkSt₂ : ComputableInPolyTime (fun p : (Q × N × CT) × St₂ => okSt₂ p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encQ (encProd ctx.encN ctx.encCT)) encSt₂) encSt₂)
    (hFailSt₂ : ComputableInPolyTime failSt₂ encSt₂ encSt₂)
    (mapQ : Q → N → Q')
    (adaptH : Q → StateT (Bool × List ℕ) (ProbOracleComp fun _ : Q' => Option CT) (Option CT))
    (innerO : Caller → Q' → StateT St₂ ProbComp (Option CT))
    (hAdapt : ∀ q ok₁ seen₁, adaptH q (ok₁, seen₁) =
      match S.mkNonce commonIV sid (getPiv q) with
      | some nonce =>
        if g₁ q (ok₁, seen₁) nonce then do
          let r ← ProbOracleComp.query (mapQ q nonce)
          pure (r, (true, getPiv q :: seen₁))
        else pure (none, (false, seen₁))
      | none => pure (none, (false, seen₁)))
    (hInner : ∀ a q nonce st₂, innerO a (mapQ q nonce) st₂ =
      if g₂ q st₂ nonce then
        let c := mkCT a q nonce
        pure (some c, okSt₂ q nonce c st₂)
      else pure (none, failSt₂ st₂)) :
    IsPPTOn (encProd encCaller (encProd encQ (encProd (encProd encBool (encList encNat)) encSt₂)))
      (encProd (encSilentOption ctx.encCT) (encProd (encProd encBool (encList encNat)) encSt₂))
      fun p => (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
        (((adaptH p.2.1).run p.2.2.1).runState (innerO p.1)).run p.2.2.2 := by
  have := ctx.hMkNonce
  have hRun : IsPPTOn
      (encProd encCaller (encProd encQ (encProd (encProd encBool (encList encNat)) encSt₂)))
      (encProd (encSilentOption ctx.encCT) (encProd (encProd encBool (encList encNat)) encSt₂))
      (fun p : Caller × Q × (Bool × List ℕ) × St₂ =>
      let q := p.2.1; let ((ok₁, seen₁), st₂) := p.2.2
      match S.mkNonce commonIV sid (getPiv q) with
      | none => pure (none, ((false, seen₁), st₂))
      | some nonce =>
        if g₁ q (ok₁, seen₁) nonce then
          if g₂ q st₂ nonce then
            let c := mkCT p.1 q nonce
            pure (some c, ((true, getPiv q :: seen₁), okSt₂ q nonce c st₂))
          else pure (none, ((true, getPiv q :: seen₁), failSt₂ st₂))
        else pure (none, ((false, seen₁), st₂))) := by realize_ppt
  refine hRun.congr fun ⟨a, q, ⟨ok₁, seen₁⟩, st₂⟩ => congrArg ProbComp.eval ?_
  change _ =
    (fun x => (x.1.1, x.1.2, x.2)) <$> ((adaptH q (ok₁, seen₁)).runState (innerO a)).run st₂
  rw [hAdapt]
  dsimp only
  cases S.mkNonce commonIV sid (getPiv q) with
  | none => simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure]
  | some nonce =>
    dsimp only
    cases h1 : g₁ q (ok₁, seen₁) nonce with
    | true =>
      simp only [↓reduceIte, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]
      rw [hInner]
      split_ifs <;> simp only [pure_bind, map_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
        map_pure]

/-! #### 3a. Cross-Mode Key Independence -/

/-- Fixed-parameter word-oracle realizability helper for `groupOSCORECrossModeToPRF`. On `encUnit`
this collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`,
or `maxReply`. -/
theorem fixedParam_isOraclePPTOn_groupOSCORECrossModeToPRF
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encCrossModeIn encBool fun (pkS, pkR, keys) => A pkS pkR keys)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op SID fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encSID (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A) := by
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctx.hSampleExp, ctx.hSmul, ctx.hMulExp, ctx.hDerivePairwiseKey⟩
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.groupOSCORECrossModeToPRF sampleExp gid sid credS credR A)) = (fun _ => do
        let a ← ProbOracleComp.sample sampleExp
        let b ← ProbOracleComp.sample sampleExp
        let kGroup ← c.queryWord (fun _ => maxReply) (fun _ => decK) sid
        let kPair := S.derivePairwiseKey kGroup credS credR ((a * b) • S.g) gid sid
        ProbOracleComp.sample (A (a • S.g) (b • S.g) (kGroup, kPair))) := by
    funext _
    simp only [GroupOSCOREScheme.groupOSCORECrossModeToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- Fixed-parameter realizability helper for `groupOSCORECrossModeToDDH`. On finite `G` this
collapses to a constant clock and does **not** bound runtime uniformly in `log q` or `log |K|`. -/
theorem fixedParam_isPPTOn_groupOSCORECrossModeToDDH [Fintype K] [Nonempty K]
    (hUnifK : IsPPTOn encUnit ctx.encK fun _ => ProbComp.uniform K)
    (gid : GID) (sid : SID) (credS credR : Cred)
    (A : G → G → K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encCrossModeIn encBool fun (pkS, pkR, keys) => A pkS pkR keys) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dh) =>
      S.groupOSCORECrossModeToDDH gid sid credS credR A pkS pkR dh := by
  have := ctx.hDerivePairwiseKey
  unfold GroupOSCOREScheme.groupOSCORECrossModeToDDH
  realize_ppt

/-- Fixed-parameter realizability helper for `groupOSCORECrossModeToKDF`. Does **not** bound
runtime uniformly in `log q` or `log |K|`. -/
theorem fixedParam_isPPTOn_groupOSCORECrossModeToKDF
    (A : G → G → K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encCrossModeIn encBool fun (pkS, pkR, keys) => A pkS pkR keys) :
    IsPPTOn (encProd (encCrossModeKDFInfo ctx.encG ctx.encK) ctx.encK) encBool
      fun (info, kPair) => GroupOSCOREScheme.groupOSCORECrossModeToKDF A info kPair := by
  unfold GroupOSCOREScheme.groupOSCORECrossModeToKDF
  realize_ppt

/-! #### 3b. Packet-Level Multi-Sender Group Mode CPA & INT-CTXT -/

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREMultiSenderCPAToPRF`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREMultiSenderCPAToPRF [DecidableEq SID]
    (toIV : K → N) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (b : Bool)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctx.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig))
      ctx.encMultiPivCPAQ (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (Option SID) K (encSilentOption ctx.encSID) ctx.encK)
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREMultiSenderCPAToPRF toIV sk valid validSID validN b
          (pcIn.codec.adapt AWord)) := by
  have := computable_messagePair_select ctx.encM b
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped := isOraclePPTOn_toWord_prf_sign_handler ctx toIV sk hToIV hSK pcOut
    (fun q : MessagePair M × D × (SID × ℕ) => q.2.2.1) (fun q => q.2.2.2)
    (fun q => q.1.select b) (fun q => q.2.1) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
    (fun _ q st n => st.1 && valid q.1.msg₀ q.1.msg₁ && validSID q.2.2.1 && validN n &&
      decide (q.2.2 ∉ st.2)) (by realize_ppt)
    (fun q st _ => (true, q.2.2 :: st.2)) (fun st => (false, st.2))
    (by realize_ppt) (by realize_ppt)
    (fun ivKey => S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b (toIV ivKey))
    (fun _ _ _ => rfl)
  have hRun := isOraclePPTOn_toWord_run_seenLog pcIn pcOut
    (prepare := fun _ : K => ()) (.const ()) hA
    (fun ivKey => S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b (toIV ivKey))
    hTyped (fun q => q.2.2) (fun ⟨_, _, _, _⟩ => by
      enc_len [GroupOSCOREEncCtx.encMultiPivCPAQ, encMultiPivCPAQuery, encExtCPAQuery])
    fun ivKey ⟨pair, ad, sid, piv⟩ ⟨ok, seen⟩ res hres => by
      dsimp only [GroupOSCOREScheme.groupOSCOREMultiSenderCPAToPRFHandler] at hres
      cases hN : S.mkNonce (toIV ivKey) sid piv with
      | none =>
        simp only [hN, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact Or.inl rfl
      | some nonce =>
        simp only [hN] at hres
        split_ifs at hres
        · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample,
            OracleCodec.toWord_pure] at hres
          obtain ⟨_, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
          obtain ⟨_, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact Or.inr rfl
        · simp only [OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          exact Or.inl rfl
  have hFinal : IsOraclePPTOn encUnit encBool fun _ => do
      let ivKey ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply none
      let (guess, ok, _) ← pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (S.groupOSCOREMultiSenderCPAToPRFHandler sk valid validSID validN b (toIV ivKey)))
          (pcIn.codec.adapt AWord)).run (true, []))
      return (ok && guess) := by
    realize_ppt
  exact hFinal.of_eq fun _ => by
    simp only [GroupOSCOREScheme.groupOSCOREMultiSenderCPAToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_query, OracleCodec.toWord_pure]

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREMultiSenderCPAAdapt`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREMultiSenderCPAAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSampIV : IsPPTOn encUnit ctx.encK fun _ => sampleIVKey)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctx.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig))
      ctx.encMultiPivCPAQ (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (MessagePair M × D × (SID × N)) (Option CT)
      ctx.encMultiCPAQuery (encSilentOption ctx.encCT))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREMultiSenderCPAAdapt toIV sampleIVKey sk valid validSID validN
          (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_toWord_optQuery_sign_handler ctx toIV sk hToIV hSK pcOut
    (fun q : MessagePair M × D × (SID × ℕ) => q.2.2.1) (fun q => q.2.2.2) (fun q => q.2.1)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ q st n => st.1 && valid q.1.msg₀ q.1.msg₁ && validSID q.2.2.1 && validN n &&
      decide (q.2.2 ∉ st.2)) (by realize_ppt)
    (fun q n => (q.1, q.2.1, (q.2.2.1, n))) (by realize_ppt)
    (fun ivKey => S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN (toIV ivKey))
    (fun _ _ _ _ => rfl)
  have hRun := isOraclePPTOn_toWord_run_seenLog pcIn pcOut
    (prepare := fun _ : K => ()) (.const ()) hA
    (fun ivKey => S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN (toIV ivKey))
    hTyped (fun q => q.2.2) (fun ⟨_, _, _, _⟩ => by
      enc_len [GroupOSCOREEncCtx.encMultiPivCPAQ, encMultiPivCPAQuery, encExtCPAQuery])
    fun ivKey ⟨pair, ad, sid, piv⟩ ⟨ok, seen⟩ res hres =>
      seenLog_support_optQuery pcOut (S.mkNonce (toIV ivKey) sid piv)
        (fun n => ok && valid pair.msg₀ pair.msg₁ && validSID sid && validN n &&
          decide ((sid, piv) ∉ seen))
        (fun n => (pair, ad, (sid, n))) (fun n ct => S.counterSig.sign (sk sid) (ct, ad, n))
        GroupOSCOREGroupPacket.mk (sid, piv) seen res hres
  have hFinal : IsOraclePPTOn encUnit encBool fun _ => do
      let ivKey ← ProbOracleComp.sample sampleIVKey
      let (guess, ok, _) ← pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (S.groupOSCOREMultiSenderCPAAdaptHandler sk valid validSID validN (toIV ivKey)))
          (pcIn.codec.adapt AWord)).run (true, []))
      return (ok && guess) := by
    realize_ppt
  exact hFinal.of_eq fun _ => by
    simp only [GroupOSCOREScheme.groupOSCOREMultiSenderCPAAdapt, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_pure]

private theorem multiSenderIntCtxtToPRF_step_growth [DecidableEq SID]
    (toIV : K → N) (sk : SID → SK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig))
      ctx.encMultiPivEncQ (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (Option SID) K (encSilentOption ctx.encSID) ctx.encK)
    {cq dq ck dk ci di cn dn ce de : ℕ}
    (hqLen : ∀ q,
      (ctx.encMultiPivEncQ q).length ≤ cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq)
    (hkLen : ∀ q w, (ctx.encK (pcOut.decodeReply q (List.take (pcOut.replyCap q) w))).length ≤
      ck * ((encSilentOption ctx.encSID q).length + 1) ^ dk)
    (hiLen : ∀ ivKey, (ctx.encN (toIV ivKey)).length ≤ ci * ((ctx.encK ivKey).length + 1) ^ di)
    (hnLen : ∀ p : N × SID × ℕ, (encSilentOption ctx.encN (S.mkNonce p.1 p.2.1 p.2.2)).length ≤
      cn * ((encProd ctx.encN (encProd ctx.encSID encNat) p).length + 1) ^ dn)
    (heLen : ∀ p : K × M × D × N, (ctx.encCT (S.aead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
      ce * ((encNonceCipherInput ctx.encK ctx.encM ctx.encD ctx.encN p).length + 1) ^ de)
    (ivKey : K) (q : NonceCipher.EncQuery M D (SID × ℕ))
    (st : NonceCipher.IntCtxtState CT D (SID × ℕ))
    (res : Option (GroupOSCOREGroupPacket CT Sig) × NonceCipher.IntCtxtState CT D (SID × ℕ))
    (hres : res ∈ OracleComp.support (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN
        (toIV ivKey) q st))) :
    let w := (pcIn.codec.encodeQuery q).2
    let Q := cq * (w.length + 1) ^ dq
    let IVL := ci * ((ctx.encK ivKey).length + 1) ^ di
    let NL := cn * (2 * IVL + 2 * Q + 2 * Q + 8) ^ dn
    let KL := ck * (2 * Q + 4) ^ dk
    let CL := ce * (2 * KL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
    (encIoTIntCtxtState ctx.encCT ctx.encD (encProd ctx.encSID encNat) res.2).length ≤
      (encIoTIntCtxtState ctx.encCT ctx.encD (encProd ctx.encSID encNat) st).length +
        (16 * CL + 16 * Q + 32 * (2 * Q + 4) + 64) := by
  intro w Q IVL NL KL CL
  rcases q with ⟨msg, ad, sid, piv⟩
  obtain ⟨hM, hD, hS, hP, hR⟩ := encMultiPivEncQuery_parts_le (Q := Q) (hqLen ⟨msg, ad, (sid, piv)⟩)
  dsimp only [GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtToPRFHandler] at hres
  cases hN : S.mkNonce (toIV ivKey) sid piv with
  | none =>
    simp only [hN, OracleCodec.toWord_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact encIoTIntCtxtState_fail_le _ _ _ st _
  | some nonce =>
    simp only [hN] at hres
    split_ifs at hres
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample,
        OracleCodec.toWord_pure, OracleCodec.queryWord] at hres
      obtain ⟨_, hkey, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain ⟨_, hrwBits, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hkey
      obtain ⟨rwRaw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrwBits
      obtain ⟨_, _, hres⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      have hKL : _ ≤ KL := (hkLen (some sid) rwRaw).trans
        (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (m := 2 * Q + 4) (by enc_len) dk))
      exact encIoTIntCtxtState_cons_le _ _ _ st (aeadEnc_enc_len_le ctx heLen
        hKL hM hD (mkNonce_enc_len_le ctx hnLen hN (hiLen ivKey) hS hP)) hD (hR.trans (by omega))
    · simp only [OracleCodec.toWord_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact encIoTIntCtxtState_fail_le _ _ _ st _

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREMultiSenderIntCtxtToPRF`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREMultiSenderIntCtxtToPRF
    [DecidableEq CT] [DecidableEq D] [DecidableEq SID]
    (toIV : K → N) (sk : SID → SK) (pk : SID → PK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (hPK : ComputableInPolyTime pk ctx.encSID ctx.encPK)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctx.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig))
      ctx.encMultiPivEncQ (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (Option SID) K (encSilentOption ctx.encSID) ctx.encK)
    (AWord : FunctionOracleComp Unit
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ))))
    (hA : IsOraclePPTOn encUnit ctx.encOptMultiPktForg fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREMultiSenderIntCtxtToPRF toIV sk pk validMsg validSID validN
          (pcIn.codec.adapt AWord)) := by
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨ctx.hMkNonce, ctx.hAeadDec, ctx.hSigVerify⟩
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  obtain ⟨ck, dk, hkLen⟩ := pcOut.exists_decodeReply_enc_length_le
  obtain ⟨ci, di, hiLen⟩ := hToIV.polyBounded_length.exists_le
  obtain ⟨cn, dn, hnLen⟩ := ctx.hMkNonce.polyBounded_length.exists_le
  obtain ⟨ce, de, heLen⟩ := ctx.hAeadEnc.polyBounded_length.exists_le
  have hTyped := isOraclePPTOn_toWord_prf_sign_handler ctx toIV sk hToIV hSK pcOut
    (fun q : NonceCipher.EncQuery M D (SID × ℕ) => q.nonce.1) (fun q => q.nonce.2)
    (fun q => q.msg) (fun q => q.ad) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
    (fun _ q (st : NonceCipher.IntCtxtState CT D (SID × ℕ)) n =>
      st.ok && validMsg q.msg && validSID q.nonce.1 && validN n && decide (q.nonce ∉ st.seen))
    (by realize_ppt)
    (fun q st ct => ⟨true, q.nonce :: st.seen, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
    (fun st => ⟨false, st.seen, st.log⟩) (by realize_ppt) (by realize_ppt)
    (fun ivKey =>
      S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN (toIV ivKey))
    (fun _ _ _ => rfl)
  have hRun := isOraclePPTOn_toWord_run_polyCodec_open pcIn pcOut
    (prepare := fun _ : K => ()) (.const ()) hA
    (fun ivKey =>
      S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN (toIV ivKey))
    hTyped ⟨true, [], []⟩
    (growth := fun ivKey w =>
      let Q := cq * (w.length + 1) ^ dq
      let IVL := ci * ((ctx.encK ivKey).length + 1) ^ di
      let NL := cn * (2 * IVL + 2 * Q + 2 * Q + 8) ^ dn
      let KL := ck * (2 * Q + 4) ^ dk
      let CL := ce * (2 * KL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
      16 * CL + 16 * Q + 32 * (2 * Q + 4) + 64)
    (by dsimp only; growth_poly)
    (multiSenderIntCtxtToPRF_step_growth ctx toIV sk validMsg validSID validN pcIn pcOut
      hqLen hkLen hiLen hnLen heLen)
  have hFinish : IsOraclePPTOn encUnit encBool fun _ => do
      let ivKey ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply none
      let (out, st) ← pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (S.groupOSCOREMultiSenderIntCtxtToPRFHandler sk validMsg validSID validN (toIV ivKey)))
          (pcIn.codec.adapt AWord)).run ⟨true, [], []⟩)
      match out with
      | none => return false
      | some f =>
        match S.mkNonce (toIV ivKey) f.nonce.1 f.nonce.2 with
        | none => return false
        | some nonce =>
          if st.ok && validSID f.nonce.1 && validN nonce &&
              decide (⟨f.ct.ciphertext, f.ad, f.nonce⟩ ∉ st.log) &&
              S.counterSig.verify (pk f.nonce.1) (f.ct.ciphertext, f.ad, nonce) f.ct.counterSig
              then do
            let key ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (some f.nonce.1)
            return (S.aead.decrypt key f.ct.ciphertext f.ad nonce).isSome
          else return false := by realize_ppt
  refine hFinish.of_eq fun _ => ?_
  simp only [GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtToPRF, OracleCodec.toWord_bind,
    OracleCodec.toWord_query]
  refine congrArg (Bind.bind _) (funext fun ivKey =>
    congrArg (Bind.bind _) (funext fun ⟨out, st⟩ => ?_))
  cases out with
  | none => simp only [OracleCodec.toWord_pure]
  | some f =>
    cases hN : S.mkNonce (toIV ivKey) f.nonce.1 f.nonce.2 with
    | none => simp only [hN, OracleCodec.toWord_pure]
    | some nonce =>
      simp only [hN]
      split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_pure]

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREMultiSenderIntCtxtAdapt`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREMultiSenderIntCtxtAdapt [DecidableEq SID]
    (toIV : K → N) (sampleIVKey : ProbComp K) (sk : SID → SK)
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hToIV : ComputableInPolyTime toIV ctx.encK ctx.encN)
    (hSampIV : IsPPTOn encUnit ctx.encK fun _ => sampleIVKey)
    (hSK : ComputableInPolyTime sk ctx.encSID ctx.encSK)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctx.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig))
      ctx.encMultiPivEncQ (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D (SID × N)) (Option CT)
      ctx.encMultiEncQ (encSilentOption ctx.encCT))
    (AWord : FunctionOracleComp Unit
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig) D (SID × ℕ))))
    (hA : IsOraclePPTOn encUnit ctx.encOptMultiPktForg fun _ => AWord) :
    IsOraclePPTOn encUnit (encOptMultiForgery ctx.encCT ctx.encD ctx.encSID ctx.encN) fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREMultiSenderIntCtxtAdapt toIV sampleIVKey sk validMsg validSID validN
          (pcIn.codec.adapt AWord)) := by
  have := ctx.hMkNonce
  have hTyped := isOraclePPTOn_toWord_optQuery_sign_handler ctx toIV sk hToIV hSK pcOut
    (fun q : NonceCipher.EncQuery M D (SID × ℕ) => q.nonce.1) (fun q => q.nonce.2) (fun q => q.ad)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ q st n => st.1 && validMsg q.msg && validSID q.nonce.1 && validN n &&
      decide (q.nonce ∉ st.2)) (by realize_ppt)
    (fun q n => ⟨q.msg, q.ad, (q.nonce.1, n)⟩) (by realize_ppt)
    (fun ivKey =>
      S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN (toIV ivKey))
    (fun _ _ _ _ => rfl)
  have hRun := isOraclePPTOn_toWord_run_seenLog pcIn pcOut
    (prepare := fun _ : K => ()) (.const ()) hA
    (fun ivKey =>
      S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN (toIV ivKey))
    hTyped (fun q => q.nonce) (fun ⟨_, _, _, _⟩ => by
      enc_len [GroupOSCOREEncCtx.encMultiPivEncQ, encMultiPivEncQuery,
        NonceCipher.encEncQuery_apply])
    fun ivKey ⟨msg, ad, sid, piv⟩ ⟨ok, seen⟩ res hres =>
      seenLog_support_optQuery pcOut (S.mkNonce (toIV ivKey) sid piv)
        (fun n => ok && validMsg msg && validSID sid && validN n && decide ((sid, piv) ∉ seen))
        (fun n => ⟨msg, ad, (sid, n)⟩) (fun n ct => S.counterSig.sign (sk sid) (ct, ad, n))
        GroupOSCOREGroupPacket.mk (sid, piv) seen res hres
  have hFinal : IsOraclePPTOn encUnit (encOptMultiForgery ctx.encCT ctx.encD ctx.encSID ctx.encN)
      fun _ => do
        let ivKey ← ProbOracleComp.sample sampleIVKey
        let commonIV := toIV ivKey
        let (out, ok, _) ← pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (S.groupOSCOREMultiSenderIntCtxtAdaptHandler sk validMsg validSID validN commonIV))
            (pcIn.codec.adapt AWord)).run (true, []))
        if ok then
          match out with
          | none => return none
          | some f =>
            match S.mkNonce commonIV f.nonce.1 f.nonce.2 with
            | none => return none
            | some nonce => return some ⟨f.ct.ciphertext, f.ad, (f.nonce.1, nonce)⟩
        else return none := by
    realize_ppt
  exact hFinal.of_eq fun _ => by
    simp only [GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtAdapt, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun ivKey =>
      congrArg (Bind.bind _) (funext fun ⟨out, ok, _⟩ => ?_))
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]
    · cases out with
      | none => simp only [↓reduceIte, OracleCodec.toWord_pure]
      | some f => cases hN : S.mkNonce (toIV ivKey) f.nonce.1 f.nonce.2 <;>
          simp [hN, OracleCodec.toWord_pure]

/-! #### 3c. Group Mode Insider Source Authentication -/

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREToCounterSigForger`. Does
**not** bound runtime uniformly in `log |K|`, `log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREToCounterSigForger [Inhabited N]
    (mk : MK) (gid : GID) (sid : SID)
    (pcIn : PolyCodec (M × D × ℕ) (Option (GroupOSCOREGroupPacket CT Sig))
      (encGroupProtectQuery ctx.encM ctx.encD) (encSilentOption ctx.encGroupPkt))
    (pcOut : PolyCodec (CT × D × N) Sig
      (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig)
    (AWord : PK → FunctionOracleComp Unit (ℕ × D × GroupOSCOREGroupPacket CT Sig))
    (hA : IsOraclePPTOn ctx.encPK (encGroupAuthOutput ctx.encD ctx.encCT ctx.encSig) AWord) :
    IsOraclePPTOn ctx.encPK
      (encProd (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig) fun pkS =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREToCounterSigForger mk gid sid
            (fun pk => pcIn.codec.adapt (AWord pk)) pkS) := by
  have := ctx.hDeriveCommonIV; have := ctx.hDeriveSenderKey; have := ctx.hMkNonce
  have := ctx.hAeadEnc
  have hQueryOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped : IsOraclePPTOn (encProd ctx.encPK (encGroupProtectQuery ctx.encM ctx.encD))
      (encSilentOption ctx.encGroupPkt) fun p =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREProtectHandler mk gid sid p.2) := by
    have heq : (fun p : PK × (M × D × ℕ) => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREProtectHandler mk gid sid p.2)) = (fun p =>
          let (msg, ad, piv) := p.2
          match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
          | none => pure none
          | some nonce => do
            let key := S.deriveSenderKey mk gid sid
            let ct := S.aead.encrypt key msg ad nonce
            let sig ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (ct, ad, nonce)
            return some ⟨ct, sig⟩) := by
      funext ⟨_, msg, ad, piv⟩
      dsimp only [GroupOSCOREScheme.groupOSCOREProtectHandler]
      cases S.mkNonce (S.deriveCommonIV mk gid) sid piv with
      | none => simp only [OracleCodec.toWord_pure]
      | some nonce => simp [OracleCodec.toWord_query]
    rw [heq]; realize_ppt
  have hSim := isOraclePPTOn_toWord_simulate_adapt pcIn pcOut hA
    (.id' (encIn := ctx.encPK)) (typed := fun _ => S.groupOSCOREProtectHandler mk gid sid) hTyped
  refine (hSim.map
    (f := fun p : ℕ × D × GroupOSCOREGroupPacket CT Sig =>
      ((p.2.2.ciphertext, p.2.1, (S.mkNonce (S.deriveCommonIV mk gid) sid p.1).getD default),
        p.2.2.counterSig))
    (by realize_ppt)).of_eq fun pkS => ?_
  simp only [GroupOSCOREScheme.groupOSCOREToCounterSigForger, OracleCodec.toWord_bind,
    OracleCodec.toWord_pure, map_eq_bind_pure_comp]
  rfl

/-! #### 3d. Packet-Level Pairwise Mode Insider CPA & INT-CTXT -/

private theorem isOraclePPTOn_pairwiseCPAAdapt_handler
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcOut : PolyCodec (MessagePair M × D × N) (Option CT)
      ctx.encCPAQuery (encSilentOption ctx.encCT)) :
    IsOraclePPTOn
      (encStatefulQuery (encProd ctx.encG ctx.encG) ctx.encPairwisePivCPAQ
        (encProd encBool (encList encNat)))
      (encProd (encSilentOption ctx.encCT) (encProd encBool (encList encNat)))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN p.2.1 p.2.2) := by
  have := ctx.hMkNonce
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have heq : (fun p : (G × G) × (MessagePair M × D × ℕ) × Bool × List ℕ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN p.2.1 p.2.2)) =
      (fun p =>
        let (pair, ad, piv) := p.2.1
        match S.mkNonce commonIV sid piv with
        | some nonce =>
          if p.2.2.1 && valid pair.msg₀ pair.msg₁ && validN nonce && decide (piv ∉ p.2.2.2) then do
            let optCt ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (pair, ad, nonce)
            pure (optCt, (true, piv :: p.2.2.2))
          else pure (none, (false, p.2.2.2))
        | none => pure (none, (false, p.2.2.2))) := by
    funext ⟨_, ⟨pair, ad, piv⟩, ok, seen⟩
    dsimp only [GroupOSCOREScheme.groupOSCOREPairwiseCPAAdaptHandler]
    cases S.mkNonce commonIV sid piv with
    | none => simp only [OracleCodec.toWord_pure]
    | some nonce =>
      dsimp only; split_ifs
      · simp [OracleCodec.toWord_query]
      · simp only [OracleCodec.toWord_pure]
  rw [heq]; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREPairwiseCPAAdapt`. Does
**not** bound runtime uniformly in `log q`, `log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREPairwiseCPAAdapt
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × ℕ) (Option CT)
      ctx.encPairwisePivCPAQ (encSilentOption ctx.encCT))
    (pcOut : PolyCodec (MessagePair M × D × N) (Option CT)
      ctx.encCPAQuery (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseCPAAdapt commonIV sid valid validN
          (fun a b => pcIn.codec.adapt (AWord a b)) pkS pkR) := by
  have hTyped := isOraclePPTOn_pairwiseCPAAdapt_handler ctx commonIV sid valid validN
    hValid hValidN pcOut
  have hRun := isOraclePPTOn_toWord_run_seenLog pcIn pcOut
    (prepare := id) (.id' (encIn := encProd ctx.encG ctx.encG)) hA
    (fun _ => S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN)
    hTyped (fun q => q.2.2) (fun ⟨_, _, _⟩ => by
      enc_len [GroupOSCOREEncCtx.encPairwisePivCPAQ, encPairwisePivCPAQuery, encSingleCPAQuery])
    fun _ ⟨pair, ad, piv⟩ ⟨ok, seen⟩ res hres =>
      seenLog_support_directQuery pcOut (S.mkNonce commonIV sid piv)
        (fun n => ok && valid pair.msg₀ pair.msg₁ && validN n && decide (piv ∉ seen))
        (fun n => (pair, ad, n)) none piv seen res hres
  refine (hRun.map (f := fun p : Bool × Bool × List ℕ => p.2.1 && p.1) (by realize_ppt)).of_eq ?_
  rintro ⟨pkS, pkR⟩
  simp only [GroupOSCOREScheme.groupOSCOREPairwiseCPAAdapt, OracleCodec.toWord_bind,
    OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]; rfl

private theorem isPPTOn_pairwiseCPA_of_key {Caller : Type} [DecidableEq N]
    {encCaller : Caller ↪ List Bool}
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × ℕ) (Option CT)
      ctx.encPairwisePivCPAQ (encSilentOption ctx.encCT))
    (keyOf : Caller → K) (hKey : ComputableInPolyTime keyOf encCaller ctx.encK)
    (pksOf : Caller → G × G)
    (hPks : ComputableInPolyTime pksOf encCaller (encProd ctx.encG ctx.encG))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn encCaller encBool fun a =>
      S.aead.cpaExperiment (pure (keyOf a)) valid validN
        (S.groupOSCOREPairwiseCPAAdapt commonIV sid valid validN
          (fun x y => pcIn.codec.adapt (AWord x y)) (pksOf a).1 (pksOf a).2) bit := by
  have ⟨_, _⟩ : _ ∧ _ := ⟨ctx.hAeadEnc, computable_messagePair_select ctx.encM bit⟩
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  obtain ⟨cn, dn, hnLen⟩ := ctx.hMkNonce.polyBounded_length.exists_le
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let NL (w : List Bool) :=
    cn * (2 * (ctx.encN commonIV).length + 2 * (ctx.encSID sid).length + 2 * Q w + 8) ^ dn
  let growth (_ : Caller) (w : List Bool) : ℕ := 8 * Q w + 8 * NL w + 32
  have hTyped := isPPTOn_pairwise_fused_handler ctx commonIV sid
    (fun q : MessagePair M × D × ℕ => q.2.2) (by realize_ppt)
    (fun q st n => st.1 && valid q.1.msg₀ q.1.msg₁ && validN n && decide (q.2.2 ∉ st.2))
    (by realize_ppt)
    (fun q (st₂ : Bool × List N) n =>
      st₂.1 && valid q.1.msg₀ q.1.msg₁ && validN n && decide (n ∉ st₂.2))
    (by realize_ppt)
    (fun a q n => S.aead.encrypt (keyOf a) (q.1.select bit) q.2.1 n) (by realize_ppt)
    (fun _ n _ st₂ => (true, n :: st₂.2)) (fun st₂ => (false, st₂.2))
    (by realize_ppt) (by realize_ppt)
    (fun q n => (q.1, q.2.1, n))
    (S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN)
    (fun a => S.aead.cpaOracle valid validN (keyOf a) bit) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hRun := isPPTOn_run_polyCodec_closed pcIn hPks hA
    (fun a q st => (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
      (((S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN q).run st.1).runState
        (S.aead.cpaOracle valid validN (keyOf a) bit)).run st.2)
    hTyped ((true, []), (true, [])) (growth := growth) (by unfold growth NL Q; growth_poly)
    fun a ⟨pair, ad, piv⟩ ⟨⟨ok₁, seen₁⟩, ⟨ok₂, seen₂⟩⟩ res hres => by
      have hQ := hqLen (pair, ad, piv)
      have hP : (encNat piv).length ≤ Q (pcIn.codec.encodeQuery (pair, ad, piv)).2 := by
        enc_len [GroupOSCOREEncCtx.encPairwisePivCPAQ, encPairwisePivCPAQuery, encSingleCPAQuery, Q]
          at hQ ⊢
      change res ∈ (ProbComp.eval ((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
        ((S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN (pair, ad, piv)
          (ok₁, seen₁)).runState (S.aead.cpaOracle valid validN (keyOf a) bit)).run
          (ok₂, seen₂))).support at hres
      dsimp only [GroupOSCOREScheme.groupOSCOREPairwiseCPAAdaptHandler] at hres
      cases hN : S.mkNonce commonIV sid piv with
      | none =>
        simp only [hN, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        rw [hres]
        enc_len [growth]
      | some nonce =>
        have hNL : (ctx.encN nonce).length ≤ NL (pcIn.codec.encodeQuery (pair, ad, piv)).2 :=
          mkNonce_enc_len_le ctx hnLen hN le_rfl le_rfl hP
        simp only [hN] at hres
        split_ifs at hres
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure] at hres
          dsimp only [StateT.run, NonceCipher.cpaOracle] at hres
          split_ifs at hres <;> (
            simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
            rw [hres]
            enc_len [growth])
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
          rw [hres]
          enc_len [growth]
  refine (hRun.map (f := fun p : Bool × (Bool × List ℕ) × (Bool × List N) =>
    p.2.2.1 && (p.2.1.1 && p.1)) (by realize_ppt)).congr fun a => ?_
  have hcol := ProbOracleComp.runState_simulateState
    (S.groupOSCOREPairwiseCPAAdaptHandler commonIV sid valid validN)
    (pcIn.codec.adapt (AWord (pksOf a).1 (pksOf a).2)) (true, [])
    (S.aead.cpaOracle valid validN (keyOf a) bit) (true, [])
  simp only [NonceCipher.cpaExperiment, GroupOSCOREScheme.groupOSCOREPairwiseCPAAdapt, pure_bind,
    OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, ProbOracleComp.simulateState] at hcol ⊢
  rw [hcol, ProbComp.eval_map, PMF.bind_map, PMF.map, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun _ => by simp only [Function.comp_def, PMF.pure_bind])

/-- Fixed-parameter realizability helper for `groupOSCOREPairwiseCPAToDDH`. On finite `G` this
collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`, or
`log |N|`. -/
theorem fixedParam_isPPTOn_groupOSCOREPairwiseCPAToDDH [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × ℕ) (Option CT)
      ctx.encPairwisePivCPAQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN
        (fun a b => pcIn.codec.adapt (AWord a b)) bit pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey; have := ctx.hDerivePairwiseKey
  exact isPPTOn_pairwiseCPA_of_key ctx (S.deriveCommonIV mk gid) sid valid validN bit
    hValid hValidN pcIn
    (fun p : G × G × G =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt) (fun p : G × G × G => (p.1, p.2.1)) (by realize_ppt) AWord hA

/-- Fixed-parameter realizability helper for `groupOSCOREPairwiseCPAToKDF`. On finite `G, K` this
collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`, or
`log |N|`. -/
theorem fixedParam_isPPTOn_groupOSCOREPairwiseCPAToKDF [DecidableEq N]
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × ℕ) (Option CT)
      ctx.encPairwisePivCPAQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseCPAToKDF commonIV sid valid validN
        (fun a b => pcIn.codec.adapt (AWord a b)) bit pks pwKey :=
  isPPTOn_pairwiseCPA_of_key ctx commonIV sid valid validN bit hValid hValidN pcIn
    Prod.snd (by realize_ppt) Prod.fst (by realize_ppt) AWord hA

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREPairwiseCPAToAEAD`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log q`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD
    (commonIV : N) (sid : SID) (valid : M → M → Bool) (validN : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (MessagePair M × D × ℕ) (Option CT)
      ctx.encPairwisePivCPAQ (encSilentOption ctx.encCT))
    (pcOut : PolyCodec (MessagePair M × D × N) (Option CT)
      ctx.encCPAQuery (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp commonIV sid valid validN
          (fun a b => pcIn.codec.adapt (AWord a b))) := by
  have := ctx.hSampleExp; have := ctx.hSmul
  have hAdapt := fixedParam_isOraclePPTOn_groupOSCOREPairwiseCPAAdapt ctx commonIV sid valid validN
    hValid hValidN pcIn pcOut AWord hA
  have heq : (fun _ : Unit => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (S.groupOSCOREPairwiseCPAToAEAD sampleExp commonIV sid valid validN
        (fun a b => pcIn.codec.adapt (AWord a b)))) = (fun _ => do
      let a ← ProbOracleComp.sample sampleExp
      let b ← ProbOracleComp.sample sampleExp
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseCPAAdapt commonIV sid valid validN
          (fun x y => pcIn.codec.adapt (AWord x y)) (a • S.g) (b • S.g))) := by
    funext _
    simp only [GroupOSCOREScheme.groupOSCOREPairwiseCPAToAEAD, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
  rw [heq]; realize_ppt

private theorem isOraclePPTOn_pairwiseIntCtxtAdapt_handler
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N) (Option CT)
      ctx.encEncQ (encSilentOption ctx.encCT)) :
    IsOraclePPTOn
      (encStatefulQuery (encProd ctx.encG ctx.encG) ctx.encPairwisePivEncQ
        (encProd encBool (encList encNat)))
      (encProd (encSilentOption ctx.encCT) (encProd encBool (encList encNat)))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN p.2.1 p.2.2) := by
  have := ctx.hMkNonce
  have hQOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have heq : (fun p : (G × G) × NonceCipher.EncQuery M D ℕ × Bool × List ℕ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN p.2.1 p.2.2)) =
      (fun p =>
        let q := p.2.1
        match S.mkNonce commonIV sid q.nonce with
        | some nonce =>
          if p.2.2.1 && validMsg q.msg && validN nonce && decide (q.nonce ∉ p.2.2.2) then do
            let optCt ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply ⟨q.msg, q.ad, nonce⟩
            pure (optCt, (true, q.nonce :: p.2.2.2))
          else pure (none, (false, p.2.2.2))
        | none => pure (none, (false, p.2.2.2))) := by
    funext ⟨_, q, ok, seen⟩
    dsimp only [GroupOSCOREScheme.groupOSCOREPairwiseIntCtxtAdaptHandler]
    cases S.mkNonce commonIV sid q.nonce with
    | none => simp only [OracleCodec.toWord_pure]
    | some nonce =>
      dsimp only; split_ifs
      · simp [OracleCodec.toWord_query]
      · simp only [OracleCodec.toWord_pure]
  rw [heq]; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREPairwiseIntCtxtAdapt`. Does
**not** bound runtime uniformly in `log q`, `log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREPairwiseIntCtxtAdapt
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N) (Option CT)
      ctx.encEncQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D ℕ)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptPivForgery ctx.encCT ctx.encD)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseIntCtxtAdapt commonIV sid validMsg validN
          (fun a b => pcIn.codec.adapt (AWord a b)) pkS pkR) := by
  have := ctx.hMkNonce
  have hTyped := isOraclePPTOn_pairwiseIntCtxtAdapt_handler ctx commonIV sid validMsg validN
    hValidMsg hValidN pcOut
  have hRun := isOraclePPTOn_toWord_run_seenLog pcIn pcOut
    (prepare := id) (.id' (encIn := encProd ctx.encG ctx.encG)) hA
    (fun _ => S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN)
    hTyped (fun q => q.nonce) (fun ⟨_, _, _⟩ => by
      enc_len [GroupOSCOREEncCtx.encPairwisePivEncQ, encPairwisePivEncQuery,
        NonceCipher.encEncQuery_apply])
    fun _ q ⟨ok, seen⟩ res hres =>
      seenLog_support_directQuery pcOut (S.mkNonce commonIV sid q.nonce)
        (fun n => ok && validMsg q.msg && validN n && decide (q.nonce ∉ seen))
        (fun n => ⟨q.msg, q.ad, n⟩) none q.nonce seen res hres
  refine (hRun.map
    (f := fun p : Option (NonceCipher.Forgery CT D ℕ) × Bool × List ℕ =>
      if p.2.1 then
        match p.1 with
        | none => none
        | some f => (S.mkNonce commonIV sid f.nonce).map fun nonce => ⟨f.ct, f.ad, nonce⟩
      else none)
    (by realize_ppt)).of_eq ?_
  rintro ⟨pkS, pkR⟩
  simp only [GroupOSCOREScheme.groupOSCOREPairwiseIntCtxtAdapt, OracleCodec.toWord_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  refine congrArg (Bind.bind _) (funext fun ⟨out, ok, _⟩ => ?_)
  cases ok <;> [simp only [Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]; cases out with
    | none => simp only [↓reduceIte, OracleCodec.toWord_pure]
    | some f => cases hN : S.mkNonce commonIV sid f.nonce <;> simp [hN, OracleCodec.toWord_pure]]

private theorem pairwiseIntCtxt_step_growth {Caller : Type} [DecidableEq N]
    {encCaller : Caller ↪ List Bool}
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (keyOf : Caller → K) {cq dq ck dk cn dn ce de : ℕ}
    (hqLen : ∀ q,
      (ctx.encPairwisePivEncQ q).length ≤ cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq)
    (hkLen : ∀ a, (ctx.encK (keyOf a)).length ≤ ck * ((encCaller a).length + 1) ^ dk)
    (hnLen : ∀ p : N × SID × ℕ, (encSilentOption ctx.encN (S.mkNonce p.1 p.2.1 p.2.2)).length ≤
      cn * ((encProd ctx.encN (encProd ctx.encSID encNat) p).length + 1) ^ dn)
    (heLen : ∀ p : K × M × D × N, (ctx.encCT (S.aead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
      ce * ((encNonceCipherInput ctx.encK ctx.encM ctx.encD ctx.encN p).length + 1) ^ de)
    (a : Caller) (q : NonceCipher.EncQuery M D ℕ)
    (st : (Bool × List ℕ) × NonceCipher.IntCtxtState CT D N)
    (res : Option CT × (Bool × List ℕ) × NonceCipher.IntCtxtState CT D N)
    (hres : res ∈ (ProbComp.eval ((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
      (((S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN q).run
        st.1).runState (S.aead.intCtxtOracle validMsg validN (keyOf a))).run st.2)).support) :
    let w := (pcIn.codec.encodeQuery q).2
    let Q := cq * (w.length + 1) ^ dq
    let KL := ck * ((encCaller a).length + 1) ^ dk
    let NL := cn * (2 * (ctx.encN commonIV).length + 2 * (ctx.encSID sid).length + 2 * Q + 8) ^ dn
    let CL := ce * (2 * KL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
    (encProd (encProd encBool (encList encNat)) (encIoTIntCtxtState ctx.encCT ctx.encD ctx.encN)
        res.2).length ≤
      (encProd (encProd encBool (encList encNat)) (encIoTIntCtxtState ctx.encCT ctx.encD ctx.encN)
        st).length + (64 * Q + 64 * NL + 32 * CL + 128) := by
  intro w Q KL NL CL
  rcases st with ⟨⟨ok₁, seen₁⟩, st₂⟩
  have hQ := hqLen q
  have hParts : (ctx.encM q.msg).length ≤ Q ∧ (ctx.encD q.ad).length ≤ Q ∧
      (encNat q.nonce).length ≤ Q := by
    refine ⟨?_, ?_, ?_⟩ <;>
      enc_len [GroupOSCOREEncCtx.encPairwisePivEncQ, encPairwisePivEncQuery,
        NonceCipher.encEncQuery_apply, Q, w] at hQ ⊢
  change res ∈ (ProbComp.eval ((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
    ((S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN q
      (ok₁, seen₁)).runState (S.aead.intCtxtOracle validMsg validN (keyOf a))).run
      st₂)).support at hres
  dsimp only [GroupOSCOREScheme.groupOSCOREPairwiseIntCtxtAdaptHandler] at hres
  cases hN : S.mkNonce commonIV sid q.nonce with
  | none =>
    simp only [hN, ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    enc_len [encIoTIntCtxtState_apply]
  | some nonce =>
    have hNL : _ ≤ NL := mkNonce_enc_len_le ctx hnLen hN le_rfl le_rfl hParts.2.2
    have hCL : _ ≤ CL := aeadEnc_enc_len_le ctx heLen (hkLen a) hParts.1 hParts.2.1 hNL
    simp only [hN] at hres
    split_ifs at hres
    · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure] at hres
      dsimp only [StateT.run, NonceCipher.intCtxtOracle] at hres
      split_ifs at hres <;> (
        simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres
        enc_len [encIoTIntCtxtState_apply, NonceCipher.encForgery_apply])
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      subst hres
      enc_len [encIoTIntCtxtState_apply]

private theorem isPPTOn_pairwiseIntCtxt_of_key {Caller : Type}
    [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    {encCaller : Caller ↪ List Bool}
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (keyOf : Caller → K) (hKey : ComputableInPolyTime keyOf encCaller ctx.encK)
    (pksOf : Caller → G × G)
    (hPks : ComputableInPolyTime pksOf encCaller (encProd ctx.encG ctx.encG))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D ℕ)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptPivForgery ctx.encCT ctx.encD)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn encCaller encBool fun a =>
      S.aead.intCtxtExperiment (pure (keyOf a)) validMsg validN
        (S.groupOSCOREPairwiseIntCtxtAdapt commonIV sid validMsg validN
          (fun x y => pcIn.codec.adapt (AWord x y)) (pksOf a).1 (pksOf a).2) := by
  have ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨ctx.hMkNonce, ctx.hAeadEnc, ctx.hAeadDec⟩
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  obtain ⟨ck, dk, hkLen⟩ := hKey.polyBounded_length.exists_le
  obtain ⟨cn, dn, hnLen⟩ := ctx.hMkNonce.polyBounded_length.exists_le
  obtain ⟨ce, de, heLen⟩ := ctx.hAeadEnc.polyBounded_length.exists_le
  have hTyped := isPPTOn_pairwise_fused_handler ctx commonIV sid
    (fun q : NonceCipher.EncQuery M D ℕ => q.nonce) (by realize_ppt)
    (fun q st n => st.1 && validMsg q.msg && validN n && decide (q.nonce ∉ st.2)) (by realize_ppt)
    (fun q (st₂ : NonceCipher.IntCtxtState CT D N) n =>
      st₂.ok && validMsg q.msg && validN n && decide (n ∉ st₂.seen)) (by realize_ppt)
    (fun a q n => S.aead.encrypt (keyOf a) q.msg q.ad n) (by realize_ppt)
    (fun q n c st₂ => ⟨true, n :: st₂.seen, ⟨c, q.ad, n⟩ :: st₂.log⟩)
    (fun st₂ => ⟨false, st₂.seen, st₂.log⟩) (by realize_ppt) (by realize_ppt)
    (fun q n => ⟨q.msg, q.ad, n⟩)
    (S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN)
    (fun a => S.aead.intCtxtOracle validMsg validN (keyOf a))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hRun := isPPTOn_run_polyCodec_closed pcIn hPks hA
    (fun a q st => (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
      (((S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN q).run st.1).runState
        (S.aead.intCtxtOracle validMsg validN (keyOf a))).run st.2)
    hTyped ((true, []), ⟨true, [], []⟩)
    (growth := fun a w =>
      let Q := cq * (w.length + 1) ^ dq
      let KL := ck * ((encCaller a).length + 1) ^ dk
      let NL := cn * (2 * (ctx.encN commonIV).length + 2 * (ctx.encSID sid).length + 2 * Q + 8) ^ dn
      let CL := ce * (2 * KL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
      64 * Q + 64 * NL + 32 * CL + 128)
    (by dsimp only; growth_poly)
    (pairwiseIntCtxt_step_growth ctx commonIV sid validMsg validN pcIn keyOf
      hqLen hkLen hnLen heLen)
  have hWins : ComputableInPolyTime
      (fun p : Caller × Option (NonceCipher.Forgery CT D ℕ) ×
          (Bool × List ℕ) × NonceCipher.IntCtxtState CT D N =>
        S.aead.intCtxtWins validN (keyOf p.1)
          (if p.2.2.1.1 then
            p.2.1.bind fun f => (S.mkNonce commonIV sid f.nonce).map fun n => ⟨f.ct, f.ad, n⟩
          else none) p.2.2.2)
      (encProd encCaller (encProd (encOptPivForgery ctx.encCT ctx.encD)
        (encProd (encProd encBool (encList encNat))
          (encIoTIntCtxtState ctx.encCT ctx.encD ctx.encN)))) encBool := by
    unfold NonceCipher.intCtxtWins
    realize_ppt
  refine (hRun.map_with (f := fun a p => S.aead.intCtxtWins validN (keyOf a)
    (if p.2.1.1 then p.1.bind fun f => (S.mkNonce commonIV sid f.nonce).map fun n => ⟨f.ct, f.ad, n⟩
    else none) p.2.2) hWins).congr fun a => ?_
  have hcol := ProbOracleComp.runState_simulateState
    (S.groupOSCOREPairwiseIntCtxtAdaptHandler commonIV sid validMsg validN)
    (pcIn.codec.adapt (AWord (pksOf a).1 (pksOf a).2)) (true, [])
    (S.aead.intCtxtOracle validMsg validN (keyOf a)) ⟨true, [], []⟩
  dsimp only [ProbOracleComp.runState, ProbOracleComp.simulateState] at hcol
  simp only [NonceCipher.intCtxtExperiment, GroupOSCOREScheme.groupOSCOREPairwiseIntCtxtAdapt,
    pure_bind, OracleComp.interpret_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_map]
  rw [hcol, ProbComp.eval_map, PMF.bind_map, PMF.map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨out, ⟨ok₁, seen₁⟩, st₂⟩ => ?_)
  cases ok₁ <;> [simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
    StateT.run_pure, ProbComp.eval_pure, Function.comp_def, PMF.pure_bind]; cases out with
    | none => simp only [↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
        ProbComp.eval_pure, Function.comp_def, PMF.pure_bind, Option.bind_none]
    | some f => cases hN : S.mkNonce commonIV sid f.nonce <;>
        simp only [hN, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
          ProbComp.eval_pure, Function.comp_def, PMF.pure_bind, Option.bind_some,
          Option.map_none, Option.map_some]]

/-- Fixed-parameter realizability helper for `groupOSCOREPairwiseIntCtxtToDDH`. On finite `G` this
collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`, or
`log |N|`. -/
theorem fixedParam_isPPTOn_groupOSCOREPairwiseIntCtxtToDDH
    [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D ℕ)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptPivForgery ctx.encCT ctx.encD)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseIntCtxtToDDH mk gid sid credS credR validMsg validN
        (fun a b => pcIn.codec.adapt (AWord a b)) pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey; have := ctx.hDerivePairwiseKey
  exact isPPTOn_pairwiseIntCtxt_of_key ctx (S.deriveCommonIV mk gid) sid validMsg validN
    hValidMsg hValidN pcIn
    (fun p : G × G × G =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt) (fun p : G × G × G => (p.1, p.2.1)) (by realize_ppt) AWord hA

/-- Fixed-parameter realizability helper for `groupOSCOREPairwiseIntCtxtToKDF`. On finite `G, K`
this collapses to a constant clock and does **not** bound runtime uniformly in `log q`, `log |K|`,
or `log |N|`. -/
theorem fixedParam_isPPTOn_groupOSCOREPairwiseIntCtxtToKDF
    [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D ℕ)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptPivForgery ctx.encCT ctx.encD)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseIntCtxtToKDF commonIV sid validMsg validN
        (fun a b => pcIn.codec.adapt (AWord a b)) pks pwKey :=
  isPPTOn_pairwiseIntCtxt_of_key ctx commonIV sid validMsg validN hValidMsg hValidN pcIn
    Prod.snd (by realize_ppt) Prod.fst (by realize_ppt) AWord hA

/-- Fixed-parameter word-oracle realizability helper for `groupOSCOREPairwiseIntCtxtToAEAD`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log q`,
`log |N|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD
    (commonIV : N) (sid : SID) (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pcIn : PolyCodec (NonceCipher.EncQuery M D ℕ) (Option CT)
      ctx.encPairwisePivEncQ (encSilentOption ctx.encCT))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N) (Option CT)
      ctx.encEncQ (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D ℕ)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptPivForgery ctx.encCT ctx.encD)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit (encOptForgery ctx.encCT ctx.encD ctx.encN) fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp commonIV sid validMsg validN
          (fun a b => pcIn.codec.adapt (AWord a b))) := by
  have := ctx.hSampleExp; have := ctx.hSmul
  have hAdapt := fixedParam_isOraclePPTOn_groupOSCOREPairwiseIntCtxtAdapt ctx commonIV sid
    validMsg validN hValidMsg hValidN pcIn pcOut AWord hA
  have heq : (fun _ : Unit => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp commonIV sid validMsg validN
        (fun a b => pcIn.codec.adapt (AWord a b)))) = (fun _ => do
      let a ← ProbOracleComp.sample sampleExp
      let b ← ProbOracleComp.sample sampleExp
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREPairwiseIntCtxtAdapt commonIV sid validMsg validN
          (fun x y => pcIn.codec.adapt (AWord x y)) (a • S.g) (b • S.g))) := by
    funext _
    simp only [GroupOSCOREScheme.groupOSCOREPairwiseIntCtxtToAEAD, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
  rw [heq]; realize_ppt

end GroupOSCORECerts

/-! ### 4. Modular EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition Helpers -/

section CompositionCerts

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃
  G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q q' : ℕ}
  [NeZero q'] [AddCommGroup G'] [Module (ZMod q') G']
  {SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig'}
  {sampleExpO : ProbComp (ZMod q')} (ctxO : GroupOSCOREEncCtx SO sampleExpO)

private theorem isPPTOn_groupProtect (gid : GID) :
    IsPPTOn
      (encProd ctxO.encMK (encProd ctxO.encSID (encProd ctxO.encSK
        (encProd encNat (encProd ctxO.encM ctxO.encD)))))
      (encSilentOption ctxO.encGroupPkt)
      fun (ms, sid, skS, piv, msg, ad) => SO.groupProtect ms gid sid skS piv msg ad := by
  have := ctxO.hDeriveCommonIV; have := ctxO.hDeriveSenderKey; have := ctxO.hMkNonce
  have := ctxO.hAeadEnc; have := ctxO.hSigSign
  unfold GroupOSCOREScheme.groupProtect; dsimp only; realize_ppt

omit [NeZero q'] [AddCommGroup G'] [Module (ZMod q') G'] in
private theorem mem_support_groupProtect_oracle_le {St : Type} {encSt : St ↪ List Bool} {B : ℕ}
    {mk : K} {gid : GID} {sid : SID} {skS : SK'} {piv : ℕ} {msg : M} {ad : D'}
    {g : N → Bool} {cont : Option (GroupOSCOREGroupPacket CT Sig') →
      ProbComp (Option (GroupOSCOREGroupPacket CT Sig') × St)}
    {failSt : St}
    {res : Option (GroupOSCOREGroupPacket CT Sig') × St}
    (hres : res ∈ (ProbComp.eval (match SO.mkNonce (SO.deriveCommonIV mk gid) sid piv with
      | some nonce =>
        if g nonce then do
          let optPkt ← SO.groupProtect mk gid sid skS piv msg ad
          cont optPkt
        else pure (none, failSt)
      | none => pure (none, failSt))).support)
    (hFail : (encSt failSt).length ≤ B)
    (hOk : ∀ nonce sig, SO.mkNonce (SO.deriveCommonIV mk gid) sid piv = some nonce →
      res ∈ (ProbComp.eval
        (cont (some ⟨SO.aead.encrypt (SO.deriveSenderKey mk gid sid) msg ad nonce, sig⟩))).support →
      (encSt res.2).length ≤ B) :
    (encSt res.2).length ≤ B := by
  cases hN : SO.mkNonce (SO.deriveCommonIV mk gid) sid piv with
  | none =>
    simp only [hN, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    exact hres ▸ hFail
  | some nonce =>
    simp only [hN] at hres
    split_ifs at hres
    · simp only [GroupOSCOREScheme.groupProtect, hN, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
      rcases hres with ⟨_, ⟨sig, _, rfl⟩, hres⟩
      exact hOk nonce sig hN hres
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      exact hres ▸ hFail

private theorem isPPTOn_groupOSCOREMultiSender_cpa_of_stateKey {α : Type} [DecidableEq SID]
    {encSrc : α ↪ List Bool}
    (gid : GID) (sk : SID → SK')
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hSK : ComputableInPolyTime sk ctxO.encSID ctxO.encSK)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivCPAQ (encSilentOption ctxO.encGroupPkt))
    (AWord : α → FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encSrc encBool AWord) :
    IsPPTOn (encProd encSrc ctxO.encMK) encBool fun (a, ms) =>
      SO.groupOSCOREMultiSenderCPAExperiment (pure ms) gid sk valid validSID validN
        (pc.codec.adapt (AWord a)) bit := by
  have ⟨_, _⟩ : _ ∧ _ := ⟨ctxO.hDeriveCommonIV, ctxO.hMkNonce⟩
  have := isPPTOn_groupProtect ctxO gid
  have hTyped : IsPPTOn
      (encProd (encProd encSrc ctxO.encMK)
        (encProd ctxO.encMultiPivCPAQ (encProd encBool (encList (encProd ctxO.encSID encNat)))))
      (encProd (encSilentOption ctxO.encGroupPkt)
        (encProd encBool (encList (encProd ctxO.encSID encNat))))
      fun p => SO.groupOSCOREMultiSenderCPAOracle gid sk valid validSID validN p.1.2 bit
        p.2.1 p.2.2 := by
    cases bit <;>
    · unfold GroupOSCOREScheme.groupOSCOREMultiSenderCPAOracle MessagePair.select
      dsimp only [cond]
      realize_ppt
  obtain ⟨cq, dq, hqLen⟩ := pc.exists_query_enc_length_le
  let growth (_ : α × K) (w : List Bool) : ℕ := 8 * (cq * (w.length + 1) ^ dq) + 16
  have hRun := isPPTOn_run_polyCodec_closed pc (.fst encSrc ctxO.encMK) hA
    (fun p => SO.groupOSCOREMultiSenderCPAOracle gid sk valid validSID validN p.2 bit)
    hTyped (true, []) (growth := growth)
    (by
      dsimp only [growth]
      growth_poly)
    fun ⟨a, ms⟩ ⟨pair, ad, sid, piv⟩ ⟨ok, seen⟩ res hres => by
      have hQ := hqLen (pair, ad, (sid, piv))
      have hSP : 2 * (ctxO.encSID sid).length + 1 + (encNat piv).length ≤
          cq * ((pc.codec.encodeQuery (pair, ad, (sid, piv))).2.length + 1) ^ dq := by
        enc_len [GroupOSCOREEncCtx.encMultiPivCPAQ, encMultiPivCPAQuery, encExtCPAQuery] at hQ ⊢
      dsimp only [GroupOSCOREScheme.groupOSCOREMultiSenderCPAOracle] at hres
      apply mem_support_groupProtect_oracle_le (SO := SO) hres (by enc_len [growth])
      intro _ _ _ hr
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      rw [hr]
      enc_len [growth]
  refine (hRun.map (f := fun p : Bool × Bool × List (SID × ℕ) => p.2.1 && p.1)
    (by realize_ppt)).congr fun ⟨a, ms⟩ => ?_
  simp only [GroupOSCOREScheme.groupOSCOREMultiSenderCPAExperiment, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_map]; rfl

private theorem multiSenderIntCtxt_step_growth {α : Type} [DecidableEq SID]
    {encSrc : α ↪ List Bool}
    (gid : GID) (sk : SID → SK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivEncQ (encSilentOption ctxO.encGroupPkt))
    {cq dq ci di ck dk cn dn ce de : ℕ}
    (hqLen : ∀ q,
      (ctxO.encMultiPivEncQ q).length ≤ cq * ((pc.codec.encodeQuery q).2.length + 1) ^ dq)
    (hiLen : ∀ p : K × GID, (ctxO.encN (SO.deriveCommonIV p.1 p.2)).length ≤
      ci * ((encProd ctxO.encMK ctxO.encGID p).length + 1) ^ di)
    (hkLen : ∀ p : K × GID × SID, (ctxO.encK (SO.deriveSenderKey p.1 p.2.1 p.2.2)).length ≤
      ck * ((encSenderKeyIn ctxO.encMK ctxO.encGID ctxO.encSID p).length + 1) ^ dk)
    (hnLen : ∀ p : N × SID × ℕ, (encSilentOption ctxO.encN (SO.mkNonce p.1 p.2.1 p.2.2)).length ≤
      cn * ((encProd ctxO.encN (encProd ctxO.encSID encNat) p).length + 1) ^ dn)
    (heLen : ∀ p : K × M × D' × N, (ctxO.encCT (SO.aead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
      ce * ((encNonceCipherInput ctxO.encK ctxO.encM ctxO.encD ctxO.encN p).length + 1) ^ de)
    (p : α × K) (q : NonceCipher.EncQuery M D' (SID × ℕ))
    (st : NonceCipher.IntCtxtState CT D' (SID × ℕ))
    (res : Option (GroupOSCOREGroupPacket CT Sig') × NonceCipher.IntCtxtState CT D' (SID × ℕ))
    (hres : res ∈ (ProbComp.eval (SO.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg
      validSID validN p.2 q st)).support) :
    let w := (pc.codec.encodeQuery q).2
    let Q := cq * (w.length + 1) ^ dq
    let MKL := (encProd encSrc ctxO.encMK p).length
    let IVL := ci * (2 * MKL + 2 * (ctxO.encGID gid).length + 4) ^ di
    let SKL := ck * (2 * MKL + 2 * (ctxO.encGID gid).length + 2 * Q + 8) ^ dk
    let NL := cn * (2 * IVL + 2 * Q + 2 * Q + 8) ^ dn
    let CL := ce * (2 * SKL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
    (encIoTIntCtxtState ctxO.encCT ctxO.encD (encProd ctxO.encSID encNat) res.2).length ≤
      (encIoTIntCtxtState ctxO.encCT ctxO.encD (encProd ctxO.encSID encNat) st).length +
        (16 * CL + 16 * Q + 32 * (2 * Q + 4) + 64) := by
  intro w Q MKL IVL SKL NL CL
  rcases q with ⟨msg, ad, sid, piv⟩
  obtain ⟨hM, hD, hS, hP, hR⟩ := encMultiPivEncQuery_parts_le (Q := Q) (hqLen ⟨msg, ad, (sid, piv)⟩)
  dsimp only [GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtOracle] at hres
  apply mem_support_groupProtect_oracle_le (SO := SO) hres (encIoTIntCtxtState_fail_le _ _ _ st _)
  intro nonce _ hN hr
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
  have hIV : _ ≤ IVL := (hiLen (p.2, gid)).trans (Nat.mul_le_mul_left ci
    (Nat.pow_le_pow_left (m := 2 * MKL + 2 * (ctxO.encGID gid).length + 4) (by enc_len [MKL]) di))
  have hSKL : _ ≤ SKL := (hkLen (p.2, gid, sid)).trans (Nat.mul_le_mul_left ck
    (Nat.pow_le_pow_left (m := 2 * MKL + 2 * (ctxO.encGID gid).length + 2 * Q + 8)
      (by enc_len [encSenderKeyIn, MKL]) dk))
  exact hr ▸ encIoTIntCtxtState_cons_le _ _ _ st (aeadEnc_enc_len_le ctxO heLen hSKL hM hD
    (mkNonce_enc_len_le ctxO hnLen hN hIV hS hP)) hD (hR.trans (by omega))

private theorem isPPTOn_groupOSCOREMultiSender_intCtxt_of_stateKey {α : Type}
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID]
    {encSrc : α ↪ List Bool}
    (gid : GID) (sk : SID → SK') (pk : SID → PK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hSK : ComputableInPolyTime sk ctxO.encSID ctxO.encSK)
    (hPK : ComputableInPolyTime pk ctxO.encSID ctxO.encPK)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivEncQ (encSilentOption ctxO.encGroupPkt))
    (AWord : α → FunctionOracleComp Unit
      (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ))))
    (hA : IsOraclePPTOn encSrc ctxO.encOptMultiPktForg AWord) :
    IsPPTOn (encProd encSrc ctxO.encMK) encBool fun (a, ms) =>
      SO.groupOSCOREMultiSenderIntCtxtExperiment (pure ms) gid sk pk validMsg validSID validN
        (pc.codec.adapt (AWord a)) := by
  have ⟨_, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨ctxO.hDeriveCommonIV, ctxO.hDeriveSenderKey, ctxO.hMkNonce, ctxO.hAeadDec, ctxO.hSigVerify,
      isPPTOn_groupProtect ctxO gid⟩
  have hTyped : IsPPTOn
      (encProd (encProd encSrc ctxO.encMK) (encProd ctxO.encMultiPivEncQ
        (encIoTIntCtxtState ctxO.encCT ctxO.encD (encProd ctxO.encSID encNat))))
      (encProd (encSilentOption ctxO.encGroupPkt)
        (encIoTIntCtxtState ctxO.encCT ctxO.encD (encProd ctxO.encSID encNat)))
      fun p => SO.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg validSID validN p.1.2
        p.2.1 p.2.2 := by
    unfold GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtOracle
    dsimp only
    realize_ppt
  obtain ⟨cq, dq, hqLen⟩ := pc.exists_query_enc_length_le
  obtain ⟨ci, di, hiLen⟩ := ctxO.hDeriveCommonIV.polyBounded_length.exists_le
  obtain ⟨ck, dk, hkLen⟩ := ctxO.hDeriveSenderKey.polyBounded_length.exists_le
  obtain ⟨cn, dn, hnLen⟩ := ctxO.hMkNonce.polyBounded_length.exists_le
  obtain ⟨ce, de, heLen⟩ := ctxO.hAeadEnc.polyBounded_length.exists_le
  have hRun := isPPTOn_run_polyCodec_closed pc (.fst encSrc ctxO.encMK) hA
    (fun p => SO.groupOSCOREMultiSenderIntCtxtOracle gid sk validMsg validSID validN p.2)
    hTyped ⟨true, [], []⟩
    (growth := fun p w =>
      let Q := cq * (w.length + 1) ^ dq
      let MKL := (encProd encSrc ctxO.encMK p).length
      let IVL := ci * (2 * MKL + 2 * (ctxO.encGID gid).length + 4) ^ di
      let SKL := ck * (2 * MKL + 2 * (ctxO.encGID gid).length + 2 * Q + 8) ^ dk
      let NL := cn * (2 * IVL + 2 * Q + 2 * Q + 8) ^ dn
      let CL := ce * (2 * SKL + 2 * Q + 2 * Q + 2 * NL + 8) ^ de
      16 * CL + 16 * Q + 32 * (2 * Q + 4) + 64)
    (by dsimp only; growth_poly)
    (multiSenderIntCtxt_step_growth ctxO gid sk validMsg validSID validN pc
      hqLen hiLen hkLen hnLen heLen)
  have hWins : ComputableInPolyTime
      (fun p : (α × K) ×
          Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ)) ×
          NonceCipher.IntCtxtState CT D' (SID × ℕ) =>
        SO.groupOSCOREMultiSenderIntCtxtWins gid pk validSID validN p.1.2 p.2.1 p.2.2)
      (encProd (encProd encSrc ctxO.encMK)
        (encProd ctxO.encOptMultiPktForg
          (encIoTIntCtxtState ctxO.encCT ctxO.encD (encProd ctxO.encSID encNat)))) encBool := by
    unfold GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtWins GroupOSCOREScheme.groupDecrypt
    dsimp only
    realize_ppt
  refine (hRun.map_with (f := fun p r =>
    SO.groupOSCOREMultiSenderIntCtxtWins gid pk validSID validN p.2 r.1 r.2) hWins).congr
    fun ⟨a, ms⟩ => by
      simp only [GroupOSCOREScheme.groupOSCOREMultiSenderIntCtxtExperiment, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
      rfl

/-- Fixed-parameter realizability helper for `(edhocSigmaOSCOREToExporterCPA ...).guess`. Does
**not** bound runtime uniformly in `log |K|`, `log |N|`, or codec caps. -/
theorem fixedParam_isPPTOn_edhocSigmaOSCOREToExporterCPA [DecidableEq SID]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (sk : SID → SK')
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃) (bit : Bool)
    (hSK : ComputableInPolyTime sk ctxO.encSID ctxO.encSK)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivCPAQ (encSilentOption ctxO.encGroupPkt))
    (AWord : St₃ → SK → SK → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd encSt₃ (encProd encSK encSK)) encBool
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsPPTOn
      (encProd encSt₃ (encProd encSK (encProd encSK (encSilentOption (encKeyPair ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToExporterCPA SO gid sk valid validSID validN Madv
          (fun s a b => pc.codec.adapt (AWord s a b)) bit).guess st₃ skI skR optKeys := by
  have := isPPTOn_groupOSCOREMultiSender_cpa_of_stateKey ctxO gid sk valid validSID validN bit
    hSK hValid hValidSID hValidN pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  unfold edhocSigmaOSCOREToExporterCPA; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `edhocSigmaOSCOREToMultiSenderCPA`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log q`,
`log |K|`, `log |D|`, `|p|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaOSCOREToMultiSenderCPA
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    {SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3}
    {sampleExpE : ProbComp (ZMod q)} (ctxE : EDHOCSigmaEncCtx SE sampleExpE St₁ St₂ St₃)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctxE.encP1In ctxE.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctxE.encP2In ctxE.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctxE.encP3In ctxE.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3)
    (pc : PolyCodec (MessagePair M × D' × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivCPAQ (encSilentOption ctxO.encGroupPkt))
    (AWord : St₃ → SK → SK → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctxE.encSt₃ (encProd ctxE.encSK ctxE.encSK)) encBool
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (edhocSigmaOSCOREToMultiSenderCPA SE sampleExpE p Madv
          (fun s a b => pc.codec.adapt (AWord s a b))) := by
  have := fixedParam_isPPTOn_edhocSigmaHandshakeSample ctxE p Madv hP1 hP2 hP3
  have := isOraclePPTOn_toWord_adapt pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (edhocSigmaOSCOREToMultiSenderCPA SE sampleExpE p Madv
        (fun s a b => pc.codec.adapt (AWord s a b)))) = (fun _ => do
          match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExpE p Madv) with
          | none => return false
          | some (st₃, skI, skR) =>
            pc.codec.toWord pc.replyCap pc.decodeReply (pc.codec.adapt (AWord st₃ skI skR))) := by
    funext _
    simp only [edhocSigmaOSCOREToMultiSenderCPA, OracleCodec.toWord_bind, OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_pure]
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `(edhocSigmaOSCOREToExporterIntCtxt ...).guess`. Does
**not** bound runtime uniformly in `log |K|`, `log |N|`, or codec caps. -/
theorem fixedParam_isPPTOn_edhocSigmaOSCOREToExporterIntCtxt
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (sk : SID → SK') (pk : SID → PK')
    (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hSK : ComputableInPolyTime sk ctxO.encSID ctxO.encSK)
    (hPK : ComputableInPolyTime pk ctxO.encSID ctxO.encPK)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivEncQ (encSilentOption ctxO.encGroupPkt))
    (AWord : St₃ → SK → SK →
      FunctionOracleComp Unit
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ))))
    (hA : IsOraclePPTOn (encProd encSt₃ (encProd encSK encSK)) ctxO.encOptMultiPktForg
      fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsPPTOn
      (encProd encSt₃ (encProd encSK (encProd encSK (encSilentOption (encKeyPair ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToExporterIntCtxt SO gid sk pk validMsg validSID validN Madv
          (fun s a b => pc.codec.adapt (AWord s a b))).guess st₃ skI skR optKeys := by
  have := isPPTOn_groupOSCOREMultiSender_intCtxt_of_stateKey ctxO gid sk pk validMsg validSID
    validN hSK hPK hValidMsg hValidSID hValidN pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  unfold edhocSigmaOSCOREToExporterIntCtxt; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `edhocSigmaOSCOREToMultiSenderIntCtxt`.
On `encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in
`log q`, `log |K|`, `log |D|`, `|p|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_edhocSigmaOSCOREToMultiSenderIntCtxt
    [NeZero q] [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    {SE : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3}
    {sampleExpE : ProbComp (ZMod q)} (ctxE : EDHOCSigmaEncCtx SE sampleExpE St₁ St₂ St₃)
    (p : EDHOCSessionParams CID Cred EAD)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctxE.encP1In ctxE.encP1Out fun (pkI, pkR, m1) => Madv.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctxE.encP2In ctxE.encP2Out fun (st₁, m2) => Madv.phase2 st₁ m2)
    (hP3 : IsPPTOn ctxE.encP3In ctxE.encP3Out fun (st₂, om3) => Madv.phase3 st₂ om3)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivEncQ (encSilentOption ctxO.encGroupPkt))
    (AWord : St₃ → SK → SK →
      FunctionOracleComp Unit
        (Option (NonceCipher.Forgery (GroupOSCOREGroupPacket CT Sig') D' (SID × ℕ))))
    (hA : IsOraclePPTOn (encProd ctxE.encSt₃ (encProd ctxE.encSK ctxE.encSK))
      ctxO.encOptMultiPktForg fun (st₃, skI, skR) => AWord st₃ skI skR) :
    IsOraclePPTOn encUnit ctxO.encOptMultiPktForg fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExpE p Madv
          (fun s a b => pc.codec.adapt (AWord s a b))) := by
  have := fixedParam_isPPTOn_edhocSigmaHandshakeSample ctxE p Madv hP1 hP2 hP3
  have := isOraclePPTOn_toWord_adapt pc (fun (st₃, skI, skR) => AWord st₃ skI skR) hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (edhocSigmaOSCOREToMultiSenderIntCtxt SE sampleExpE p Madv
        (fun s a b => pc.codec.adapt (AWord s a b)))) = (fun _ => do
          match ← ProbOracleComp.sample (edhocSigmaHandshakeSample SE sampleExpE p Madv) with
          | none => return none
          | some (st₃, skI, skR) =>
            pc.codec.toWord pc.replyCap pc.decodeReply (pc.codec.adapt (AWord st₃ skI skR))) := by
    funext _
    simp only [edhocSigmaOSCOREToMultiSenderIntCtxt, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_pure]
  rw [heq]; realize_ppt

/-- Fixed-parameter realizability helper for `authKEMOSCOREToExporterCPA`. Does **not** bound
runtime uniformly in `log |K|`, `log |N|`, or codec caps. -/
theorem fixedParam_isPPTOn_authKEMOSCOREToExporterCPA [DecidableEq SID]
    {PKE CTE PKR SKR CTR PKI SKI CTI : Type}
    {encFSView :
      AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 ↪
        List Bool}
    (gid : GID) (sk : SID → SK')
    (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hSK : ComputableInPolyTime sk ctxO.encSID ctxO.encSK)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivCPAQ (encSilentOption ctxO.encGroupPkt))
    (AWord : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encFSView encBool AWord) :
    IsPPTOn (encProd encFSView (encKeyPair ctxO.encMK)) encBool fun (v, keys) =>
      authKEMOSCOREToExporterCPA SO gid sk valid validSID validN
        (fun view => pc.codec.adapt (AWord view)) bit v keys := by
  have := isPPTOn_groupOSCOREMultiSender_cpa_of_stateKey ctxO gid sk valid validSID validN bit
    hSK hValid hValidSID hValidN pc AWord hA
  unfold authKEMOSCOREToExporterCPA; realize_ppt

/-- Fixed-parameter word-oracle realizability helper for `authKEMOSCOREToMultiSenderCPA`. On
`encUnit` this collapses to a constant clock and does **not** bound runtime uniformly in `log |K|`,
`log |D|`, `|p|`, or codec caps. -/
theorem fixedParam_isOraclePPTOn_authKEMOSCOREToMultiSenderCPA [Fintype K] [Nonempty K]
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS : Type}
    {SA : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3}
    (ctxA : AuthKEMEncCtx SA) (p : EDHOCSessionParams CID Cred EAD)
    (pc : PolyCodec (MessagePair M × D' × (SID × ℕ)) (Option (GroupOSCOREGroupPacket CT Sig'))
      ctxO.encMultiPivCPAQ (encSilentOption ctxO.encGroupPkt))
    (AWord : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn ctxA.encFSView encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (authKEMOSCOREToMultiSenderCPA SA p fun view => pc.codec.adapt (AWord view)) := by
  have := fixedParam_isPPTOn_authKEMFSViewSample ctxA p
  have := isOraclePPTOn_toWord_adapt pc AWord hA
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply
      (authKEMOSCOREToMultiSenderCPA SA p fun view => pc.codec.adapt (AWord view))) = (fun _ => do
        let view ← ProbOracleComp.sample (SA.authKEMFSViewSample p)
        pc.codec.toWord pc.replyCap pc.decodeReply (pc.codec.adapt (AWord view))) := by
    funext _
    simp only [authKEMOSCOREToMultiSenderCPA, OracleCodec.toWord_bind, OracleCodec.toWord_sample]
  rw [heq]; realize_ppt

end CompositionCerts

end GroupOSCOREAndComposition

end Cslib.Crypto.Protocols.IoT
