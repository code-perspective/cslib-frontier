/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict oracle-PPT efficiency certificates for Synthetic-IV (SIV) reductions

This module isolates the Turing-machine encodings and fixed-parameter strict oracle-PPT
(`IsOraclePPTOn`) certificates for the three explicit security reductions in
`CslibFrontier.Crypto.Protocols.AEAD.SIV` (reusing shared `Cslib.Probability.PolyCodec` from
`Computability.Probabilistic.Oracle.Codec` and canonical `NonceCipher.encEncQuery` /
`NonceCipher.encForgery` from `NonceBased`):

* `encSIVInput` and `encMRAEQuery`: framed tuple encodings for SIV inputs and left-or-right
  MRAE-CPA queries.
* `isOraclePPTOn_sivCPAToIV`, `isOraclePPTOn_sivCPAToPRF`, and `isOraclePPTOn_sivIntCtxtToPRF`:
  direct `IsOraclePPTOn` certificates over `PolyCodec` for all three Layer-A SIV reductions.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.encSIVInput`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encMRAEQuery`: framed encodings for SIV input and MRAE-CPA
  query structures.
* `Cslib.Crypto.Protocols.AEAD.SIV.encSIVReply`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encSIVKeyArg`: named compound encodings for optional `(tag, ct)`
  replies and `(key, tag, payload)` inputs.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivCPAToPRF`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivIntCtxtToPRF`: fixed-parameter strict
  oracle-PPT certificates for `sivCPAToIV`, `sivCPAToPRF`, and `sivIntCtxtToPRF`.

## References

* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], full version (ePrint 2006/221, Aug. 2007), Sections 3–4
  and 7 (Definition 1, Definition 5): motivates the intermediate SIV MRAE-CPA and single-forgery
  INT-CTXT reductions.
* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV]: motivates generic SIV
  misuse-resistant encryption and ciphertext integrity.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NonceCipher

/-! ### 1. Framed encodings for SIV domain structures -/

section Encodings

variable {K₂ M D C C' T N X : Type}

/-- Framed tuple encoding of `SIVInput N D M` in declaration order `(nonce, ad, msg)`. -/
enc_structure encSIVInput (encN : N ↪ List Bool) (encD : D ↪ List Bool) (encM : M ↪ List Bool) :
    SIVInput N D M where
  nonce : encN, ad : encD, msg : encM

/-- Framed tuple encoding of `MRAEQuery M D N` in declaration order `(pair, ad, nonce)`. -/
enc_structure encMRAEQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    MRAEQuery M D N where
  pair : (encMessagePair encM), ad : encD, nonce : encN

/-- Compound encoding of an optional SIV ciphertext reply `Option (T × C')`: `none ↦ []`,
`some (t, c') ↦ true :: encProd encT encC' (t, c')` (with `t` framed). -/
abbrev encSIVReply (encT : T ↪ List Bool) (encC' : C' ↪ List Bool) :
    Option (T × C') ↪ List Bool :=
  encSilentOption (encProd encT encC')

/-- Compound encoding of a `(k₂, t, x)` encryption or decryption argument tuple, framing `k₂` and
`t`. -/
abbrev encSIVKeyArg (encK₂ : K₂ ↪ List Bool) (encT : T ↪ List Bool) (encX : X ↪ List Bool) :
    (K₂ × T × X) ↪ List Bool :=
  encProd encK₂ (encProd encT encX)

end Encodings

section ReductionEncodings

variable {N D M C : Type}

private enc_structure encMRAECPAState (encN : N ↪ List Bool)
    (encD : D ↪ List Bool) (encM : M ↪ List Bool) : MRAECPAState N D M where
  ok : encBool,
  seenLeft : (encList (encSIVInput encN encD encM)),
  seenRight : (encList (encSIVInput encN encD encM))

/-! ### 2. Shared polynomial-time state helpers -/

private theorem computableInPolyTime_mraeCPAAdmissible
    {Caller M D N : Type} [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {input : Caller ↪ List Bool} {encM : M ↪ List Bool}
    {encD : D ↪ List Bool} {encN : N ↪ List Bool}
    {valid : M → M → Bool} {validNonce : N → Bool}
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    ComputableInPolyTime
      (fun p : Caller × MRAEQuery M D N × MRAECPAState N D M =>
        mraeCPAAdmissible valid validNonce p.2.1 p.2.2)
      (encProd input (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      encBool := by
  realize_ppt [mraeCPAAdmissible]

private theorem mraeCPAStateStep_len_le
    {M D N : Type} {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN : N ↪ List Bool}
    (q : MRAEQuery M D N) (st : MRAECPAState N D M) :
    (encMRAECPAState encN encD encM (mraeCPAStateStep q st)).length ≤
      (encMRAECPAState encN encD encM st).length + 32 * (encMRAEQuery encM encD encN q).length +
        32 := by
  have hM₀ : (encM q.pair.msg₀).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply, encMessagePair, encOfEquiv_apply, MessagePair.equivProd,
      Equiv.coe_fn_mk]
  have hM₁ : (encM q.pair.msg₁).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply, encMessagePair, encOfEquiv_apply, MessagePair.equivProd,
      Equiv.coe_fn_mk]
  have hD : (encD q.ad).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply]
  have hN : (encN q.nonce).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply]
  enc_len [encMRAECPAState_apply, encSIVInput_apply, mraeCPAStateStep]

/-! ### 3. Fixed-parameter strict oracle-PPT certificates for SIV reductions -/

section ReductionCertificates

variable {K₂ M D T C' N : Type}

private theorem isOraclePPTOn_condQuery {α Q R γ : Type} {encA : α ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encG : γ ↪ List Bool}
    (pcOut : PolyCodec Q R encQ encR)
    {cond : α → Bool} {prep : α → Q} {post : α → R → γ} {fallback : α → γ}
    (hCond : ComputableInPolyTime cond encA encBool)
    (hPrep : ComputableInPolyTime prep encA encQ)
    (hPost : ComputableInPolyTime (fun p : α × R => post p.1 p.2) (encProd encA encR) encG)
    (hFall : ComputableInPolyTime fallback encA encG) :
    IsOraclePPTOn encA encG fun a =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (if cond a then do
          let r ← ProbOracleComp.query (spec := fun _ : Q => R) (prep a)
          pure (post a r)
        else
          pure (fallback a)) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  refine (IsOraclePPTOn.cond hCond ((hQueryWord.preprocess hPrep).map_with hPost)
    (no := fun a => pure (fallback a)) (by realize_ppt)).of_eq fun a => ?_
  by_cases hcond : cond a = true
  · simp only [hcond, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_sivCPAToIVHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool}
    {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : PolyCodec (MessagePair M) (Option (T × C'))
      (encMessagePair encM) (encSIVReply encT encC'))
    (valid : M → M → Bool) (validNonce : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encUnit (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      (encProd (encSIVReply encT encC') (encMRAECPAState encN encD encM))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToIVHandler valid validNonce p.2.1 p.2.2) :=
  isOraclePPTOn_condQuery pcOut
    (computableInPolyTime_mraeCPAAdmissible (input := encUnit) (encM := encM)
      (encD := encD) (encN := encN) hValid hValidNonce)
    (by realize_ppt) (by realize_ppt [mraeCPAStateStep]) (by realize_ppt)

/-- **Fixed-parameter strict oracle-PPT certificate for `sivCPAToIV`**: given polynomial-time
validity checks and syntactic word codecs for the MRAE-CPA (`pcIn`) and IV-CPA (`pcOut`) oracles,
translating `sivCPAToIV` to word queries via `pcOut.codec.toWord` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool}
    {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : PolyCodec (MRAEQuery M D N) (Option (T × C'))
      (encMRAEQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : PolyCodec (MessagePair M) (Option (T × C'))
      (encMessagePair encM) (encSIVReply encT encC'))
    (valid : M → M → Bool) (validNonce : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToIV valid validNonce (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivCPAToIVHandler (D := D) (N := N) (encD := encD) (encN := encN)
    pcOut valid validNonce hValid hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  let growth (_ : Unit) (w : List Bool) : ℕ := 32 * (cq * (w.length + 1) ^ dq) + 32
  have hRun := hA.run_polyCodec_open_of_bounded_growth (input := encUnit) pcIn (.const ())
    (typed := fun _ q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivCPAToIVHandler valid validNonce q st))
    hTyped (⟨true, [], []⟩ : MRAECPAState N D M) (fun _ _ => True) (fun _ => trivial)
    (growth := growth)
    (by
      dsimp only [growth]
      growth_poly)
    fun _ q st _ res hres => by
      refine ⟨trivial, ?_⟩
      dsimp only [sivCPAToIVHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord, OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨_, _, hres⟩ := hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hstep := mraeCPAStateStep_len_le (encM := encM) (encD := encD) (encN := encN) q st
        have hQ := hqLen q
        dsimp only [growth]
        omega
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encMRAECPAState_apply, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  have hsim := ProbOracleComp.simulate_simulateState
    (pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply)
    (sivCPAToIVHandler valid validNonce) (pcIn.codec.adapt AWord) ⟨true, [], []⟩
  dsimp only [ProbOracleComp.simulateState] at hsim
  simp only [sivCPAToIV, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]
  rw [hsim, OracleCodec.interpret_adapt]

private theorem isOraclePPTOn_sivCPAToPRFHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      (encProd (encSIVReply encT encC') (encMRAECPAState encN encD encM))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToPRFHandler enc valid validNonce p.1 b p.2.1 p.2.2) := by
  refine (isOraclePPTOn_condQuery pcOut
    (computableInPolyTime_mraeCPAAdmissible (input := encK₂) (encM := encM)
      (encD := encD) (encN := encN) hValid hValidNonce)
    (prep := fun p => ⟨p.2.1.nonce, p.2.1.ad, if b then p.2.1.pair.msg₁ else p.2.1.pair.msg₀⟩)
    (by realize_ppt)
    (post := fun p t => (some (t, enc p.1 t (if b then p.2.1.pair.msg₁ else p.2.1.pair.msg₀)),
      mraeCPAStateStep p.2.1 p.2.2))
    (by realize_ppt [mraeCPAStateStep])
    (fallback := fun p => (none, ⟨false, p.2.2.seenLeft, p.2.2.seenRight⟩))
    (by realize_ppt)).of_eq ?_
  rintro ⟨k₂, q, st⟩
  simp only [sivCPAToPRFHandler, MessagePair.select, Bool.cond_eq_ite]

/-- **Fixed-parameter strict oracle-PPT certificate for `sivCPAToPRF`**: given polynomial-time
encryption, key sampling, validity checks, and syntactic word codecs for the MRAE-CPA (`pcIn`) and
PRF (`pcOut`) oracles, translating `sivCPAToPRF` to word queries preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : PolyCodec (MRAEQuery M D N) (Option (T × C'))
      (encMRAEQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (hSampleK₂ : IsPPTOn encUnit encK₂ fun _ => sampleK₂)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToPRF enc sampleK₂ valid validNonce b (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivCPAToPRFHandler pcOut enc valid validNonce b
    hEnc hValid hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  let growth (_ : K₂) (w : List Bool) : ℕ := 32 * (cq * (w.length + 1) ^ dq) + 32
  have hRun := hA.run_polyCodec_open_of_bounded_growth (input := encK₂) pcIn (.const ())
    (typed := fun k₂ q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivCPAToPRFHandler enc valid validNonce k₂ b q st))
    hTyped (⟨true, [], []⟩ : MRAECPAState N D M) (fun _ _ => True) (fun _ => trivial)
    (growth := growth)
    (by
      dsimp only [growth]
      growth_poly)
    fun k₂ q st _ res hres => by
      refine ⟨trivial, ?_⟩
      dsimp only [sivCPAToPRFHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord, OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨_, _, hres⟩ := hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hstep := mraeCPAStateStep_len_le (encM := encM) (encD := encD) (encN := encN) q st
        have hQ := hqLen q
        dsimp only [growth]
        omega
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encMRAECPAState_apply, growth]
  have hCont := hRun.map (f := fun r => r.2.ok && r.1) (by realize_ppt)
  refine ((hSampleK₂.isOraclePPTOn (Operation := Unit)).bind hCont).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [sivCPAToPRF, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
    Function.comp_def]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun k₂ => ?_)
  have hsim := ProbOracleComp.simulate_simulateState
    (pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply)
    (sivCPAToPRFHandler enc valid validNonce k₂ b) (pcIn.codec.adapt AWord) ⟨true, [], []⟩
  dsimp only [ProbOracleComp.simulateState] at hsim
  rw [hsim, OracleCodec.interpret_adapt]

private theorem isOraclePPTOn_sivIntCtxtToPRFHandler
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (NonceCipher.encEncQuery encM encD encN)
        (encList (NonceCipher.encForgery (encProd encT encC') encD encN))))
      (encProd (encSIVReply encT encC')
        (encList (NonceCipher.encForgery (encProd encT encC') encD encN)))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivIntCtxtToPRFHandler enc validMsg validNonce p.1 p.2.1 p.2.2) :=
  isOraclePPTOn_condQuery pcOut (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private def sivIntCtxtFinishWord
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (dec : K₂ → T → C' → M) (validNonce : N → Bool)
    (k₂ : K₂) (r : NonceCipher.Forgery (T × C') D N × List (NonceCipher.Forgery (T × C') D N)) :
    FunctionOracleComp Unit Bool :=
  if validNonce r.1.nonce && decide (r.1 ∉ r.2) then
    (fun tCheck => decide (tCheck = r.1.ct.1)) <$>
      pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
        ⟨r.1.nonce, r.1.ad, dec k₂ r.1.ct.1 r.1.ct.2⟩
  else
    pure false

private theorem isOraclePPTOn_sivIntCtxtFinish
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (dec : K₂ → T → C' → M) (validNonce : N → Bool)
    (hDec : ComputableInPolyTime (fun p : K₂ × T × C' => dec p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encC') encM)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (NonceCipher.encForgery (encProd encT encC') encD encN)
        (encList (NonceCipher.encForgery (encProd encT encC') encD encN))))
      encBool (fun p => sivIntCtxtFinishWord pcOut dec validNonce p.1 p.2) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  exact IsOraclePPTOn.cond (by realize_ppt)
    ((hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)) (by realize_ppt)

private theorem sivIntCtxtRecord_len_le
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    {enc : K₂ → T → M → C'} {ce de ct dt B KBound : ℕ}
    (heLen : ∀ p : K₂ × T × M,
      (encC' (enc p.1 p.2.1 p.2.2)).length ≤
        ce * ((encSIVKeyArg encK₂ encT encM p).length + 1) ^ de)
    {k₂ : K₂} (hk : (encK₂ k₂).length ≤ KBound)
    {q : NonceCipher.EncQuery M D N} (hQ : (NonceCipher.encEncQuery encM encD encN q).length ≤ B)
    {t : T} (ht : (encT t).length ≤
      ct * ((encSIVInput encN encD encM ⟨q.nonce, q.ad, q.msg⟩).length + 1) ^ dt) :
    (NonceCipher.encForgery (encProd encT encC') encD encN
      ⟨(t, enc k₂ t q.msg), q.ad, q.nonce⟩).length ≤
      4 * B + 4 * (ct * (5 * B + 8) ^ dt) +
        2 * (ce * (2 * KBound + 2 * (ct * (5 * B + 8) ^ dt) + B + 4) ^ de) + 12 := by
  have hM : (encM q.msg).length ≤ B := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
  have hD : (encD q.ad).length ≤ B := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
  have hN : (encN q.nonce).length ≤ B := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
  have htB : (encT t).length ≤ ct * (5 * B + 8) ^ dt :=
    ht.trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by enc_len [encSIVInput_apply]) dt))
  have hcB : (encC' (enc k₂ t q.msg)).length ≤
      ce * (2 * KBound + 2 * (ct * (5 * B + 8) ^ dt) + B + 4) ^ de := by
    refine (heLen (k₂, t, q.msg)).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
    enc_len
  enc_len [NonceCipher.encForgery_apply]

/-- **Fixed-parameter strict oracle-PPT certificate for `sivIntCtxtToPRF`**: given polynomial-time
encryption, decryption, key sampling, validity checks, and syntactic word codecs for the MRAE
INT-CTXT (`pcIn`) and PRF (`pcOut`) oracles, translating `sivIntCtxtToPRF` to word queries
preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D N) (Option (T × C'))
      (NonceCipher.encEncQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : PolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (hSampleK₂ : IsPPTOn encUnit encK₂ fun _ => sampleK₂)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hDec : ComputableInPolyTime (fun p : K₂ × T × C' => dec p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encC') encM)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit (NonceCipher.Forgery (T × C') D N)}
    (hA : IsOraclePPTOn encUnit (NonceCipher.encForgery (encProd encT encC') encD encN)
      fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivIntCtxtToPRFHandler pcOut enc validMsg validNonce
    hEnc hValidMsg hValidNonce
  have hFin := isOraclePPTOn_sivIntCtxtFinish pcOut dec validNonce hDec hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := pcIn.exists_query_enc_length_le
  obtain ⟨ct, dt, htLen⟩ := pcOut.exists_decodeReply_enc_length_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let qB (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let growth (k₂ : K₂) (w : List Bool) : ℕ :=
    2 * (4 * qB w + 4 * (ct * (5 * qB w + 8) ^ dt) +
      2 * (ce * (2 * (encK₂ k₂).length + 2 * (ct * (5 * qB w + 8) ^ dt) + qB w + 4) ^ de) + 12) + 2
  have hRun := hA.run_polyCodec_open_of_bounded_growth (input := encK₂) pcIn (.const ())
    (typed := fun k₂ q log => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivIntCtxtToPRFHandler enc validMsg validNonce k₂ q log))
    hTyped ([] : List (NonceCipher.Forgery (T × C') D N)) (fun _ _ => True) (fun _ => trivial)
    (growth := growth)
    (by
      dsimp only [growth, qB]
      growth_poly)
    fun k₂ q log _ res hres => by
      refine ⟨trivial, ?_⟩
      dsimp only [sivIntCtxtToPRFHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord] at hres
        supp_cases hres with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
        have hrec := sivIntCtxtRecord_len_le heLen (KBound := (encK₂ k₂).length) le_rfl (hqLen q)
          (htLen ⟨q.nonce, q.ad, q.msg⟩ w)
        enc_len [growth, qB]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact Nat.le_add_right _ _
  have hCont := hRun.bind_with (second := sivIntCtxtFinishWord pcOut dec validNonce) hFin
  refine ((hSampleK₂.isOraclePPTOn (Operation := Unit)).bind hCont).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [sivIntCtxtToPRF, sivIntCtxtFinishWord, OracleCodec.toWord,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
  refine congrArg (Bind.bind _) (funext fun k₂ => ?_)
  have hsim := ProbOracleComp.simulate_simulateState
    (pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply)
    (sivIntCtxtToPRFHandler enc validMsg validNonce k₂) (pcIn.codec.adapt AWord) []
  dsimp only [ProbOracleComp.simulateState] at hsim
  rw [hsim, OracleCodec.interpret_adapt]
  refine congrArg (Bind.bind _) (funext fun ⟨f, log⟩ => ?_)
  split_ifs
  · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]
  · rfl

end ReductionCertificates

end ReductionEncodings

end Cslib.Crypto.Protocols.AEAD.SIV
