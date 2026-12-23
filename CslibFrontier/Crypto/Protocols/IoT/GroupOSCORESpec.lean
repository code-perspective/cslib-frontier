/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.IoT.CBOR
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.FinEnum

/-!
# RFC 10021 Group OSCORE Specification, Nonce Construction, and EDHOC Exporter Bridge

This module formalizes the canonical byte-level and typed RFC 8613 / RFC 10021 Group OSCORE
multi-sender AEAD construction:

1. **Part A — Canonical byte-level HKDF key derivation and AEAD nonce construction (`@[expose]`):**
   * `oscoreInfo`: exact 5-element deterministic CBOR array
     `[id : bstr, id_context : bstr / null, alg_aead : uint, type : tstr, L : uint]`
     (RFC 8613 §3.2.1 and RFC 10021 §2.3, locators not verified), matching RFC 8613 Appendix C.1
     test vectors bit-for-bit in the Lean kernel (`decide +kernel`), with proved injectivity across
     all five fields (`oscoreInfo_injective`).
   * `groupOSCOREDeriveCommonIV`, `groupOSCOREDeriveSenderKey`, `groupOSCOREDeriveSenderIV`, and
     `groupOSCOREDerivePairwiseKey`: HKDF-SHA-256 derivation of `Common IV`, per-sender Group Mode
     `Sender Key` / `Sender IV` bound to `Gid`, and static-static DH Pairwise Mode keys with
     distinct HKDF `type` label (`"Pairwise Key"` vs `"Key"` / `"IV"`).
   * `groupOSCORENonceRaw` and `groupOSCORENonce`: exact RFC 8613 §5.2 / RFC 10021 AEAD nonce
     `Common IV ⊕ (S ∥ 0-pad ∥ Sender ID ∥ pad₅(Partial IV))`, proving exact length
     (`length_groupOSCORENonce`) and strict injectivity over all valid `(Sender ID, Partial IV)`
     pairs (`groupOSCORENonce_injective`).
   * `edhocByteScheduleToGroupOSCORE`: direct RFC 9528 Appendix A.1 bridge exporting OSCORE Master
     Secret and Master Salt from `EDHOCByteSchedule` into Group OSCORE `Common IV` and `Sender Key`.
2. **Part B — Typed multi-sender Group Mode vs Pairwise Mode construction (`GroupOSCOREScheme`):**
   * Distinct **Group Mode** (`groupProtect` / `groupDecrypt`: per-sender AEAD +
     countersignature via `Cslib.Crypto.Signature.Scheme`) and **Pairwise Mode**
     (`pairwiseEncrypt` / `pairwiseDecrypt`: static-static Diffie–Hellman pairwise key + AEAD),
     with exact honest correctness theorems `groupOSCORE_groupMode_correct` and
     `groupOSCORE_pairwiseMode_correct`.

3. **Part C: Part A to Part B Bridge (`groupOSCOREByteScheme`):**
   * Instantiates `GroupOSCOREScheme` directly from any `EDHOCHashKDF` suite (such as
     `edhocSuiteSHA256`) over fixed-length byte strings (`FixedBytes`), proving nonce injectivity
     (`groupOSCOREByteScheme_mkNonce_injective`) directly from `groupOSCORENonce_injective` and
     HKDF `Common IV` vs `Sender Key` info separation (`groupOSCORE_keyOrIVInfo_injective`) from
     `oscoreKeyTypeKey_ne_iv` and `oscoreInfo_injective`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.oscoreInfo`, `Cslib.Crypto.Protocols.IoT.oscoreInfoBytes`,
  `Cslib.Crypto.Protocols.IoT.groupOSCOREDeriveCommonIV`,
  `Cslib.Crypto.Protocols.IoT.groupOSCOREDeriveSenderKey`,
  `Cslib.Crypto.Protocols.IoT.groupOSCOREDeriveSenderIV`,
  `Cslib.Crypto.Protocols.IoT.groupOSCOREDerivePairwiseKey`: RFC 8613 / RFC 10021 HKDF derivation.
* `Cslib.Crypto.Protocols.IoT.groupOSCORENonceRaw`, `Cslib.Crypto.Protocols.IoT.groupOSCORENonce`:
  exact RFC 8613 §5.2 / RFC 10021 AEAD nonce construction.
* `Cslib.Crypto.Protocols.IoT.edhocByteScheduleToGroupOSCORE`: byte-level EDHOC -> Group OSCORE
  context bridge.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREGroupPacket`: typed Group Mode and Pairwise Mode scheme
  with partial nonce derivation `mkNonce : N → SID → ℕ → Option N`.
* `Cslib.Crypto.Protocols.IoT.groupOSCOREByteScheme`: Part A -> `GroupOSCOREScheme` constructor
  over `FixedBytes` backed by `EDHOCHashKDF`.

## Main results

* `Cslib.Crypto.Protocols.IoT.oscoreInfo_injective`,
  `Cslib.Crypto.Protocols.IoT.groupOSCORE_keyOrIVInfo_injective`: exact domain-separation
  injectivity of the 5-element OSCORE/Group OSCORE HKDF `info` CBOR array and separation between
  `Common IV` and per-sender `Sender Key` info strings.
* `Cslib.Crypto.Protocols.IoT.length_groupOSCORENonce`,
  `Cslib.Crypto.Protocols.IoT.groupOSCORENonce_injective`: length preservation and strict
  collision-freeness of `groupOSCORENonce` across all valid `(Sender ID, Partial IV)` pairs.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_groupMode_correct`,
  `Cslib.Crypto.Protocols.IoT.GroupOSCOREScheme.groupOSCORE_pairwiseMode_correct`: exact honest
  decryption and authentication correctness for Group Mode and Pairwise Mode.
* `Cslib.Crypto.Protocols.IoT.groupOSCOREByteScheme_mkNonce_injective`: nonce injectivity of the
  bridged Part A scheme derived from `groupOSCORENonce_injective`.

## References

* M. Tiloca, G. Selander, F. Palombini, J. Preuß Mattsson, and R. Höglund, *Group Object Security
  for Constrained RESTful Environments (Group OSCORE)*, IETF RFC 10021 (locator not verified).
* G. Selander, J. Mattsson, F. Palombini, and L. Seitz, *Object Security for Constrained RESTful
  Environments (OSCORE)*, IETF RFC 8613, July 2019, Sections 3.2, 5.2, and Appendix C
  (locator not verified).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869].
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Probability

/-! ## Part A: Byte-Level RFC 8613 / RFC 10021 HKDF and Nonce Construction -/

@[expose] section ByteLevel

/-- OSCORE / Group OSCORE HKDF `type` text octets for Group Mode Sender Keys (`"Key"`). -/
def oscoreKeyTypeKey : List Byte := asciiBytes "Key"

/-- OSCORE / Group OSCORE HKDF `type` text octets for Common/Sender IVs (`"IV"`). -/
def oscoreKeyTypeIV : List Byte := asciiBytes "IV"

/-- Group OSCORE HKDF `type` text octets separating Pairwise Mode keys (`"Pairwise Key"`). -/
def oscoreKeyTypePairwise : List Byte := asciiBytes "Pairwise Key"

/-- `"Key"` and `"IV"` HKDF info types are distinct. -/
theorem oscoreKeyTypeKey_ne_iv : oscoreKeyTypeKey ≠ oscoreKeyTypeIV := by decide

/-- `"Key"` and `"Pairwise Key"` HKDF info types are distinct. -/
theorem oscoreKeyTypeKey_ne_pairwise : oscoreKeyTypeKey ≠ oscoreKeyTypePairwise := by decide

/-- `"IV"` and `"Pairwise Key"` HKDF info types are distinct. -/
theorem oscoreKeyTypeIV_ne_pairwise : oscoreKeyTypeIV ≠ oscoreKeyTypePairwise := by decide

/-- Exact RFC 8613 §3.2.1 / RFC 10021 §2.3 (locators not verified) 5-element CBOR array
`info = [id : bstr, id_context : bstr / null, alg_aead : uint, type : tstr, L : uint]`. -/
def oscoreInfo (id : List Byte) (gid : Option (List Byte)) (algAead : ℕ)
    (keyType : List Byte) (len : ℕ) : Option (List Byte) := do
  let fId ← cborBstr id
  let fGid ← cborOptBstr gid
  let fAlg ← cborUInt algAead
  let fTy ← cborTstrBytes keyType
  let fLen ← cborUInt len
  cborArray [fId, fGid, fAlg, fTy, fLen]

/-- Total byte wrapper for `oscoreInfo`, returning `[]` only if an argument exceeds `256 ^ 4`. -/
def oscoreInfoBytes (id : List Byte) (gid : Option (List Byte)) (algAead : ℕ)
    (keyType : List Byte) (len : ℕ) : List Byte :=
  (oscoreInfo id gid algAead keyType len).getD []

/-- Exact domain-separation injectivity of `oscoreInfo`: equal serialized CBOR `info` arrays
recover identical `(id, gid, algAead, keyType, len)` tuples. -/
theorem oscoreInfo_injective
    {id₁ id₂ kt₁ kt₂ out : List Byte} {gid₁ gid₂ : Option (List Byte)} {a₁ a₂ l₁ l₂ : ℕ}
    (h₁ : oscoreInfo id₁ gid₁ a₁ kt₁ l₁ = some out)
    (h₂ : oscoreInfo id₂ gid₂ a₂ kt₂ l₂ = some out) :
    id₁ = id₂ ∧ gid₁ = gid₂ ∧ a₁ = a₂ ∧ kt₁ = kt₂ ∧ l₁ = l₂ := by
  unfold oscoreInfo at h₁ h₂
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, cborArray, Option.map_eq_some_iff]
    at h₁ h₂
  obtain ⟨bId₁, hbId₁, bGid₁, hbGid₁, bA₁, hbA₁, bKt₁, hbKt₁, bL₁, hbL₁, hd₁, hhd₁, rfl⟩ := h₁
  obtain ⟨bId₂, hbId₂, bGid₂, hbGid₂, bA₂, hbA₂, bKt₂, hbKt₂, bL₂, hbL₂, hd₂, hhd₂, heq⟩ := h₂
  have hhd : hd₁ = hd₂ := by
    have hlen : [bId₁, bGid₁, bA₁, bKt₁, bL₁].length = [bId₂, bGid₂, bA₂, bKt₂, bL₂].length := rfl
    rw [hlen] at hhd₁
    exact Option.some.inj (hhd₁.symm.trans hhd₂)
  subst hhd
  have hflat : bId₁ ++ (bGid₁ ++ (bA₁ ++ (bKt₁ ++ bL₁))) =
      bId₂ ++ (bGid₂ ++ (bA₂ ++ (bKt₂ ++ bL₂))) := by
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using
      List.append_cancel_left heq.symm
  obtain ⟨rfl, hrest1⟩ := cborBstr_append_inj hbId₁ hbId₂ hflat
  obtain ⟨rfl, hrest2⟩ := cborOptBstr_append_inj hbGid₁ hbGid₂ hrest1
  obtain ⟨rfl, hrest3⟩ := cborUInt_append_inj hbA₁ hbA₂ hrest2
  obtain ⟨rfl, hrest4⟩ := cborTstrBytes_append_inj hbKt₁ hbKt₂ hrest3
  have hrest4' : bL₁ ++ [] = bL₂ ++ [] := by simpa only [List.append_nil] using hrest4
  obtain ⟨rfl, _⟩ := cborUInt_append_inj hbL₁ hbL₂ hrest4'
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Domain-separation injectivity between Group OSCORE `Common IV` HKDF info (`none`, `id = []`,
`type = "IV"`) and per-sender `Sender Key` HKDF info (`some sid`, `id = sid`, `type = "Key"`),
combining `oscoreKeyTypeKey_ne_iv` and `oscoreInfo_injective`. -/
theorem groupOSCORE_keyOrIVInfo_injective
    {gid : Option (List Byte)} {algAead keyLen ivLen : ℕ}
    {q₁ q₂ : Option (List Byte)} {out : List Byte}
    (h₁ : (match q₁ with
      | none => oscoreInfo [] gid algAead oscoreKeyTypeIV ivLen
      | some sid => oscoreInfo sid gid algAead oscoreKeyTypeKey keyLen) = some out)
    (h₂ : (match q₂ with
      | none => oscoreInfo [] gid algAead oscoreKeyTypeIV ivLen
      | some sid => oscoreInfo sid gid algAead oscoreKeyTypeKey keyLen) = some out) :
    q₁ = q₂ := by
  cases q₁ with
  | none =>
    cases q₂ with
    | none => rfl
    | some sid₂ => exact absurd (oscoreInfo_injective h₂ h₁).2.2.2.1 oscoreKeyTypeKey_ne_iv
  | some sid₁ =>
    cases q₂ with
    | none => exact absurd (oscoreInfo_injective h₁ h₂).2.2.2.1 oscoreKeyTypeKey_ne_iv
    | some sid₂ => exact congrArg some (oscoreInfo_injective h₁ h₂).1

/-- Derive the RFC 8613 / RFC 10021 Group OSCORE `Common IV` via `suite` HKDF (`id = []`,
`type = "IV"`), returning `none` when `ivLen > suite.maxExpandLen`. -/
def groupOSCOREDeriveCommonIV (suite : EDHOCHashKDF) (masterSecret masterSalt : List Byte)
    (gid : Option (List Byte)) (algAead : ℕ := 10) (ivLen : ℕ := 13) : Option (List Byte) :=
  suite.expand (suite.extract masterSalt masterSecret)
    (oscoreInfoBytes [] gid algAead oscoreKeyTypeIV ivLen) ivLen

/-- Derive a per-sender Group Mode `Sender Key` via `suite` HKDF bound to `(senderID, gid)`
(`type = "Key"`), returning `none` when `keyLen > suite.maxExpandLen`. -/
def groupOSCOREDeriveSenderKey (suite : EDHOCHashKDF) (masterSecret masterSalt senderID : List Byte)
    (gid : Option (List Byte)) (algAead : ℕ := 10) (keyLen : ℕ := 16) : Option (List Byte) :=
  suite.expand (suite.extract masterSalt masterSecret)
    (oscoreInfoBytes senderID gid algAead oscoreKeyTypeKey keyLen) keyLen

/-- Derive a per-sender `Sender IV` via `suite` HKDF bound to `(senderID, gid)` (`type = "IV"`),
returning `none` when `ivLen > suite.maxExpandLen`. -/
def groupOSCOREDeriveSenderIV (suite : EDHOCHashKDF) (masterSecret masterSalt senderID : List Byte)
    (gid : Option (List Byte)) (algAead : ℕ := 10) (ivLen : ℕ := 13) : Option (List Byte) :=
  suite.expand (suite.extract masterSalt masterSecret)
    (oscoreInfoBytes senderID gid algAead oscoreKeyTypeIV ivLen) ivLen

/-- Derive a Pairwise Mode key via `suite` HKDF (returning `none` when
`keyLen > suite.maxExpandLen`), using `senderKey` as salt, abstract prefix-free
CBOR-framed `(senderCred, recipCred, sharedSecret)` as IKM, and distinct `type = "Pairwise Key"`
in the HKDF `info` array (note: RFC 10021 builds a distinct `info` CBOR array rather than
concatenating credentials into IKM; locator not verified). -/
def groupOSCOREDerivePairwiseKey (suite : EDHOCHashKDF)
    (senderKey senderCred recipCred sharedSecret senderID : List Byte)
    (gid : Option (List Byte)) (algAead : ℕ := 10) (keyLen : ℕ := 16) : Option (List Byte) :=
  let ikm := cborBstrBytes senderCred ++ cborBstrBytes recipCred ++ cborBstrBytes sharedSecret
  suite.expand (suite.extract senderKey ikm)
    (oscoreInfoBytes senderID gid algAead oscoreKeyTypePairwise keyLen) keyLen

/-- `groupOSCOREDeriveCommonIV` returns `some` of length `ivLen` when `ivLen ≤ suite.maxExpandLen`,
and `none` otherwise. -/
@[simp, scoped grind =] theorem length_groupOSCOREDeriveCommonIV (suite : EDHOCHashKDF)
    (masterSecret masterSalt : List Byte) (gid : Option (List Byte)) (algAead ivLen : ℕ) :
    (groupOSCOREDeriveCommonIV suite masterSecret masterSalt gid algAead ivLen).map List.length =
      if ivLen ≤ suite.maxExpandLen then some ivLen else none :=
  suite.expand_length _ _ _

/-- `groupOSCOREDeriveSenderKey` returns `some` of length `keyLen` when
`keyLen ≤ suite.maxExpandLen`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_groupOSCOREDeriveSenderKey (suite : EDHOCHashKDF)
    (masterSecret masterSalt senderID : List Byte) (gid : Option (List Byte))
    (algAead keyLen : ℕ) :
    (groupOSCOREDeriveSenderKey suite masterSecret masterSalt senderID gid algAead keyLen).map
        List.length =
      if keyLen ≤ suite.maxExpandLen then some keyLen else none :=
  suite.expand_length _ _ _

/-- `groupOSCOREDeriveSenderIV` returns `some` of length `ivLen` when `ivLen ≤ suite.maxExpandLen`,
and `none` otherwise. -/
@[simp, scoped grind =] theorem length_groupOSCOREDeriveSenderIV (suite : EDHOCHashKDF)
    (masterSecret masterSalt senderID : List Byte) (gid : Option (List Byte))
    (algAead ivLen : ℕ) :
    (groupOSCOREDeriveSenderIV suite masterSecret masterSalt senderID gid algAead ivLen).map
        List.length =
      if ivLen ≤ suite.maxExpandLen then some ivLen else none :=
  suite.expand_length _ _ _

/-- `groupOSCOREDerivePairwiseKey` returns `some` of length `keyLen` when
`keyLen ≤ suite.maxExpandLen`, and `none` otherwise. -/
@[simp, scoped grind =] theorem length_groupOSCOREDerivePairwiseKey (suite : EDHOCHashKDF)
    (senderKey senderCred recipCred sharedSecret senderID : List Byte)
    (gid : Option (List Byte)) (algAead keyLen : ℕ) :
    (groupOSCOREDerivePairwiseKey suite senderKey senderCred recipCred sharedSecret senderID gid
        algAead keyLen).map List.length =
      if keyLen ≤ suite.maxExpandLen then some keyLen else none :=
  suite.expand_length _ _ _

/-- Unmasked RFC 8613 §5.2 / RFC 10021 nonce body:
`S (1 byte = |senderID|) ∥ 0-pad(nonceLen - 6 - |senderID|) ∥ senderID ∥ I2OSP(piv, 5)`.
Returns `none` if `nonceLen < 7`, `|senderID| > nonceLen - 6`, `|senderID| ≥ 256`, or
`piv ≥ 256 ^ 5`. -/
def groupOSCORENonceRaw (nonceLen : ℕ) (senderID : List Byte) (piv : ℕ) : Option (List Byte) :=
  if h : 7 ≤ nonceLen ∧ senderID.length ≤ nonceLen - 6 ∧ senderID.length < 256 then
    (i2osp 5 piv).map fun pivBytes =>
      let sByte : Byte := ⟨senderID.length, h.2.2⟩
      let pad := List.replicate (nonceLen - 6 - senderID.length) (0 : Byte)
      sByte :: (pad ++ senderID ++ pivBytes)
  else
    none

/-- Exact RFC 8613 §5.2 / RFC 10021 AEAD nonce:
`Common IV ⊕ (S ∥ 0-pad ∥ Sender ID ∥ pad₅(Partial IV))`. -/
def groupOSCORENonce (commonIV senderID : List Byte) (piv : ℕ) : Option (List Byte) :=
  (groupOSCORENonceRaw commonIV.length senderID piv).map (xorBytes commonIV)

/-- Every successful `groupOSCORENonceRaw` output has exact length `nonceLen`. -/
theorem length_groupOSCORENonceRaw {nonceLen piv : ℕ} {senderID raw : List Byte}
    (h : groupOSCORENonceRaw nonceLen senderID piv = some raw) :
    raw.length = nonceLen := by
  unfold groupOSCORENonceRaw at h
  split_ifs at h with hcond
  obtain ⟨pivBytes, hpiv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hpl : pivBytes.length = 5 := i2osp_length hpiv
  simp only [List.length_cons, List.length_append, List.length_replicate, hpl]
  omega

/-- Every successful `groupOSCORENonce` output has exact length `commonIV.length`. -/
theorem length_groupOSCORENonce {commonIV senderID nonce : List Byte} {piv : ℕ}
    (h : groupOSCORENonce commonIV senderID piv = some nonce) :
    nonce.length = commonIV.length := by
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [xorBytes_length, length_groupOSCORENonceRaw hraw, Nat.min_self]

/-- Strict injectivity of `groupOSCORENonceRaw` on `(senderID, piv)`: the leading length byte
`S = |senderID|` distinguishes variable-length zero-prefixed sender IDs (such as `[]` vs `[0x00]`),
and `I2OSP(piv, 5)` fixes the trailing 5-byte Partial IV. -/
theorem groupOSCORENonceRaw_injective {nonceLen piv₁ piv₂ : ℕ} {sid₁ sid₂ raw : List Byte}
    (h₁ : groupOSCORENonceRaw nonceLen sid₁ piv₁ = some raw)
    (h₂ : groupOSCORENonceRaw nonceLen sid₂ piv₂ = some raw) :
    sid₁ = sid₂ ∧ piv₁ = piv₂ := by
  unfold groupOSCORENonceRaw at h₁ h₂
  split_ifs at h₁ with hc₁
  split_ifs at h₂ with hc₂
  obtain ⟨p₁, hp₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨p₂, hp₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  simp only [List.cons.injEq] at heq
  have hlen : sid₁.length = sid₂.length := (congrArg Fin.val heq.1).symm
  have htail : List.replicate (nonceLen - 6 - sid₁.length) (0 : Byte) ++ (sid₁ ++ p₁) =
      List.replicate (nonceLen - 6 - sid₁.length) (0 : Byte) ++ (sid₂ ++ p₂) := by
    simpa only [hlen, List.append_assoc] using heq.2.symm
  have hsp : sid₁ ++ p₁ = sid₂ ++ p₂ := List.append_cancel_left htail
  obtain ⟨hsid, hp⟩ := List.append_inj hsp hlen
  subst hp
  exact ⟨hsid, i2osp_injective hp₁ hp₂⟩

/-- **Strict collision-freeness of RFC 8613 / RFC 10021 `groupOSCORENonce`:** for any fixed
`commonIV`, equal AEAD nonces force identical `(Sender ID, Partial IV)` pairs. -/
theorem groupOSCORENonce_injective {commonIV sid₁ sid₂ nonce : List Byte} {piv₁ piv₂ : ℕ}
    (h₁ : groupOSCORENonce commonIV sid₁ piv₁ = some nonce)
    (h₂ : groupOSCORENonce commonIV sid₂ piv₂ = some nonce) :
    sid₁ = sid₂ ∧ piv₁ = piv₂ := by
  obtain ⟨raw₁, hraw₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨raw₂, hraw₂, heq⟩ := Option.map_eq_some_iff.mp h₂
  have hlen₁ : raw₁.length ≤ commonIV.length := (length_groupOSCORENonceRaw hraw₁).le
  have hlen₂ : raw₂.length ≤ commonIV.length := (length_groupOSCORENonceRaw hraw₂).le
  have hrawEq : raw₁ = raw₂ := by
    have hxor := congrArg (xorBytes commonIV) heq
    rw [xorBytes_cancel_left hlen₁, xorBytes_cancel_left hlen₂] at hxor
    exact hxor.symm
  subst hrawEq
  exact groupOSCORENonceRaw_injective hraw₁ hraw₂

/-- Byte-level Group OSCORE context exported from an EDHOC session schedule. -/
structure EDHOCGroupOSCOREContext where
  /-- Group identifier `Gid`. -/
  gid : List Byte
  /-- Group OSCORE `Common IV`. -/
  commonIV : List Byte
  /-- Per-sender Group Mode `Sender Key`. -/
  senderKey : List Byte
  deriving DecidableEq, Repr

/-- Export an EDHOC byte schedule (`EDHOC_Exporter` Master Secret and Master Salt) directly into
a Group OSCORE `Common IV` and per-sender `Sender Key`, returning `none` if `ivLen` or `keyLen`
exceeds `suite.maxExpandLen`. -/
def edhocByteScheduleToGroupOSCORE (suite : EDHOCHashKDF) (sc : EDHOCByteSchedule)
    (gid senderID : List Byte) (algAead : ℕ := 10) (keyLen : ℕ := 16) (ivLen : ℕ := 13) :
    Option EDHOCGroupOSCOREContext := do
  let commonIV ←
    groupOSCOREDeriveCommonIV suite sc.oscoreMasterSecret sc.oscoreMasterSalt (some gid) algAead
      ivLen
  let senderKey ←
    groupOSCOREDeriveSenderKey suite sc.oscoreMasterSecret sc.oscoreMasterSalt senderID (some gid)
      algAead keyLen
  pure { gid, commonIV, senderKey }

end ByteLevel

/-! ## Part B: Typed Group Mode and Pairwise Mode Construction -/

section TypedGroupOSCORE

/-- Group Mode protected packet carrying AEAD ciphertext and sender countersignature. -/
structure GroupOSCOREGroupPacket (CT Sig : Type) where
  /-- AEAD ciphertext encrypted under the sender's Group Mode `Sender Key`. -/
  ciphertext : CT
  /-- Sender countersignature authenticating `(ciphertext, externalAAD, nonce)`. -/
  counterSig : Sig
  deriving DecidableEq

/-- Canonical typed RFC 10021 Group OSCORE scheme over an additive `ZMod q`-module `G`,
deterministic nonce-based AEAD `NonceCipher`, and sender countersignature `Signature.Scheme`. -/
structure GroupOSCOREScheme
    (G : Type) (q : ℕ) (MK K M D CT N SID GID Cred PK SK Sig : Type) where
  /-- Group generator `g` for static-static Diffie–Hellman in Pairwise Mode. -/
  g : G
  /-- Underlying nonce-based AEAD cipher (`Cslib.Crypto.NonceCipher`). -/
  aead : NonceCipher K M D CT N
  /-- Countersignature scheme for Group Mode source authentication. -/
  counterSig : Signature.Scheme PK SK (CT × D × N) Sig
  /-- Derive `Common IV` from `(masterKey, gid)`. -/
  deriveCommonIV : MK → GID → N
  /-- Derive Group Mode `Sender Key` from `(masterKey, gid, senderID)`. -/
  deriveSenderKey : MK → GID → SID → K
  /-- Derive Pairwise Mode key from `(senderKey, senderCred, recipCred, dhShared, gid, sid)`. -/
  derivePairwiseKey : K → Cred → Cred → G → GID → SID → K
  /-- Construct AEAD nonce from `(commonIV, senderID, partialIV)`, returning `none` when outside
  the valid nonce domain (such as `piv ≥ 256 ^ 5` or oversized `senderID`). -/
  mkNonce : N → SID → ℕ → Option N

namespace GroupOSCOREScheme

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ}
  (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)

/-- Group Mode probabilistic protection: derive `nonce` via `S.mkNonce`, encrypt under
`Sender Key`, and countersign `(ct, ad, nonce)` under `skS`; returns `none` if `mkNonce` fails. -/
@[expose] def groupProtect (mk : MK) (gid : GID) (sid : SID) (skS : SK) (piv : ℕ)
    (msg : M) (ad : D) : ProbComp (Option (GroupOSCOREGroupPacket CT Sig)) := do
  match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
  | none => return none
  | some nonce =>
    let key := S.deriveSenderKey mk gid sid
    let ct := S.aead.encrypt key msg ad nonce
    let sig ← S.counterSig.sign skS (ct, ad, nonce)
    return some ⟨ct, sig⟩

/-- Group Mode verification and decryption: derive `nonce` via `S.mkNonce`, verify sender
countersignature `pkS` first, then AEAD-decrypt under the sender's Group Mode `Sender Key`. -/
@[expose] def groupDecrypt (mk : MK) (gid : GID) (sid : SID) (pkS : PK) (piv : ℕ)
    (ad : D) (pkt : GroupOSCOREGroupPacket CT Sig) : Option M :=
  match S.mkNonce (S.deriveCommonIV mk gid) sid piv with
  | none => none
  | some nonce =>
    let key := S.deriveSenderKey mk gid sid
    if S.counterSig.verify pkS (pkt.ciphertext, ad, nonce) pkt.counterSig then
      S.aead.decrypt key pkt.ciphertext ad nonce
    else
      none

/-- Pairwise Mode encryption from sender `sid` (`skS`, `credS`) to recipient (`pkR`, `credR`):
derives the pairwise key via static-static DH `skS • pkR`, derives `nonce` via `S.mkNonce`, and
encrypts with `S.aead` (returning `none` when `mkNonce` fails). -/
@[expose] def pairwiseEncrypt [AddCommGroup G] [Module (ZMod q) G]
    (mk : MK) (gid : GID) (sid : SID)
    (credS credR : Cred) (skS : ZMod q) (pkR : G) (piv : ℕ) (msg : M) (ad : D) : Option CT :=
  (S.mkNonce (S.deriveCommonIV mk gid) sid piv).map fun nonce =>
    let baseKey := S.deriveSenderKey mk gid sid
    let pwKey := S.derivePairwiseKey baseKey credS credR (skS • pkR) gid sid
    S.aead.encrypt pwKey msg ad nonce

/-- Pairwise Mode decryption by recipient (`skR`, `credR`) of a message from sender `sid`
(`pkS`, `credS`): derives the same pairwise key via static-static DH `skR • pkS` and `nonce` via
`S.mkNonce`. -/
@[expose] def pairwiseDecrypt [AddCommGroup G] [Module (ZMod q) G]
    (mk : MK) (gid : GID) (sid : SID)
    (credS credR : Cred) (pkS : G) (skR : ZMod q) (piv : ℕ) (ct : CT) (ad : D) : Option M :=
  (S.mkNonce (S.deriveCommonIV mk gid) sid piv).bind fun nonce =>
    let baseKey := S.deriveSenderKey mk gid sid
    let pwKey := S.derivePairwiseKey baseKey credS credR (skR • pkS) gid sid
    S.aead.decrypt pwKey ct ad nonce

/-- **Honest correctness of Group Mode:** any packet `some pkt` produced by `groupProtect` under a
supported signing keypair decrypts to the exact plaintext under `NonceCipher.Correct` and
`Signature.Scheme.Correct`. -/
theorem groupOSCORE_groupMode_correct
    (haead : S.aead.Correct) (hsig : S.counterSig.Correct)
    (mk : MK) (gid : GID) (sid : SID) (piv : ℕ) (msg : M) (ad : D)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.counterSig.keyGen).support)
    {pkt : GroupOSCOREGroupPacket CT Sig}
    (hpkt : some pkt ∈ (ProbComp.eval (S.groupProtect mk gid sid keys.2 piv msg ad)).support) :
    S.groupDecrypt mk gid sid keys.1 piv ad pkt = some msg := by
  simp only [groupProtect] at hpkt
  cases hN : S.mkNonce (S.deriveCommonIV mk gid) sid piv with
  | none =>
    simp only [hN, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      reduceCtorEq] at hpkt
  | some nonce =>
    simp only [hN, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hpkt
    obtain ⟨sig, hsigMem, rfl⟩ := hpkt
    have hver := hsig keys hkeys _ sig hsigMem
    simp only [groupDecrypt, hN, hver, ↓reduceIte]
    exact haead _ _ _ _

/-- **Honest correctness of Pairwise Mode:** because static-static Diffie-Hellman is symmetric
(`skS • (skR • g) = skR • (skS • g)`), recipient decryption recovers every honestly encrypted
Pairwise Mode plaintext under `NonceCipher.Correct`. -/
theorem groupOSCORE_pairwiseMode_correct [AddCommGroup G] [Module (ZMod q) G]
    (haead : S.aead.Correct)
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (skS skR : ZMod q) (piv : ℕ) (msg : M) (ad : D) {ct : CT}
    (hct : S.pairwiseEncrypt mk gid sid credS credR skS (skR • S.g) piv msg ad = some ct) :
    S.pairwiseDecrypt mk gid sid credS credR (skS • S.g) skR piv ct ad = some msg := by
  simp only [pairwiseEncrypt, Option.map_eq_some_iff] at hct
  obtain ⟨nonce, hN, rfl⟩ := hct
  have hdh : skR • (skS • S.g) = skS • (skR • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  simp only [pairwiseDecrypt, hN, Option.bind_some, hdh]
  exact haead _ _ _ _

end GroupOSCOREScheme

/-! ## Part C: Bridge from Part A Byte-Level HKDF and Nonce Construction to `GroupOSCOREScheme` -/

section ByteSchemeBridge

/-- Extract a `FixedBytes len` from a `suite.expand` call whose output length `len` is within
`suite.maxExpandLen`. -/
@[expose] def expandFixedBytes (suite : EDHOCHashKDF) (prk info : List Byte)
    (len : ℕ) (hlen : len ≤ suite.maxExpandLen) : FixedBytes len :=
  let hSome : (suite.expand prk info len).isSome = true :=
    (suite.toByteKDF.expand_isSome_iff prk info len).mpr hlen
  let out := (suite.expand prk info len).get hSome
  FixedBytes.ofListExact out
    (KDF.ByteKDF.length_of_expand_eq_some (Option.some_get hSome).symm)

/-- `expandFixedBytes`'s list view agrees with `suite.expand prk info len`. -/
theorem toList_expandFixedBytes (suite : EDHOCHashKDF) (prk info : List Byte)
    (len : ℕ) (hlen : len ≤ suite.maxExpandLen) :
    some (expandFixedBytes suite prk info len hlen).toList = suite.expand prk info len := by
  simp only [expandFixedBytes, FixedBytes.toList_ofListExact, Option.some_get]

/-- Canonical Part A -> `GroupOSCOREScheme` bridge over fixed-length byte strings (`FixedBytes`)
backed by an arbitrary `EDHOCHashKDF` suite (such as `edhocSuiteSHA256`), using exact
`groupOSCOREDeriveCommonIV`, `groupOSCOREDeriveSenderKey`, `groupOSCOREDerivePairwiseKey`, and
`groupOSCORENonce`. -/
@[expose] def groupOSCOREByteScheme
    {G M D CT SID GID Cred PK SK Sig : Type} {q msLen keyLen ivLen : ℕ}
    (suite : EDHOCHashKDF) (masterSalt : List Byte) (algAead : ℕ)
    (hKey : keyLen ≤ suite.maxExpandLen) (hIv : ivLen ≤ suite.maxExpandLen)
    (g : G) (encodeDH : G → List Byte) (sidBytes : SID → List Byte)
    (gidBytes : GID → Option (List Byte)) (credBytes : Cred → List Byte)
    (aead : NonceCipher (FixedBytes keyLen) M D CT (FixedBytes ivLen))
    (counterSig : Signature.Scheme PK SK (CT × D × FixedBytes ivLen) Sig) :
    GroupOSCOREScheme G q (FixedBytes msLen) (FixedBytes keyLen) M D CT (FixedBytes ivLen)
      SID GID Cred PK SK Sig where
  g := g
  aead := aead
  counterSig := counterSig
  deriveCommonIV mk gid :=
    expandFixedBytes suite (suite.extract masterSalt mk.toList)
      (oscoreInfoBytes [] (gidBytes gid) algAead oscoreKeyTypeIV ivLen) ivLen hIv
  deriveSenderKey mk gid sid :=
    expandFixedBytes suite (suite.extract masterSalt mk.toList)
      (oscoreInfoBytes (sidBytes sid) (gidBytes gid) algAead oscoreKeyTypeKey keyLen) keyLen hKey
  derivePairwiseKey senderKey credS credR dhShared gid sid :=
    let ikm := cborBstrBytes (credBytes credS) ++ cborBstrBytes (credBytes credR) ++
      cborBstrBytes (encodeDH dhShared)
    expandFixedBytes suite (suite.extract senderKey.toList ikm)
      (oscoreInfoBytes (sidBytes sid) (gidBytes gid) algAead oscoreKeyTypePairwise keyLen)
      keyLen hKey
  mkNonce commonIV sid piv :=
    match h : groupOSCORENonce commonIV.toList (sidBytes sid) piv with
    | none => none
    | some n =>
      some (FixedBytes.ofListExact n
        (by rw [length_groupOSCORENonce h, FixedBytes.length_toList]))

/-- `groupOSCOREByteScheme.deriveCommonIV` agrees bit-for-bit with Part A's
`groupOSCOREDeriveCommonIV`. -/
theorem groupOSCOREByteScheme_deriveCommonIV_toList
    {G M D CT SID GID Cred PK SK Sig : Type} {q msLen keyLen ivLen : ℕ}
    (suite : EDHOCHashKDF) (masterSalt : List Byte) (algAead : ℕ)
    (hKey : keyLen ≤ suite.maxExpandLen) (hIv : ivLen ≤ suite.maxExpandLen)
    (g : G) (encodeDH : G → List Byte) (sidBytes : SID → List Byte)
    (gidBytes : GID → Option (List Byte)) (credBytes : Cred → List Byte)
    (aead : NonceCipher (FixedBytes keyLen) M D CT (FixedBytes ivLen))
    (counterSig : Signature.Scheme PK SK (CT × D × FixedBytes ivLen) Sig)
    (mk : FixedBytes msLen) (gid : GID) :
    some ((groupOSCOREByteScheme (q := q) suite masterSalt algAead hKey hIv g encodeDH sidBytes
        gidBytes credBytes aead counterSig).deriveCommonIV mk gid).toList =
      groupOSCOREDeriveCommonIV suite mk.toList masterSalt (gidBytes gid) algAead ivLen :=
  toList_expandFixedBytes _ _ _ _ hIv

/-- `groupOSCOREByteScheme.deriveSenderKey` agrees bit-for-bit with Part A's
`groupOSCOREDeriveSenderKey`. -/
theorem groupOSCOREByteScheme_deriveSenderKey_toList
    {G M D CT SID GID Cred PK SK Sig : Type} {q msLen keyLen ivLen : ℕ}
    (suite : EDHOCHashKDF) (masterSalt : List Byte) (algAead : ℕ)
    (hKey : keyLen ≤ suite.maxExpandLen) (hIv : ivLen ≤ suite.maxExpandLen)
    (g : G) (encodeDH : G → List Byte) (sidBytes : SID → List Byte)
    (gidBytes : GID → Option (List Byte)) (credBytes : Cred → List Byte)
    (aead : NonceCipher (FixedBytes keyLen) M D CT (FixedBytes ivLen))
    (counterSig : Signature.Scheme PK SK (CT × D × FixedBytes ivLen) Sig)
    (mk : FixedBytes msLen) (gid : GID) (sid : SID) :
    some ((groupOSCOREByteScheme (q := q) suite masterSalt algAead hKey hIv g encodeDH sidBytes
        gidBytes credBytes aead counterSig).deriveSenderKey mk gid sid).toList =
      groupOSCOREDeriveSenderKey suite mk.toList masterSalt (sidBytes sid) (gidBytes gid)
        algAead keyLen :=
  toList_expandFixedBytes _ _ _ _ hKey

/-- `groupOSCOREByteScheme.derivePairwiseKey` agrees bit-for-bit with Part A's
`groupOSCOREDerivePairwiseKey`. -/
theorem groupOSCOREByteScheme_derivePairwiseKey_toList
    {G M D CT SID GID Cred PK SK Sig : Type} {q msLen keyLen ivLen : ℕ}
    (suite : EDHOCHashKDF) (masterSalt : List Byte) (algAead : ℕ)
    (hKey : keyLen ≤ suite.maxExpandLen) (hIv : ivLen ≤ suite.maxExpandLen)
    (g : G) (encodeDH : G → List Byte) (sidBytes : SID → List Byte)
    (gidBytes : GID → Option (List Byte)) (credBytes : Cred → List Byte)
    (aead : NonceCipher (FixedBytes keyLen) M D CT (FixedBytes ivLen))
    (counterSig : Signature.Scheme PK SK (CT × D × FixedBytes ivLen) Sig)
    (sk : FixedBytes keyLen) (credS credR : Cred) (dh : G) (gid : GID) (sid : SID) :
    some ((groupOSCOREByteScheme (q := q) (msLen := msLen) suite masterSalt algAead hKey hIv g
        encodeDH sidBytes gidBytes credBytes aead counterSig).derivePairwiseKey sk credS credR dh
        gid sid).toList =
      groupOSCOREDerivePairwiseKey suite sk.toList (credBytes credS) (credBytes credR)
        (encodeDH dh) (sidBytes sid) (gidBytes gid) algAead keyLen :=
  toList_expandFixedBytes _ _ _ _ hKey

/-- **Nonce injectivity of `groupOSCOREByteScheme`:** whenever `sidBytes` is injective, equal
nonces returned by `(groupOSCOREByteScheme ...).mkNonce commonIV` force equal `(sid, piv)`,
inherited directly from Part A's `groupOSCORENonce_injective`. -/
theorem groupOSCOREByteScheme_mkNonce_injective
    {G M D CT SID GID Cred PK SK Sig : Type} {q msLen keyLen ivLen : ℕ}
    (suite : EDHOCHashKDF) (masterSalt : List Byte) (algAead : ℕ)
    (hKey : keyLen ≤ suite.maxExpandLen) (hIv : ivLen ≤ suite.maxExpandLen)
    (g : G) (encodeDH : G → List Byte) {sidBytes : SID → List Byte}
    (hSidInj : Function.Injective sidBytes)
    (gidBytes : GID → Option (List Byte)) (credBytes : Cred → List Byte)
    (aead : NonceCipher (FixedBytes keyLen) M D CT (FixedBytes ivLen))
    (counterSig : Signature.Scheme PK SK (CT × D × FixedBytes ivLen) Sig)
    (commonIV : FixedBytes ivLen) {sid₁ sid₂ : SID} {piv₁ piv₂ : ℕ} {n : FixedBytes ivLen}
    (h₁ : (groupOSCOREByteScheme (q := q) (msLen := msLen) suite masterSalt algAead hKey hIv g
      encodeDH sidBytes gidBytes credBytes aead counterSig).mkNonce commonIV sid₁ piv₁ = some n)
    (h₂ : (groupOSCOREByteScheme (q := q) (msLen := msLen) suite masterSalt algAead hKey hIv g
      encodeDH sidBytes gidBytes credBytes aead counterSig).mkNonce commonIV sid₂ piv₂ = some n) :
    sid₁ = sid₂ ∧ piv₁ = piv₂ := by
  simp only [groupOSCOREByteScheme] at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · rename_i n₁ hn₁ n₂ hn₂
      have hEq : n₁ = n₂ := by
        have h1' := Option.some.inj h₁
        have h2' := Option.some.inj h₂
        have htl := congrArg FixedBytes.toList (h1'.trans h2'.symm)
        simpa only [FixedBytes.toList_ofListExact] using htl
      subst hEq
      obtain ⟨hSid, hPiv⟩ := groupOSCORENonce_injective hn₁ hn₂
      exact ⟨hSidInj hSid, hPiv⟩

end ByteSchemeBridge

end TypedGroupOSCORE

end Cslib.Crypto.Protocols.IoT
