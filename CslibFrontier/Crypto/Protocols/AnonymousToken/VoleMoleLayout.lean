/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# Domain separation, Fiat–Shamir transcripts, `KP800` layouts, and VOLEitH wire layouts

This module formalizes the exact byte-level domain separation tags, Fiat–Shamir transcript
framings, `100`-byte (`800`-bit) `Keccak-p[800, 12]` (`KP800`) input encodings and output splits,
ideal-permutation commitment bounds, and FAEST v3 VOLEitH (`Em128f`/`Em128s`) wire layouts of
`vole-mole-rs` ([VoleMoleRs2026], commit `653e0e88`), covering `VOLE-ACT`, `VOLE-IHAT`, `PoMFRIT`
blind signatures ([PoMFRIT2026]), and `UOV` (`OV(256, 119, 45)`):

* **4-byte binary DST table and `dst::Hash` framing (`src/dst.rs`, `src/voleith/mod.rs`)**:
  Every tag is `scheme_le16 || version || purpose`. All 19 tags across `ihat` (`1`), `act` (`2`),
  `blind_sign` (`3`), and `uov` (`4`) are pairwise distinct (`allVoleMoleDsts_nodup`). Every
  scheme-level SHAKE128 query ends with `hashSuffix = 0x80` (`dstHashFrame`), whereas every
  VOLEitH Fiat–Shamir query ends with a tag `< 0x80` (`0, 1, 3, 4, 5, 8..17`), yielding global
  cross-layer separation (`dstHashFrame_ne_voleithQuery`). Length-prefixed variable fields
  (`encodeVarField`) parse unambiguously (`encodeVarField_append_inj`), and all VOLEitH
  `mu`/`chal1`/`chal2` transcript modes (direct vs. delayed instance binding, with or without
  challenge binders) are pairwise injective and mutually disjoint.
* **`KP800` state encodings (`src/circuit/keccak800.rs`, `src/act/mod.rs`, `src/ihat/mod.rs`)**:
  Variable fields are packed from byte `0`, zero-padded to byte `96`, and suffixed by the `4`-byte
  DST at bytes `96..100` (`kp800DstOff = 96`, `kp800MinReserved = 16`):
  - **ACT `Com(t:8, r:24)`** (`256` var / `544` fixed bits): squeezes `(c:32, nf:24)` with `44` B
    (`352` bits) of hidden capacity (`actComOutputEquiv`).
  - **ACT `Tag(c:32, x:8, salt:16, ctx_cred:32, is_init:1)`** (`705` var / `95` fixed bits total;
    `351` fixed bits with public `ctx_cred`, `is_init` at bit `704 = 8 * 88`).
  - **IHAT `Com(r:24)`** (`192` var / `608` fixed bits, `32`-byte commitment `c`).
  - **IHAT `Tag(c:32, salt:16, ctx_iss:32)`** (`640` var / `160` fixed bits total; `416` fixed
    bits with public `ctx_iss`, `45`-byte UOV target).
  - **IHAT `Derive(r:24, ctx_red:32, show_index:2)`** (`464` var / `336` fixed bits, `24`-byte
    nullifier).
  All five state families are injective, carry exact valid-set cardinalities, and are mutually
  pairwise disjoint at bytes `96..100`.
* **Ideal-permutation security bounds**: Reuses `Cslib.Crypto.Protocols.Commitment.IdealPerm` to
  prove bidirectional static hiding for `actComState` even when the full `56`-byte squeezed output
  `(c, nf)` is revealed (`2 * Q * (2^-192 + 2^-352)`) as well as for `32`-byte `c` alone
  (`2 * Q * (2^-192 + 2^-544)`), and fixed-target preimage bounds for `actComState` and
  `ihatComState`. (Static hiding and fixed-target preimage only; adaptive hiding and collision
  binding are outside this module.)
* **VOLEitH proof and signature wire layouts (`src/voleith/params.rs`)**: Exact `VoleithWireLayout`
  covering both `REUSE_CRT_WITNESS = true` (`ACT`/`IHAT`) and `REUSE_CRT_WITNESS = false`
  (`PoMFRIT`), one-hot Anchor selector sizing `oneHotSelectorBytes n = (n + 7) / 8`, and exact
  byte-count theorems matching `vole-mole-rs` (`13637`/`17472` B ACT spend, `12719`/`16554` B
  64-Anchor IHAT redeem, and `5611` B PoMFRIT blind signature).

## Main definitions

* `Dst`, `mkDst`, `hashSuffix`, `ihatDst*`, `actDst*`, `blindSignDst*`, `uovDstPreimage`,
  `allVoleMoleDsts`, `encodeVarField`, `dstHashFrame`, `VoleithTranscriptTag`,
  `muTranscript`, `chal1Transcript`, `voleGenDigestTranscript`, `chal2Transcript`
* `kp800DstOff`, `kp800MinReserved`, `kp800PrefixEquiv`, `actComOutputEquiv`,
  `uovTargetOutputEquiv`, `ihatDeriveOutputEquiv`, `stateBit`, `kp800StateWithDst`
* `ActComInput`, `actComState`, `actComValidSet`, `ActTagInput`, `actTagState`, `actTagValidSet`,
  `IhatComInput`, `ihatComState`, `ihatComValidSet`, `IhatTagInput`, `ihatTagState`,
  `ihatTagValidSet`, `IhatDeriveInput`, `ihatDeriveState`, `ihatDeriveValidSet`
* `actComPermSpec`, `actComSqueezedPermSpec`, `oneHotSelectorBytes`, `VoleithWireLayout`,
  `actSpendWitnessBytes`, `ihatRedeemWitnessBytes`, `pomfritWitnessBytes`, `pomfritSigBytes`

## Main results

* `allVoleMoleDsts_nodup`, `encodeVarField_append_inj`, `dstHashFrame_injective`,
  `dstHashFrame_ne_voleithQuery`, `muTranscript_inj`, `chal1Transcript_injective`,
  `chal2Transcript_injective`: complete domain separation and Fiat–Shamir transcript injectivity.
* `actComState_injective`, `actTagState_injective`, `ihatComState_injective`,
  `ihatTagState_injective`, `ihatDeriveState_injective`: injectivity of all five `KP800` layouts.
* `card_actComValidSet`, `card_actTagValidSet`, `card_ihatComValidSet`, `card_ihatTagValidSet`,
  `card_ihatDeriveValidSet`: exact valid-set cardinalities (`2^256`, `2^705`, `2^192`, `2^640`,
  `2^464`).
* `actTagState_initBit`, `kp800_validSets_pairwise_disjoint`: `is_init` bit placement and
  complete `5`-way mutual domain separation.
* `actCom_idealPerm_hiding_le`, `actComSqueezed_idealPerm_hiding_le`,
  `actCom_idealPerm_targetPreimage_le`, `ihatCom_idealPerm_targetPreimage_le`: ideal-permutation
  static hiding and fixed-target preimage bounds for `vole-mole-rs` `Com`.
* `VoleithWireLayout.proofBytes_separate_sub_reuse`, `VoleithWireLayout.proofBytes_degree_overhead`,
  `actSpendProofBytes_small`, `actSpendProofBytes_fast`, `ihatRedeemProofBytes_64_small`,
  `ihatRedeemProofBytes_64_fast`, `pomfritSigBytes_eq`: exact wire-size theorems.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [C. Baum et al., *PoMFRIT*][PoMFRIT2026], Algorithm 2 and Appendix D.3.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/dst.rs`, `src/circuit/keccak800.rs`, `src/voleith/mod.rs`, `src/voleith/params.rs`,
  `src/act/mod.rs`, `src/ihat/mod.rs`, `src/blind_sign/mod.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleMoleLayout

open Cslib.Crypto
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Probability OracleComp RandomPermutation
open scoped ENNReal NNReal

/-! ### 4-byte binary DST table and `dst::Hash` / VOLEitH Fiat–Shamir framing -/

/-- `4`-byte binary domain separation tag `scheme_le16 || version || purpose` (`src/dst.rs`). -/
abbrev Dst : Type := FixedBytes 4

/-- Construct a `4`-byte DST from `scheme` (`u16` little-endian), `version`, and `purpose`. -/
@[expose] def mkDst (scheme : ℕ) (version purpose : Byte) : Dst :=
  fun i => match i with
  | ⟨0, _⟩ => ⟨scheme % 256, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨(scheme / 256) % 256, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => version
  | ⟨3, _⟩ => purpose

/-- Final suffix byte `0x80` appended to every scheme-level `dst::Hash` SHAKE128 query. Every
VOLEitH Fiat–Shamir query ends with a tag strictly below `0x80`. -/
@[expose] def hashSuffix : Byte := 0x80

/-- IHAT `Com` DST (`scheme = 1, version = 0, purpose = 1`). -/
@[expose] def ihatDstCom : Dst := mkDst 1 0 1
/-- IHAT `Derive` DST (`scheme = 1, version = 0, purpose = 2`). -/
@[expose] def ihatDstDerive : Dst := mkDst 1 0 2
/-- IHAT `Tag` DST (`scheme = 1, version = 0, purpose = 3`). -/
@[expose] def ihatDstTag : Dst := mkDst 1 0 3
/-- IHAT `ISSUE_SEED` DST (`scheme = 1, version = 0, purpose = 4`). -/
@[expose] def ihatDstIssueSeed : Dst := mkDst 1 0 4
/-- IHAT `REDEEM_PROOF` DST (`scheme = 1, version = 0, purpose = 5`). -/
@[expose] def ihatDstRedeemProof : Dst := mkDst 1 0 5
/-- IHAT `REDEEM_SEED` DST (`scheme = 1, version = 0, purpose = 6`). -/
@[expose] def ihatDstRedeemSeed : Dst := mkDst 1 0 6
/-- IHAT `REDEEM_COMBINE` DST (`scheme = 1, version = 0, purpose = 7`). -/
@[expose] def ihatDstRedeemCombine : Dst := mkDst 1 0 7

/-- ACT `Com` DST (`scheme = 2, version = 0, purpose = 1`). -/
@[expose] def actDstCom : Dst := mkDst 2 0 1
/-- ACT `Tag` DST (`scheme = 2, version = 0, purpose = 2`). -/
@[expose] def actDstTag : Dst := mkDst 2 0 2
/-- ACT `ISSUE_SEED` DST (`scheme = 2, version = 0, purpose = 4`). -/
@[expose] def actDstIssueSeed : Dst := mkDst 2 0 4
/-- ACT `SPEND_PROOF` DST (`scheme = 2, version = 0, purpose = 5`). -/
@[expose] def actDstSpendProof : Dst := mkDst 2 0 5
/-- ACT `SPEND_SEED` DST (`scheme = 2, version = 0, purpose = 6`). -/
@[expose] def actDstSpendSeed : Dst := mkDst 2 0 6
/-- ACT `SPEND_COMBINE` DST (`scheme = 2, version = 0, purpose = 7`). -/
@[expose] def actDstSpendCombine : Dst := mkDst 2 0 7

/-- PoMFRIT `blind_sign` `PROOF` DST (`scheme = 3, version = 0, purpose = 1`). -/
@[expose] def blindSignDstProof : Dst := mkDst 3 0 1
/-- PoMFRIT `blind_sign` `SEED` DST (`scheme = 3, version = 0, purpose = 2`). -/
@[expose] def blindSignDstSeed : Dst := mkDst 3 0 2
/-- PoMFRIT `blind_sign` `COMBINE` DST (`scheme = 3, version = 0, purpose = 3`). -/
@[expose] def blindSignDstCombine : Dst := mkDst 3 0 3
/-- PoMFRIT `blind_sign` `REFRESHER` DST (`scheme = 3, version = 0, purpose = 4`). -/
@[expose] def blindSignDstRefresher : Dst := mkDst 3 0 4
/-- PoMFRIT `blind_sign` `TARGET` DST (`scheme = 3, version = 0, purpose = 5`). -/
@[expose] def blindSignDstTarget : Dst := mkDst 3 0 5

/-- UOV `PREIMAGE` DST (`scheme = 4, version = 0, purpose = 1`). -/
@[expose] def uovDstPreimage : Dst := mkDst 4 0 1

/-- Complete list of all 19 `vole-mole-rs` domain separation tags (`src/dst.rs::ALL`). -/
@[expose] def allVoleMoleDsts : List Dst :=
  [ihatDstCom, ihatDstDerive, ihatDstTag, ihatDstIssueSeed, ihatDstRedeemProof, ihatDstRedeemSeed,
   ihatDstRedeemCombine, actDstCom, actDstTag, actDstIssueSeed, actDstSpendProof, actDstSpendSeed,
   actDstSpendCombine, blindSignDstProof, blindSignDstSeed, blindSignDstCombine,
   blindSignDstRefresher, blindSignDstTarget, uovDstPreimage]

/-- All 19 `vole-mole-rs` domain separation tags are pairwise distinct (certifying the
compile-time assertion in `src/dst.rs`). -/
theorem allVoleMoleDsts_nodup : allVoleMoleDsts.Nodup := by
  decide

/-- `u32`-little-endian length-prefixed encoding of a variable-length field
(`dst::Hash::update_var`). -/
@[expose] def encodeVarField (data : List Byte) : List Byte :=
  (natToFixedBytesLE 4 data.length).toList ++ data

/-- Length-prefixed variable fields parse unambiguously when prepended to arbitrary suffixes
provided both lengths fit in `u32` (`< 2^32`). -/
theorem encodeVarField_append_inj {a b r₁ r₂ : List Byte}
    (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32)
    (heq : encodeVarField a ++ r₁ = encodeVarField b ++ r₂) :
    a = b ∧ r₁ = r₂ := by
  simp only [encodeVarField, List.append_assoc] at heq
  obtain ⟨hlen, hrest⟩ := List.append_inj heq (by simp)
  have hlenEq : a.length = b.length :=
    natToFixedBytesLE_injOn 4 (by simpa only [Set.mem_Iio, Nat.reduceMul] using ha)
      (by simpa only [Set.mem_Iio, Nat.reduceMul] using hb) (List.ofFn_injective hlen)
  exact List.append_inj hrest hlenEq

/-- Complete byte stream absorbed into SHAKE128 by `dst::Hash`: `dst || body || [0x80]`. -/
@[expose] def dstHashFrame (d : Dst) (body : List Byte) : List Byte :=
  d.toList ++ body ++ [hashSuffix]

/-- `dstHashFrame` is jointly injective in `(d, body)`. -/
theorem dstHashFrame_injective : Function.Injective (Function.uncurry dstHashFrame) := by
  rintro ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ h
  simp only [Function.uncurry, dstHashFrame] at h
  have hpref : d₁.toList ++ b₁ = d₂.toList ++ b₂ := (List.append_inj_left' h rfl)
  obtain ⟨hd, hb⟩ := List.append_inj hpref (by simp only [FixedBytes.length_toList])
  exact Prod.ext (List.ofFn_injective hd) hb

/-- Explicit trailing tags used by FAEST v3 and the `vole-mole-rs` VOLEitH extensions
(`src/voleith/{mod,bavc}.rs`). Note that `vole-mole-rs` hashes BAVC leaves via AES (`keygen_ctr`)
rather than SHAKE128 tag `0`, and uses tag `1` in `bavc.rs`; all FAEST v3 tags remain `< 0x80`. -/
inductive VoleithTranscriptTag where
  /-- Reserved FAEST v3 BAVC leaf tag (`H_0 = 0`; `vole-mole-rs` uses AES `keygen_ctr`). -/
  | bavcLeaf
  /-- BAVC commitment digest (`H_1 = 1`). -/
  | bavcCommit
  /-- Prover seed and `iv_pre` derivation (`H_3 = 3`). -/
  | seedIvPre
  /-- IV derivation `hash_iv` (`H_4 = 4`). -/
  | hashIv
  /-- CRT gate hash (`H_5 = 5`). -/
  | crtGate
  /-- Direct instance-binding `mu` (`MU_TAG = 8`). -/
  | mu
  /-- Standard `chal1` without binder (`CHAL1_TAG = 9`). -/
  | chal1
  /-- Standard `chal2` without binder (`CHAL2_TAG = 10`). -/
  | chal2
  /-- Grinding challenge `delta` (`11`). -/
  | grinding
  /-- Delayed instance-binding `mu` (`MU_DELAYED_TAG = 12`). -/
  | muDelayed
  /-- Partial-witness VOLE generation digest (`VOLE_GEN_DIGEST_TAG = 13`). -/
  | voleGenDigest
  /-- Delayed instance-binding `chal2` without binder (`CHAL2_DELAYED_TAG = 14`). -/
  | chal2Delayed
  /-- `chal1` with a `32`-byte binder (`CHAL1_BINDER_TAG = 15`). -/
  | chal1Binder
  /-- Direct `chal2` with a `32`-byte binder (`CHAL2_BINDER_TAG = 16`). -/
  | chal2Binder
  /-- Delayed `chal2` with a `32`-byte binder (`CHAL2_DELAYED_BINDER_TAG = 17`). -/
  | chal2DelayedBinder
  deriving DecidableEq, Repr

/-- Numeric byte encoding of each `VoleithTranscriptTag`. -/
@[expose] def VoleithTranscriptTag.toByte : VoleithTranscriptTag → Byte
  | .bavcLeaf => 0
  | .bavcCommit => 1
  | .seedIvPre => 3
  | .hashIv => 4
  | .crtGate => 5
  | .mu => 8
  | .chal1 => 9
  | .chal2 => 10
  | .grinding => 11
  | .muDelayed => 12
  | .voleGenDigest => 13
  | .chal2Delayed => 14
  | .chal1Binder => 15
  | .chal2Binder => 16
  | .chal2DelayedBinder => 17

/-- `VoleithTranscriptTag.toByte` is injective across all 15 VOLEitH transcript tags. -/
theorem VoleithTranscriptTag.toByte_injective :
    Function.Injective VoleithTranscriptTag.toByte := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Every VOLEitH Fiat–Shamir tag byte is strictly less than `hashSuffix = 0x80`. -/
theorem VoleithTranscriptTag.toByte_lt_hashSuffix (t : VoleithTranscriptTag) :
    t.toByte.val < hashSuffix.val := by
  cases t <;> decide

/-- Framed VOLEitH SHAKE128 query `payload ++ [tag.toByte]`. -/
@[expose] def voleithQueryFrame (payload : List Byte) (tag : VoleithTranscriptTag) : List Byte :=
  payload ++ [tag.toByte]

/-- Every `dst::Hash` query (`... || 0x80`) is strictly distinct from every VOLEitH Fiat–Shamir
query (`... || tag` with `tag < 0x80`), regardless of payload contents or lengths. -/
theorem dstHashFrame_ne_voleithQuery (d : Dst) (body payload : List Byte)
    (tag : VoleithTranscriptTag) :
    dstHashFrame d body ≠ voleithQueryFrame payload tag := by
  intro h
  have hlast : hashSuffix = tag.toByte := by
    have := List.append_inj_right' h rfl
    exact (List.cons.inj this).1
  have hlt := tag.toByte_lt_hashSuffix
  rw [← hlast] at hlt
  exact Nat.lt_irrefl _ hlt

/-- `voleithQueryFrame` is jointly injective in `(payload, tag)`. -/
theorem voleithQueryFrame_injective :
    Function.Injective (Function.uncurry voleithQueryFrame) := by
  rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ h
  simp only [Function.uncurry, voleithQueryFrame] at h
  have htag := VoleithTranscriptTag.toByte_injective
    (List.cons.inj (List.append_inj_right' h rfl)).1
  exact Prod.ext (List.append_inj_left' h rfl) htag

/-- VOLEitH `mu` transcript: `Instance` absorbs `instBytes || dst || [8]`, while `Delayed`
absorbs `witnessBytes_le4 || witnessPrefixBytes_le4 || dst || [12]` (`src/voleith/mod.rs`). -/
@[expose] def muTranscript (dst : Dst) : (List Byte ⊕ (ℕ × ℕ)) → List Byte
  | .inl instBytes => voleithQueryFrame (instBytes ++ dst.toList) .mu
  | .inr (w, wp) =>
      voleithQueryFrame
        ((natToFixedBytesLE 4 w).toList ++ (natToFixedBytesLE 4 wp).toList ++ dst.toList)
        .muDelayed

/-- Direct and delayed `mu` transcripts never collide, and each mode is injective (on `u32`
lengths in `Delayed` mode). -/
theorem muTranscript_inj {dst₁ dst₂ : Dst} {x₁ x₂ : List Byte ⊕ (ℕ × ℕ)}
    (hx₁ : ∀ w wp, x₁ = .inr (w, wp) → w < 2 ^ 32 ∧ wp < 2 ^ 32)
    (hx₂ : ∀ w wp, x₂ = .inr (w, wp) → w < 2 ^ 32 ∧ wp < 2 ^ 32)
    (h : muTranscript dst₁ x₁ = muTranscript dst₂ x₂) :
    dst₁ = dst₂ ∧ x₁ = x₂ := by
  rcases x₁ with i₁ | ⟨w₁, wp₁⟩ <;> rcases x₂ with i₂ | ⟨w₂, wp₂⟩
  · have ⟨hp, _⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    have hd := List.ofFn_injective (List.append_inj_right' hp (by simp))
    have hi := List.append_inj_left' hp (by simp)
    exact ⟨hd, congrArg Sum.inl hi⟩
  · have ⟨_, ht⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    exact nomatch ht
  · have ⟨_, ht⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    exact nomatch ht
  · have ⟨hp, _⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    have hd := List.ofFn_injective (List.append_inj_right' hp (by simp))
    have hlens := List.append_inj_left' hp (by simp)
    obtain ⟨hw, hwp⟩ := List.append_inj hlens (by simp)
    obtain ⟨hw₁, hwp₁⟩ := hx₁ w₁ wp₁ rfl
    obtain ⟨hw₂, hwp₂⟩ := hx₂ w₂ wp₂ rfl
    have hwEq := natToFixedBytesLE_injOn 4 (by simpa only [Set.mem_Iio, Nat.reduceMul] using hw₁)
      (by simpa only [Set.mem_Iio, Nat.reduceMul] using hw₂) (List.ofFn_injective hw)
    have hwpEq := natToFixedBytesLE_injOn 4 (by simpa only [Set.mem_Iio, Nat.reduceMul] using hwp₁)
      (by simpa only [Set.mem_Iio, Nat.reduceMul] using hwp₂) (List.ofFn_injective hwp)
    exact ⟨hd, by rw [hwEq, hwpEq]⟩

/-- VOLEitH `chal1` transcript (`src/voleith/mod.rs::hash_chal1`): absorbs `mu`, `check`,
`proof[off_corrections..off_vole_check]` (`corrections || cmult`), `iv_pre`, optional `32`-byte
binder, and encodes binder presence in the trailing tag (`CHAL1_TAG = 9` vs.
`CHAL1_BINDER_TAG = 15`) so a binder cannot be confused with a longer `corrections || cmult` slice.
-/
@[expose] def chal1Transcript (mu : FixedBytes 32) (check : FixedBytes 32)
    (correctionsAndCmult : List Byte) (ivPre : FixedBytes 16) (binder? : Option (FixedBytes 32)) :
    List Byte :=
  let core := mu.toList ++ check.toList ++ correctionsAndCmult ++ ivPre.toList
  match binder? with
  | none => voleithQueryFrame core .chal1
  | some b => voleithQueryFrame (core ++ b.toList) .chal1Binder

/-- `chal1Transcript` is jointly injective in `(mu, check, correctionsAndCmult, ivPre, binder?)`.
-/
theorem chal1Transcript_injective
    {mu₁ mu₂ check₁ check₂ : FixedBytes 32} {corr₁ corr₂ : List Byte}
    {iv₁ iv₂ : FixedBytes 16} {b₁ b₂ : Option (FixedBytes 32)}
    (h : chal1Transcript mu₁ check₁ corr₁ iv₁ b₁ = chal1Transcript mu₂ check₂ corr₂ iv₂ b₂) :
    mu₁ = mu₂ ∧ check₁ = check₂ ∧ corr₁ = corr₂ ∧ iv₁ = iv₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · have ⟨hp, _⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    have hiv := List.ofFn_injective (List.append_inj_right' hp (by simp))
    have hrest := List.append_inj_left' hp (by simp)
    simp only [List.append_assoc] at hrest
    obtain ⟨hmu, hrest⟩ := List.append_inj hrest (by simp)
    obtain ⟨hchk, hcorr⟩ := List.append_inj hrest (by simp)
    exact ⟨List.ofFn_injective hmu, List.ofFn_injective hchk, hcorr, hiv, rfl⟩
  · exact nomatch (Prod.mk.inj (voleithQueryFrame_injective h)).2
  · exact nomatch (Prod.mk.inj (voleithQueryFrame_injective h)).2
  · rename_i x₁ x₂
    have ⟨hp, _⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
    have hx := List.ofFn_injective (List.append_inj_right' hp (by simp))
    have hcore := List.append_inj_left' hp (by simp)
    have hiv := List.ofFn_injective (List.append_inj_right' hcore (by simp))
    have hrest := List.append_inj_left' hcore (by simp)
    simp only [List.append_assoc] at hrest
    obtain ⟨hmu, hrest⟩ := List.append_inj hrest (by simp)
    obtain ⟨hchk, hcorr⟩ := List.append_inj hrest (by simp)
    exact ⟨List.ofFn_injective hmu, List.ofFn_injective hchk, hcorr, hiv, congrArg some hx⟩

/-- VOLEitH `vole_gen_digest` transcript (`src/voleith/mod.rs::hash_vole_gen`): absorbs `chal1`
(`136` B), `voleCheckProof` (`64` B), `prefixCorrection`, and trailing tag `13`. -/
@[expose] def voleGenDigestTranscript (chal1 : FixedBytes 136) (voleCheckProof : FixedBytes 64)
    (prefixCorrection : List Byte) : List Byte :=
  voleithQueryFrame (chal1.toList ++ voleCheckProof.toList ++ prefixCorrection) .voleGenDigest

/-- `voleGenDigestTranscript` is jointly injective in `(chal1, voleCheckProof, prefixCorrection)`.
-/
theorem voleGenDigestTranscript_injective
    {c₁ c₂ : FixedBytes 136} {v₁ v₂ : FixedBytes 64} {p₁ p₂ : List Byte}
    (h : voleGenDigestTranscript c₁ v₁ p₁ = voleGenDigestTranscript c₂ v₂ p₂) :
    c₁ = c₂ ∧ v₁ = v₂ ∧ p₁ = p₂ := by
  have ⟨hp, _⟩ := Prod.mk.inj (voleithQueryFrame_injective h)
  simp only [List.append_assoc] at hp
  obtain ⟨hc, hp⟩ := List.append_inj hp (by simp)
  obtain ⟨hv, hpref⟩ := List.append_inj hp (by simp)
  exact ⟨List.ofFn_injective hc, List.ofFn_injective hv, hpref⟩

/-- VOLEitH `chal2` transcript (`src/voleith/mod.rs::{vole_gen,verify_commit,finish_chal2}` and
`src/voleith/kos.rs::absorb`): absorbs the fixed-length `264`-byte prefix
`chal1 (136 B) || hu (64 B) || hv (64 B)` (where `hu` is `VOLE_CHECK_PROOF_BYTES` and `hv`/`hq` is
`[Block; 4]`), optional delayed `muInst`, optional `32`-byte `chal2Binder`, and witness
`correction`, encoding both delayed-instance and binder presence in the trailing tag
(`10`, `14`, `16`, `17`). -/
@[expose] def chal2Transcript (chal1 : FixedBytes 136) (hu hv : FixedBytes 64)
    (delayedMu? : Option (FixedBytes 32)) (binder? : Option (FixedBytes 32))
    (correction : List Byte) : List Byte :=
  let prefix2 := chal1.toList ++ hu.toList ++ hv.toList
  match delayedMu?, binder? with
  | none, none => voleithQueryFrame (prefix2 ++ correction) .chal2
  | some mu, none => voleithQueryFrame (prefix2 ++ mu.toList ++ correction) .chal2Delayed
  | none, some b => voleithQueryFrame (prefix2 ++ b.toList ++ correction) .chal2Binder
  | some mu, some b =>
      voleithQueryFrame (prefix2 ++ mu.toList ++ b.toList ++ correction) .chal2DelayedBinder

/-- `chal2Transcript` is jointly injective in `(chal1, hu, hv, delayedMu?, binder?, correction)`,
proving that all four `(delayed, binder)` modes are mutually domain-separated and parse
unambiguously. -/
theorem chal2Transcript_injective
    {ch₁ ch₂ : FixedBytes 136} {hu₁ hu₂ hv₁ hv₂ : FixedBytes 64}
    {m₁ m₂ b₁ b₂ : Option (FixedBytes 32)} {c₁ c₂ : List Byte}
    (h : chal2Transcript ch₁ hu₁ hv₁ m₁ b₁ c₁ = chal2Transcript ch₂ hu₂ hv₂ m₂ b₂ c₂) :
    ch₁ = ch₂ ∧ hu₁ = hu₂ ∧ hv₁ = hv₂ ∧ m₁ = m₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  cases m₁ <;> cases b₁ <;> cases m₂ <;> cases b₂ <;>
    have ⟨hp, ht⟩ := Prod.mk.inj (voleithQueryFrame_injective h) <;>
    cases ht
  · simp only [List.append_assoc] at hp
    obtain ⟨hch, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhu, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhv, hc⟩ := List.append_inj hp (by simp)
    exact ⟨List.ofFn_injective hch, List.ofFn_injective hhu, List.ofFn_injective hhv, rfl, rfl, hc⟩
  · simp only [List.append_assoc] at hp
    obtain ⟨hch, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhu, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhv, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hb, hc⟩ := List.append_inj hp (by simp)
    exact ⟨List.ofFn_injective hch, List.ofFn_injective hhu, List.ofFn_injective hhv, rfl,
      congrArg some (List.ofFn_injective hb), hc⟩
  · simp only [List.append_assoc] at hp
    obtain ⟨hch, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhu, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhv, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hm, hc⟩ := List.append_inj hp (by simp)
    exact ⟨List.ofFn_injective hch, List.ofFn_injective hhu, List.ofFn_injective hhv,
      congrArg some (List.ofFn_injective hm), rfl, hc⟩
  · simp only [List.append_assoc] at hp
    obtain ⟨hch, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhu, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hhv, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hm, hp⟩ := List.append_inj hp (by simp)
    obtain ⟨hb, hc⟩ := List.append_inj hp (by simp)
    exact ⟨List.ofFn_injective hch, List.ofFn_injective hhu, List.ofFn_injective hhv,
      congrArg some (List.ofFn_injective hm), congrArg some (List.ofFn_injective hb), hc⟩

/-! ### `KP800` output splits and state builder (`DST_OFF = 96`, `MIN_RESERVED_BYTES = 16`) -/

/-- Byte offset of the `4`-byte trailing DST in every `100`-byte `KP800` initial state. -/
abbrev kp800DstOff : ℕ := 96

/-- Minimum number of constant/fixed bytes required in every `KP800` initial state
(`MIN_RESERVED_BYTES = 16`, i.e. `128` fixed bits). -/
abbrev kp800MinReserved : ℕ := 16

/-- Split a `100`-byte `KP800` output state at byte `k ≤ 100` into digest and tail. -/
@[expose] def kp800PrefixEquiv (k : ℕ) (hk : k ≤ 100) :
    FixedBytes 100 ≃ FixedBytes k × FixedBytes (100 - k) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hk).symm) (Equiv.refl Byte)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Byte)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (100 - k)) Byte))

/-- First projection of `kp800PrefixEquiv k hk` reads the leading `k` bytes. -/
@[simp, scoped grind =] theorem kp800PrefixEquiv_fst (k : ℕ) (hk : k ≤ 100) (s : FixedBytes 100)
    (i : Fin k) : (kp800PrefixEquiv k hk s).1 i = s ⟨i.val, by omega⟩ := rfl

/-- Second projection of `kp800PrefixEquiv k hk` reads the trailing `100 - k` bytes. -/
@[simp, scoped grind =] theorem kp800PrefixEquiv_snd (k : ℕ) (hk : k ≤ 100) (s : FixedBytes 100)
    (j : Fin (100 - k)) : (kp800PrefixEquiv k hk s).2 j = s ⟨k + j.val, by omega⟩ := rfl

/-- `32`-byte commitment output split (`FixedBytes 32 × FixedBytes 68`). -/
@[expose] def kp800Com32OutputEquiv : FixedBytes 100 ≃ FixedBytes 32 × FixedBytes 68 :=
  kp800PrefixEquiv 32 (by decide)

/-- Squeezed `56`-byte `VOLE-ACT` `Com(t, r) → (c, nf)` output split: `32`-byte commitment `c`,
`24`-byte nullifier `nf`, and `44`-byte (`352`-bit) hidden output capacity (`src/act/mod.rs`). -/
@[expose] def actComOutputEquiv :
    FixedBytes 100 ≃ (FixedBytes 32 × FixedBytes 24) × FixedBytes 44 :=
  (kp800PrefixEquiv 56 (by decide)).trans
    (Equiv.prodCongr
      ((Equiv.arrowCongr (finCongr (by decide : 32 + 24 = 56)).symm (Equiv.refl Byte)).trans
        ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Byte)).trans
          (Equiv.sumArrowEquivProdArrow (Fin 32) (Fin 24) Byte)))
      (Equiv.refl (FixedBytes 44)))

/-- Public `56`-byte `(commitment, nullifier)` slice extracted by `actComOutputEquiv`. -/
@[expose] def actComOutputPair (s : FixedBytes 100) : FixedBytes 32 × FixedBytes 24 :=
  (actComOutputEquiv s).1

/-- Commitment prefix (`bytes 0..32`) of `actComOutputPair`. -/
@[simp, scoped grind =] theorem actComOutputPair_com (s : FixedBytes 100) (i : Fin 32) :
    (actComOutputPair s).1 i = s ⟨i.val, by omega⟩ := rfl

/-- Nullifier slice (`bytes 32..56`) of `actComOutputPair`. -/
@[simp, scoped grind =] theorem actComOutputPair_nf (s : FixedBytes 100) (i : Fin 24) :
    (actComOutputPair s).2 i = s ⟨32 + i.val, by omega⟩ := rfl

/-- Hidden capacity tail (`bytes 56..100`) of `actComOutputEquiv`. -/
@[simp, scoped grind =] theorem actComOutputEquiv_tail (s : FixedBytes 100) (j : Fin 44) :
    (actComOutputEquiv s).2 j = s ⟨56 + j.val, by omega⟩ := rfl

/-- `KP800` output split for `45`-byte (`360`-bit) UOV targets (`ACT` `Tag` and `IHAT` `Tag`). -/
@[expose] def uovTargetOutputEquiv : FixedBytes 100 ≃ FixedBytes 45 × FixedBytes 55 :=
  kp800PrefixEquiv 45 (by decide)

/-- `KP800` output split for `VOLE-IHAT` `Derive` (`24`-byte nullifier, `76`-byte tail). -/
@[expose] def ihatDeriveOutputEquiv : FixedBytes 100 ≃ FixedBytes 24 × FixedBytes 76 :=
  kp800PrefixEquiv 24 (by decide)

/-- Read little-endian bit `i : Fin 800` (`byte = i / 8`, `bit = i % 8`) of a `100`-byte state. -/
@[expose] def stateBit (s : FixedBytes 100) (i : Fin 800) : Bool :=
  (s ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8)

/-- Build a `100`-byte `KP800` initial state placing `payload` at bytes `0..payload.length`,
zero padding through byte `96`, and `dst` at bytes `96..100` (`init_state_with_fixed`). -/
@[expose] def kp800StateWithDst (payload : List Byte) (hlen : payload.length ≤ kp800DstOff)
    (dst : Dst) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (payload ++ List.replicate (kp800DstOff - payload.length) 0 ++ dst.toList)
    (by
      simp only [List.length_append, List.length_replicate, FixedBytes.length_toList, kp800DstOff]
      dsimp only [kp800DstOff] at hlen
      omega)

/-- Bytes `96..100` of `kp800StateWithDst payload hlen dst` equal `dst`. -/
@[simp, scoped grind =] theorem kp800StateWithDst_dstByte (payload : List Byte)
    (hlen : payload.length ≤ kp800DstOff) (dst : Dst) (i : Fin 4) :
    kp800StateWithDst payload hlen dst ⟨96 + i.val, by omega⟩ = dst i := by
  have hlist : (kp800StateWithDst payload hlen dst).toList =
      (payload ++ List.replicate (kp800DstOff - payload.length) 0) ++ dst.toList := by
    rw [kp800StateWithDst, FixedBytes.toList_ofListExact]
  have hpreLen : (payload ++ List.replicate (kp800DstOff - payload.length) 0).length = 96 := by
    simp only [List.length_append, List.length_replicate, kp800DstOff]
    dsimp only [kp800DstOff] at hlen
    omega
  have hget : kp800StateWithDst payload hlen dst ⟨96 + i.val, by omega⟩ =
      ((payload ++ List.replicate (kp800DstOff - payload.length) 0) ++ dst.toList)[96 + i.val]'(by
        simp only [List.length_append, hpreLen, FixedBytes.length_toList]; omega) := by
    have := congrArg (fun l : List Byte => l[96 + i.val]?) hlist
    rw [FixedBytes.toList, List.getElem?_ofFn, dite_eq_left (by omega : 96 + i.val < 100),
      List.getElem?_eq_getElem (by
        simp only [List.length_append, hpreLen, FixedBytes.length_toList]; omega)] at this
    exact Option.some.inj this
  rw [hget, List.getElem_append_right (by omega)]
  simp only [hpreLen, Nat.add_sub_cancel_left, FixedBytes.toList, List.getElem_ofFn]

private lemma kp800StateWithDst_eq_iff {p₁ p₂ : List Byte}
    {h₁ : p₁.length ≤ kp800DstOff} {h₂ : p₂.length ≤ kp800DstOff} {d₁ d₂ : Dst}
    (hlen : p₁.length = p₂.length) :
    kp800StateWithDst p₁ h₁ d₁ = kp800StateWithDst p₂ h₂ d₂ ↔ p₁ = p₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    have hlist := congrArg FixedBytes.toList h
    simp only [kp800StateWithDst, FixedBytes.toList_ofListExact] at hlist
    have hd := List.ofFn_injective (List.append_inj_right' hlist (by simp))
    have hpre := List.append_inj_left' hlist (by simp)
    exact ⟨(List.append_inj hpre hlen).1, hd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma kp800StateWithDst_ne_of_dst_ne {p₁ p₂ : List Byte}
    {h₁ : p₁.length ≤ kp800DstOff} {h₂ : p₂.length ≤ kp800DstOff} {d₁ d₂ : Dst}
    (hne : d₁ ≠ d₂) :
    kp800StateWithDst p₁ h₁ d₁ ≠ kp800StateWithDst p₂ h₂ d₂ := by
  intro h
  apply hne
  funext i
  rw [← kp800StateWithDst_dstByte p₁ h₁ d₁ i, h, kp800StateWithDst_dstByte]

private lemma card_range_toFinset {α γ : Type*} [Fintype α] {f : α → γ}
    (hf : Function.Injective f) : (Set.finite_range f).toFinset.card = Fintype.card α := by
  have heq : (Set.finite_range f).toFinset = Finset.univ.map ⟨f, hf⟩ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
  rw [heq, Finset.card_map, Finset.card_univ]

private lemma fixedBytes_append_inj {n : ℕ} (X₁ X₂ : FixedBytes n) (A₁ A₂ : List Byte)
    (h : X₁.toList ++ A₁ = X₂.toList ++ A₂) : X₁ = X₂ ∧ A₁ = A₂ := by
  obtain ⟨hX, hA⟩ := List.append_inj h (by simp only [FixedBytes.length_toList])
  exact ⟨List.ofFn_injective hX, hA⟩

/-! ### Exact `VOLE-ACT` `KP800` state encodings (`src/act/mod.rs`) -/

/-- Semantic `256`-bit (`32`-byte) input to `VOLE-ACT` `Com(t, r)` (`src/act/mod.rs::com_state`). -/
structure ActComInput where
  /-- `8`-byte little-endian committed credit balance `t`. -/
  t : FixedBytes 8
  /-- `24`-byte (`192`-bit) secret commitment opening `r`. -/
  r : FixedBytes 24
  deriving DecidableEq, Inhabited

instance : Fintype ActComInput :=
  Fintype.ofEquiv (FixedBytes 8 × FixedBytes 24)
    ⟨fun ⟨t, r⟩ => ⟨t, r⟩, fun a => (a.t, a.r), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-ACT` `Com(t, r)` state: `t:8 || r:24 || 0^64 || actDstCom`
(`256` var / `544` fixed bits). -/
@[expose] def actComState (inp : ActComInput) : FixedBytes 100 :=
  kp800StateWithDst (inp.t.toList ++ inp.r.toList)
    (by simp only [List.length_append, FixedBytes.length_toList]; decide) actDstCom

/-- `actComState` is injective on `(t, r)`. -/
theorem actComState_injective : Function.Injective actComState := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h
  have ⟨hp, _⟩ := (kp800StateWithDst_eq_iff (by simp [FixedBytes.length_toList])).mp h
  obtain ⟨rfl, hr⟩ := fixedBytes_append_inj t₁ t₂ r₁.toList r₂.toList hp
  exact congrArg (ActComInput.mk t₁) (List.ofFn_injective hr)

/-- Valid `100`-byte `VOLE-ACT` `Com` input states (`|actComValidSet| = 2^256`). -/
noncomputable def actComValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range actComState).toFinset

/-- Membership characterization for `actComValidSet`. -/
@[simp, scoped grind =] theorem mem_actComValidSet {s : FixedBytes 100} :
    s ∈ actComValidSet ↔ ∃ inp, actComState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^256` (`256` variable / `544` fixed bits) of `actComValidSet`. -/
theorem card_actComValidSet : actComValidSet.card = 2 ^ 256 := by
  trans 2 ^ (8 * 8 + 8 * 24)
  · rw [actComValidSet, card_range_toFinset actComState_injective, Fintype.ofEquiv_card,
      Fintype.card_prod, FixedBytes.card, FixedBytes.card, ← pow_add]
  · exact congrArg (2 ^ ·) (by decide)

/-- Semantic `705`-bit input to salted five-argument `VOLE-ACT` `Tag(c, x, salt, ctx_cred, is_init)`
(`src/act/mod.rs::tag_state`). -/
structure ActTagInput where
  /-- `32`-byte commitment `c`. -/
  c : FixedBytes 32
  /-- `8`-byte little-endian credit delta (`initial_balance` at issuance, `refund` at spend). -/
  x : FixedBytes 8
  /-- `16`-byte issuer-sampled signing salt `salt`. -/
  salt : FixedBytes 16
  /-- `32`-byte credential context `ctx_cred`. -/
  ctxCred : FixedBytes 32
  /-- `1`-bit issuance flag (`true` for freshly issued credentials, `false` for change). -/
  isInit : Bool
  deriving DecidableEq, Inhabited

instance : Fintype ActTagInput :=
  Fintype.ofEquiv (FixedBytes 32 × FixedBytes 8 × FixedBytes 16 × FixedBytes 32 × Bool)
    ⟨fun ⟨c, x, salt, ctx, b⟩ => ⟨c, x, salt, ctx, b⟩,
     fun a => (a.c, a.x, a.salt, a.ctxCred, a.isInit), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-ACT` `Tag` state:
`c:32 || x:8 || salt:16 || ctx_cred:32 || [is_init]:1 || 0^7 || actDstTag`
(`705` var / `95` fixed bits total; `351 ≥ 128` fixed bits with public `ctx_cred`). -/
@[expose] def actTagState (inp : ActTagInput) : FixedBytes 100 :=
  kp800StateWithDst
    (inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList ++
      [if inp.isInit then (1 : Byte) else 0])
    (by simp only [List.length_append, FixedBytes.length_toList, List.length_cons,
      List.length_nil]; decide)
    actDstTag

/-- Byte `88` of `actTagState` encodes `if inp.isInit then 1 else 0`. -/
@[simp, scoped grind =] theorem actTagState_byte88 (inp : ActTagInput) :
    actTagState inp ⟨88, by decide⟩ = if inp.isInit then 1 else 0 := by
  let pre := inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList
  have hpre : pre.length = 88 := by
    simp only [pre, List.length_append, FixedBytes.length_toList]
  have hlist : (actTagState inp).toList =
      pre ++ ((if inp.isInit then (1 : Byte) else 0) ::
        (List.replicate 7 (0 : Byte) ++ actDstTag.toList)) := by
    rw [actTagState, kp800StateWithDst, FixedBytes.toList_ofListExact]
    have hlen : (inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList ++
        [if inp.isInit then (1 : Byte) else 0]).length = 89 := by
      simp only [List.length_append, FixedBytes.length_toList, List.length_cons, List.length_nil]
    rw [hlen]
    simp only [pre, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hlenOut :
      88 < (pre ++ ((if inp.isInit then (1 : Byte) else 0) ::
        (List.replicate 7 (0 : Byte) ++ actDstTag.toList))).length := by
    simp only [List.length_append, hpre, List.length_cons, List.length_replicate,
      FixedBytes.length_toList]
    decide
  have hget : actTagState inp ⟨88, by decide⟩ =
      (pre ++ ((if inp.isInit then (1 : Byte) else 0) ::
        (List.replicate 7 (0 : Byte) ++ actDstTag.toList)))[88]'hlenOut := by
    have := congrArg (fun l : List Byte => l[88]?) hlist
    rw [FixedBytes.toList, List.getElem?_ofFn, dite_eq_left (by decide : 88 < 100),
      List.getElem?_eq_getElem hlenOut] at this
    exact Option.some.inj this
  rw [hget, List.getElem_append_right (by omega)]
  simp only [hpre, Nat.sub_self, List.getElem_cons_zero]

/-- Bit `704 = 8 * 88` of `actTagState` equals `inp.isInit`; high bits `705..711` are `false`. -/
theorem actTagState_initBit (inp : ActTagInput) :
    stateBit (actTagState inp) ⟨704, by decide⟩ = inp.isInit ∧
    ∀ b : Fin 7, stateBit (actTagState inp) ⟨705 + b.val, by omega⟩ = false := by
  refine ⟨?_, fun b => ?_⟩
  · change (actTagState inp ⟨88, by decide⟩).val.testBit 0 = inp.isInit
    rw [actTagState_byte88]
    cases inp.isInit <;> decide
  · simp only [stateBit, show (705 + b.val) / 8 = 88 by omega,
      show (705 + b.val) % 8 = b.val + 1 by omega, actTagState_byte88]
    cases inp.isInit <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
      Nat.testBit_succ, show (1 : ℕ) / 2 = 0 from rfl, Nat.zero_testBit]

/-- `actTagState` is injective on all five fields `(c, x, salt, ctxCred, isInit)`. -/
theorem actTagState_injective : Function.Injective actTagState := by
  rintro ⟨c₁, x₁, s₁, ctx₁, b₁⟩ ⟨c₂, x₂, s₂, ctx₂, b₂⟩ h
  have ⟨hp, _⟩ := (kp800StateWithDst_eq_iff (by
    simp only [List.length_append, FixedBytes.length_toList, List.length_cons, List.length_nil])).mp
    h
  simp only [List.append_assoc] at hp
  obtain ⟨rfl, hp⟩ := fixedBytes_append_inj c₁ c₂ _ _ hp
  obtain ⟨rfl, hp⟩ := fixedBytes_append_inj x₁ x₂ _ _ hp
  obtain ⟨rfl, hp⟩ := fixedBytes_append_inj s₁ s₂ _ _ hp
  obtain ⟨rfl, hp⟩ := fixedBytes_append_inj ctx₁ ctx₂ _ _ hp
  have hflag : (if b₁ then (1 : Byte) else 0) = if b₂ then 1 else 0 := (List.cons.inj hp).1
  cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hflag (by decide)

/-- Initial and change `actTagState` blocks always differ at byte `88` (bit `704`). -/
theorem actTagState_init_ne_change (c₁ c₂ : FixedBytes 32) (x₁ x₂ : FixedBytes 8)
    (s₁ s₂ : FixedBytes 16) (ctx₁ ctx₂ : FixedBytes 32) :
    actTagState ⟨c₁, x₁, s₁, ctx₁, true⟩ ≠ actTagState ⟨c₂, x₂, s₂, ctx₂, false⟩ :=
  fun h => absurd (show (1 : Byte) = 0 from
    (actTagState_byte88 _).symm.trans
      ((congrFun h ⟨88, by decide⟩).trans (actTagState_byte88 _))) (by decide)

/-- Valid `100`-byte `VOLE-ACT` `Tag` input states (`|actTagValidSet| = 2^705`). -/
noncomputable def actTagValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range actTagState).toFinset

/-- Membership characterization for `actTagValidSet`. -/
@[simp, scoped grind =] theorem mem_actTagValidSet {s : FixedBytes 100} :
    s ∈ actTagValidSet ↔ ∃ inp, actTagState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^705` (`705` variable bits) of `actTagValidSet`. -/
theorem card_actTagValidSet : actTagValidSet.card = 2 ^ 705 := by
  trans 2 ^ (8 * 32 + (8 * 8 + (8 * 16 + (8 * 32 + 1))))
  · rw [actTagValidSet, card_range_toFinset actTagState_injective, Fintype.ofEquiv_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      FixedBytes.card, FixedBytes.card, FixedBytes.card, Fintype.card_bool,
      ← pow_succ, ← pow_add, ← pow_add, ← pow_add]
  · exact congrArg (2 ^ ·) (by decide)

/-! ### Exact `VOLE-IHAT` `KP800` state encodings (`src/ihat/mod.rs`) -/

/-- Semantic `192`-bit (`24`-byte) input to `VOLE-IHAT` `Com(r)` (`src/ihat/mod.rs::com_state`). -/
structure IhatComInput where
  /-- `24`-byte (`192`-bit) secret commitment opening `r` (doubling as the nullifier key). -/
  r : FixedBytes 24
  deriving DecidableEq, Inhabited

instance : Fintype IhatComInput :=
  Fintype.ofEquiv (FixedBytes 24) ⟨IhatComInput.mk, IhatComInput.r, fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-IHAT` `Com(r)` state: `r:24 || 0^72 || ihatDstCom`
(`192` var / `608` fixed bits). -/
@[expose] def ihatComState (inp : IhatComInput) : FixedBytes 100 :=
  kp800StateWithDst inp.r.toList (by simp only [FixedBytes.length_toList]; decide) ihatDstCom

/-- `ihatComState` is injective on `r`. -/
theorem ihatComState_injective : Function.Injective ihatComState := by
  rintro ⟨r₁⟩ ⟨r₂⟩ h
  have ⟨hp, _⟩ := (kp800StateWithDst_eq_iff (by simp [FixedBytes.length_toList])).mp h
  exact congrArg IhatComInput.mk (List.ofFn_injective hp)

/-- Valid `100`-byte `VOLE-IHAT` `Com` input states (`|ihatComValidSet| = 2^192`). -/
noncomputable def ihatComValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range ihatComState).toFinset

/-- Membership characterization for `ihatComValidSet`. -/
@[simp, scoped grind =] theorem mem_ihatComValidSet {s : FixedBytes 100} :
    s ∈ ihatComValidSet ↔ ∃ inp, ihatComState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^192` (`192` variable / `608` fixed bits) of `ihatComValidSet`. -/
theorem card_ihatComValidSet : ihatComValidSet.card = 2 ^ 192 := by
  trans 2 ^ (8 * 24)
  · rw [ihatComValidSet, card_range_toFinset ihatComState_injective, Fintype.ofEquiv_card,
      FixedBytes.card]
  · exact congrArg (2 ^ ·) (by decide)

/-- Semantic `640`-bit (`80`-byte) input to salted `VOLE-IHAT` `Tag(c, salt, ctx_iss)`
(`src/ihat/mod.rs::tag_state`). -/
structure IhatTagInput where
  /-- `32`-byte commitment `c`. -/
  c : FixedBytes 32
  /-- `16`-byte Anchor-sampled signing salt `salt`. -/
  salt : FixedBytes 16
  /-- `32`-byte issuance context `ctx_iss`. -/
  ctxIss : FixedBytes 32
  deriving DecidableEq, Inhabited

instance : Fintype IhatTagInput :=
  Fintype.ofEquiv (FixedBytes 32 × FixedBytes 16 × FixedBytes 32)
    ⟨fun ⟨c, s, ctx⟩ => ⟨c, s, ctx⟩, fun a => (a.c, a.salt, a.ctxIss), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-IHAT` `Tag(c, salt, ctx_iss)` state:
`c:32 || salt:16 || ctx_iss:32 || 0^16 || ihatDstTag` (`640` var / `160` fixed bits). -/
@[expose] def ihatTagState (inp : IhatTagInput) : FixedBytes 100 :=
  kp800StateWithDst (inp.c.toList ++ inp.salt.toList ++ inp.ctxIss.toList)
    (by simp only [List.length_append, FixedBytes.length_toList]; decide) ihatDstTag

/-- `ihatTagState` is injective on `(c, salt, ctxIss)`. -/
theorem ihatTagState_injective : Function.Injective ihatTagState := by
  rintro ⟨c₁, s₁, ctx₁⟩ ⟨c₂, s₂, ctx₂⟩ h
  have ⟨hp, _⟩ := (kp800StateWithDst_eq_iff (by simp [FixedBytes.length_toList])).mp h
  simp only [List.append_assoc] at hp
  obtain ⟨rfl, hp1⟩ := fixedBytes_append_inj c₁ c₂ _ _ hp
  obtain ⟨rfl, hctx⟩ := fixedBytes_append_inj s₁ s₂ _ _ hp1
  exact congrArg (IhatTagInput.mk c₁ s₁) (List.ofFn_injective hctx)

/-- Valid `100`-byte `VOLE-IHAT` `Tag` input states (`|ihatTagValidSet| = 2^640`). -/
noncomputable def ihatTagValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range ihatTagState).toFinset

/-- Membership characterization for `ihatTagValidSet`. -/
@[simp, scoped grind =] theorem mem_ihatTagValidSet {s : FixedBytes 100} :
    s ∈ ihatTagValidSet ↔ ∃ inp, ihatTagState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^640` (`640` variable / `160` fixed bits) of `ihatTagValidSet`. -/
theorem card_ihatTagValidSet : ihatTagValidSet.card = 2 ^ 640 := by
  trans 2 ^ (8 * 32 + (8 * 16 + 8 * 32))
  · rw [ihatTagValidSet, card_range_toFinset ihatTagState_injective, Fintype.ofEquiv_card,
      Fintype.card_prod, Fintype.card_prod, FixedBytes.card, FixedBytes.card,
      ← pow_add, ← pow_add]
  · exact congrArg (2 ^ ·) (by decide)

/-- Semantic `464`-bit (`58`-byte) input to `VOLE-IHAT` `Derive(r, ctx_red, show_index)`
(`src/ihat/mod.rs::derive_state`, reusing opening `r` as the nullifier key). -/
structure IhatDeriveInput where
  /-- `24`-byte secret opening / nullifier key `r`. -/
  r : FixedBytes 24
  /-- `32`-byte redemption context `ctx_red`. -/
  ctxRed : FixedBytes 32
  /-- `2`-byte little-endian multishow index `show_index`. -/
  showIndex : FixedBytes 2
  deriving DecidableEq, Inhabited

instance : Fintype IhatDeriveInput :=
  Fintype.ofEquiv (FixedBytes 24 × FixedBytes 32 × FixedBytes 2)
    ⟨fun ⟨r, ctx, idx⟩ => ⟨r, ctx, idx⟩, fun a => (a.r, a.ctxRed, a.showIndex),
     fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `VOLE-IHAT` `Derive(r, ctx_red, show_index)` state:
`r:24 || ctx_red:32 || show_index:2 || 0^38 || ihatDstDerive` (`464` var / `336` fixed bits). -/
@[expose] def ihatDeriveState (inp : IhatDeriveInput) : FixedBytes 100 :=
  kp800StateWithDst (inp.r.toList ++ inp.ctxRed.toList ++ inp.showIndex.toList)
    (by simp only [List.length_append, FixedBytes.length_toList]; decide) ihatDstDerive

/-- `ihatDeriveState` is injective on `(r, ctxRed, showIndex)`. -/
theorem ihatDeriveState_injective : Function.Injective ihatDeriveState := by
  rintro ⟨r₁, ctx₁, i₁⟩ ⟨r₂, ctx₂, i₂⟩ h
  have ⟨hp, _⟩ := (kp800StateWithDst_eq_iff (by simp [FixedBytes.length_toList])).mp h
  simp only [List.append_assoc] at hp
  obtain ⟨rfl, hp1⟩ := fixedBytes_append_inj r₁ r₂ _ _ hp
  obtain ⟨rfl, hi⟩ := fixedBytes_append_inj ctx₁ ctx₂ _ _ hp1
  exact congrArg (IhatDeriveInput.mk r₁ ctx₁) (List.ofFn_injective hi)

/-- Valid `100`-byte `VOLE-IHAT` `Derive` input states (`|ihatDeriveValidSet| = 2^464`). -/
noncomputable def ihatDeriveValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range ihatDeriveState).toFinset

/-- Membership characterization for `ihatDeriveValidSet`. -/
@[simp, scoped grind =] theorem mem_ihatDeriveValidSet {s : FixedBytes 100} :
    s ∈ ihatDeriveValidSet ↔ ∃ inp, ihatDeriveState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^464` (`464` variable / `336` fixed bits) of `ihatDeriveValidSet`. -/
theorem card_ihatDeriveValidSet : ihatDeriveValidSet.card = 2 ^ 464 := by
  trans 2 ^ (8 * 24 + (8 * 32 + 8 * 2))
  · rw [ihatDeriveValidSet, card_range_toFinset ihatDeriveState_injective, Fintype.ofEquiv_card,
      Fintype.card_prod, Fintype.card_prod, FixedBytes.card, FixedBytes.card, FixedBytes.card,
      ← pow_add, ← pow_add]
  · exact congrArg (2 ^ ·) (by decide)

/-! ### Complete 5-way mutual domain separation across all `KP800` state families -/

private lemma disjoint_validSets_of_dst_ne {α β : Type*}
    {S T : Finset (FixedBytes 100)} {f : α → List Byte} {g : β → List Byte}
    {hf : ∀ a, (f a).length ≤ kp800DstOff} {hg : ∀ b, (g b).length ≤ kp800DstOff}
    {d₁ d₂ : Dst} (hne : d₁ ≠ d₂)
    (hS : ∀ s, s ∈ S ↔ ∃ a, kp800StateWithDst (f a) (hf a) d₁ = s)
    (hT : ∀ s, s ∈ T ↔ ∃ b, kp800StateWithDst (g b) (hg b) d₂ = s) :
    Disjoint S T :=
  Finset.disjoint_left.mpr fun s hs ht => by
    obtain ⟨a, rfl⟩ := (hS s).mp hs
    obtain ⟨b, hb⟩ := (hT _).mp ht
    exact kp800StateWithDst_ne_of_dst_ne hne hb.symm

/-- `actComValidSet` and `actTagValidSet` are disjoint (`actDstCom ≠ actDstTag` at bytes `96..100`).
-/
theorem disjoint_actComValidSet_actTagValidSet : Disjoint actComValidSet actTagValidSet :=
  disjoint_validSets_of_dst_ne (by decide : actDstCom ≠ actDstTag)
    (fun _ => mem_actComValidSet) (fun _ => mem_actTagValidSet)

/-- `ihatComValidSet` and `ihatTagValidSet` are disjoint (`ihatDstCom ≠ ihatDstTag`). -/
theorem disjoint_ihatComValidSet_ihatTagValidSet : Disjoint ihatComValidSet ihatTagValidSet :=
  disjoint_validSets_of_dst_ne (by decide : ihatDstCom ≠ ihatDstTag)
    (fun _ => mem_ihatComValidSet) (fun _ => mem_ihatTagValidSet)

/-- `ihatComValidSet` and `ihatDeriveValidSet` are disjoint (`ihatDstCom ≠ ihatDstDerive`). -/
theorem disjoint_ihatComValidSet_ihatDeriveValidSet : Disjoint ihatComValidSet ihatDeriveValidSet :=
  disjoint_validSets_of_dst_ne (by decide : ihatDstCom ≠ ihatDstDerive)
    (fun _ => mem_ihatComValidSet) (fun _ => mem_ihatDeriveValidSet)

/-- `ihatTagValidSet` and `ihatDeriveValidSet` are disjoint (`ihatDstTag ≠ ihatDstDerive`). -/
theorem disjoint_ihatTagValidSet_ihatDeriveValidSet : Disjoint ihatTagValidSet ihatDeriveValidSet :=
  disjoint_validSets_of_dst_ne (by decide : ihatDstTag ≠ ihatDstDerive)
    (fun _ => mem_ihatTagValidSet) (fun _ => mem_ihatDeriveValidSet)

/-- Cross-protocol separation: all `VOLE-ACT` `KP800` states (`scheme = 2`) are disjoint from all
`VOLE-IHAT` `KP800` states (`scheme = 1`) at byte `96`. -/
theorem act_disjoint_ihat :
    Disjoint (actComValidSet ∪ actTagValidSet)
      (ihatComValidSet ∪ ihatTagValidSet ∪ ihatDeriveValidSet) := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  have hbyte2 : s ⟨96, by decide⟩ = 2 := by
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨inp, rfl⟩ := mem_actComValidSet.mp h
      exact kp800StateWithDst_dstByte _ _ actDstCom 0
    · obtain ⟨inp, rfl⟩ := mem_actTagValidSet.mp h
      exact kp800StateWithDst_dstByte _ _ actDstTag 0
  have hbyte1 : s ⟨96, by decide⟩ = 1 := by
    rcases Finset.mem_union.mp ht with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · obtain ⟨inp, rfl⟩ := mem_ihatComValidSet.mp h'
        exact kp800StateWithDst_dstByte _ _ ihatDstCom 0
      · obtain ⟨inp, rfl⟩ := mem_ihatTagValidSet.mp h'
        exact kp800StateWithDst_dstByte _ _ ihatDstTag 0
    · obtain ⟨inp, rfl⟩ := mem_ihatDeriveValidSet.mp h
      exact kp800StateWithDst_dstByte _ _ ihatDstDerive 0
  exact absurd (hbyte2.symm.trans hbyte1) (by decide)

/-- Complete `5`-way mutual pairwise domain separation across all five `vole-mole-rs` `KP800`
input families (`actCom`, `actTag`, `ihatCom`, `ihatTag`, `ihatDerive`). -/
theorem kp800_validSets_pairwise_disjoint :
    [actComValidSet, actTagValidSet, ihatComValidSet, ihatTagValidSet,
      ihatDeriveValidSet].Pairwise Disjoint := by
  have hAC_IC : Disjoint actComValidSet ihatComValidSet :=
    act_disjoint_ihat.mono (Finset.subset_union_left)
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hAC_IT : Disjoint actComValidSet ihatTagValidSet :=
    act_disjoint_ihat.mono (Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hAC_ID : Disjoint actComValidSet ihatDeriveValidSet :=
    act_disjoint_ihat.mono Finset.subset_union_left Finset.subset_union_right
  have hAT_IC : Disjoint actTagValidSet ihatComValidSet :=
    act_disjoint_ihat.mono Finset.subset_union_right
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hAT_IT : Disjoint actTagValidSet ihatTagValidSet :=
    act_disjoint_ihat.mono Finset.subset_union_right
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hAT_ID : Disjoint actTagValidSet ihatDeriveValidSet :=
    act_disjoint_ihat.mono Finset.subset_union_right Finset.subset_union_right
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  exact ⟨⟨disjoint_actComValidSet_actTagValidSet, hAC_IC, hAC_IT, hAC_ID⟩,
    ⟨hAT_IC, hAT_IT, hAT_ID⟩,
    ⟨disjoint_ihatComValidSet_ihatTagValidSet, disjoint_ihatComValidSet_ihatDeriveValidSet⟩,
    disjoint_ihatTagValidSet_ihatDeriveValidSet⟩

/-! ### Ideal-permutation static hiding and target-preimage bounds for `vole-mole-rs` `Com` -/

/-- `PermCommitmentSpec` for `VOLE-ACT` `Com(t, r)` outputting the `32`-byte commitment `c`
(`68`-byte hidden tail). -/
@[expose] def actComPermSpec :
    PermCommitmentSpec (FixedBytes 8) (FixedBytes 24) (FixedBytes 32) (FixedBytes 68)
      (FixedBytes 100) where
  stateEquiv := kp800Com32OutputEquiv
  encode t r := actComState ⟨t, r⟩
  encode_inj _ _ _ h := by
    have := actComState_injective h
    exact (ActComInput.mk.inj this).2

/-- `PermCommitmentSpec` for `VOLE-ACT` `Com(t, r)` outputting the **full `56`-byte squeezed pair**
`(c, nf)` (`44`-byte = `352`-bit hidden capacity). -/
@[expose] def actComSqueezedPermSpec :
    PermCommitmentSpec (FixedBytes 8) (FixedBytes 24) (FixedBytes 32 × FixedBytes 24)
      (FixedBytes 44) (FixedBytes 100) where
  stateEquiv := actComOutputEquiv
  encode t r := actComState ⟨t, r⟩
  encode_inj _ _ _ h := by
    have := actComState_injective h
    exact (ActComInput.mk.inj this).2

/-- Bidirectional ideal-permutation static hiding bound for `VOLE-ACT` `Com(t, r)` revealing only
the `32`-byte commitment `c`: advantage at most `2 * Q * (2^-192 + 2^-544)`. (Static messages
chosen before queries; does not address adaptive hiding.) -/
theorem actCom_idealPerm_hiding_le (t₀ t₁ : FixedBytes 8)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld actComPermSpec t₀ A)
        (permComHidingWorld actComPermSpec t₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ 192 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) := by
  have h := permComHiding_advantage_le actComPermSpec t₀ t₁ A hQ
  simpa only [FixedBytes.card, Nat.reduceMul] using h

/-- Bidirectional ideal-permutation static hiding bound for `VOLE-ACT` `Com(t, r)` even when **both
the `32`-byte commitment `c` and the `24`-byte squeezed nullifier `nf`** (`56` bytes total) are
revealed: advantage at most `2 * Q * (2^-192 + 2^-352)`. This certifies MiniSHAKE's `44`-byte
(`352`-bit) hidden output capacity alongside the `192`-bit opening `r`. -/
theorem actComSqueezed_idealPerm_hiding_le (t₀ t₁ : FixedBytes 8)
    (A : FixedBytes 32 × FixedBytes 24 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ p, ProbOracleComp.IsQueryBounded (A p) Q) :
    Game.advantage (permComHidingWorld actComSqueezedPermSpec t₀ A)
        (permComHidingWorld actComSqueezedPermSpec t₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ 192 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 352 : ℕ) : ℝ≥0)⁻¹) := by
  have h := permComHiding_advantage_le actComSqueezedPermSpec t₀ t₁ A hQ
  simpa only [FixedBytes.card, Nat.reduceMul] using h

/-- Bidirectional ideal-permutation fixed-target preimage bound for `VOLE-ACT` `Com(t, r)`:
probability at most `((Q_fwd + 1) * 2^544 + Q_inv * 2^256) / (2^800 - (Q_fwd + Q_inv + 1))`.
(Fixed-target preimage resistance only; does not address birthday collision binding.) -/
theorem actCom_idealPerm_targetPreimage_le (cStar : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability
        (permComTargetPreimageGame kp800Com32OutputEquiv actComValidSet cStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le kp800Com32OutputEquiv actComValidSet cStar A
    hFwd hInv
  simpa only [FixedBytes.card, card_actComValidSet, Nat.reduceMul] using h

/-- Bidirectional ideal-permutation fixed-target preimage bound for `VOLE-IHAT` `Com(r)`:
probability at most `((Q_fwd + 1) * 2^544 + Q_inv * 2^192) / (2^800 - (Q_fwd + Q_inv + 1))`. -/
theorem ihatCom_idealPerm_targetPreimage_le (cStar : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv) :
    (Game.succProbability
        (permComTargetPreimageGame kp800Com32OutputEquiv ihatComValidSet cStar A) : ℝ≥0∞) ≤
      (((Q_fwd + 1 : ℕ) : ℝ≥0∞) * ((2 ^ 544 : ℕ) : ℝ≥0∞) +
        (Q_inv : ℝ≥0∞) * ((2 ^ 192 : ℕ) : ℝ≥0∞)) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := permComTargetPreimage_succProbability_le kp800Com32OutputEquiv ihatComValidSet cStar A
    hFwd hInv
  simpa only [FixedBytes.card, card_ihatComValidSet, Nat.reduceMul] using h

/-! ### Parametric VOLEitH wire layouts and exact `vole-mole-rs` proof/signature byte counts -/

/-- One-hot Anchor-selector byte length `⌈n / 8⌉` (`src/ihat/mod.rs::selector_bytes`). -/
@[expose] def oneHotSelectorBytes (n : ℕ) : ℕ := (n + 7) / 8

/-- `oneHotSelectorBytes n` is at least `1` whenever `0 < n`. -/
theorem one_le_oneHotSelectorBytes {n : ℕ} (hn : 0 < n) : 1 ≤ oneHotSelectorBytes n := by
  unfold oneHotSelectorBytes
  omega

/-- `8 * oneHotSelectorBytes n` covers all `n` Anchor indices. -/
theorem le_eight_mul_oneHotSelectorBytes (n : ℕ) : n ≤ 8 * oneHotSelectorBytes n := by
  unfold oneHotSelectorBytes
  omega

/-- Parametric VOLEitH proof-layout configuration at the `128`-bit CRT level (`312` CRT gates =
`39` B per mask, `4` KOS masks, `64` B VOLE-check proof; `src/voleith/params.rs`). -/
structure VoleithWireLayout where
  /-- Length of the circuit witness in bytes. -/
  witnessBytes : ℕ
  /-- Maximum QuickSilver constraint degree `d` (`2 ≤ d ≤ 61`). -/
  qsDegree : ℕ
  /-- Whether the first `16` witness bytes (`128` bits) are reused as CRT gate-label rows. -/
  reuseCrt : Bool := false
  deriving DecidableEq

namespace VoleithWireLayout

/-- Parameter validity: `2 ≤ qsDegree ≤ 61` (so `5 ≤ nMask ≤ 64` fits in a `64`-bit gate-hash
word) and `16 ≤ witnessBytes` whenever the first `16` witness bytes supply the CRT label rows. -/
@[expose] def Valid (L : VoleithWireLayout) : Prop :=
  2 ≤ L.qsDegree ∧ L.qsDegree ≤ 61 ∧ (L.reuseCrt = true → 16 ≤ L.witnessBytes)

instance (L : VoleithWireLayout) : Decidable L.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Number of CRT VOLE masks `n_mask = (qsDegree - 1) + 4`. -/
@[expose] def nMask (L : VoleithWireLayout) : ℕ := (L.qsDegree - 1) + 4

/-- Corrected VOLE byte count `corr_bytes = witnessBytes + (if reuseCrt then 0 else 16)`. -/
@[expose] def corrBytes (L : VoleithWireLayout) : ℕ := L.witnessBytes + if L.reuseCrt then 0 else 16

/-- Row offset of the `128` CRT label rows (`0` if reused, `8 * witnessBytes` if separate). -/
@[expose] def labelRowOffset (L : VoleithWireLayout) : ℕ :=
  if L.reuseCrt then 0 else 8 * L.witnessBytes

/-- Number of rows hashed by the KOS consistency check (`8 * corrBytes + (qsDegree - 1)`). -/
@[expose] def kosRows (L : VoleithWireLayout) : ℕ := 8 * L.corrBytes + (L.qsDegree - 1)

/-- Exact VOLEitH proof size in bytes for tree count `tau` and BAVC opening budget `tOpen`. -/
@[expose] def proofBytes (L : VoleithWireLayout) (tau tOpen : ℕ) : ℕ :=
  L.corrBytes * (tau - 1) + L.nMask * 39 + 64 + L.witnessBytes + (L.qsDegree - 1) * 16 +
    (tau * 32 + tOpen * 16) + 16 + 16 + 4

/-- Exact `FAEST-EM-128f` (`τ = 17`, `T_OPEN = 105`) proof size in bytes. -/
@[expose] def em128fProofBytes (L : VoleithWireLayout) : ℕ := L.proofBytes 17 105

/-- Exact `FAEST-EM-128s` (`τ = 11`, `T_OPEN = 103`) proof size in bytes. -/
@[expose] def em128sProofBytes (L : VoleithWireLayout) : ℕ := L.proofBytes 11 103

/-- Every valid layout satisfies `1 ≤ qsDegree`. -/
theorem Valid.one_le_qsDegree {L : VoleithWireLayout} (h : L.Valid) : 1 ≤ L.qsDegree :=
  Nat.le_trans (by decide) h.1

/-- Every valid layout has `5 ≤ nMask ≤ 64` (fitting in a `64`-bit gate-hash word). -/
theorem Valid.nMask_bounds {L : VoleithWireLayout} (h : L.Valid) : 5 ≤ L.nMask ∧ L.nMask ≤ 64 := by
  obtain ⟨h2, h61, _⟩ := h
  simp only [nMask]
  omega

/-- Every valid layout provides at least `16` corrected bytes (`128` bits) for CRT label rows. -/
theorem Valid.sixteen_le_corrBytes {L : VoleithWireLayout} (h : L.Valid) : 16 ≤ L.corrBytes := by
  obtain ⟨_, _, h16⟩ := h
  cases hreuse : L.reuseCrt
  · simp only [corrBytes, hreuse, Bool.false_eq_true, ↓reduceIte]
    omega
  · simpa only [corrBytes, hreuse, ↓reduceIte, add_zero] using h16 hreuse

/-- For `tau ≥ 1`, disabling CRT reuse adds `16 * (tau - 1)` proof bytes (`256` B for `Em128f`,
`160` B for `Em128s`). -/
theorem proofBytes_separate_sub_reuse (w d tau tOpen : ℕ) (htau : 1 ≤ tau) :
    (VoleithWireLayout.mk w d false).proofBytes tau tOpen =
      (VoleithWireLayout.mk w d true).proofBytes tau tOpen + 16 * (tau - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' htau
  simp only [proofBytes, corrBytes, nMask, Bool.false_eq_true, ↓reduceIte, add_zero,
    Nat.add_sub_cancel]
  ring

/-- Raising degree from `d₁` to `d₂` (`1 ≤ d₁ ≤ d₂`) adds `55 * (d₂ - d₁)` proof bytes. -/
theorem proofBytes_degree_overhead (w d₁ d₂ tau tOpen : ℕ) (reuse : Bool)
    (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    (VoleithWireLayout.mk w d₂ reuse).proofBytes tau tOpen =
      (VoleithWireLayout.mk w d₁ reuse).proofBytes tau tOpen + 55 * (d₂ - d₁) := by
  simp only [proofBytes, corrBytes, nMask]
  omega

end VoleithWireLayout

/-- Exact `VOLE-ACT` spend witness byte length (`256 + 3 * committedStatesBytes`, matching
`src/act/spend.rs::SPEND_WITNESS_BYTES`: `556` B for `Small`, `856` B for `Fast`). -/
@[expose] def actSpendWitnessBytes (committedStatesBytes : ℕ) : ℕ :=
  24 + 8 + 8 + 32 + 8 + 24 + 119 + 8 + 8 + 1 + 16 + 3 * committedStatesBytes

/-- Exact `VOLE-IHAT` redemption witness byte length for `numAnchors` Anchors
(`193 + 3 * committedStatesBytes + oneHotSelectorBytes numAnchors + 1`, matching
`src/ihat/redeem.rs::redeem_witness_bytes`: `494 + ⌈n/8⌉` for `Small`, `794 + ⌈n/8⌉` for `Fast`). -/
@[expose] def ihatRedeemWitnessBytes (committedStatesBytes numAnchors : ℕ) : ℕ :=
  24 + 2 + 119 + 32 + 16 + 3 * committedStatesBytes + oneHotSelectorBytes numAnchors + 1

/-- Exact `PoMFRIT` blind-signature witness byte length (`45 + 119 = 164` B, matching
`src/blind_sign/mod.rs::WITNESS_BYTES`). -/
@[expose] def pomfritWitnessBytes : ℕ := 45 + 119

/-- Exact `PoMFRIT` blind-signature wire length (`Em128f` proof + `32`-byte refresher, matching
`src/blind_sign/mod.rs::SIGNATURE_BYTES`). -/
@[expose] def pomfritSigBytes : ℕ :=
  (VoleithWireLayout.mk pomfritWitnessBytes 2 false).em128fProofBytes + 32

/-- `VOLE-ACT` `Small` (`s7`, degree `32`, `Em128f`) spend proof is exactly `13637` bytes. -/
theorem actSpendProofBytes_small :
    (VoleithWireLayout.mk (actSpendWitnessBytes 100) 32 true).em128fProofBytes = 13637 := by
  decide

/-- `VOLE-ACT` `Fast` (`s5, s9`, degree `9`, `Em128f`) spend proof is exactly `17472` bytes. -/
theorem actSpendProofBytes_fast :
    (VoleithWireLayout.mk (actSpendWitnessBytes 200) 9 true).em128fProofBytes = 17472 := by
  decide

/-- `VOLE-IHAT` `Small` (`s7`, degree `32`, `Em128f`, `64` Anchors) redeem proof is `12719` bytes.
-/
theorem ihatRedeemProofBytes_64_small :
    (VoleithWireLayout.mk (ihatRedeemWitnessBytes 100 64) 32 true).em128fProofBytes = 12719 := by
  decide

/-- `VOLE-IHAT` `Fast` (`s5, s9`, degree `9`, `Em128f`, `64` Anchors) redeem proof is `16554` bytes.
-/
theorem ihatRedeemProofBytes_64_fast :
    (VoleithWireLayout.mk (ihatRedeemWitnessBytes 200 64) 9 true).em128fProofBytes = 16554 := by
  decide

/-- `PoMFRIT` (`Em128f`, degree `2`, separate CRT label rows, plus `32`-byte refresher) blind
signature is exactly `5611` bytes. -/
theorem pomfritSigBytes_eq : pomfritSigBytes = 5611 := by
  decide

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let z (n : ℕ) : FixedBytes n := fun _ => 0
    let c0 := actComState ⟨z 8, z 24⟩
    let t1 := actTagState ⟨z 32, z 8, z 16, z 32, true⟩
    let ic := ihatComState ⟨z 24⟩
    let it := ihatTagState ⟨z 32, z 16, z 32⟩
    let id := ihatDeriveState ⟨z 24, z 32, z 2⟩
    c0 ⟨96, by decide⟩ = 2 ∧ c0 ⟨99, by decide⟩ = 1 ∧
    t1 ⟨96, by decide⟩ = 2 ∧ t1 ⟨99, by decide⟩ = 2 ∧ t1 ⟨88, by decide⟩ = 1 ∧
    actTagState ⟨z 32, z 8, z 16, z 32, false⟩ ⟨88, by decide⟩ = 0 ∧
    ic ⟨96, by decide⟩ = 1 ∧ ic ⟨99, by decide⟩ = 1 ∧
    it ⟨96, by decide⟩ = 1 ∧ it ⟨99, by decide⟩ = 3 ∧
    id ⟨96, by decide⟩ = 1 ∧ id ⟨99, by decide⟩ = 2 ∧
    allVoleMoleDsts.length = 19 ∧
    (VoleithWireLayout.mk 164 2 false).Valid ∧
    ¬ (VoleithWireLayout.mk 15 32 true).Valid ∧
    ¬ (VoleithWireLayout.mk 100 1 true).Valid ∧
    ¬ (VoleithWireLayout.mk 100 62 true).Valid ∧
    oneHotSelectorBytes 1 = 1 ∧ oneHotSelectorBytes 8 = 1 ∧ oneHotSelectorBytes 9 = 2 ∧
    oneHotSelectorBytes 64 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide, by decide, rfl, rfl, rfl, rfl⟩
  · exact kp800StateWithDst_dstByte _ _ actDstCom 0
  · exact kp800StateWithDst_dstByte _ _ actDstCom 3
  · exact kp800StateWithDst_dstByte _ _ actDstTag 0
  · exact kp800StateWithDst_dstByte _ _ actDstTag 3
  · exact actTagState_byte88 _
  · exact actTagState_byte88 _
  · exact kp800StateWithDst_dstByte _ _ ihatDstCom 0
  · exact kp800StateWithDst_dstByte _ _ ihatDstCom 3
  · exact kp800StateWithDst_dstByte _ _ ihatDstTag 0
  · exact kp800StateWithDst_dstByte _ _ ihatDstTag 3
  · exact kp800StateWithDst_dstByte _ _ ihatDstDerive 0
  · exact kp800StateWithDst_dstByte _ _ ihatDstDerive 3

end Cslib.Crypto.AnonymousToken.VoleMoleLayout
