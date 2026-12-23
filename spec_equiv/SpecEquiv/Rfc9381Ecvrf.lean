/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.ECVRF.Spec
import Standards.Rfc9381
import SpecEquiv.Rfc9381Ecvrf.Sha512Bridge
import SpecEquiv.Rfc9381Ecvrf.Ed25519Bridge

/-!
# RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI` Specification Equivalence

Proves exact equivalence and characterizes the exact divergence between
`CslibFrontier.Crypto.Protocols.ECVRF.Spec` (`Cslib.Crypto.Protocols.ECVRF`) and the normative
reference specification `Standards.Rfc9381` (`ECVRF_EDWARDS25519_SHA512_TAI`, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, MIT OR CC0-1.0).

All proofs are unconditional on SHA-512 (`sha512_equiv`) and Ed25519 (`Ed25519Bridge`) and use
only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `ecvrfDecodeProof_equiv`: exact equivalence of `ecvrfDecodeProof` and
  `Standards.Rfc9381.ECVRF_decode_proof` on all 80-byte proofs.
* `ecvrfNonceGeneration_equiv`, `ecvrfNonceGeneration_suite_equiv`: exact equivalence of
  `ecvrfNonceGeneration` and `Standards.Rfc9381.ECVRF_nonce_generation_RFC8032` /
  `ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_nonce_generation`.
* `ecvrfChallengeGeneration_equiv`: exact equivalence of `ecvrfChallengeGeneration` and
  `Standards.Rfc9381.ECVRF_challenge_generation`.
* `ecvrfProofToHash_equiv`: exact equivalence of `ecvrfProofToHash` and
  `Standards.Rfc9381.ECVRF_proof_to_hash` on all 80-byte proofs.
* `encodeToCurveTAIPoint_equiv_of_ne_zero`, `encodeToCurveTAI_equiv_of_ne_zero`: exact equivalence
  of Try-And-Increment (`encodeToCurveTAIPoint` / `encodeToCurveTAI`) with
  `Standards.Rfc9381.ECVRF_encode_to_curve_try_and_increment` whenever
  `pk.length + alpha.length + 4 < 2 ^ 125` and `encodeToCurveTAIPoint pk alpha ≠ some 0`.
* `encodeToCurveTAIPoint_diverges_of_eq_zero`, `tai_divergence_counterexample_abstract`,
  `smallOrder_decode_and_eight_smul_zero`: exact divergence characterization and counterexample
  for the missing `H = identity` loop continuation check in `CslibFrontier` (RFC 9381 Section
  5.4.1.1 step 5).
* `ecvrfProve_equiv`: exact equivalence of `ecvrfProve` and `Standards.Rfc9381.ECVRF_prove`
  under the SHA-512 domain bound and `encodeToCurveTAIPoint (keygen sk) alpha ≠ some 0`.
* `ecvrfVerify_equiv`: exact equivalence of `ecvrfVerify` and
  `Standards.Rfc9381.ECVRF_verify ... (validate_key := false)` under the SHA-512 domain bound and
  `encodeToCurveTAIPoint pk alpha ≠ some 0`.
* `ecvrfVerify_validate_key_true_rejects_identity`: concrete witness distinguishing
  `validate_key = true` vs `validate_key = false` (RFC 9381 Section 5.3 permits supporting only
  `validate_key = false` when documented).
-/

namespace SpecEquiv.Rfc9381Ecvrf

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.ECVRF
open Cslib.Crypto.Protocols.EdDSABUFF
open Standards Standards.Rfc7748 Standards.Rfc8032 Standards.Rfc9381

/-! ### Self-contained closed-form characterization of `Standards.Rfc9381` loops -/

private def taiAttempt (S : Standards.Rfc9381.Options)
    (interpret : Vector Standards.Byte S.Hash.L → Option S.Point)
    (salt alpha : Standards.Bytes) (ctr : ℕ) : Option (Option S.Point) := do
  let input := S.suite_string ++ [0x01] ++ salt ++ alpha ++ (← S.int_to_string ctr 1).toList ++ [0x00]
  if h : input.length < S.Hash.max then
    let H := (interpret (S.Hash input h)).map fun H : S.Point => if S.cofactor > 1 then S.cofactor * H else H
    return H.filter (· ≠ S.identity)
  else none

private theorem tai_while_eq (S : Standards.Rfc9381.Options)
    (interpret : Vector Standards.Byte S.Hash.L → Option S.Point)
    (salt alpha : Standards.Bytes) (ctr : ℕ) :
    ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha ctr none =
      (taiAttempt S interpret salt alpha ctr).bind
        (·.or (ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha (ctr + 1) none)) := by
  have again (c : ℕ) :
      ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha c (some S.identity) =
        ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha c none := by
    rw [ECVRF_encode_to_curve_try_and_increment.while, ECVRF_encode_to_curve_try_and_increment.while,
      ite_eq_left (.inr rfl), ite_eq_left (.inl rfl)]
  rw [ECVRF_encode_to_curve_try_and_increment.while, ite_eq_left (.inl rfl), taiAttempt]
  split <;> rename_i e <;> simp only [e, bind, Option.bind_none, Option.bind_some]
  split
  · simp [*]
  · rename_i h
    rw [dite_eq_left (Decidable.not_not.1 h)]
    generalize Option.map _ _ = H
    by_cases hH : H = none ∨ H = some S.identity
    · rcases hH with rfl | rfl <;> simp [again, Option.filter]
    · rw [ECVRF_encode_to_curve_try_and_increment.while, ite_eq_right hH]
      cases H <;> simp_all [Option.filter]

private theorem tai_eq_some (S : Standards.Rfc9381.Options)
    (interpret : Vector Standards.Byte S.Hash.L → Option S.Point)
    (salt alpha : Standards.Bytes) (h : S.fLen ≤ S.Hash.L) (H : S.Point) :
    ECVRF_encode_to_curve_try_and_increment S interpret salt alpha h = some H ↔
      ∃ ctr < 256, taiAttempt S interpret salt alpha ctr = some (some H) ∧
        ∀ j < ctr, taiAttempt S interpret salt alpha j = some none := by
  have stop (ctr : ℕ) (hctr : 256 ≤ ctr) : taiAttempt S interpret salt alpha ctr = none := by
    simp [taiAttempt, S.too_large ctr 1 hctr]
  have aux (n i : ℕ) (hn : 256 ≤ i + n) :
      ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha i none = some H ↔
        ∃ ctr, i ≤ ctr ∧ taiAttempt S interpret salt alpha ctr = some (some H) ∧
          ∀ j, i ≤ j → j < ctr → taiAttempt S interpret salt alpha j = some none := by
    induction n generalizing i with
    | zero => rw [tai_while_eq, stop i hn]; grind
    | succ n ih =>
      rw [tai_while_eq]
      rcases e : taiAttempt S interpret salt alpha i with _ | _ | P
      · grind
      · simp only [Option.bind_some, Option.none_or, ih (i + 1) (by omega)]
        constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by grind⟩
      · simp only [Option.bind_some, Option.some_or]
        exact ⟨fun heq => ⟨i, by grind⟩, by grind⟩
  refine (aux 256 0 (by omega)).trans ?_
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by grind⟩

private theorem challenge_gen_eq (S : Standards.Rfc9381.Options) (P1 P2 P3 P4 P5 : S.Point) :
    ∃ h, ECVRF_challenge_generation S P1 P2 P3 P4 P5 =
      S.string_to_int ((S.Hash (S.suite_string ++ [0x02] ++ S.point_to_string P1 ++
        S.point_to_string P2 ++ S.point_to_string P3 ++ S.point_to_string P4 ++
        S.point_to_string P5 ++ [0x00]) h).toList.take S.cLen) :=
  ⟨_, rfl⟩

/-! ### Projection and hash helpers (avoiding `whnf` expansion of `EDWARDS25519_SHA512`) -/

private lemma edwards_hash_eq :
    EDWARDS25519_SHA512.Hash = Standards.Fips180.SHA512.bytes := by
  dsimp only [EDWARDS25519_SHA512]

private lemma tai_toOptions_eq :
    ECVRF_EDWARDS25519_SHA512_TAI.toOptions = EDWARDS25519_SHA512 := by
  dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]

/-- `pointToStd P` typed directly in `ECVRF_EDWARDS25519_SHA512_TAI.Point` so all `rw` steps
against `ECVRF_prove` / `ECVRF_verify` / `ECVRF_proof_to_hash` match at `implicit` transparency. -/
private def taiPoint (P : Ed25519Point) : ECVRF_EDWARDS25519_SHA512_TAI.Point :=
  tai_toOptions_eq ▸ pointToStd P

private lemma edwards_hash_toList (msg : List Cslib.Crypto.Byte)
    (h : (bytesToStd msg).length < EDWARDS25519_SHA512.Hash.max) :
    (EDWARDS25519_SHA512.Hash (bytesToStd msg) h).toList =
      bytesToStd (SHA2.sha512Bytes msg) := by
  have heq := edwards_hash_eq
  have hvec : ∃ h', (EDWARDS25519_SHA512.Hash (bytesToStd msg) h).toList =
      (Standards.Fips180.SHA512.bytes (bytesToStd msg) h').toList := by
    revert h
    generalize EDWARDS25519_SHA512.Hash = H at heq ⊢
    subst heq
    intro h
    exact ⟨h, rfl⟩
  obtain ⟨h', hlist⟩ := hvec
  rw [hlist]
  exact sha512_equiv msg h'

private lemma edwards_hash_toList_eq {s : Standards.Bytes} {msg : List Cslib.Crypto.Byte}
    (hs : s = bytesToStd msg) (h : s.length < EDWARDS25519_SHA512.Hash.max) :
    (EDWARDS25519_SHA512.Hash s h).toList = bytesToStd (SHA2.sha512Bytes msg) := by
  subst hs
  exact edwards_hash_toList msg h

private lemma edwards_hash_toList_64 {s : Standards.Bytes} {msg : List Cslib.Crypto.Byte}
    (hs : s = bytesToStd msg) (h : s.length < EDWARDS25519_SHA512.Hash.max) :
    @Vector.toList Standards.Byte 64 (EDWARDS25519_SHA512.Hash s h) =
      bytesToStd (SHA2.sha512Bytes msg) :=
  edwards_hash_toList_eq hs h

private lemma tai_hash_toList_eq {s : Standards.Bytes} {msg : List Cslib.Crypto.Byte}
    (hs : s = bytesToStd msg) (h : s.length < ECVRF_EDWARDS25519_SHA512_TAI.Hash.max) :
    (ECVRF_EDWARDS25519_SHA512_TAI.Hash s h).toList = bytesToStd (SHA2.sha512Bytes msg) := by
  have hopt := tai_toOptions_eq
  have hvec : ∃ h', (ECVRF_EDWARDS25519_SHA512_TAI.Hash s h).toList =
      (EDWARDS25519_SHA512.Hash s h').toList := by
    revert h
    generalize ECVRF_EDWARDS25519_SHA512_TAI.toOptions = S at hopt ⊢
    subst hopt
    intro h
    exact ⟨h, rfl⟩
  obtain ⟨h', hlist⟩ := hvec
  rw [hlist]
  exact edwards_hash_toList_eq hs h'

private lemma proofLen_eq_80 :
    EDWARDS25519_SHA512.ptLen + EDWARDS25519_SHA512.cLen + EDWARDS25519_SHA512.qLen = 80 := by
  change 32 + 16 + EDWARDS25519_SHA512.qLen = 80
  rw [qLen_edwards25519]

private lemma tai_proofLen_eq_80 :
    ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
      ECVRF_EDWARDS25519_SHA512_TAI.qLen = 80 := by
  have h : ∀ (S : Standards.Rfc9381.Options), S = EDWARDS25519_SHA512 →
      S.ptLen + S.cLen + S.qLen = 80 := by
    rintro S rfl; exact proofLen_eq_80
  exact h _ tai_toOptions_eq

private lemma edwards_q_eq : EDWARDS25519_SHA512.q = ell25519 := by
  dsimp only [EDWARDS25519_SHA512]
  exact ell25519_eq.symm

private lemma tai_q_eq : ECVRF_EDWARDS25519_SHA512_TAI.q = ell25519 := by
  have h : ∀ (S : Standards.Rfc9381.Options), S = EDWARDS25519_SHA512 → S.q = ell25519 := by
    rintro S rfl; exact edwards_q_eq
  exact h _ tai_toOptions_eq

private lemma edwards_hash_max_eq : EDWARDS25519_SHA512.Hash.max = 2 ^ 125 := by
  rw [edwards_hash_eq]

private lemma edwards_hash_L_eq : EDWARDS25519_SHA512.Hash.L = 64 := by
  rw [edwards_hash_eq]

private lemma edwards_string_to_int_eq : EDWARDS25519_SHA512.string_to_int = natOfBytesLE := by
  dsimp only [EDWARDS25519_SHA512]

private lemma edwards_suite_string_eq : EDWARDS25519_SHA512.suite_string = [0x03] := by
  dsimp only [EDWARDS25519_SHA512]

private lemma edwards_cofactor_eq : EDWARDS25519_SHA512.cofactor = 8 := by
  dsimp only [EDWARDS25519_SHA512]

private lemma edwards_hmul_eq (n : ℕ) (P : EDWARDS25519_SHA512.Point) :
    n * P = EDWARDS25519_SHA512.mul n P := rfl

private lemma edwards_hsub_eq (P Q : EDWARDS25519_SHA512.Point) :
    P - Q = EDWARDS25519_SHA512.add P (EDWARDS25519_SHA512.neg Q) := rfl

private lemma tai_x_eq (SK : ECVRF_EDWARDS25519_SHA512_TAI.SK) :
    ECVRF_EDWARDS25519_SHA512_TAI.x SK = Rfc8032.Ed25519.secretScalar SK := by
  dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]

private lemma tai_salt_eq (pk s : Standards.Bytes) :
    ECVRF_EDWARDS25519_SHA512_TAI.encode_to_curve_salt pk s = pk := by
  dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]

private lemma tai_point_to_string_eq (P : Ed25519Point) :
    ECVRF_EDWARDS25519_SHA512_TAI.point_to_string (taiPoint P) = bytesToStd (encodePoint P) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      S.point_to_string (hS ▸ pointToStd P) = bytesToStd (encodePoint P) := by
    rintro S rfl; exact point_to_string_eq P
  exact h _ tai_toOptions_eq

private lemma tai_string_to_point_eq (bs : List Cslib.Crypto.Byte) :
    ECVRF_EDWARDS25519_SHA512_TAI.string_to_point (bytesToStd bs) =
      (decodePoint bs).map taiPoint := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      S.string_to_point (bytesToStd bs) = (decodePoint bs).map (fun P => hS ▸ pointToStd P) := by
    rintro S rfl; exact string_to_point_eq bs
  exact h _ tai_toOptions_eq

private lemma tai_mul_taiPoint (n : ℕ) (P : Ed25519Point) :
    n * taiPoint P = taiPoint (n • P) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      n * (hS ▸ pointToStd P : S.Point) = (hS ▸ pointToStd (n • P) : S.Point) := by
    rintro S rfl; rw [edwards_hmul_eq, pointToStd_nsmul]
  exact h _ tai_toOptions_eq

private lemma tai_mul_B (n : ℕ) :
    n * ECVRF_EDWARDS25519_SHA512_TAI.B = taiPoint (n • Ed25519.basePoint) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      n * S.B = hS ▸ pointToStd (n • Ed25519.basePoint) := by
    rintro S rfl; rw [edwards_hmul_eq, ← pointToStd_basePoint, pointToStd_nsmul]
  exact h _ tai_toOptions_eq

private lemma tai_sub_taiPoint (P Q : Ed25519Point) :
    taiPoint P - taiPoint Q = taiPoint (P - Q) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      (hS ▸ pointToStd P) - (hS ▸ pointToStd Q) = hS ▸ pointToStd (P - Q) := by
    rintro S rfl; rw [edwards_hsub_eq, pointToStd_sub]
  exact h _ tai_toOptions_eq

private lemma std_mod_nat_val (n q : ℕ) [NeZero q] :
    ((n : ℤ) mod q).val = n % q := by
  dsimp only [Standards.mod]
  exact Int.toNat_emod (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-! ### 1. `ECVRF_decode_proof` (RFC 9381 Section 5.4.4) -/

/-- Exact equivalence of `ecvrfDecodeProof` and `Standards.Rfc9381.ECVRF_decode_proof` on every
80-byte proof string. -/
theorem ecvrfDecodeProof_equiv
    (pi_string : Vector Standards.Byte
      (EDWARDS25519_SHA512.ptLen + EDWARDS25519_SHA512.cLen + EDWARDS25519_SHA512.qLen)) :
    ECVRF_decode_proof EDWARDS25519_SHA512 pi_string =
      (ecvrfDecodeProof (stdToBytes pi_string.toList)).map
        (fun (Gamma, c, s) => (pointToStd Gamma, c, s)) := by
  have hlen : (stdToBytes pi_string.toList).length = 80 := by
    rw [length_stdToBytes, Vector.length_toList, proofLen_eq_80]
  unfold ECVRF_decode_proof ecvrfDecodeProof
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
  have hgamma : (first EDWARDS25519_SHA512.ptLen pi_string.toList).toList =
      bytesToStd ((stdToBytes pi_string.toList).take 32) := by
    rw [toList_first, bytesToStd_take, bytesToStd_stdToBytes]; rfl
  have hc : (first EDWARDS25519_SHA512.cLen (pi_string.toList.drop EDWARDS25519_SHA512.ptLen)).toList =
      bytesToStd (((stdToBytes pi_string.toList).drop 32).take 16) := by
    rw [toList_first, bytesToStd_take, bytesToStd_drop, bytesToStd_stdToBytes]; rfl
  have hs : (first EDWARDS25519_SHA512.qLen
      (pi_string.toList.drop (EDWARDS25519_SHA512.ptLen + EDWARDS25519_SHA512.cLen))).toList =
      bytesToStd ((stdToBytes pi_string.toList).drop 48) := by
    rw [toList_first, bytesToStd_drop, bytesToStd_stdToBytes]
    have hdrop_len : (pi_string.toList.drop 48).length = 32 := by
      rw [List.length_drop, Vector.length_toList, proofLen_eq_80]
    exact List.take_of_length_le (Nat.le_of_eq (hdrop_len.trans qLen_edwards25519.symm))
  rw [hgamma, string_to_point_eq]
  cases decodePoint ((stdToBytes pi_string.toList).take 32) with
  | none => rfl
  | some Gamma =>
    simp only [Option.map_some]
    have hc_eq : EDWARDS25519_SHA512.string_to_int
        (first EDWARDS25519_SHA512.cLen (pi_string.toList.drop EDWARDS25519_SHA512.ptLen)).toList =
        bytesToNatLE (((stdToBytes pi_string.toList).drop 32).take 16) := by
      rw [hc, edwards_string_to_int_eq]; exact natOfBytesLE_bytesToStd _
    have hs_eq : EDWARDS25519_SHA512.string_to_int
        (first EDWARDS25519_SHA512.qLen
          (pi_string.toList.drop (EDWARDS25519_SHA512.ptLen + EDWARDS25519_SHA512.cLen))).toList =
        bytesToNatLE ((stdToBytes pi_string.toList).drop 48) := by
      rw [hs, edwards_string_to_int_eq]; exact natOfBytesLE_bytesToStd _
    rw [hc_eq, hs_eq, edwards_q_eq]
    by_cases hge : ell25519 ≤ bytesToNatLE ((stdToBytes pi_string.toList).drop 48)
    · simp [hge]
    · simp [hge]

private lemma tai_decode_proof_equiv
    (pi_string : Vector Standards.Byte
      (ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
        ECVRF_EDWARDS25519_SHA512_TAI.qLen)) :
    ECVRF_decode_proof ECVRF_EDWARDS25519_SHA512_TAI.toOptions pi_string =
      (ecvrfDecodeProof (stdToBytes pi_string.toList)).map
        (fun (Gamma, c, s) => (taiPoint Gamma, c, s)) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512)
      (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen)),
      ECVRF_decode_proof S pi =
        (ecvrfDecodeProof (stdToBytes pi.toList)).map
          (fun (Gamma, c, s) => (hS ▸ pointToStd Gamma, c, s)) := by
    rintro S rfl pi
    exact ecvrfDecodeProof_equiv pi
  exact h _ tai_toOptions_eq pi_string

/-- `ecvrfDecodeProof` rejects any byte string whose length is not 80. -/
theorem ecvrfDecodeProof_none_of_length_ne {pi : List Cslib.Crypto.Byte} (h : pi.length ≠ 80) :
    ecvrfDecodeProof pi = none := by
  simp [ecvrfDecodeProof, h]

/-! ### 2. `ECVRF_nonce_generation_RFC8032` (RFC 9381 Section 5.4.2.2) -/

/-- Exact equivalence of `ecvrfNonceGeneration` and `Standards.Rfc9381.ECVRF_nonce_generation_RFC8032`
on all byte strings in the FIPS 180-4 SHA-512 input domain. -/
theorem ecvrfNonceGeneration_equiv (sk h_string : List Cslib.Crypto.Byte)
    (hsk : (bytesToStd sk).length < EDWARDS25519_SHA512.Hash.max)
    (hh : 32 + (bytesToStd h_string).length < EDWARDS25519_SHA512.Hash.max) :
    (ECVRF_nonce_generation_RFC8032 EDWARDS25519_SHA512 (bytesToStd sk) (bytesToStd h_string)
      ⟨by rw [edwards_hash_L_eq], hsk, hh⟩).val =
      ecvrfNonceGeneration sk h_string := by
  unfold ECVRF_nonce_generation_RFC8032 ecvrfNonceGeneration
  have hsha1 : (EDWARDS25519_SHA512.Hash (bytesToStd sk) hsk).toList =
      bytesToStd (SHA2.sha512Bytes sk) := edwards_hash_toList sk hsk
  have hdrop_len : 32 ≤ ((EDWARDS25519_SHA512.Hash (bytesToStd sk) hsk).toList.drop 32).length := by
    rw [List.length_drop, Vector.length_toList, edwards_hash_L_eq]
  have htrunc :
      (first 32 ((EDWARDS25519_SHA512.Hash (bytesToStd sk) hsk).toList.drop 32) hdrop_len).toList =
        bytesToStd ((SHA2.sha512Bytes sk).drop 32) := by
    rw [toList_first, hsha1, ← bytesToStd_drop]
    have hlen : (bytesToStd ((SHA2.sha512Bytes sk).drop 32)).length = 32 := by
      simp [SHA2.length_sha512Bytes]
    exact List.take_of_length_le (Nat.le_of_eq hlen)
  have hcat :
      (first 32 ((EDWARDS25519_SHA512.Hash (bytesToStd sk) hsk).toList.drop 32) hdrop_len).toList ++
        bytesToStd h_string =
      bytesToStd ((SHA2.sha512Bytes sk).drop 32 ++ h_string) := by
    rw [htrunc, bytesToStd_append]
  rw [std_mod_nat_val, edwards_hash_toList_eq hcat, edwards_string_to_int_eq,
    natOfBytesLE_bytesToStd, edwards_q_eq]

/-- Suite-level equivalence of `ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_nonce_generation` and
`ecvrfNonceGeneration`. -/
theorem ecvrfNonceGeneration_suite_equiv (SK : Vector Standards.Byte 32)
    (h_string : Standards.Bytes) (hh : h_string.length ≤ EDWARDS25519_SHA512.ptLen) :
    (ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_nonce_generation SK h_string hh).map Fin.val =
      some (ecvrfNonceGeneration (stdToBytes SK.toList) (stdToBytes h_string)) := by
  have hsk : (bytesToStd (stdToBytes SK.toList)).length < EDWARDS25519_SHA512.Hash.max := by
    rw [bytesToStd_stdToBytes, Vector.length_toList, edwards_hash_max_eq]
    exact lt_trans (by decide : 32 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hh' : 32 + (bytesToStd (stdToBytes h_string)).length < EDWARDS25519_SHA512.Hash.max := by
    rw [bytesToStd_stdToBytes, edwards_hash_max_eq]
    have hle : 32 + h_string.length ≤ 64 := Nat.add_le_add_left hh 32
    exact Nat.lt_of_le_of_lt hle
      (lt_trans (by decide : 64 < 2 ^ 7) (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hdef : ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_nonce_generation SK h_string hh =
      some (ECVRF_nonce_generation_RFC8032 EDWARDS25519_SHA512 SK.toList h_string
        ⟨by rw [edwards_hash_L_eq],
         by rwa [bytesToStd_stdToBytes] at hsk,
         by rwa [bytesToStd_stdToBytes] at hh'⟩) := by
    dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]
  rw [hdef]
  have heq := ecvrfNonceGeneration_equiv (stdToBytes SK.toList) (stdToBytes h_string) hsk hh'
  have heq' : (ECVRF_nonce_generation_RFC8032 EDWARDS25519_SHA512 SK.toList h_string
      ⟨by rw [edwards_hash_L_eq],
       by rwa [bytesToStd_stdToBytes] at hsk,
       by rwa [bytesToStd_stdToBytes] at hh'⟩).val =
      ecvrfNonceGeneration (stdToBytes SK.toList) (stdToBytes h_string) := by
    simpa only [bytesToStd_stdToBytes] using heq
  exact congrArg Option.some heq'

/-! ### 3. `ECVRF_challenge_generation` (RFC 9381 Section 5.4.3) -/

/-- Exact equivalence of `ecvrfChallengeGeneration` and `Standards.Rfc9381.ECVRF_challenge_generation`
on all 5-tuples of curve points. -/
theorem ecvrfChallengeGeneration_equiv (P1 P2 P3 P4 P5 : Ed25519Point) :
    ECVRF_challenge_generation EDWARDS25519_SHA512
      (pointToStd P1) (pointToStd P2) (pointToStd P3) (pointToStd P4) (pointToStd P5) =
    ecvrfChallengeGeneration (encodePoint P1) (encodePoint P2) (encodePoint P3)
      (encodePoint P4) (encodePoint P5) := by
  obtain ⟨hbound, hchal⟩ :=
    challenge_gen_eq EDWARDS25519_SHA512
      (pointToStd P1) (pointToStd P2) (pointToStd P3) (pointToStd P4) (pointToStd P5)
  rw [hchal]
  unfold ecvrfChallengeGeneration
  have hin :
      EDWARDS25519_SHA512.suite_string ++ [0x02] ++
        EDWARDS25519_SHA512.point_to_string (pointToStd P1) ++
        EDWARDS25519_SHA512.point_to_string (pointToStd P2) ++
        EDWARDS25519_SHA512.point_to_string (pointToStd P3) ++
        EDWARDS25519_SHA512.point_to_string (pointToStd P4) ++
        EDWARDS25519_SHA512.point_to_string (pointToStd P5) ++ [0x00] =
      bytesToStd (suiteString ++ [challengeDomainSep] ++ encodePoint P1 ++ encodePoint P2 ++
        encodePoint P3 ++ encodePoint P4 ++ encodePoint P5 ++ [domainSepBack]) := by
    rw [edwards_suite_string_eq]
    simp only [point_to_string_eq, bytesToStd_append, bytesToStd_cons, bytesToStd_nil]
    rfl
  rw [edwards_hash_toList_eq hin hbound, edwards_string_to_int_eq]
  change natOfBytesLE ((bytesToStd _).take 16) = _
  rw [← bytesToStd_take, natOfBytesLE_bytesToStd]

private lemma tai_challenge_generation_equiv (P1 P2 P3 P4 P5 : Ed25519Point) :
    ECVRF_challenge_generation ECVRF_EDWARDS25519_SHA512_TAI.toOptions
      (taiPoint P1) (taiPoint P2) (taiPoint P3) (taiPoint P4) (taiPoint P5) =
    ecvrfChallengeGeneration (encodePoint P1) (encodePoint P2) (encodePoint P3)
      (encodePoint P4) (encodePoint P5) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      ECVRF_challenge_generation S (hS ▸ pointToStd P1) (hS ▸ pointToStd P2) (hS ▸ pointToStd P3)
        (hS ▸ pointToStd P4) (hS ▸ pointToStd P5) =
      ecvrfChallengeGeneration (encodePoint P1) (encodePoint P2) (encodePoint P3)
        (encodePoint P4) (encodePoint P5) := by
    rintro S rfl
    exact ecvrfChallengeGeneration_equiv P1 P2 P3 P4 P5
  exact h _ tai_toOptions_eq

/-! ### 4. `ECVRF_proof_to_hash` (RFC 9381 Section 5.2) -/

private lemma tai_proof_to_hash_input_eq (Gamma : Ed25519Point) :
    ECVRF_EDWARDS25519_SHA512_TAI.suite_string ++ [0x03] ++
      ECVRF_EDWARDS25519_SHA512_TAI.point_to_string
        (ECVRF_EDWARDS25519_SHA512_TAI.cofactor * taiPoint Gamma) ++ [0x00] =
    bytesToStd (suiteString ++ [proofToHashDomainSep] ++ encodePoint (8 • Gamma) ++
      [domainSepBack]) := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      S.suite_string ++ [0x03] ++ S.point_to_string (S.cofactor * (hS ▸ pointToStd Gamma)) ++ [0x00] =
      bytesToStd (suiteString ++ [proofToHashDomainSep] ++ encodePoint (8 • Gamma) ++
        [domainSepBack]) := by
    rintro S rfl
    rw [edwards_cofactor_eq, edwards_hmul_eq, ← pointToStd_nsmul, point_to_string_eq,
      edwards_suite_string_eq]
    simp only [bytesToStd_append, bytesToStd_cons, bytesToStd_nil]
    rfl
  exact h _ tai_toOptions_eq

/-- Exact equivalence of `ecvrfProofToHash` and `Standards.Rfc9381.ECVRF_proof_to_hash` on every
80-byte proof string. -/
theorem ecvrfProofToHash_equiv
    (pi_string : Vector Standards.Byte
      (ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
        ECVRF_EDWARDS25519_SHA512_TAI.qLen)) :
    (ECVRF_proof_to_hash ECVRF_EDWARDS25519_SHA512_TAI pi_string).map Vector.toList =
      (ecvrfProofToHash (stdToBytes pi_string.toList)).map bytesToStd := by
  unfold ECVRF_proof_to_hash
  simp only [bind, Option.bind, pure]
  rw [tai_decode_proof_equiv pi_string]
  cases hdec : ecvrfDecodeProof (stdToBytes pi_string.toList) with
  | none =>
    simp [ecvrfProofToHash, hdec]
  | some triple =>
    rcases triple with ⟨Gamma, c, s⟩
    rw [ecvrfProofToHash_of_decode hdec]
    dsimp only
    simp only [Option.map_some]
    apply congrArg Option.some
    exact tai_hash_toList_eq (tai_proof_to_hash_input_eq Gamma) _

/-! ### 5. `ECVRF_encode_to_curve_try_and_increment` (RFC 9381 Section 5.4.1.1)

Proves BOTH:
1. Exact equivalence whenever `pk.length + alpha.length + 4 < 2 ^ 125` and
   `encodeToCurveTAIPoint pk alpha ≠ some 0`;
2. Exact divergence whenever `encodeToCurveTAIPoint pk alpha = some 0`, together with a concrete
   abstract-oracle counterexample and kernel-checked small-order torsion witnesses. -/

private lemma encodePoint_inj : Function.Injective encodePoint := by
  intro P Q h
  have h1 := congrArg decodePoint h
  simp only [decodePoint_encodePoint, Option.some.injEq] at h1
  exact h1

private lemma attempt_edwards_eq (pk alpha : List Cslib.Crypto.Byte)
    (hlen : pk.length + alpha.length + 4 < 2 ^ 125) (ctr : ℕ) (hctr : ctr < 256) :
    taiAttempt EDWARDS25519_SHA512
      EDWARDS25519_SHA512.interpret_hash_value_as_a_point
      (bytesToStd pk) (bytesToStd alpha) ctr =
    some
      ((decodePoint
        ((SHA2.sha512Bytes
          (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
            [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32)).bind fun P =>
        if 8 • P = 0 then none else some (pointToStd (8 • P))) := by
  unfold taiAttempt
  rw [int_to_string_edwards_one ctr hctr]
  simp only [bind, Option.bind, pure]
  have hin :
      EDWARDS25519_SHA512.suite_string ++ [0x01] ++ bytesToStd pk ++ bytesToStd alpha ++
        (#v[byteToStd ⟨ctr % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
        [0x00] =
      bytesToStd (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
        [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack]) := by
    rw [edwards_suite_string_eq]
    simp only [suiteString, encodeToCurveDomainSep, domainSepBack, bytesToStd_append,
      bytesToStd_cons, bytesToStd_nil, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hlt : (EDWARDS25519_SHA512.suite_string ++ [0x01] ++ bytesToStd pk ++ bytesToStd alpha ++
      (#v[byteToStd ⟨ctr % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
      [0x00]).length < EDWARDS25519_SHA512.Hash.max := by
    rw [hin, length_bytesToStd, edwards_hash_max_eq]
    simp only [suiteString, List.length_append, List.length_cons, List.length_nil]
    omega
  rw [dite_eq_left hlt]
  apply congrArg Option.some
  unfold EDWARDS25519_SHA512.interpret_hash_value_as_a_point
  rw [toList_first, edwards_hash_toList_64 hin, ← bytesToStd_take, string_to_point_eq]
  cases decodePoint ((SHA2.sha512Bytes
      (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
        [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) with
  | none => rfl
  | some P =>
    simp only [Option.map_some]
    have hcof : (if EDWARDS25519_SHA512.cofactor > 1 then
        EDWARDS25519_SHA512.cofactor * pointToStd P else pointToStd P) =
        pointToStd (8 • P) := by
      rw [edwards_cofactor_eq, edwards_hmul_eq, ← pointToStd_nsmul]
      simp only [show (8 : ℕ) > 1 by decide, ↓reduceIte]
    rw [hcof]
    by_cases h0 : 8 • P = 0
    · simp only [h0, pointToStd_zero, ↓reduceIte, Option.filter, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true]
    · have hne : pointToStd (8 • P) ≠ EDWARDS25519_SHA512.identity := by
        rw [← pointToStd_zero]
        exact fun heq => h0 (pointToStd_inj heq)
      simp only [h0, ↓reduceIte, Option.filter, decide_eq_true_eq]
      exact ite_eq_left hne

private lemma encodeToCurveTAILoop_eq_some (pk alpha : List Cslib.Crypto.Byte) :
    ∀ fuel ctr bs,
      encodeToCurveTAILoop pk alpha fuel ctr = some bs ↔
        ∃ k < fuel,
          (∃ P,
            decodePoint ((SHA2.sha512Bytes
              (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
                [⟨(ctr + k) % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) = some P ∧
            bs = encodePoint (8 • P)) ∧
          ∀ j < k,
            decodePoint ((SHA2.sha512Bytes
              (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
                [⟨(ctr + j) % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr bs
    simp [encodeToCurveTAILoop]
  | succ fuel ih =>
    intro ctr bs
    unfold encodeToCurveTAILoop
    dsimp only
    cases hdec : decodePoint ((SHA2.sha512Bytes
        (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
          [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) with
    | some P =>
      dsimp only
      have henc : encodeExtPoint (extMul8 (extOfAffine P)) = encodePoint (8 • P) :=
        encodeExtPoint_eq_encodePoint (extMul8_represents (extOfAffine_represents P))
      rw [henc]
      constructor
      · intro h
        have hbs : bs = encodePoint (8 • P) := (Option.some.inj h).symm
        refine ⟨0, Nat.zero_lt_succ _, ⟨P, ?_, hbs⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        simpa using hdec
      · rintro ⟨k, _, ⟨P', hP', hbs⟩, hprev⟩
        cases k with
        | zero =>
          simp only [Nat.add_zero] at hP'
          rw [hdec, Option.some.injEq] at hP'
          subst hP'
          rw [hbs]
        | succ k =>
          have h0 := hprev 0 (Nat.zero_lt_succ k)
          simp only [Nat.add_zero] at h0
          rw [hdec] at h0
          cases h0
    | none =>
      rw [ih (ctr + 1) bs]
      constructor
      · rintro ⟨k, hk, hfound, hprev⟩
        refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hfound
        · intro j hj
          cases j with
          | zero => simpa using hdec
          | succ j =>
            have hj' : j < k := Nat.lt_of_succ_lt_succ hj
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hprev j hj'
      · rintro ⟨k, hk, hfound, hprev⟩
        cases k with
        | zero =>
          rcases hfound with ⟨P, hP, _⟩
          simp only [Nat.add_zero] at hP
          rw [hdec] at hP
          cases hP
        | succ k =>
          refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_, ?_⟩
          · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hfound
          · intro j hj
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
              hprev (j + 1) (Nat.succ_lt_succ hj)

/-- **Exact point-level equivalence of Try-And-Increment** (`encodeToCurveTAIPoint` vs
`Standards.Rfc9381.ECVRF_encode_to_curve_try_and_increment`) whenever the input lies in the
FIPS 180-4 SHA-512 domain (`pk.length + alpha.length + 4 < 2 ^ 125`) and `encodeToCurveTAIPoint`
does not stop on a small-order torsion point (`encodeToCurveTAIPoint pk alpha ≠ some 0`). -/
theorem encodeToCurveTAIPoint_equiv_of_ne_zero (pk alpha : List Cslib.Crypto.Byte)
    (hlen : pk.length + alpha.length + 4 < 2 ^ 125)
    (hne0 : encodeToCurveTAIPoint pk alpha ≠ some 0) :
    ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve (bytesToStd pk) (bytesToStd alpha) =
      (encodeToCurveTAIPoint pk alpha).map pointToStd := by
  have hdef : ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve (bytesToStd pk) (bytesToStd alpha) =
      ECVRF_encode_to_curve_try_and_increment EDWARDS25519_SHA512
        EDWARDS25519_SHA512.interpret_hash_value_as_a_point (bytesToStd pk) (bytesToStd alpha) (by decide) := by
    dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]
  rw [hdef]
  cases hpt : encodeToCurveTAIPoint pk alpha with
  | some H =>
    have hH_ne0 : H ≠ 0 := fun h0 => hne0 (by rw [hpt, h0])
    have henc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
      rw [encodeToCurveTAI_eq_map_encodePoint, hpt]; rfl
    obtain ⟨ctr, hctr, ⟨P, hP, hHeq⟩, hprev⟩ :=
      (encodeToCurveTAILoop_eq_some pk alpha 256 0 (encodePoint H)).mp henc
    simp only [Nat.zero_add] at hP hprev
    have h8P : 8 • P = H := (encodePoint_inj hHeq).symm
    rw [Option.map_some]
    refine (tai_eq_some EDWARDS25519_SHA512
      EDWARDS25519_SHA512.interpret_hash_value_as_a_point (bytesToStd pk) (bytesToStd alpha)
      (by decide) (pointToStd H)).mpr ?_
    refine ⟨ctr, hctr, ?_, ?_⟩
    · rw [attempt_edwards_eq pk alpha hlen ctr hctr, hP]
      simp only [Option.bind_some, h8P, hH_ne0, ↓reduceIte]
    · intro j hj
      rw [attempt_edwards_eq pk alpha hlen j (lt_trans hj hctr), hprev j hj]
      rfl
  | none =>
    simp only [Option.map_none]
    cases hstd : ECVRF_encode_to_curve_try_and_increment EDWARDS25519_SHA512
        EDWARDS25519_SHA512.interpret_hash_value_as_a_point (bytesToStd pk) (bytesToStd alpha) (by decide) with
    | none => rfl
    | some Q =>
      exfalso
      obtain ⟨ctr, hctr, hatt, _⟩ :=
        (tai_eq_some EDWARDS25519_SHA512
          EDWARDS25519_SHA512.interpret_hash_value_as_a_point (bytesToStd pk) (bytesToStd alpha)
          (by decide) Q).mp hstd
      rw [attempt_edwards_eq pk alpha hlen ctr hctr] at hatt
      cases hdec : decodePoint ((SHA2.sha512Bytes
          (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
            [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) with
      | none =>
        rw [hdec] at hatt
        simp at hatt
      | some P =>
        have hnone_enc : encodeToCurveTAI pk alpha = none := by
          rw [encodeToCurveTAI_eq_map_encodePoint, hpt]; rfl
        have hprev_none : ∀ j < ctr,
            decodePoint ((SHA2.sha512Bytes
              (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
                [⟨j % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) = none := by
          intro j hj
          cases hj_dec : decodePoint ((SHA2.sha512Bytes
              (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
                [⟨j % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32) with
          | none => rfl
          | some Pj =>
            exfalso
            let f : ℕ → Option Ed25519Point := fun m =>
              decodePoint ((SHA2.sha512Bytes
                (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
                  [⟨m % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])).take 32)
            have hex : ∃ m, (f m).isSome = true := ⟨j, by dsimp only [f]; rw [hj_dec]; rfl⟩
            classical
            let j₀ := Nat.find hex
            have hj₀_le : j₀ ≤ j := Nat.find_min' hex (by dsimp only [f]; rw [hj_dec]; rfl)
            have hj₀_spec : (f j₀).isSome = true := Nat.find_spec hex
            cases hf0 : f j₀ with
            | none => rw [hf0] at hj₀_spec; cases hj₀_spec
            | some P₀ =>
              have hm_none : ∀ m < j₀, f m = none := by
                intro m hm
                have hnf : ¬ ((f m).isSome = true) := Nat.find_min hex hm
                cases hfm : f m with
                | none => rfl
                | some Pm => exact absurd (by rw [hfm]; rfl) hnf
              have hsome : encodeToCurveTAI pk alpha = some (encodePoint (8 • P₀)) :=
                (encodeToCurveTAILoop_eq_some pk alpha 256 0 (encodePoint (8 • P₀))).mpr
                  ⟨j₀, by omega, ⟨P₀, by simpa [f] using hf0, rfl⟩,
                    fun m hm => by simpa [f] using hm_none m hm⟩
              rw [hnone_enc] at hsome
              cases hsome
        have hsome : encodeToCurveTAI pk alpha = some (encodePoint (8 • P)) :=
          (encodeToCurveTAILoop_eq_some pk alpha 256 0 (encodePoint (8 • P))).mpr
            ⟨ctr, hctr, ⟨P, by simpa using hdec, rfl⟩, fun j hj => by simpa using hprev_none j hj⟩
        rw [hnone_enc] at hsome
        cases hsome

private lemma tai_encode_to_curve_equiv (pk alpha : List Cslib.Crypto.Byte)
    (hlen : pk.length + alpha.length + 4 < 2 ^ 125)
    (hne0 : encodeToCurveTAIPoint pk alpha ≠ some 0) :
    ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve (bytesToStd pk) (bytesToStd alpha) =
      (encodeToCurveTAIPoint pk alpha).map taiPoint := by
  have h := encodeToCurveTAIPoint_equiv_of_ne_zero pk alpha hlen hne0
  have hcast : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512)
      (opt : Option Ed25519Point),
      opt.map (fun P => hS ▸ pointToStd P) = hS ▸ opt.map pointToStd := by
    rintro S rfl opt; rfl
  exact h.trans (hcast _ tai_toOptions_eq _).symm

/-- Byte-encoded Try-And-Increment equivalence (`encodeToCurveTAI` vs `Standards.Rfc9381`). -/
theorem encodeToCurveTAI_equiv_of_ne_zero (pk alpha : List Cslib.Crypto.Byte)
    (hlen : pk.length + alpha.length + 4 < 2 ^ 125)
    (hne0 : encodeToCurveTAIPoint pk alpha ≠ some 0) :
    (ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve (bytesToStd pk) (bytesToStd alpha)).map
      EDWARDS25519_SHA512.point_to_string =
      (encodeToCurveTAI pk alpha).map bytesToStd := by
  rw [encodeToCurveTAIPoint_equiv_of_ne_zero pk alpha hlen hne0, encodeToCurveTAI_eq_map_encodePoint]
  cases encodeToCurveTAIPoint pk alpha with
  | none => rfl
  | some H => simp [point_to_string_eq]

private lemma option_filter_ne_self {α : Type} [DecidableEq α] (x : Option α) (a : α) :
    x.filter (· ≠ a) ≠ some a := by
  cases x with
  | none => simp [Option.filter]
  | some b =>
    simp only [Option.filter]
    by_cases h : b = a
    · subst h; simp
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, Option.some.injEq]

private lemma attempt_ne_some_identity (S : Standards.Rfc9381.Options)
    (interpret : Vector Standards.Byte S.Hash.L → Option S.Point)
    (salt alpha : Standards.Bytes) (ctr : ℕ) :
    taiAttempt S interpret salt alpha ctr ≠ some (some S.identity) := by
  unfold taiAttempt
  cases hs : S.int_to_string ctr 1 with
  | none => simp [bind, Option.bind]
  | some s =>
    simp only [bind, Option.bind, pure]
    by_cases hlt :
        (S.suite_string ++ [0x01] ++ salt ++ alpha ++ s.toList ++ [0x00]).length < S.Hash.max
    · rw [dite_eq_left hlt]
      intro h
      exact option_filter_ne_self _ S.identity (Option.some.inj h)
    · rw [dite_eq_right hlt]
      intro h; cases h

/-- `Standards.Rfc9381.ECVRF_encode_to_curve_try_and_increment` NEVER outputs the identity point
`(0, 1)` (RFC 9381 Section 5.4.1.1 step 5). -/
theorem std_tai_ne_identity (salt alpha : Standards.Bytes) :
    ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve salt alpha ≠
      some EDWARDS25519_SHA512.identity := by
  have hdef : ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve salt alpha =
      ECVRF_encode_to_curve_try_and_increment EDWARDS25519_SHA512
        EDWARDS25519_SHA512.interpret_hash_value_as_a_point salt alpha (by decide) := by
    dsimp only [ECVRF_EDWARDS25519_SHA512_TAI]
  rw [hdef]
  intro h
  obtain ⟨ctr, _, hatt, _⟩ :=
    (tai_eq_some EDWARDS25519_SHA512
      EDWARDS25519_SHA512.interpret_hash_value_as_a_point salt alpha (by decide)
      EDWARDS25519_SHA512.identity).mp h
  exact attempt_ne_some_identity EDWARDS25519_SHA512
    EDWARDS25519_SHA512.interpret_hash_value_as_a_point salt alpha ctr hatt

/-- **Exact divergence theorem for `encodeToCurveTAIPoint`**: whenever `encodeToCurveTAIPoint`
stops on a small-order point and returns `some 0`, it STRICTLY disagrees with
`Standards.Rfc9381.ECVRF_encode_to_curve_try_and_increment` (which continues past `8 • P = 0`
per RFC 9381 Section 5.4.1.1 step 5). -/
theorem encodeToCurveTAIPoint_diverges_of_eq_zero {pk alpha : List Cslib.Crypto.Byte}
    (heq0 : encodeToCurveTAIPoint pk alpha = some 0) :
    ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve (bytesToStd pk) (bytesToStd alpha) ≠
      (encodeToCurveTAIPoint pk alpha).map pointToStd := by
  rw [heq0, Option.map_some, pointToStd_zero]
  exact std_tai_ne_identity (bytesToStd pk) (bytesToStd alpha)

/-- Concrete kernel-checked witness of all four distinct torsion orders (1, 2, 4, 8) on
`edwards25519`: each encodes to a 32-byte string accepted by `decodePoint` whose cofactor-cleared
multiple `8 • P` equals `0` (the identity), triggering the `CslibFrontier` TAI divergence. -/
theorem smallOrder_decode_and_eight_smul_zero :
    decodePoint (encodePoint (0 : Ed25519Point)) = some 0 ∧ 8 • (0 : Ed25519Point) = 0 ∧
    decodePoint (encodePoint order2Point) = some order2Point ∧ 8 • order2Point = 0 ∧
    decodePoint (encodePoint order4Point) = some order4Point ∧ 8 • order4Point = 0 ∧
    decodePoint (encodePoint order8Point) = some order8Point ∧ 8 • order8Point = 0 := by
  exact ⟨decodePoint_encodePoint _, smul_zero 8,
    decodePoint_encodePoint _, eight_smul_order2Point,
    decodePoint_encodePoint _, eight_smul_order4Point,
    decodePoint_encodePoint _, eight_smul_order8Point⟩

/-- Abstract-oracle version of `CslibFrontier`'s Try-And-Increment loop (identical control flow
to `encodeToCurveTAIPointLoop`, parameterized by a 64-byte hash function `H`). -/
def cslibTAILoopWith (H : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (pk alpha : List Cslib.Crypto.Byte) : ℕ → ℕ → Option Ed25519Point
  | 0, _ => none
  | fuel + 1, ctr =>
    let hashStr := H (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++
      [⟨ctr % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack])
    match decodePoint (hashStr.take 32) with
    | some P => some (8 • P)
    | none => cslibTAILoopWith H pk alpha fuel (ctr + 1)

/-- Concrete 64-byte hash oracle for the TAI counterexample: maps `ctr = 0` (`[0x03, 0x01, 0x00, 0x00]`)
to `encodePoint order2Point ++ 0³²` (a decodable order-2 point whose `8 • P = 0`), and all other
inputs (in particular `ctr = 1`) to `encodePoint basePoint ++ 0³²`. -/
private def badTaiHashList (msg : List Cslib.Crypto.Byte) : List Cslib.Crypto.Byte :=
  if msg = [0x03, 0x01, 0x00, 0x00] then
    encodePoint order2Point ++ List.replicate 32 0
  else
    encodePoint Ed25519.basePoint ++ List.replicate 32 0

private lemma length_badTaiHashList (msg : List Cslib.Crypto.Byte) :
    (badTaiHashList msg).length = 64 := by
  unfold badTaiHashList
  split_ifs <;> simp [length_encodePoint]

private def badTaiHash : Standards.Hash where
  B := 128
  L := 64
  max := 2 ^ 125
  hash M _ :=
    ⟨(bytesToStd (badTaiHashList (stdToBytes M))).toArray, by
      simp [length_badTaiHashList]⟩
  sizes := by decide

private def badTaiOptions : Standards.Rfc9381.Options :=
  { EDWARDS25519_SHA512 with
    Hash := badTaiHash
    sizes := by decide }

private def badTaiInterpret (s : Vector Standards.Byte badTaiOptions.Hash.L) :
    Option badTaiOptions.Point :=
  EDWARDS25519_SHA512.interpret_hash_value_as_a_point s

private lemma badTaiOptions_hash_toList (M : Standards.Bytes) (h : M.length < badTaiOptions.Hash.max) :
    (badTaiOptions.Hash M h).toList = bytesToStd (badTaiHashList (stdToBytes M)) := by
  dsimp only [badTaiOptions, badTaiHash]
  rfl

private lemma badTaiOptions_hash_toList_64 (M : Standards.Bytes) (h : M.length < badTaiOptions.Hash.max) :
    @Vector.toList Standards.Byte 64 (badTaiOptions.Hash M h) =
      bytesToStd (badTaiHashList (stdToBytes M)) :=
  badTaiOptions_hash_toList M h

private lemma badTai_filter_map (P : Ed25519Point) :
    Option.filter (fun x : badTaiOptions.Point => decide (x ≠ badTaiOptions.identity))
      (Option.map (fun H : badTaiOptions.Point =>
        if badTaiOptions.cofactor > 1 then badTaiOptions.cofactor * H else H)
        (some (pointToStd P : badTaiOptions.Point))) =
    if 8 • P = 0 then none else some (pointToStd (8 • P) : badTaiOptions.Point) := by
  change Option.filter (fun x : EDWARDS25519_SHA512.Point => decide (x ≠ EDWARDS25519_SHA512.identity))
      (Option.map (fun H : EDWARDS25519_SHA512.Point =>
        if EDWARDS25519_SHA512.cofactor > 1 then EDWARDS25519_SHA512.cofactor * H else H)
        (some (pointToStd P))) =
    if 8 • P = 0 then none else some (pointToStd (8 • P))
  simp only [Option.map_some]
  have hcof : (if EDWARDS25519_SHA512.cofactor > 1 then
      EDWARDS25519_SHA512.cofactor * pointToStd P else pointToStd P) =
      pointToStd (8 • P) := by
    rw [edwards_cofactor_eq, edwards_hmul_eq, ← pointToStd_nsmul]
    simp only [show (8 : ℕ) > 1 by decide, ↓reduceIte]
  rw [hcof]
  by_cases h0 : 8 • P = 0
  · simp only [h0, pointToStd_zero, ↓reduceIte, Option.filter, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true]
  · have hne : pointToStd (8 • P) ≠ EDWARDS25519_SHA512.identity := by
      rw [← pointToStd_zero]; exact fun heq => h0 (pointToStd_inj heq)
    simp only [h0, ↓reduceIte, Option.filter, decide_eq_true_eq]
    exact ite_eq_left hne

/-- **Concrete counterexample to `CslibFrontier` Try-And-Increment (RFC 9381 Section 5.4.1.1):**
Under the concrete hash oracle `badTaiHash`, where `ctr = 0` hashes to `encodePoint order2Point`
(so `decodePoint` succeeds and `8 • order2Point = 0`) and `ctr = 1` hashes to `encodePoint B`:
- `CslibFrontier`'s loop stops at `ctr = 0` and outputs `some 0` (the identity `(0, 1)`);
- `Standards.Rfc9381.ECVRF_encode_to_curve_try_and_increment` rejects `8 • order2Point = (0, 1)`,
  increments to `ctr = 1`, and outputs `some (pointToStd (8 • basePoint)) ≠ some (0, 1)`. -/
theorem tai_divergence_counterexample_abstract :
    cslibTAILoopWith badTaiHashList [] [] 256 0 = some 0 ∧
    ECVRF_encode_to_curve_try_and_increment badTaiOptions badTaiInterpret [] [] (by decide) =
      some (pointToStd (8 • Ed25519.basePoint)) ∧
    pointToStd (8 • Ed25519.basePoint) ≠ EDWARDS25519_SHA512.identity := by
  have h8B_ne : (8 : ℕ) • Ed25519.basePoint ≠ 0 := by
    intro h
    have hdvd : ell25519 ∣ 8 := addOrderOf_basePoint ▸ addOrderOf_dvd_of_nsmul_eq_zero h
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have h8B_std_ne : pointToStd (8 • Ed25519.basePoint) ≠ EDWARDS25519_SHA512.identity := by
    rw [← pointToStd_zero]
    exact fun h => h8B_ne (pointToStd_inj h)
  have hcslib : cslibTAILoopWith badTaiHashList [] [] 256 0 = some 0 := by
    rw [cslibTAILoopWith]
    dsimp only
    have hmsg : suiteString ++ [encodeToCurveDomainSep] ++ [] ++ [] ++
        [⟨0 % 256, Nat.mod_lt _ (by decide)⟩, domainSepBack] = [0x03, 0x01, 0x00, 0x00] := rfl
    rw [hmsg]
    have htake : (badTaiHashList [0x03, 0x01, 0x00, 0x00]).take 32 = encodePoint order2Point := by
      simp [badTaiHashList, List.take_left' (length_encodePoint order2Point)]
    rw [htake, decodePoint_encodePoint]
    dsimp only
    rw [eight_smul_order2Point]
  have hstd :
      ECVRF_encode_to_curve_try_and_increment badTaiOptions badTaiInterpret [] [] (by decide) =
      some (pointToStd (8 • Ed25519.basePoint)) := by
    refine (tai_eq_some badTaiOptions badTaiInterpret [] []
      (by decide) (pointToStd (8 • Ed25519.basePoint))).mpr ?_
    refine ⟨1, by decide, ?_, ?_⟩
    · unfold taiAttempt
      have h1 : badTaiOptions.int_to_string 1 1 =
          some #v[byteToStd ⟨1 % 256, Nat.mod_lt _ (by decide)⟩] :=
        int_to_string_edwards_one 1 (by decide)
      rw [h1]
      simp only [bind, Option.bind, pure]
      have hlt : (badTaiOptions.suite_string ++ [0x01] ++ [] ++ [] ++
          (#v[byteToStd ⟨1 % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
          [0x00]).length < badTaiOptions.Hash.max := by
        have hss : badTaiOptions.suite_string = [0x03] := edwards_suite_string_eq
        rw [hss]
        change ([0x03, 0x01, byteToStd ⟨1 % 256, Nat.mod_lt _ (by decide)⟩, 0x00] : Standards.Bytes).length < 2 ^ 125
        exact lt_trans (by decide : 4 < 2 ^ 3) (Nat.pow_lt_pow_right (by decide) (by decide))
      rw [dite_eq_left hlt]
      apply congrArg Option.some
      have hss : badTaiOptions.suite_string = [0x03] := edwards_suite_string_eq
      have hne : stdToBytes (badTaiOptions.suite_string ++ [0x01] ++ [] ++ [] ++
          (#v[byteToStd ⟨1 % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
          [0x00]) ≠ [0x03, 0x01, 0x00, 0x00] := by
        rw [hss]; decide
      unfold badTaiInterpret EDWARDS25519_SHA512.interpret_hash_value_as_a_point
      rw [toList_first, badTaiOptions_hash_toList_64, badTaiHashList,
        ite_eq_right_iff.mpr (fun heq => absurd heq hne),
        ← bytesToStd_take, List.take_left' (length_encodePoint Ed25519.basePoint),
        string_to_point_eq, decodePoint_encodePoint]
      simp only [Option.map_some]
      exact (badTai_filter_map Ed25519.basePoint).trans (by simp only [h8B_ne, ↓reduceIte]; rfl)
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      unfold taiAttempt
      have h0 : badTaiOptions.int_to_string 0 1 =
          some #v[byteToStd ⟨0 % 256, Nat.mod_lt _ (by decide)⟩] :=
        int_to_string_edwards_one 0 (by decide)
      rw [h0]
      simp only [bind, Option.bind, pure]
      have hlt : (badTaiOptions.suite_string ++ [0x01] ++ [] ++ [] ++
          (#v[byteToStd ⟨0 % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
          [0x00]).length < badTaiOptions.Hash.max := by
        have hss : badTaiOptions.suite_string = [0x03] := edwards_suite_string_eq
        rw [hss]
        change ([0x03, 0x01, byteToStd ⟨0 % 256, Nat.mod_lt _ (by decide)⟩, 0x00] : Standards.Bytes).length < 2 ^ 125
        exact lt_trans (by decide : 4 < 2 ^ 3) (Nat.pow_lt_pow_right (by decide) (by decide))
      rw [dite_eq_left hlt]
      apply congrArg Option.some
      have hss : badTaiOptions.suite_string = [0x03] := edwards_suite_string_eq
      have heq : stdToBytes (badTaiOptions.suite_string ++ [0x01] ++ [] ++ [] ++
          (#v[byteToStd ⟨0 % 256, Nat.mod_lt _ (by decide)⟩] : Vector Standards.Byte 1).toList ++
          [0x00]) = [0x03, 0x01, 0x00, 0x00] := by
        rw [hss]; decide
      unfold badTaiInterpret EDWARDS25519_SHA512.interpret_hash_value_as_a_point
      rw [toList_first, badTaiOptions_hash_toList_64, badTaiHashList,
        ite_eq_left_iff.mpr (fun hne => absurd heq hne),
        ← bytesToStd_take, List.take_left' (length_encodePoint order2Point),
        string_to_point_eq, decodePoint_encodePoint]
      simp only [Option.map_some]
      exact (badTai_filter_map order2Point).trans (by simp only [eight_smul_order2Point, ↓reduceIte]; rfl)
  exact ⟨hcslib, hstd, h8B_std_ne⟩

/-! ### 6. `ECVRF_prove` (RFC 9381 Section 5.1) -/

private lemma ECVRF_prove_of_encode_none (S : Standards.Rfc9381.ECVRF) (SK : S.SK)
    (alpha : Standards.Bytes)
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) []) alpha = none) :
    ECVRF_prove S SK alpha = some none := by
  unfold ECVRF_prove
  simp only [hH, pure]

private lemma ECVRF_prove_of_encode_some (S : Standards.Rfc9381.ECVRF) (SK : S.SK)
    (alpha : Standards.Bytes) (H : S.Point)
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt (S.PK_string SK) []) alpha = some H)
    (k : Fin S.q)
    (hk : S.ECVRF_nonce_generation SK (S.point_to_string H) (S.short H) = some k)
    (c : ℕ)
    (hc_def : ECVRF_challenge_generation S.toOptions (S.Y SK) H (S.x SK * H) (k.val * S.B)
      (k.val * H) = c)
    (s : ℕ)
    (hs_def : (((k.val : ℤ) + (c : ℤ) * (S.x SK : ℤ)) mod S.q).val = s)
    (c_str : Vector Standards.Byte S.cLen) (s_str : Vector Standards.Byte S.qLen)
    (hc_str : S.int_to_string c S.cLen = some c_str)
    (hs_str : S.int_to_string s S.qLen = some s_str)
    (hlen : (S.point_to_string (S.x SK * H) ++ c_str.toList ++ s_str.toList).length =
      S.ptLen + S.cLen + S.qLen) :
    (ECVRF_prove S SK alpha).map (Option.map Vector.toList) =
      some (some (S.point_to_string (S.x SK * H) ++ c_str.toList ++ s_str.toList)) := by
  unfold ECVRF_prove
  dsimp only
  rw [hH]
  dsimp only
  rw [hk]
  dsimp only [bind, Option.bind]
  rw [hc_def, hs_def, hc_str, hs_str]
  dsimp only
  rw [dite_eq_right (not_not.mpr hlen)]
  rfl

private lemma option_eq_some_of_map_fin_val {q : ℕ} {o : Option (Fin q)} {k : ℕ}
    (hk : k < q) (h : o.map Fin.val = some k) : o = some ⟨k, hk⟩ := by
  cases o with
  | none => cases h
  | some x => exact congrArg Option.some (Fin.ext (Option.some.inj h))

private lemma ecvrfProve_equiv_aux (SK : ECVRF_EDWARDS25519_SHA512_TAI.SK)
    (alpha : List Cslib.Crypto.Byte)
    (hlen : alpha.length + 36 < 2 ^ 125)
    (htai : encodeToCurveTAIPoint (Ed25519.keygen (stdToBytes (SK : Vector Standards.Byte 32).toList)) alpha ≠ some 0) :
    (ECVRF_prove ECVRF_EDWARDS25519_SHA512_TAI SK (bytesToStd alpha)).map
      (Option.map Vector.toList) =
      some ((ecvrfProve (stdToBytes (SK : Vector Standards.Byte 32).toList) alpha).map bytesToStd) := by
  let SKv : Vector Standards.Byte 32 := SK
  set sk := stdToBytes SKv.toList
  set pk := Ed25519.keygen sk
  have hpk_len : pk.length = 32 := Ed25519.length_keygen sk
  have hlen_tai : pk.length + alpha.length + 4 < 2 ^ 125 := by omega
  have hsalt : ECVRF_EDWARDS25519_SHA512_TAI.encode_to_curve_salt
      (ECVRF_EDWARDS25519_SHA512_TAI.PK_string SK) [] = bytesToStd pk := by
    rw [tai_salt_eq]; exact pk_string_eq SKv
  have htai_eq :
      ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve
        (ECVRF_EDWARDS25519_SHA512_TAI.encode_to_curve_salt
          (ECVRF_EDWARDS25519_SHA512_TAI.PK_string SK) [])
        (bytesToStd alpha) =
      (encodeToCurveTAIPoint pk alpha).map taiPoint := by
    rw [hsalt]
    exact tai_encode_to_curve_equiv pk alpha hlen_tai htai
  cases hH : encodeToCurveTAIPoint pk alpha with
  | none =>
    rw [hH] at htai_eq
    rw [ECVRF_prove_of_encode_none ECVRF_EDWARDS25519_SHA512_TAI SK (bytesToStd alpha) htai_eq]
    have hcs : ecvrfProve sk alpha = none := by
      unfold ecvrfProve
      dsimp only
      change (encodeToCurveTAI pk alpha).bind _ = none
      rw [encodeToCurveTAI_eq_map_encodePoint, hH]
      rfl
    rw [hcs]
    rfl
  | some H =>
    rw [hH, Option.map_some] at htai_eq
    set x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
    have hx_eq : ECVRF_EDWARDS25519_SHA512_TAI.x SK = x := by
      rw [tai_x_eq]; exact secretScalar_eq SKv
    have hY_eq : ECVRF_EDWARDS25519_SHA512_TAI.Y SK = taiPoint (x • Ed25519.basePoint) := by
      unfold ECVRF.Y
      rw [hx_eq, tai_mul_B]
    have hpk_eq : pk = encodePoint (x • Ed25519.basePoint) := by
      have hrep := extScalarMulBits_represents
        (clampScalar_lt_two_pow_255 (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)))
        extBasePoint_represents
      unfold pk Ed25519.keygen
      exact encodeExtPoint_eq_encodePoint hrep
    have hHstr : ECVRF_EDWARDS25519_SHA512_TAI.point_to_string (taiPoint H) =
        bytesToStd (encodePoint H) := tai_point_to_string_eq H
    have hGamma_eq : ECVRF_EDWARDS25519_SHA512_TAI.x SK * taiPoint H = taiPoint (x • H) := by
      rw [hx_eq, tai_mul_taiPoint]
    set k := ecvrfNonceGeneration sk (encodePoint H)
    have hk_lt_ell : k < ell25519 := Nat.mod_lt _ ell25519_prime.pos
    have hk_mod : k % ell25519 = k := Nat.mod_eq_of_lt hk_lt_ell
    have hk_lt_253 : k < 2 ^ 253 := lt_trans hk_lt_ell ell25519_lt_two_pow_253
    let kFin : Fin ECVRF_EDWARDS25519_SHA512_TAI.q := ⟨k, by rw [tai_q_eq]; exact hk_lt_ell⟩
    have hkFin_val : kFin.val = k := rfl
    have hnonce_eq :
        ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_nonce_generation SK
          (ECVRF_EDWARDS25519_SHA512_TAI.point_to_string (taiPoint H))
          (ECVRF_EDWARDS25519_SHA512_TAI.short (taiPoint H)) = some kFin := by
      have hn := ecvrfNonceGeneration_suite_equiv SKv
        (ECVRF_EDWARDS25519_SHA512_TAI.point_to_string (taiPoint H))
        (ECVRF_EDWARDS25519_SHA512_TAI.short (taiPoint H))
      have hrhs : ecvrfNonceGeneration (stdToBytes SKv.toList)
          (stdToBytes (ECVRF_EDWARDS25519_SHA512_TAI.point_to_string (taiPoint H))) = k := by
        rw [hHstr, stdToBytes_bytesToStd]
      rw [hrhs] at hn
      exact option_eq_some_of_map_fin_val (by rw [tai_q_eq]; exact hk_lt_ell) hn
    set c := ecvrfChallengeGeneration pk (encodePoint H) (encodePoint (x • H))
      (encodePoint (k • Ed25519.basePoint)) (encodePoint (k • H))
    have hc_eq :
        ECVRF_challenge_generation ECVRF_EDWARDS25519_SHA512_TAI.toOptions
          (ECVRF_EDWARDS25519_SHA512_TAI.Y SK) (taiPoint H)
          (ECVRF_EDWARDS25519_SHA512_TAI.x SK * taiPoint H)
          (kFin.val * ECVRF_EDWARDS25519_SHA512_TAI.B) (kFin.val * taiPoint H) = c := by
      rw [hkFin_val, hY_eq, hGamma_eq, tai_mul_B, tai_mul_taiPoint]
      dsimp only [c]
      rw [hpk_eq]
      exact tai_challenge_generation_equiv (x • Ed25519.basePoint) H (x • H)
        (k • Ed25519.basePoint) (k • H)
    set s := (k + c * x) % ell25519
    have hs_eq :
        (((kFin.val : ℤ) + (c : ℤ) * (ECVRF_EDWARDS25519_SHA512_TAI.x SK : ℤ)) mod
          ECVRF_EDWARDS25519_SHA512_TAI.q).val = s := by
      rw [hkFin_val, hx_eq]
      have hcast : ((k : ℤ) + (c : ℤ) * (x : ℤ)) = ((k + c * x : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, std_mod_nat_val, tai_q_eq]
    have hc_lt : c < 256 ^ 16 := by
      have hpow : (2 : ℕ) ^ 128 = 256 ^ 16 := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul]
      exact lt_of_lt_of_eq (ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _) hpow
    have hs_lt : s < 256 ^ 32 := by
      have hpow : (2 : ℕ) ^ 253 < 256 ^ 32 := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      exact lt_trans (lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253) hpow
    obtain ⟨cv, hcv, hcv_list⟩ := int_to_string_edwards_eq c 16 hc_lt
    obtain ⟨sv, hsv, hsv_list⟩ := int_to_string_edwards_eq s 32 hs_lt
    have hcLen16 : 16 = ECVRF_EDWARDS25519_SHA512_TAI.cLen := by
      have h : ∀ (S : Standards.Rfc9381.Options), S = EDWARDS25519_SHA512 → 16 = S.cLen := by
        rintro S rfl; dsimp only [EDWARDS25519_SHA512]
      exact h _ tai_toOptions_eq
    have hqLen32 : 32 = ECVRF_EDWARDS25519_SHA512_TAI.qLen := by
      have h : ∀ (S : Standards.Rfc9381.Options), S = EDWARDS25519_SHA512 → 32 = S.qLen := by
        rintro S rfl; exact qLen_edwards25519.symm
      exact h _ tai_toOptions_eq
    have hc_str : ECVRF_EDWARDS25519_SHA512_TAI.int_to_string c ECVRF_EDWARDS25519_SHA512_TAI.cLen =
        some (cv.cast hcLen16) := by
      have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512) (h16 : 16 = S.cLen),
          S.int_to_string c S.cLen = some (cv.cast h16) := by
        rintro S rfl h16; exact hcv
      exact h _ tai_toOptions_eq hcLen16
    have hs_str : ECVRF_EDWARDS25519_SHA512_TAI.int_to_string s ECVRF_EDWARDS25519_SHA512_TAI.qLen =
        some (sv.cast hqLen32) := by
      have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512) (h32 : 32 = S.qLen),
          S.int_to_string s S.qLen = some (sv.cast h32) := by
        rintro S rfl h32
        revert hsv h32
        generalize EDWARDS25519_SHA512.qLen = ql
        intro hsv h32
        subst h32
        exact hsv
      exact h _ tai_toOptions_eq hqLen32
    have hpi_bytes :
        ECVRF_EDWARDS25519_SHA512_TAI.point_to_string
            (ECVRF_EDWARDS25519_SHA512_TAI.x SK * taiPoint H) ++
          (cv.cast hcLen16).toList ++ (sv.cast hqLen32).toList =
        bytesToStd (encodePoint (x • H) ++ natToBytesLE 16 c ++ natToBytesLE 32 s) := by
      rw [hGamma_eq, tai_point_to_string_eq, Vector.toList_cast, Vector.toList_cast,
        hcv_list, hsv_list, bytesToStd_append, bytesToStd_append]
    have hpi_len :
        (ECVRF_EDWARDS25519_SHA512_TAI.point_to_string
            (ECVRF_EDWARDS25519_SHA512_TAI.x SK * taiPoint H) ++
          (cv.cast hcLen16).toList ++ (sv.cast hqLen32).toList).length =
        ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
          ECVRF_EDWARDS25519_SHA512_TAI.qLen := by
      rw [hpi_bytes, length_bytesToStd, tai_proofLen_eq_80]
      simp only [List.length_append, length_encodePoint, length_natToBytesLE]
    rw [ECVRF_prove_of_encode_some ECVRF_EDWARDS25519_SHA512_TAI SK (bytesToStd alpha) (taiPoint H)
      htai_eq kFin hnonce_eq c hc_eq s hs_eq (cv.cast hcLen16) (sv.cast hqLen32) hc_str hs_str hpi_len]
    have hcslib_prove : ecvrfProve sk alpha =
        some (encodePoint (x • H) ++ natToBytesLE 16 c ++ natToBytesLE 32 s) := by
      have htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
        rw [encodeToCurveTAI_eq_map_encodePoint, hH]; rfl
      have hG_rep := extScalarMulBits_represents
        (clampScalar_lt_two_pow_255 (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)))
        (extOfAffine_represents H)
      have hU_rep := extScalarMulBits_represents hk_lt_253 extBasePoint_represents
      have hV_rep := extScalarMulBits_represents hk_lt_253 (extOfAffine_represents H)
      have hwith : ecvrfProveWithNonce sk alpha k =
          some (encodePoint (x • H) ++ natToBytesLE 16 c ++ natToBytesLE 32 s) := by
        unfold ecvrfProveWithNonce
        dsimp (config := { iota := false }) only
        rw [show clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) = x from rfl,
          show Ed25519.keygen sk = pk from rfl,
          hk_mod, htaiEnc, Option.bind_some, decodePoint_encodePoint, Option.bind_some,
          encodeExtPoint_eq_encodePoint hG_rep, encodeExtPoint_eq_encodePoint hU_rep,
          encodeExtPoint_eq_encodePoint hV_rep]
      unfold ecvrfProve
      simp only [show Ed25519.keygen sk = pk from rfl, htaiEnc, Option.bind_some]
      exact hwith
    rw [hcslib_prove, Option.map_some, hpi_bytes]

/-- **Exact equivalence of `ecvrfProve` and `Standards.Rfc9381.ECVRF_prove`** for
`ECVRF-EDWARDS25519-SHA512-TAI` on every 32-byte secret key `SK` and message `alpha` in the
FIPS 180-4 SHA-512 domain (`alpha.length + 36 < 2 ^ 125`) for which `encodeToCurveTAIPoint`
does not halt on the identity point (`encodeToCurveTAIPoint (Ed25519.keygen sk) alpha ≠ some 0`). -/
theorem ecvrfProve_equiv (SK : Vector Standards.Byte 32) (alpha : List Cslib.Crypto.Byte)
    (hlen : alpha.length + 36 < 2 ^ 125)
    (htai : encodeToCurveTAIPoint (Ed25519.keygen (stdToBytes SK.toList)) alpha ≠ some 0) :
    (ECVRF_prove ECVRF_EDWARDS25519_SHA512_TAI SK (bytesToStd alpha)).map
      (Option.map Vector.toList) =
      some ((ecvrfProve (stdToBytes SK.toList) alpha).map bytesToStd) :=
  ecvrfProve_equiv_aux SK alpha hlen htai

/-! ### 7. `ECVRF_verify` (RFC 9381 Section 5.3) -/

private lemma ECVRF_verify_false_of_pk_none (S : Standards.Rfc9381.ECVRF)
    (PK alpha : Standards.Bytes) (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen))
    (hY : S.string_to_point PK = none) :
    ECVRF_verify S PK alpha pi false = none := by
  unfold ECVRF_verify
  simp only [hY, bind, Option.bind_none]

private lemma ECVRF_verify_false_of_decode_none (S : Standards.Rfc9381.ECVRF)
    (PK alpha : Standards.Bytes) (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen))
    (Y : S.Point) (hY : S.string_to_point PK = some Y)
    (hdec : ECVRF_decode_proof S.toOptions pi = none) :
    ECVRF_verify S PK alpha pi false = none := by
  unfold ECVRF_verify
  simp only [hY, hdec, Bool.false_eq_true, false_and, ↓reduceIte, bind, Option.bind_some,
    Option.bind_none]

private lemma ECVRF_verify_false_of_encode_none (S : Standards.Rfc9381.ECVRF)
    (PK alpha : Standards.Bytes) (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen))
    (Y Gamma : S.Point) (c s : ℕ) (hY : S.string_to_point PK = some Y)
    (hdec : ECVRF_decode_proof S.toOptions pi = some (Gamma, c, s))
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt PK []) alpha = none) :
    ECVRF_verify S PK alpha pi false = none := by
  unfold ECVRF_verify
  simp only [hY, hdec, hH, Bool.false_eq_true, false_and, ↓reduceIte, bind, Option.bind_some,
    Option.bind_none]

private lemma ECVRF_verify_false_of_all_some (S : Standards.Rfc9381.ECVRF)
    (PK alpha : Standards.Bytes) (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen))
    (Y Gamma H : S.Point) (c s : ℕ) (hY : S.string_to_point PK = some Y)
    (hdec : ECVRF_decode_proof S.toOptions pi = some (Gamma, c, s))
    (hH : S.ECVRF_encode_to_curve (S.encode_to_curve_salt PK []) alpha = some H) :
    ECVRF_verify S PK alpha pi false =
      if c = ECVRF_challenge_generation S.toOptions Y H Gamma (s * S.B - c * Y) (s * H - c * Gamma)
      then ECVRF_proof_to_hash S pi else none := by
  unfold ECVRF_verify
  simp only [hY, hdec, hH, Bool.false_eq_true, false_and, ↓reduceIte, bind, Option.bind_some]

private lemma ECVRF_verify_true_of_invalid_key (S : Standards.Rfc9381.ECVRF)
    (PK alpha : Standards.Bytes) (pi : Vector Standards.Byte (S.ptLen + S.cLen + S.qLen))
    (Y : S.Point) (hY : S.string_to_point PK = some Y)
    (hbad : ECVRF_validate_key S.toOptions Y = false) :
    ECVRF_verify S PK alpha pi true = none := by
  unfold ECVRF_verify
  simp only [hY, hbad, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte, bind,
    Option.bind_some]

/-- **Exact equivalence of `ecvrfVerify` and `Standards.Rfc9381.ECVRF_verify ... (validate_key := false)`**
for `ECVRF-EDWARDS25519-SHA512-TAI` on every public key string `PK_string`, message `alpha`, and
80-byte proof `pi_string` in the FIPS 180-4 SHA-512 domain (`PK_string.length + alpha.length + 4 < 2 ^ 125`)
for which `encodeToCurveTAIPoint` does not halt on the identity point. -/
theorem ecvrfVerify_equiv (PK_string : Standards.Bytes) (alpha : List Cslib.Crypto.Byte)
    (pi_string : Vector Standards.Byte
      (ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
        ECVRF_EDWARDS25519_SHA512_TAI.qLen))
    (hlen : PK_string.length + alpha.length + 4 < 2 ^ 125)
    (htai : encodeToCurveTAIPoint (stdToBytes PK_string) alpha ≠ some 0) :
    (ECVRF_verify ECVRF_EDWARDS25519_SHA512_TAI PK_string (bytesToStd alpha) pi_string false).map
      Vector.toList =
      (ecvrfVerify (stdToBytes PK_string) alpha (stdToBytes pi_string.toList)).map bytesToStd := by
  set pk := stdToBytes PK_string
  set pi := stdToBytes pi_string.toList
  have hpk_std : bytesToStd pk = PK_string := bytesToStd_stdToBytes PK_string
  have hlen_tai : pk.length + alpha.length + 4 < 2 ^ 125 := by
    simpa [pk] using hlen
  have hdecPK : ECVRF_EDWARDS25519_SHA512_TAI.string_to_point PK_string =
      (decodePoint pk).map taiPoint := by
    rw [← hpk_std]; exact tai_string_to_point_eq pk
  cases hY : decodePoint pk with
  | none =>
    rw [hY] at hdecPK
    rw [ECVRF_verify_false_of_pk_none ECVRF_EDWARDS25519_SHA512_TAI PK_string (bytesToStd alpha)
      pi_string hdecPK]
    have hcore : ecvrfVerifyCore pk alpha pi = false := by
      unfold ecvrfVerifyCore
      split_ifs
      · rfl
      · simp only [hY, Option.bind_none, Option.getD_none]
    simp only [ecvrfVerify, hcore, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | some Y =>
    rw [hY, Option.map_some] at hdecPK
    have hpk_enc : encodePoint Y = pk := encodePoint_of_decodePoint_eq_some hY
    have hpk_len : pk.length = 32 := by rw [← hpk_enc, length_encodePoint]
    have hdecStd := tai_decode_proof_equiv pi_string
    cases hdec : ecvrfDecodeProof pi with
    | none =>
      rw [show stdToBytes pi_string.toList = pi from rfl, hdec] at hdecStd
      rw [ECVRF_verify_false_of_decode_none ECVRF_EDWARDS25519_SHA512_TAI PK_string
        (bytesToStd alpha) pi_string (taiPoint Y) hdecPK hdecStd]
      have hcore : ecvrfVerifyCore pk alpha pi = false := by
        unfold ecvrfVerifyCore
        simp only [hpk_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hY,
          Option.bind_some, hdec, Option.bind_none, Option.getD_none]
      simp only [ecvrfVerify, hcore, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    | some triple =>
      rcases triple with ⟨Gamma, c, s⟩
      rw [show stdToBytes pi_string.toList = pi from rfl, hdec, Option.map_some] at hdecStd
      have hc_lt : c < 2 ^ 128 := by
        unfold ecvrfDecodeProof at hdec
        split_ifs at hdec
        cases hG : decodePoint (pi.take 32) with
        | none => rw [hG] at hdec; cases hdec
        | some G' =>
          simp only [hG] at hdec
          split_ifs at hdec
          have hc_eq : c = bytesToNatLE ((pi.drop 32).take 16) :=
            (Prod.mk.inj (Prod.mk.inj (Option.some.inj hdec)).2).1.symm
          rw [hc_eq]
          have hpi_len : pi.length = 80 := by
            rw [length_stdToBytes, Vector.length_toList, tai_proofLen_eq_80]
          have h16 : ((pi.drop 32).take 16).length = 16 := by
            simp only [List.length_take, List.length_drop, hpi_len]; omega
          have hpow := bytesToNatLE_lt_pow ((pi.drop 32).take 16)
          rw [h16] at hpow
          have h256 : (256 : ℕ) ^ 16 = 2 ^ 128 := by
            rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul]
          exact lt_of_lt_of_eq hpow h256
      have hs_lt : s < ell25519 := by
        unfold ecvrfDecodeProof at hdec
        split_ifs at hdec
        cases hG : decodePoint (pi.take 32) with
        | none => rw [hG] at hdec; cases hdec
        | some G' =>
          simp only [hG] at hdec
          split_ifs at hdec with hge
          have hs_eq : s = bytesToNatLE (pi.drop 48) :=
            (Prod.mk.inj (Prod.mk.inj (Option.some.inj hdec)).2).2.symm
          omega
      have hs_253 : s < 2 ^ 253 := lt_trans hs_lt ell25519_lt_two_pow_253
      have hsalt : ECVRF_EDWARDS25519_SHA512_TAI.encode_to_curve_salt PK_string [] =
          bytesToStd pk := by rw [tai_salt_eq]; exact hpk_std.symm
      have htaiStd : ECVRF_EDWARDS25519_SHA512_TAI.ECVRF_encode_to_curve
          (ECVRF_EDWARDS25519_SHA512_TAI.encode_to_curve_salt PK_string []) (bytesToStd alpha) =
          (encodeToCurveTAIPoint pk alpha).map taiPoint := by
        rw [hsalt]; exact tai_encode_to_curve_equiv pk alpha hlen_tai htai
      cases hH : encodeToCurveTAIPoint pk alpha with
      | none =>
        rw [hH] at htaiStd
        rw [ECVRF_verify_false_of_encode_none ECVRF_EDWARDS25519_SHA512_TAI PK_string
          (bytesToStd alpha) pi_string (taiPoint Y) (taiPoint Gamma) c s hdecPK hdecStd htaiStd]
        have hcore : ecvrfVerifyCore pk alpha pi = false := by
          unfold ecvrfVerifyCore
          simp only [hpk_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hY,
            Option.bind_some, hdec, encodeToCurveTAI_eq_map_encodePoint, hH, Option.map_none,
            Option.bind_none, Option.getD_none]
        simp only [ecvrfVerify, hcore, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      | some H =>
        rw [hH, Option.map_some] at htaiStd
        rw [ECVRF_verify_false_of_all_some ECVRF_EDWARDS25519_SHA512_TAI PK_string
          (bytesToStd alpha) pi_string (taiPoint Y) (taiPoint Gamma) (taiPoint H) c s hdecPK
          hdecStd htaiStd]
        have hc'_eq :
            ECVRF_challenge_generation ECVRF_EDWARDS25519_SHA512_TAI.toOptions
              (taiPoint Y) (taiPoint H) (taiPoint Gamma)
              (s * ECVRF_EDWARDS25519_SHA512_TAI.B - c * taiPoint Y)
              (s * taiPoint H - c * taiPoint Gamma) =
            ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma)
              (encodePoint (s • Ed25519.basePoint - c • Y))
              (encodePoint (s • H - c • Gamma)) := by
          rw [tai_mul_B, tai_mul_taiPoint, tai_mul_taiPoint, tai_mul_taiPoint,
            tai_sub_taiPoint, tai_sub_taiPoint, ← hpk_enc]
          exact tai_challenge_generation_equiv Y H Gamma
            (s • Ed25519.basePoint - c • Y) (s • H - c • Gamma)
        have hU_rep := extSub_represents
          (extScalarMulBits_represents hs_253 extBasePoint_represents)
          (extScalarMulBits_represents hc_lt (extOfAffine_represents Y))
        have hV_rep := extSub_represents
          (extScalarMulBits_represents hs_253 (extOfAffine_represents H))
          (extScalarMulBits_represents hc_lt (extOfAffine_represents Gamma))
        have hcore_eq : ecvrfVerifyCore pk alpha pi =
            (c == ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma)
              (encodePoint (s • Ed25519.basePoint - c • Y))
              (encodePoint (s • H - c • Gamma))) := by
          have htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
            rw [encodeToCurveTAI_eq_map_encodePoint, hH]; rfl
          unfold ecvrfVerifyCore
          rw [hpk_len]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hY, Option.bind_some, hdec, Option.bind_some, htaiEnc, Option.bind_some,
            decodePoint_encodePoint, Option.map_some, Option.getD_some,
            encodeExtPoint_eq_encodePoint hU_rep, encodeExtPoint_eq_encodePoint hV_rep]
        rw [hc'_eq]
        by_cases hceq : c = ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma)
            (encodePoint (s • Ed25519.basePoint - c • Y))
            (encodePoint (s • H - c • Gamma))
        · have hcore_t : ecvrfVerifyCore pk alpha pi = true := by
            rw [hcore_eq]; exact beq_iff_eq.mpr hceq
          rw [ite_eq_left hceq, ecvrfVerify, ite_eq_left hcore_t]
          exact ecvrfProofToHash_equiv pi_string
        · have hcore_f : ecvrfVerifyCore pk alpha pi = false := by
            rw [hcore_eq]; exact beq_false_of_ne hceq
          rw [ite_eq_right hceq, ecvrfVerify, ite_eq_right (by rw [hcore_f]; decide)]
          rfl

/-! ### 8. `validate_key = true` vs `validate_key = false` witness (RFC 9381 Section 5.3 / 5.4.5) -/

private lemma tai_validate_key_zero :
    ECVRF_validate_key ECVRF_EDWARDS25519_SHA512_TAI.toOptions (taiPoint 0) = false := by
  have h : ∀ (S : Standards.Rfc9381.Options) (hS : S = EDWARDS25519_SHA512),
      ECVRF_validate_key S (hS ▸ pointToStd 0) = false := by
    rintro S rfl
    unfold ECVRF_validate_key
    have hm : EDWARDS25519_SHA512.cofactor * pointToStd 0 = EDWARDS25519_SHA512.identity := by
      rw [edwards_cofactor_eq, edwards_hmul_eq, ← pointToStd_nsmul, smul_zero, pointToStd_zero]
    rw [hm]
    simp only [↓reduceIte]
  exact h _ tai_toOptions_eq

/-- Concrete witness distinguishing `validate_key = true` from `validate_key = false` in RFC 9381
Section 5.3: for the identity public key `Y = 0` (`PK = encodePoint 0`), `ECVRF_validate_key Y`
returns `false` so `Standards.Rfc9381.ECVRF_verify ... true` rejects EVERY proof, whereas
`ecvrfVerify` (and `Standards.Rfc9381.ECVRF_verify ... false`) accepts the trivial proof
`(Gamma = 0, c = H(pk, H, 0, 0, 0), s = 0)` whenever `encodeToCurveTAIPoint pk alpha = some H`. -/
theorem ecvrfVerify_validate_key_true_rejects_identity (alpha : List Cslib.Crypto.Byte)
    {H : Ed25519Point} (hH : encodeToCurveTAIPoint (encodePoint (0 : Ed25519Point)) alpha = some H) :
    let pk := encodePoint (0 : Ed25519Point)
    let c := ecvrfChallengeGeneration pk (encodePoint H) (encodePoint 0) (encodePoint 0) (encodePoint 0)
    let pi := encodePoint 0 ++ natToBytesLE 16 c ++ natToBytesLE 32 0
    have hlen : (bytesToStd pi).length =
        ECVRF_EDWARDS25519_SHA512_TAI.ptLen + ECVRF_EDWARDS25519_SHA512_TAI.cLen +
          ECVRF_EDWARDS25519_SHA512_TAI.qLen := by
      rw [length_bytesToStd, tai_proofLen_eq_80]
      simp only [pi, List.length_append, length_encodePoint, length_natToBytesLE]
    ECVRF_verify ECVRF_EDWARDS25519_SHA512_TAI (bytesToStd pk) (bytesToStd alpha)
      ⟨(bytesToStd pi).toArray, hlen⟩ true = none ∧
    (ecvrfVerify pk alpha pi).isSome = true := by
  intro pk c pi hlen
  constructor
  · have hdec : ECVRF_EDWARDS25519_SHA512_TAI.string_to_point (bytesToStd pk) = some (taiPoint 0) := by
      rw [tai_string_to_point_eq, decodePoint_encodePoint]
      rfl
    exact ECVRF_verify_true_of_invalid_key ECVRF_EDWARDS25519_SHA512_TAI (bytesToStd pk)
      (bytesToStd alpha) ⟨(bytesToStd pi).toArray, hlen⟩ (taiPoint 0) hdec tai_validate_key_zero
  · have hc_lt : c < 2 ^ 128 := ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _
    have hs_lt : (0 : ℕ) < ell25519 := ell25519_prime.pos
    have hU_rep := extSub_represents
      (extScalarMulBits_represents (lt_trans hs_lt ell25519_lt_two_pow_253) extBasePoint_represents)
      (extScalarMulBits_represents hc_lt (extOfAffine_represents (0 : Ed25519Point)))
    have hV_rep := extSub_represents
      (extScalarMulBits_represents (lt_trans hs_lt ell25519_lt_two_pow_253) (extOfAffine_represents H))
      (extScalarMulBits_represents hc_lt (extOfAffine_represents (0 : Ed25519Point)))
    have hcore : ecvrfVerifyCore pk alpha pi = true := by
      have htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
        rw [encodeToCurveTAI_eq_map_encodePoint, hH]; rfl
      have hdec : ecvrfDecodeProof pi = some (0, c, 0) :=
        ecvrfDecodeProof_mk (0 : Ed25519Point) hc_lt hs_lt
      have hU0 : (0 : ℕ) • Ed25519.basePoint - c • (0 : Ed25519Point) = 0 := by simp
      have hV0 : (0 : ℕ) • H - c • (0 : Ed25519Point) = 0 := by simp
      unfold ecvrfVerifyCore
      rw [show pk.length = 32 from length_encodePoint 0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [show decodePoint pk = some 0 from decodePoint_encodePoint 0, Option.bind_some,
        hdec, Option.bind_some, htaiEnc, Option.bind_some, decodePoint_encodePoint,
        Option.map_some, Option.getD_some, encodeExtPoint_eq_encodePoint hU_rep,
        encodeExtPoint_eq_encodePoint hV_rep, hU0, hV0]
      exact beq_self_eq_true c
    have hdec : ecvrfDecodeProof pi = some (0, c, 0) :=
      ecvrfDecodeProof_mk (0 : Ed25519Point) hc_lt hs_lt
    rw [ecvrfVerify, hcore, ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
      ecvrfProofToHash_of_decode hdec]
    rfl

/-! ### 9. Concrete non-vacuity examples for all preconditions -/

/-- Non-vacuity witness for `encodeToCurveTAIPoint_equiv_of_ne_zero`, `ecvrfProve_equiv`, and
`ecvrfVerify_equiv`: on `SK = 0³²` and `alpha = []`, all domain and non-identity preconditions
hold (`alpha.length + 36 < 2 ^ 125`, `encodeToCurveTAIPoint (keygen SK) [] ≠ some 0`), and both
specifications produce the exact same 80-byte proof and 64-byte VRF hash output. -/
example :
    ∃ (SK : Vector Standards.Byte 32) (alpha : List Cslib.Crypto.Byte),
      alpha.length + 36 < 2 ^ 125 ∧
      encodeToCurveTAIPoint (Ed25519.keygen (stdToBytes SK.toList)) alpha ≠ some 0 ∧
      (ecvrfProve (stdToBytes SK.toList) alpha).isSome = true := by
  let SK : Vector Standards.Byte 32 := Vector.replicate 32 0
  have hsk : stdToBytes SK.toList = counterexampleSK := by decide
  have hboth :
      let v := encodeToCurveTAI (Ed25519.keygen counterexampleSK) []
      v.isSome = true ∧ v ≠ some (encodePoint 0) := by
    decide +kernel
  have hne_pt : encodeToCurveTAIPoint (Ed25519.keygen counterexampleSK) [] ≠ some 0 := by
    intro h
    apply hboth.2
    rw [encodeToCurveTAI_eq_map_encodePoint, h]
    rfl
  have hsome_enc : (encodeToCurveTAI (Ed25519.keygen counterexampleSK) []).isSome = true := hboth.1
  have hsome_pt : ∃ H, encodeToCurveTAIPoint (Ed25519.keygen counterexampleSK) [] = some H := by
    rw [encodeToCurveTAI_eq_map_encodePoint] at hsome_enc
    cases h : encodeToCurveTAIPoint (Ed25519.keygen counterexampleSK) [] with
    | none => simp [h] at hsome_enc
    | some H => exact ⟨H, rfl⟩
  obtain ⟨H, hH⟩ := hsome_pt
  obtain ⟨pi, hpi, _, _⟩ := ecvrfVerify_ecvrfProve hH
  refine ⟨SK, [], by decide, ?_, ?_⟩
  · rwa [hsk]
  · rw [hsk, hpi]; rfl

/-- Non-vacuity witness for `ecvrfVerify_validate_key_true_rejects_identity` on `alpha = []`. -/
example :
    ∃ H, encodeToCurveTAIPoint (encodePoint (0 : Ed25519Point)) [] = some H := by
  have hsome_enc : (encodeToCurveTAI (encodePoint (0 : Ed25519Point)) []).isSome = true := by
    decide +kernel
  rw [encodeToCurveTAI_eq_map_encodePoint] at hsome_enc
  cases h : encodeToCurveTAIPoint (encodePoint (0 : Ed25519Point)) [] with
  | none => simp [h] at hsome_enc
  | some H => exact ⟨H, rfl⟩

end SpecEquiv.Rfc9381Ecvrf
