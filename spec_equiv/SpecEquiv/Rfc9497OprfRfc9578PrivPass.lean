/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger

Equivalence proofs comparing CslibFrontier's RFC 9497 (OPRF/VOPRF/POPRF) and
RFC 9578 (Privacy Pass VOPRF token type 0x0001) specifications against the
normative reference specifications `Standards.Rfc9497` and `Standards.Rfc9578`
(Upstream attribution: Copyright (c) 2026 Anthropic PBC, MIT OR CC0-1.0,
commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Protocol
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat
import CslibFrontier.Crypto.Protocols.PrivacyPass.Spec
import Standards.Basic.Lemmas
import Standards.Rfc9497
import Standards.Rfc9578

namespace SpecEquiv.Rfc9497OprfRfc9578PrivPass

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.OPRF.RFC9497

/-! ## Section 1: Byte, ASCII, and I2OSP/OS2IP Representation Bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToStd (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def stdToByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

/-- Convert a `List Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def bytesToStd (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map byteToStd

/-- Convert `Standards.Bytes` to `List Cslib.Crypto.Byte`. -/
def stdToBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map stdToByte

@[simp] theorem byteToStd_toNat (b : Cslib.Crypto.Byte) :
    (byteToStd b).toNat = b.val := rfl

@[simp] theorem stdToByte_val (b : Standards.Byte) :
    (stdToByte b).val = b.toNat := rfl

@[simp] theorem stdToByte_byteToStd (b : Cslib.Crypto.Byte) :
    stdToByte (byteToStd b) = b := by
  apply Fin.ext
  rfl

@[simp] theorem byteToStd_stdToByte (b : Standards.Byte) :
    byteToStd (stdToByte b) = b := by
  apply BitVec.eq_of_toNat_eq
  rfl

theorem byteToStd_injective : Function.Injective byteToStd :=
  Function.LeftInverse.injective stdToByte_byteToStd

theorem stdToByte_injective : Function.Injective stdToByte :=
  Function.LeftInverse.injective byteToStd_stdToByte

@[simp] theorem stdToBytes_bytesToStd (bs : List Cslib.Crypto.Byte) :
    stdToBytes (bytesToStd bs) = bs := by
  simp [stdToBytes, bytesToStd, Function.comp_def]

@[simp] theorem bytesToStd_stdToBytes (bs : Standards.Bytes) :
    bytesToStd (stdToBytes bs) = bs := by
  simp [stdToBytes, bytesToStd, Function.comp_def]

theorem bytesToStd_injective : Function.Injective bytesToStd :=
  Function.LeftInverse.injective stdToBytes_bytesToStd

theorem stdToBytes_injective : Function.Injective stdToBytes :=
  Function.LeftInverse.injective bytesToStd_stdToBytes

@[simp] theorem bytesToStd_nil : bytesToStd [] = [] := rfl
@[simp] theorem bytesToStd_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    bytesToStd (b :: bs) = byteToStd b :: bytesToStd bs := rfl
@[simp] theorem bytesToStd_append (xs ys : List Cslib.Crypto.Byte) :
    bytesToStd (xs ++ ys) = bytesToStd xs ++ bytesToStd ys := List.map_append
@[simp] theorem bytesToStd_length (bs : List Cslib.Crypto.Byte) :
    (bytesToStd bs).length = bs.length := List.length_map _

@[simp] theorem stdToBytes_nil : stdToBytes [] = [] := rfl
@[simp] theorem stdToBytes_cons (b : Standards.Byte) (bs : Standards.Bytes) :
    stdToBytes (b :: bs) = stdToByte b :: stdToBytes bs := rfl
@[simp] theorem stdToBytes_append (xs ys : Standards.Bytes) :
    stdToBytes (xs ++ ys) = stdToBytes xs ++ stdToBytes ys := List.map_append
@[simp] theorem stdToBytes_length (bs : Standards.Bytes) :
    (stdToBytes bs).length = bs.length := List.length_map _

/-- Exact agreement between `Cslib.Crypto.asciiBytes` and `Standards.Rfc8032.ascii`. -/
@[simp] theorem bytesToStd_asciiBytes (s : String) :
    bytesToStd (Cslib.Crypto.asciiBytes s) = Standards.Rfc8032.ascii s := by
  unfold bytesToStd Cslib.Crypto.asciiBytes Standards.Rfc8032.ascii
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp [byteToStd, BitVec.toNat_ofNat]

/-- Exact agreement between `stdToBytes ∘ Standards.Rfc8032.ascii` and `Cslib.Crypto.asciiBytes`. -/
@[simp] theorem stdToBytes_ascii (s : String) :
    stdToBytes (Standards.Rfc8032.ascii s) = Cslib.Crypto.asciiBytes s := by
  rw [← bytesToStd_asciiBytes, stdToBytes_bytesToStd]

private theorem natOfBytesLE_append_singleton (xs : Standards.Bytes) (b : Standards.Byte) :
    Standards.natOfBytesLE (xs ++ [b]) = Standards.natOfBytesLE xs + 256 ^ xs.length * b.toNat := by
  induction xs with
  | nil => simp [Standards.natOfBytesLE]
  | cons x xs ih =>
    simp only [List.cons_append, Standards.natOfBytesLE, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]
    ring

/-- Exact equivalence between `Cslib.Crypto.os2ip` and `Standards.Rfc8017.OS2IP`. -/
theorem os2ip_eq_OS2IP (bs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.os2ip bs = Standards.Rfc8017.OS2IP (bytesToStd bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Cslib.Crypto.os2ip_cons, Standards.Rfc8017.OS2IP, Standards.natOfBytesBE,
      bytesToStd_cons, List.reverse_cons, natOfBytesLE_append_singleton, List.length_reverse,
      bytesToStd_length, byteToStd_toNat] at ih ⊢
    rw [ih]
    ring

/-- Exact equivalence of `Standards.natOfBytesBE` with `Cslib.Crypto.os2ip ∘ stdToBytes`. -/
theorem natOfBytesBE_eq_os2ip (bs : Standards.Bytes) :
    Standards.natOfBytesBE bs = Cslib.Crypto.os2ip (stdToBytes bs) := by
  simpa [Standards.Rfc8017.OS2IP] using (os2ip_eq_OS2IP (stdToBytes bs)).symm

private theorem natOfBytesBE_bytesBE {n : ℕ} (x : BitVec (8 * n)) :
    Standards.natOfBytesBE (Standards.bytesBE x).toList = x.toNat := by
  rw [← Standards.natOfBitsMsb_bitsOfBytesMsb, Standards.bitsOfBytesMsb_bytesBE]
  simp only [Standards.natOfBitsMsb, Standards.bitsMsb, Vector.toList_reverse, List.reverse_reverse,
    Standards.natOfBitsLsb_bitsLsb]

/-- Exact equivalence between `Cslib.Crypto.i2osp` and `Standards.Rfc8017.I2OSP`
(modulo argument order and `List Byte` vs `Vector Byte`). -/
theorem i2osp_eq_I2OSP (len x : ℕ) :
    (Cslib.Crypto.i2osp len x).map bytesToStd =
      (Standards.Rfc8017.I2OSP x len).map Vector.toList := by
  unfold Standards.Rfc8017.I2OSP
  by_cases h : x ≥ 256 ^ len
  · have hnone : Cslib.Crypto.i2osp len x = none := Cslib.Crypto.i2osp_eq_none_iff.mpr h
    simp [h, hnone]
  · have hlt : x < 256 ^ len := Nat.lt_of_not_ge h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hlt)
    simp only [hbs, h, ↓reduceDIte, Option.map_some, Option.some.injEq]
    have hlen1 : bs.length = len := Cslib.Crypto.i2osp_length hbs
    have hlen2 : (stdToBytes (Standards.bytesBE (BitVec.ofNatLT x
        (by rw [Nat.pow_mul]; exact hlt))).toList).length = len := by
      simp
    have hos1 : Cslib.Crypto.os2ip bs = x := Cslib.Crypto.os2ip_i2osp hbs
    have hos2 : Cslib.Crypto.os2ip (stdToBytes (Standards.bytesBE (BitVec.ofNatLT x
        (by rw [Nat.pow_mul]; exact hlt))).toList) = x := by
      rw [← natOfBytesBE_eq_os2ip, natOfBytesBE_bytesBE]
      rfl
    have heq : bs = stdToBytes (Standards.bytesBE (BitVec.ofNatLT x
        (by rw [Nat.pow_mul]; exact hlt))).toList :=
      Cslib.Crypto.os2ip_injective_of_length_eq (hlen1.trans hlen2.symm) (hos1.trans hos2.symm)
    rw [heq, bytesToStd_stdToBytes]

/-- Exact equivalence of `I2OSP` and `i2osp` in `List` form on `x < 256 ^ len`. -/
theorem I2OSP_toList_of_i2osp {len x : ℕ} {bs : List Cslib.Crypto.Byte}
    (h : Cslib.Crypto.i2osp len x = some bs) :
    ∃ v : Vector Standards.Byte len,
      Standards.Rfc8017.I2OSP x len = some v ∧ v.toList = bytesToStd bs := by
  have heq := i2osp_eq_I2OSP len x
  rw [h] at heq
  cases hstd : Standards.Rfc8017.I2OSP x len with
  | none => simp [hstd] at heq
  | some v =>
    simp only [hstd, Option.map_some, Option.some.injEq] at heq
    exact ⟨v, rfl, heq.symm⟩

/-! ## Section 2: RFC 9497 Wire Framing, Modes, DSTs, Ciphersuites, and Transcripts -/

/-- Exact agreement of RFC 9497 mode bytes (`Table 1`). -/
theorem rfc9497_modes_eq :
    byteToStd Wire.modeOPRF = Standards.Rfc9497.modeOPRF ∧
    byteToStd Wire.modeVOPRF = Standards.Rfc9497.modeVOPRF ∧
    byteToStd Wire.modePOPRF = Standards.Rfc9497.modePOPRF := by
  decide

/-- Exact agreement of `Mode.toByte` with `Standards.Rfc9497` mode constants. -/
theorem rfc9497_modeToByte_eq :
    byteToStd Mode.oprf.toByte = Standards.Rfc9497.modeOPRF ∧
    byteToStd Mode.voprf.toByte = Standards.Rfc9497.modeVOPRF ∧
    byteToStd Mode.poprf.toByte = Standards.Rfc9497.modePOPRF := by
  decide

/-- Exact equivalence of `Wire.createContextString` and `Standards.Rfc9497.CreateContextString`
(`RFC 9497 Section 3.1`). -/
theorem rfc9497_createContextString_eq (modeByte : Cslib.Crypto.Byte)
    (suiteID : List Cslib.Crypto.Byte) :
    bytesToStd (Wire.createContextString modeByte suiteID) =
      Standards.Rfc9497.CreateContextString (byteToStd modeByte) (bytesToStd suiteID) := by
  simp [Wire.createContextString, Standards.Rfc9497.CreateContextString]

/-- Exact equivalence of all four standalone RFC 9497 domain separation tags. -/
theorem rfc9497_dsts_eq (modeByte : Cslib.Crypto.Byte) (suiteID : List Cslib.Crypto.Byte) :
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd modeByte) (bytesToStd suiteID)
    bytesToStd (Wire.hashToGroupDST modeByte suiteID) = Standards.Rfc8032.ascii "HashToGroup-" ++ ctx ∧
    bytesToStd (Wire.hashToScalarDST modeByte suiteID) = Standards.Rfc8032.ascii "HashToScalar-" ++ ctx ∧
    bytesToStd (Wire.deriveKeyPairDST modeByte suiteID) = Standards.Rfc8032.ascii "DeriveKeyPair" ++ ctx ∧
    bytesToStd (Wire.seedDST modeByte suiteID) = Standards.Rfc8032.ascii "Seed-" ++ ctx := by
  simp [Wire.hashToGroupDST, Wire.hashToScalarDST, Wire.deriveKeyPairDST, Wire.seedDST,
    Wire.dst, Wire.DomainTag.prefixBytes, rfc9497_createContextString_eq]

/-- Exact agreement of all five RFC 9497 ciphersuite parameter records (`Sections 4.1-4.5`):
`identifier`, `Ne`, `Ns`, and `Nh`. -/
theorem rfc9497_ciphersuite_params_eq :
    (bytesToStd Wire.ristretto255Sha512.suiteIDBytes = Standards.Rfc9497.ristretto255.suite.identifier ∧
      Wire.ristretto255Sha512.Ne = Standards.Rfc9497.ristretto255.suite.Ne ∧
      Wire.ristretto255Sha512.Ns = Standards.Rfc9497.ristretto255.suite.Ns ∧
      Wire.ristretto255Sha512.Nh = Standards.Rfc9497.ristretto255.suite.Nh) ∧
    (bytesToStd Wire.decaf448Shake256.suiteIDBytes = Standards.Rfc9497.decaf448.suite.identifier ∧
      Wire.decaf448Shake256.Ne = Standards.Rfc9497.decaf448.suite.Ne ∧
      Wire.decaf448Shake256.Ns = Standards.Rfc9497.decaf448.suite.Ns ∧
      Wire.decaf448Shake256.Nh = Standards.Rfc9497.decaf448.suite.Nh) ∧
    (bytesToStd Wire.p256Sha256.suiteIDBytes = Standards.Rfc9497.P256.suite.identifier ∧
      Wire.p256Sha256.Ne = Standards.Rfc9497.P256.suite.Ne ∧
      Wire.p256Sha256.Ns = Standards.Rfc9497.P256.suite.Ns ∧
      Wire.p256Sha256.Nh = Standards.Rfc9497.P256.suite.Nh) ∧
    (bytesToStd Wire.p384Sha384.suiteIDBytes = Standards.Rfc9497.P384.suite.identifier ∧
      Wire.p384Sha384.Ne = Standards.Rfc9497.P384.suite.Ne ∧
      Wire.p384Sha384.Ns = Standards.Rfc9497.P384.suite.Ns ∧
      Wire.p384Sha384.Nh = Standards.Rfc9497.P384.suite.Nh) ∧
    (bytesToStd Wire.p521Sha512.suiteIDBytes = Standards.Rfc9497.P521.suite.identifier ∧
      Wire.p521Sha512.Ne = Standards.Rfc9497.P521.suite.Ne ∧
      Wire.p521Sha512.Ns = Standards.Rfc9497.P521.suite.Ns ∧
      Wire.p521Sha512.Nh = Standards.Rfc9497.P521.suite.Nh) := by
  simp only [Wire.CiphersuiteParams.suiteIDBytes, bytesToStd_asciiBytes,
    Wire.ristretto255Sha512, Wire.decaf448Shake256, Wire.p256Sha256, Wire.p384Sha384, Wire.p521Sha512,
    Standards.Rfc9497.ristretto255.suite, Standards.Rfc9497.decaf448.suite,
    Standards.Rfc9497.P256.suite, Standards.Rfc9497.P384.suite, Standards.Rfc9497.P521.suite,
    Standards.Rfc9497.weierstrassSuite, Standards.Fips180.SHA256.bytes,
    Standards.Fips180.SHA384.bytes, Standards.Fips180.SHA512.bytes]
  decide

/-- Helper: 2-byte length-prefixed encoding matches `I2OSP x.length 2 ++ x`. -/
theorem rfc9497_lenPrefixed_eq (bs : List Cslib.Crypto.Byte) :
    (Wire.lenPrefixed bs).map bytesToStd =
      (Standards.Rfc8017.I2OSP (bytesToStd bs).length 2).map (fun v => v.toList ++ bytesToStd bs) := by
  unfold Wire.lenPrefixed
  rw [bytesToStd_length]
  have h := i2osp_eq_I2OSP 2 bs.length
  cases hi : Cslib.Crypto.i2osp 2 bs.length with
  | none =>
    rw [hi] at h
    cases hstd : Standards.Rfc8017.I2OSP bs.length 2 with
    | none => simp
    | some v => simp [hstd] at h
  | some hdr =>
    obtain ⟨v, hstd, hv⟩ := I2OSP_toList_of_i2osp hi
    simp [hstd, hv]

private theorem option_map_eq_bind {α β : Type} (o : Option α) (f : α → β) :
    o.map f = o >>= (fun a => some (f a)) := by
  cases o <;> rfl

private theorem lenPrefixed_bind_eq (bs : List Cslib.Crypto.Byte)
    (f : List Cslib.Crypto.Byte → Option Standards.Bytes)
    (g : Vector Standards.Byte 2 → Option Standards.Bytes)
    (hfg : ∀ (p : List Cslib.Crypto.Byte) (v : Vector Standards.Byte 2),
      bytesToStd p = v.toList ++ bytesToStd bs → f p = g v) :
    (Wire.lenPrefixed bs >>= f) =
      (Standards.Rfc8017.I2OSP bs.length 2 >>= g) := by
  have h := rfc9497_lenPrefixed_eq bs
  rw [bytesToStd_length] at h
  cases hp : Wire.lenPrefixed bs with
  | none =>
    rw [hp] at h
    cases hi : Standards.Rfc8017.I2OSP bs.length 2 with
    | none => rfl
    | some v => simp [hi] at h
  | some p =>
    rw [hp] at h
    cases hi : Standards.Rfc8017.I2OSP bs.length 2 with
    | none => simp [hi] at h
    | some v =>
      simp only [hi, Option.map_some, Option.some.injEq] at h
      simpa using hfg p v h

private theorem i2osp_bind_eq (len x : ℕ)
    (f : List Cslib.Crypto.Byte → Option Standards.Bytes)
    (g : Vector Standards.Byte len → Option Standards.Bytes)
    (hfg : ∀ (p : List Cslib.Crypto.Byte) (v : Vector Standards.Byte len),
      bytesToStd p = v.toList → f p = g v) :
    (Cslib.Crypto.i2osp len x >>= f) =
      (Standards.Rfc8017.I2OSP x len >>= g) := by
  have h := i2osp_eq_I2OSP len x
  cases hp : Cslib.Crypto.i2osp len x with
  | none =>
    rw [hp] at h
    cases hi : Standards.Rfc8017.I2OSP x len with
    | none => rfl
    | some v => simp [hi] at h
  | some p =>
    rw [hp] at h
    cases hi : Standards.Rfc8017.I2OSP x len with
    | none => simp [hi] at h
    | some v =>
      simp only [hi, Option.map_some, Option.some.injEq] at h
      simpa using hfg p v h

/-- Exact equivalence of `Wire.framedInfo` with `Standards.Rfc9497` POPRF `framedInfo`. -/
theorem rfc9497_framedInfo_eq (info : List Cslib.Crypto.Byte) :
    (Wire.framedInfo info).map bytesToStd =
      (do
        let l ← Standards.Rfc8017.I2OSP (bytesToStd info).length 2
        pure (Standards.Rfc8032.ascii "Info" ++ l.toList ++ bytesToStd info)) := by
  unfold Wire.framedInfo
  simp only [bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind, Option.bind_assoc,
    Option.bind_some]
  exact lenPrefixed_bind_eq info _ _ fun p v hv => by
    simp [hv, List.append_assoc]

/-- Exact equivalence of `Wire.deriveKeyPairInput` with `Standards.Rfc9497.deriveKeyPair` input. -/
theorem rfc9497_deriveKeyPairInput_eq (seed info : List Cslib.Crypto.Byte)
    (counter : Cslib.Crypto.Byte) :
    (Wire.deriveKeyPairInput seed info counter).map bytesToStd =
      (do
        let l ← Standards.Rfc8017.I2OSP (bytesToStd info).length 2
        let c ← Standards.Rfc8017.I2OSP counter.val 1
        pure (bytesToStd seed ++ l.toList ++ bytesToStd info ++ c.toList)) := by
  unfold Wire.deriveKeyPairInput
  have hc_i2osp : Cslib.Crypto.i2osp 1 counter.val = some [counter] := by
    simpa [Cslib.Crypto.os2ip] using Cslib.Crypto.i2osp_os2ip [counter]
  obtain ⟨vc, hvc, hvcList⟩ := I2OSP_toList_of_i2osp hc_i2osp
  simp only [bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind, Option.bind_assoc,
    Option.bind_some]
  exact lenPrefixed_bind_eq info _ _ fun p v hv => by
    simp [hvc, hvcList, hv, List.append_assoc]

/-- Exact equivalence of `Wire.finalizeInput` with `Standards.Rfc9497.OPRF.Finalize` transcript. -/
theorem rfc9497_finalizeInput_eq (input unblinded : List Cslib.Crypto.Byte) :
    (Wire.finalizeInput input unblinded).map bytesToStd =
      (do
        let l1 ← Standards.Rfc8017.I2OSP (bytesToStd input).length 2
        let l2 ← Standards.Rfc8017.I2OSP (bytesToStd unblinded).length 2
        pure (l1.toList ++ bytesToStd input ++ l2.toList ++ bytesToStd unblinded ++
          Standards.Rfc8032.ascii "Finalize")) := by
  unfold Wire.finalizeInput
  simp only [Wire.frameFields, bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]
  refine lenPrefixed_bind_eq input _ _ fun p1 v1 hv1 => ?_
  refine lenPrefixed_bind_eq unblinded _ _ fun p2 v2 hv2 => ?_
  simp [hv1, hv2, List.append_assoc]

/-- Exact equivalence of `Wire.poprfFinalizeInput` with `Standards.Rfc9497.POPRF.unblind` transcript. -/
theorem rfc9497_poprfFinalizeInput_eq (input info unblinded : List Cslib.Crypto.Byte) :
    (Wire.poprfFinalizeInput input info unblinded).map bytesToStd =
      (do
        let l1 ← Standards.Rfc8017.I2OSP (bytesToStd input).length 2
        let l2 ← Standards.Rfc8017.I2OSP (bytesToStd info).length 2
        let l3 ← Standards.Rfc8017.I2OSP (bytesToStd unblinded).length 2
        pure (l1.toList ++ bytesToStd input ++ l2.toList ++ bytesToStd info ++
          l3.toList ++ bytesToStd unblinded ++ Standards.Rfc8032.ascii "Finalize")) := by
  unfold Wire.poprfFinalizeInput
  simp only [Wire.frameFields, bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]
  refine lenPrefixed_bind_eq input _ _ fun p1 v1 hv1 => ?_
  refine lenPrefixed_bind_eq info _ _ fun p2 v2 hv2 => ?_
  refine lenPrefixed_bind_eq unblinded _ _ fun p3 v3 hv3 => ?_
  simp [hv1, hv2, hv3, List.append_assoc]

/-- Exact equivalence of `Wire.seedInput` with `Standards.Rfc9497.ComputeComposites` `seedTranscript`. -/
theorem rfc9497_seedInput_eq (pkS : List Cslib.Crypto.Byte) (modeByte : Cslib.Crypto.Byte)
    (suiteID : List Cslib.Crypto.Byte) :
    let seedDST := Standards.Rfc8032.ascii "Seed-" ++
      Standards.Rfc9497.CreateContextString (byteToStd modeByte) (bytesToStd suiteID)
    (Wire.seedInput pkS modeByte suiteID).map bytesToStd =
      (do
        let l1 ← Standards.Rfc8017.I2OSP (bytesToStd pkS).length 2
        let l2 ← Standards.Rfc8017.I2OSP seedDST.length 2
        pure (l1.toList ++ bytesToStd pkS ++ l2.toList ++ seedDST)) := by
  intro seedDST
  unfold Wire.seedInput
  have hdst : bytesToStd (Wire.seedDST modeByte suiteID) = seedDST :=
    (rfc9497_dsts_eq modeByte suiteID).2.2.2
  rw [bytesToStd_length, ← hdst, bytesToStd_length]
  simp only [Wire.frameFields, option_map_eq_bind, Option.bind_eq_bind, Option.pure_def,
    Option.bind_assoc, Option.bind_some]
  refine lenPrefixed_bind_eq pkS _ _ fun p1 v1 hv1 => ?_
  refine lenPrefixed_bind_eq (Wire.seedDST modeByte suiteID) _ _ fun p2 v2 hv2 => ?_
  simp [hv1, hv2, hdst, List.append_assoc]

/-- Exact equivalence of `Wire.compositeInput` with `Standards.Rfc9497.ComputeComposites`
`compositeTranscript`. -/
theorem rfc9497_compositeInput_eq (seed : List Cslib.Crypto.Byte) (index : ℕ)
    (mi zi : List Cslib.Crypto.Byte) :
    (Wire.compositeInput seed index mi zi).map bytesToStd =
      (do
        let ls ← Standards.Rfc8017.I2OSP (bytesToStd seed).length 2
        let li ← Standards.Rfc8017.I2OSP index 2
        let lm ← Standards.Rfc8017.I2OSP (bytesToStd mi).length 2
        let lz ← Standards.Rfc8017.I2OSP (bytesToStd zi).length 2
        pure (ls.toList ++ bytesToStd seed ++ li.toList ++
          lm.toList ++ bytesToStd mi ++ lz.toList ++ bytesToStd zi ++
          Standards.Rfc8032.ascii "Composite")) := by
  unfold Wire.compositeInput
  simp only [Wire.frameFields, bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]
  refine lenPrefixed_bind_eq seed _ _ fun ps vs hvs => ?_
  refine i2osp_bind_eq 2 index _ _ fun pi vi hvi => ?_
  refine lenPrefixed_bind_eq mi _ _ fun pm vm hvm => ?_
  refine lenPrefixed_bind_eq zi _ _ fun pz vz hvz => ?_
  simp [hvs, hvi, hvm, hvz, List.append_assoc]

/-- Exact equivalence of `Wire.challengeInput` with `Standards.Rfc9497.GenerateProof`/`VerifyProof`
`challengeTranscript`. -/
theorem rfc9497_challengeInput_eq (bm a0 a1 a2 a3 : List Cslib.Crypto.Byte) :
    (Wire.challengeInput bm a0 a1 a2 a3).map bytesToStd =
      (do
        let lb ← Standards.Rfc8017.I2OSP (bytesToStd bm).length 2
        let l0 ← Standards.Rfc8017.I2OSP (bytesToStd a0).length 2
        let l1 ← Standards.Rfc8017.I2OSP (bytesToStd a1).length 2
        let l2 ← Standards.Rfc8017.I2OSP (bytesToStd a2).length 2
        let l3 ← Standards.Rfc8017.I2OSP (bytesToStd a3).length 2
        pure (lb.toList ++ bytesToStd bm ++ l0.toList ++ bytesToStd a0 ++
          l1.toList ++ bytesToStd a1 ++ l2.toList ++ bytesToStd a2 ++
          l3.toList ++ bytesToStd a3 ++ Standards.Rfc8032.ascii "Challenge")) := by
  unfold Wire.challengeInput
  simp only [Wire.frameFields, bytesToStd_length, option_map_eq_bind, Option.bind_eq_bind,
    Option.pure_def, Option.bind_assoc, Option.bind_some]
  refine lenPrefixed_bind_eq bm _ _ fun pb vb hvb => ?_
  refine lenPrefixed_bind_eq a0 _ _ fun p0 v0 hv0 => ?_
  refine lenPrefixed_bind_eq a1 _ _ fun p1 v1 hv1 => ?_
  refine lenPrefixed_bind_eq a2 _ _ fun p2 v2 hv2 => ?_
  refine lenPrefixed_bind_eq a3 _ _ fun p3 v3 hv3 => ?_
  simp [hvb, hv0, hv1, hv2, hv3, List.append_assoc]

/-! ## Section 3: Scalar (`ZMod q` ↔ `Standards.GF q`) and Parameterized Group Bridge -/

/-- Convert a `ZMod q` scalar to `Standards.GF q` (`Fin q`). -/
def scalarToStd {q : ℕ} [NeZero q] (x : ZMod q) : Standards.GF q :=
  ⟨x.val, ZMod.val_lt x⟩

/-- Convert a `Standards.GF q` (`Fin q`) scalar to `ZMod q`. -/
def stdToScalar {q : ℕ} [NeZero q] (x : Standards.GF q) : ZMod q :=
  (x.val : ZMod q)

@[simp] theorem scalarToStd_val {q : ℕ} [NeZero q] (x : ZMod q) :
    (scalarToStd x).val = x.val := rfl

@[simp] theorem finVal_scalarToStd {q : ℕ} [NeZero q] (x : ZMod q) :
    Fin.val (scalarToStd x) = x.val := rfl

@[simp] theorem stdToScalar_val {q : ℕ} [NeZero q] (x : Standards.GF q) :
    (stdToScalar x).val = x.val := by
  exact ZMod.val_natCast_of_lt x.isLt

@[simp] theorem stdToScalar_scalarToStd {q : ℕ} [NeZero q] (x : ZMod q) :
    stdToScalar (scalarToStd x) = x := by
  simp [stdToScalar, scalarToStd, Standards.GF.val]

@[simp] theorem scalarToStd_stdToScalar {q : ℕ} [NeZero q] (x : Standards.GF q) :
    scalarToStd (stdToScalar x) = x := by
  apply Fin.ext
  exact ZMod.val_natCast_of_lt x.isLt

theorem scalarToStd_injective {q : ℕ} [NeZero q] : Function.Injective (@scalarToStd q _) :=
  Function.LeftInverse.injective stdToScalar_scalarToStd

@[simp] theorem scalarToStd_zero {q : ℕ} [NeZero q] :
    scalarToStd (0 : ZMod q) = (0 : Standards.GF q) := by
  apply Fin.ext
  have hpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  change (0 : ZMod q).val = (0 % q)
  simp

@[simp] theorem scalarToStd_one {q : ℕ} [Fact q.Prime] :
    scalarToStd (1 : ZMod q) = (1 : Standards.GF q) := by
  apply Fin.ext
  have hgt : 1 < q := (Fact.out : q.Prime).one_lt
  change (1 : ZMod q).val = 1 % q
  rw [ZMod.val_one, Nat.mod_eq_of_lt hgt]

@[simp] theorem scalarToStd_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    scalarToStd (x + y) = scalarToStd x + scalarToStd y := by
  apply Fin.ext
  change (x + y).val = (x.val + y.val) % q
  exact ZMod.val_add x y

@[simp] theorem scalarToStd_mul {q : ℕ} [NeZero q] (x y : ZMod q) :
    scalarToStd (x * y) = scalarToStd x * scalarToStd y := by
  apply Fin.ext
  change (x * y).val = (x.val * y.val) % q
  exact ZMod.val_mul x y

@[simp] theorem scalarToStd_sub {q : ℕ} [NeZero q] (x y : ZMod q) :
    scalarToStd (x - y) = scalarToStd x - scalarToStd y := by
  apply Fin.ext
  change (x - y).val = ((q - y.val) + x.val) % q
  have h1 : (((q - y.val) + x.val : ℕ) : ZMod q) = x - y := by
    have hle : y.val ≤ q := le_of_lt (ZMod.val_lt y)
    rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_eq_sub]
  rw [← h1, ZMod.val_natCast]

private theorem scalarToStd_pow {q : ℕ} [Fact q.Prime] (x : ZMod q) (k : ℕ) :
    scalarToStd (x ^ k) = (scalarToStd x) ^ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    change scalarToStd (x ^ k) = Standards.iterate (· * ·) 1 (scalarToStd x) k
    rw [Standards.iterate]
    by_cases hk : k = 0
    · subst hk
      simp [scalarToStd_one]
    · simp only [hk, ↓reduceIte]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      have hrec : scalarToStd (x ^ (k / 2)) = Standards.iterate (· * ·) 1 (scalarToStd x) (k / 2) :=
        ih (k / 2) hlt
      by_cases hmod : k % 2 = 0
      · simp only [hmod, ↓reduceIte]
        rw [← hrec, ← scalarToStd_mul, ← pow_add]
        congr 2
        omega
      · simp only [hmod, ↓reduceIte]
        rw [← hrec, ← scalarToStd_mul, ← scalarToStd_mul, ← pow_add, ← pow_succ]
        congr 2
        omega

/-- For any prime `q` and any nonzero `x : ZMod q`, `Standards.GF`'s inversion (`x ^ (q - 2)`)
agrees exactly with `ZMod`'s multiplicative inverse `x⁻¹`. -/
theorem scalarToStd_inv {q : ℕ} [Fact q.Prime] {x : ZMod q} (hx : x ≠ 0) :
    scalarToStd x⁻¹ = (scalarToStd x)⁻¹ := by
  change scalarToStd x⁻¹ = (scalarToStd x) ^ (q - 2)
  rw [← scalarToStd_pow]
  congr 1
  have hprime : q.Prime := Fact.out
  by_cases h2 : q = 2
  · subst h2
    fin_cases x
    · exact absurd rfl hx
    · change (1 : ZMod 2)⁻¹ = (1 : ZMod 2) ^ 0
      rw [inv_one, pow_zero]
  · have hge3 : 3 ≤ q := by
      have := hprime.two_le
      omega
    have hfermat : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    have hmul : x * x ^ (q - 2) = 1 := by
      rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
      exact hfermat
    exact inv_eq_of_mul_eq_one_right hmul

/-- Convert a unit `r : (ZMod S.Order)ˣ` to a `Standards.Rfc9497.Group.RandomScalar` when
`ZMod S.Order` is nontrivial (so every unit is nonzero). -/
def unitToRandomScalar (S : Standards.Rfc9497.Group) [Nontrivial (ZMod S.Order)]
    (r : (ZMod S.Order)ˣ) : S.RandomScalar :=
  ⟨scalarToStd r.val, fun h => by
    have h0 : (r.val : ZMod S.Order) = 0 := by
      apply scalarToStd_injective
      simpa using h
    exact r.ne_zero h0⟩

/-- Convert a `BatchedProof S.Order` to `Standards.Rfc9497.Proof S`. -/
def proofToStd (S : Standards.Rfc9497.Ciphersuite) (p : BatchedProof S.Order) :
    Standards.Rfc9497.Proof S :=
  (scalarToStd p.c, scalarToStd p.s)

/-- Parameterized prime-order group bridge from an additive `ZMod S.Order`-module `(G, g)`
into a `Standards.Rfc9497.Group` `S`. -/
structure GroupBridge (S : Standards.Rfc9497.Group) (G : Type)
    [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] (g : G) where
  toStd : G → S.Element
  toStd_zero : toStd 0 = S.Identity
  toStd_gen : toStd g = S.Generator
  toStd_add : ∀ x y : G, toStd (x + y) = S.add (toStd x) (toStd y)
  toStd_smul : ∀ (k : ZMod S.Order) (x : G), toStd (k • x) = S.mul (scalarToStd k) (toStd x)
  equal_iff : ∀ x y : G, S.equal (toStd x) (toStd y) = decide (x = y)

namespace GroupBridge

theorem toStd_injective {S : Standards.Rfc9497.Group} {G : Type}
    [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    (B : GroupBridge S G g) : Function.Injective B.toStd := by
  intro x y h
  have heq := B.equal_iff x y
  rw [h, B.equal_iff y y] at heq
  simpa using heq.symm

theorem toStd_scalarMultGen {S : Standards.Rfc9497.Group} {G : Type}
    [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    (B : GroupBridge S G g) (k : ZMod S.Order) :
    B.toStd (k • g) = S.ScalarMultGen (scalarToStd k) := by
  simp [Standards.Rfc9497.Group.ScalarMultGen, B.toStd_smul, B.toStd_gen, HMul.hMul]

end GroupBridge

/-- Hash and serialization compatibility linking a `Standards.Rfc9497.Ciphersuite` `S` and
`contextString` to `DLEQHashes S.Order G`. -/
structure DLEQBridge (S : Standards.Rfc9497.Ciphersuite) (ctx : Standards.Bytes)
    (G : Type) [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] (g : G)
    (hashes : DLEQHashes S.Order G) extends GroupBridge S.toGroup G g where
  ne_lt : S.Ne < 65536
  nh_lt : S.Nh < 65536
  seedDST_lt : (Standards.Rfc8032.ascii "Seed-" ++ ctx).length < 65536
  ser_total : ∀ x : G, ∃ v : Vector Standards.Byte S.Ne, S.SerializeElement (toStd x) = some v
  seed_hash_total : ∀ b : Vector Standards.Byte S.Ne,
    ∃ seed : Vector Standards.Byte S.Nh,
      (do
        let l1 ← Standards.Rfc8017.I2OSP S.Ne 2
        let seedDST := Standards.Rfc8032.ascii "Seed-" ++ ctx
        let l2 ← Standards.Rfc8017.I2OSP seedDST.length 2
        S.Hash (l1.toList ++ b.toList ++ l2.toList ++ seedDST)) = some seed
  weight_eq : ∀ (pk c d : G) (i : ℕ) (_hi : i < 65536)
      (bPk bC bD : Vector Standards.Byte S.Ne) (seed : Vector Standards.Byte S.Nh),
      S.SerializeElement (toStd pk) = some bPk →
      S.SerializeElement (toStd c) = some bC →
      S.SerializeElement (toStd d) = some bD →
      (do
        let l1 ← Standards.Rfc8017.I2OSP S.Ne 2
        let seedDST := Standards.Rfc8032.ascii "Seed-" ++ ctx
        let l2 ← Standards.Rfc8017.I2OSP seedDST.length 2
        S.Hash (l1.toList ++ bPk.toList ++ l2.toList ++ seedDST)) = some seed →
      (do
        let ls ← Standards.Rfc8017.I2OSP S.Nh 2
        let li ← Standards.Rfc8017.I2OSP i 2
        let lc ← Standards.Rfc8017.I2OSP S.Ne 2
        let ld ← Standards.Rfc8017.I2OSP S.Ne 2
        S.HashToScalar ctx (ls.toList ++ seed.toList ++ li.toList ++
          lc.toList ++ bC.toList ++ ld.toList ++ bD.toList ++
          Standards.Rfc8032.ascii "Composite")) =
        some (scalarToStd (hashes.batchWeight pk i c d))
  challenge_eq : ∀ (pk M Z t2 t3 : G)
      (bPk bM bZ b2 b3 : Vector Standards.Byte S.Ne),
      S.SerializeElement (toStd pk) = some bPk →
      S.SerializeElement (toStd M) = some bM →
      S.SerializeElement (toStd Z) = some bZ →
      S.SerializeElement (toStd t2) = some b2 →
      S.SerializeElement (toStd t3) = some b3 →
      (do
        let lb ← Standards.Rfc8017.I2OSP S.Ne 2
        let l0 ← Standards.Rfc8017.I2OSP S.Ne 2
        let l1 ← Standards.Rfc8017.I2OSP S.Ne 2
        let l2 ← Standards.Rfc8017.I2OSP S.Ne 2
        let l3 ← Standards.Rfc8017.I2OSP S.Ne 2
        S.HashToScalar ctx (lb.toList ++ bPk.toList ++ l0.toList ++ bM.toList ++
          l1.toList ++ bZ.toList ++ l2.toList ++ b2.toList ++ l3.toList ++ b3.toList ++
          Standards.Rfc8032.ascii "Challenge")) =
        some (scalarToStd (hashes.challenge pk M Z t2 t3))

/-- Full RFC 9497 OPRF/VOPRF/POPRF bridge extending `DLEQBridge` with `H1`, `H2`, `H2_poprf`, `H3`. -/
structure OPRFBridge (S : Standards.Rfc9497.Ciphersuite) (ctx : Standards.Bytes)
    (G : Type) [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] (g : G)
    (H1 : List Cslib.Crypto.Byte → G)
    (H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte)
    (H2_poprf : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte)
    (H3 : List Cslib.Crypto.Byte → ZMod S.Order)
    (hashes : DLEQHashes S.Order G) extends DLEQBridge S ctx G g hashes where
  h1_eq : ∀ x : Standards.Rfc9497.PrivateInput,
    S.HashToGroup ctx x.val = some (toStd (H1 (stdToBytes x.val)))
  h2_eq : ∀ (input : Standards.Rfc9497.PrivateInput) (N : G) (bN : Vector Standards.Byte S.Ne),
    S.SerializeElement (toStd N) = some bN →
    (do
      let l1 ← Standards.Rfc8017.I2OSP input.val.length 2
      let l2 ← Standards.Rfc8017.I2OSP S.Ne 2
      S.Hash (l1.toList ++ input.val ++ l2.toList ++ bN.toList ++
        Standards.Rfc8032.ascii "Finalize")).map Vector.toList =
      some (bytesToStd (H2 (stdToBytes input.val) N))
  h2_poprf_eq : ∀ (input : Standards.Rfc9497.PrivateInput) (info : Standards.Rfc9497.PublicInput)
      (N : G) (bN : Vector Standards.Byte S.Ne),
    S.SerializeElement (toStd N) = some bN →
    (do
      let l1 ← Standards.Rfc8017.I2OSP input.val.length 2
      let l2 ← Standards.Rfc8017.I2OSP info.val.length 2
      let l3 ← Standards.Rfc8017.I2OSP S.Ne 2
      S.Hash (l1.toList ++ input.val ++ l2.toList ++ info.val ++
        l3.toList ++ bN.toList ++ Standards.Rfc8032.ascii "Finalize")).map Vector.toList =
      some (bytesToStd (H2_poprf (stdToBytes input.val) (stdToBytes info.val) N))
  h3_eq : ∀ info : Standards.Rfc9497.PublicInput,
    (do
      let li ← Standards.Rfc8017.I2OSP info.val.length 2
      S.HashToScalar ctx (Standards.Rfc8032.ascii "Info" ++ li.toList ++ info.val)) =
      some (scalarToStd (H3 (stdToBytes info.val)))

/-! ## Section 4: RFC 9497 Batched DLEQ & Three-Mode Protocol Equivalence -/

private theorem list_sum_finRange_eq_finset_sum {m : ℕ} {G : Type} [AddCommGroup G] (f : Fin m → G) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  have huniv : (Finset.univ : Finset (Fin m)) = ⟨↑(List.finRange m), List.nodup_finRange m⟩ := by
    ext i
    simp only [Finset.mem_univ, true_iff]
    exact List.mem_finRange i
  rw [huniv]
  simp [Finset.sum, Multiset.map_coe]

/-- Helper: `I2OSP x 2` returns `some _` when `x < 65536`. -/
private theorem I2OSP2_exists {x : ℕ} (hx : x < 65536) :
    ∃ v : Vector Standards.Byte 2, Standards.Rfc8017.I2OSP x 2 = some v := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
    ((Cslib.Crypto.i2osp_isSome_iff (len := 2) (n := x)).mpr (by simpa using hx))
  obtain ⟨v, hv, _⟩ := I2OSP_toList_of_i2osp hbs
  exact ⟨v, hv⟩

/-- **RFC 9497 `ComputeComposites` equivalence (`Section 2.2.2`)**: for any nonempty batch
`[NeZero m]` with `m ≤ 65536`, `Standards.Rfc9497.ComputeComposites` agrees identically with
`BatchedDLEQ.computeComposites`. -/
theorem rfc9497_computeComposites_equiv {S : Standards.Rfc9497.Ciphersuite} {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {hashes : DLEQHashes S.Order G} (B : DLEQBridge S ctx G g hashes)
    {m : ℕ} [NeZero m] (hm : m ≤ 65536) (pk : G) (C D : Fin m → G) :
    let stmt : BatchedStatement G := ⟨pk, List.ofFn C, List.ofFn D, by simp⟩
    let comp := computeComposites stmt (hashes.weights stmt)
    Standards.Rfc9497.ComputeComposites S ctx (B.toStd pk)
      (Vector.ofFn (fun i => B.toStd (C i)))
      (Vector.ofFn (fun i => B.toStd (D i))) =
      some (B.toStd comp.M, B.toStd comp.Z) := by
  intro stmt comp
  obtain ⟨bPk, hbPk⟩ := B.ser_total pk
  obtain ⟨vNe, hvNe⟩ := I2OSP2_exists B.ne_lt
  obtain ⟨vNh, hvNh⟩ := I2OSP2_exists B.nh_lt
  obtain ⟨vDst, hvDst⟩ := I2OSP2_exists B.seedDST_lt
  obtain ⟨seed, hseed⟩ := B.seed_hash_total bPk
  have hseedHash : S.Hash (vNe.toList ++ bPk.toList ++ vDst.toList ++
      (Standards.Rfc8032.ascii "Seed-" ++ ctx)) = some seed := by
    simp only [hvNe, hvDst, Option.bind_eq_bind, Option.bind_some] at hseed
    exact hseed
  let Cvec := Vector.ofFn (fun i => B.toStd (C i))
  let Dvec := Vector.ofFn (fun i => B.toStd (D i))
  let step : Fin m → S.Element × S.Element → Option (ForInStep (S.Element × S.Element)) :=
    fun i r => do
      let Ci : Standards.Bytes ← (S.SerializeElement Cvec[i]).bind (fun a => some a.toList)
      let Di : Standards.Bytes ← (S.SerializeElement Dvec[i]).bind (fun a => some a.toList)
      let compositeTranscript :=
        (← Standards.Rfc8017.I2OSP S.Nh 2).toList ++ seed.toList ++
        (← Standards.Rfc8017.I2OSP i.val 2).toList ++
        (← Standards.Rfc8017.I2OSP Ci.length 2).toList ++ Ci ++
        (← Standards.Rfc8017.I2OSP Di.length 2).toList ++ Di ++
        Standards.Rfc8032.ascii "Composite"
      let di ← S.HashToScalar ctx compositeTranscript
      pure (ForInStep.yield (di * Cvec[i] + r.1, di * Dvec[i] + r.2))
  have hstep : ∀ (i : Fin m) (st : G × G),
      step i (B.toStd st.1, B.toStd st.2) =
        some (ForInStep.yield
          (B.toStd (hashes.batchWeight pk i.val (C i) (D i) • C i + st.1),
           B.toStd (hashes.batchWeight pk i.val (C i) (D i) • D i + st.2))) := by
    intro i st
    obtain ⟨bC, hbC⟩ := B.ser_total (C i)
    obtain ⟨bD, hbD⟩ := B.ser_total (D i)
    have hiLt : i.val < 65536 := Nat.lt_of_lt_of_le i.isLt hm
    obtain ⟨vi, hvi⟩ := I2OSP2_exists hiLt
    have hw := B.weight_eq pk (C i) (D i) i.val hiLt bPk bC bD seed hbPk hbC hbD hseed
    have hhs : S.HashToScalar ctx (vNh.toList ++ seed.toList ++ vi.toList ++
        vNe.toList ++ bC.toList ++ vNe.toList ++ bD.toList ++
        Standards.Rfc8032.ascii "Composite") =
        some (scalarToStd (hashes.batchWeight pk i.val (C i) (D i))) := by
      simp only [hvNh, hvi, hvNe, Option.bind_eq_bind, Option.bind_some] at hw
      exact hw
    dsimp only [step, Cvec, Dvec]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hbC, hbD, Option.bind_eq_bind, Option.bind_some,
      Vector.length_toList, hvNh, hvi, hvNe, hhs, Option.pure_def, Option.some.injEq,
      ForInStep.yield.injEq, Prod.mk.injEq]
    constructor
    · rw [B.toStd_add, B.toStd_smul]; rfl
    · rw [B.toStd_add, B.toStd_smul]; rfl
  have hloop : ∀ (L : List (Fin m)) (accM accZ : G),
      forIn L (B.toStd accM, B.toStd accZ) step =
        some (B.toStd (accM + (L.map fun i => hashes.batchWeight pk i.val (C i) (D i) • C i).sum),
              B.toStd (accZ + (L.map fun i => hashes.batchWeight pk i.val (C i) (D i) • D i).sum)) := by
    intro L
    induction L with
    | nil => intro accM accZ; simp
    | cons i L ih =>
      intro accM accZ
      simp only [List.forIn_cons, hstep i (accM, accZ), Option.bind_eq_bind, Option.bind_some]
      rw [ih (hashes.batchWeight pk i.val (C i) (D i) • C i + accM)
        (hashes.batchWeight pk i.val (C i) (D i) • D i + accZ)]
      simp only [List.map_cons, List.sum_cons, Option.some.injEq, Prod.mk.injEq]
      constructor <;> congr 1 <;> abel
  have hmain := hloop (List.finRange m) 0 0
  simp only [B.toStd_zero, zero_add, list_sum_finRange_eq_finset_sum] at hmain
  have hM : (∑ i : Fin m, hashes.batchWeight pk i.val (C i) (D i) • C i) = comp.M := by
    simp only [comp, computeComposites, DLEQHashes.weights, stmt]
    refine (Fintype.sum_equiv (finCongr (List.length_ofFn (f := C))) _ _ fun i => ?_).symm
    simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]; rfl
  have hZ : (∑ i : Fin m, hashes.batchWeight pk i.val (C i) (D i) • D i) = comp.Z := by
    simp only [comp, computeComposites, DLEQHashes.weights, stmt]
    refine (Fintype.sum_equiv (finCongr (List.length_ofFn (f := C))) _ _ fun i => ?_).symm
    simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]; rfl
  rw [hM, hZ] at hmain
  unfold Standards.Rfc9497.ComputeComposites
  simp only [hbPk, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Vector.length_toList,
    hvNe, hvDst, hseedHash]
  change (forIn (List.finRange m) (S.Identity, S.Identity) step).bind (fun __s => some (__s.1, __s.2)) = _
  rw [hmain]
  rfl

/-- **RFC 9497 `ComputeCompositesFast` equivalence (`Section 2.2.1`)**: on any valid batch
(`∀ i, D i = k • C i`) of length `0 < m ≤ 65536`, `Standards.Rfc9497.ComputeCompositesFast`
agrees identically with `BatchedDLEQ.computeComposites`. -/
theorem rfc9497_computeCompositesFast_equiv {S : Standards.Rfc9497.Ciphersuite} {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {hashes : DLEQHashes S.Order G} (B : DLEQBridge S ctx G g hashes)
    {m : ℕ} [NeZero m] (hm : m ≤ 65536) (k : ZMod S.Order) (pk : G) (C D : Fin m → G)
    (hvalid : ∀ i : Fin m, D i = k • C i) :
    let stmt : BatchedStatement G := ⟨pk, List.ofFn C, List.ofFn D, by simp⟩
    let comp := computeComposites stmt (hashes.weights stmt)
    Standards.Rfc9497.ComputeCompositesFast S ctx (scalarToStd k) (B.toStd pk)
      (Vector.ofFn (fun i => B.toStd (C i)))
      (Vector.ofFn (fun i => B.toStd (D i))) =
      some (B.toStd comp.M, B.toStd comp.Z) := by
  intro stmt comp
  obtain ⟨bPk, hbPk⟩ := B.ser_total pk
  obtain ⟨vNe, hvNe⟩ := I2OSP2_exists B.ne_lt
  obtain ⟨vNh, hvNh⟩ := I2OSP2_exists B.nh_lt
  obtain ⟨vDst, hvDst⟩ := I2OSP2_exists B.seedDST_lt
  obtain ⟨seed, hseed⟩ := B.seed_hash_total bPk
  have hseedHash : S.Hash (vNe.toList ++ bPk.toList ++ vDst.toList ++
      (Standards.Rfc8032.ascii "Seed-" ++ ctx)) = some seed := by
    simp only [hvNe, hvDst, Option.bind_eq_bind, Option.bind_some] at hseed
    exact hseed
  let Cvec := Vector.ofFn (fun i => B.toStd (C i))
  let Dvec := Vector.ofFn (fun i => B.toStd (D i))
  let step : Fin m → S.Element → Option (ForInStep S.Element) :=
    fun i r => do
      let Ci : Standards.Bytes ← (S.SerializeElement Cvec[i]).bind (fun a => some a.toList)
      let Di : Standards.Bytes ← (S.SerializeElement Dvec[i]).bind (fun a => some a.toList)
      let compositeTranscript :=
        (← Standards.Rfc8017.I2OSP S.Nh 2).toList ++ seed.toList ++
        (← Standards.Rfc8017.I2OSP i.val 2).toList ++
        (← Standards.Rfc8017.I2OSP Ci.length 2).toList ++ Ci ++
        (← Standards.Rfc8017.I2OSP Di.length 2).toList ++ Di ++
        Standards.Rfc8032.ascii "Composite"
      let di ← S.HashToScalar ctx compositeTranscript
      pure (ForInStep.yield (di * Cvec[i] + r))
  have hstep : ∀ (i : Fin m) (accM : G),
      step i (B.toStd accM) =
        some (ForInStep.yield (B.toStd (hashes.batchWeight pk i.val (C i) (D i) • C i + accM))) := by
    intro i accM
    obtain ⟨bC, hbC⟩ := B.ser_total (C i)
    obtain ⟨bD, hbD⟩ := B.ser_total (D i)
    have hiLt : i.val < 65536 := Nat.lt_of_lt_of_le i.isLt hm
    obtain ⟨vi, hvi⟩ := I2OSP2_exists hiLt
    have hw := B.weight_eq pk (C i) (D i) i.val hiLt bPk bC bD seed hbPk hbC hbD hseed
    have hhs : S.HashToScalar ctx (vNh.toList ++ seed.toList ++ vi.toList ++
        vNe.toList ++ bC.toList ++ vNe.toList ++ bD.toList ++
        Standards.Rfc8032.ascii "Composite") =
        some (scalarToStd (hashes.batchWeight pk i.val (C i) (D i))) := by
      simp only [hvNh, hvi, hvNe, Option.bind_eq_bind, Option.bind_some] at hw
      exact hw
    dsimp only [step, Cvec, Dvec]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hbC, hbD, Option.bind_eq_bind, Option.bind_some,
      Vector.length_toList, hvNh, hvi, hvNe, hhs, Option.pure_def, Option.some.injEq,
      ForInStep.yield.injEq]
    rw [B.toStd_add, B.toStd_smul]; rfl
  have hloop : ∀ (L : List (Fin m)) (accM : G),
      forIn L (B.toStd accM) step =
        some (B.toStd (accM + (L.map fun i => hashes.batchWeight pk i.val (C i) (D i) • C i).sum)) := by
    intro L
    induction L with
    | nil => intro accM; simp
    | cons i L ih =>
      intro accM
      simp only [List.forIn_cons, hstep i accM, Option.bind_eq_bind, Option.bind_some]
      rw [ih (hashes.batchWeight pk i.val (C i) (D i) • C i + accM)]
      simp only [List.map_cons, List.sum_cons, Option.some.injEq]
      congr 1
      abel
  have hmain := hloop (List.finRange m) 0
  simp only [B.toStd_zero, zero_add, list_sum_finRange_eq_finset_sum] at hmain
  have hM : (∑ i : Fin m, hashes.batchWeight pk i.val (C i) (D i) • C i) = comp.M := by
    simp only [comp, computeComposites, DLEQHashes.weights, stmt]
    refine (Fintype.sum_equiv (finCongr (List.length_ofFn (f := C))) _ _ fun i => ?_).symm
    simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]; rfl
  have hZ : k • comp.M = comp.Z := by
    symm
    refine computeComposites_Z_eq_smul_M (stmt := stmt) (sk := k) (fun i => ?_) (hashes.weights stmt)
    have hlt : i.val < m := (List.length_ofFn (f := C)) ▸ i.isLt
    simpa [stmt] using hvalid ⟨i.val, hlt⟩
  rw [hM] at hmain
  unfold Standards.Rfc9497.ComputeCompositesFast
  simp only [hbPk, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Vector.length_toList,
    hvNe, hvDst, hseedHash]
  change (forIn (List.finRange m) S.Identity step).bind (fun M => some (M, scalarToStd k * M)) = _
  rw [hmain]
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [← hZ, B.toStd_smul]
  rfl

/-- **RFC 9497 `GenerateProof` equivalence (`Section 2.2.1`)**: on any valid batch
(`∀ i, D i = k • C i`) of length `0 < m ≤ 65536` and nonzero nonce `r : (ZMod S.Order)ˣ`,
`Standards.Rfc9497.GenerateProof` equals `BatchedDLEQ.generateProof`. -/
theorem rfc9497_generateProof_equiv {S : Standards.Rfc9497.Ciphersuite} [Nontrivial (ZMod S.Order)]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {hashes : DLEQHashes S.Order G} (B : DLEQBridge S ctx G g hashes)
    {m : ℕ} [NeZero m] (hm : m ≤ 65536) (k : ZMod S.Order) (pk : G) (C D : Fin m → G)
    (hvalid : ∀ i : Fin m, D i = k • C i) (r : (ZMod S.Order)ˣ) :
    let stmt : BatchedStatement G := ⟨pk, List.ofFn C, List.ofFn D, by simp⟩
    Standards.Rfc9497.GenerateProof S ctx (scalarToStd k) S.Generator (B.toStd pk)
      (Vector.ofFn (fun i => B.toStd (C i)))
      (Vector.ofFn (fun i => B.toStd (D i)))
      (unitToRandomScalar S.toGroup r) =
      some (proofToStd S (generateProof g hashes.challenge stmt (hashes.weights stmt) k r.val)) := by
  intro stmt
  set comp := computeComposites stmt (hashes.weights stmt)
  have hcomp := rfc9497_computeCompositesFast_equiv B hm k pk C D hvalid
  obtain ⟨bPk, hbPk⟩ := B.ser_total pk
  obtain ⟨bM, hbM⟩ := B.ser_total comp.M
  obtain ⟨bZ, hbZ⟩ := B.ser_total comp.Z
  obtain ⟨b2, hb2⟩ := B.ser_total (r.val • g)
  obtain ⟨b3, hb3⟩ := B.ser_total (r.val • comp.M)
  obtain ⟨vNe, hvNe⟩ := I2OSP2_exists B.ne_lt
  have hch := B.challenge_eq pk comp.M comp.Z (r.val • g) (r.val • comp.M)
    bPk bM bZ b2 b3 hbPk hbM hbZ hb2 hb3
  have hch' : S.HashToScalar ctx (vNe.toList ++ bPk.toList ++ vNe.toList ++ bM.toList ++
      vNe.toList ++ bZ.toList ++ vNe.toList ++ b2.toList ++ vNe.toList ++ b3.toList ++
      Standards.Rfc8032.ascii "Challenge") =
      some (scalarToStd (hashes.challenge pk comp.M comp.Z (r.val • g) (r.val • comp.M))) := by
    simp only [hvNe, Option.bind_eq_bind, Option.bind_some] at hch
    exact hch
  have ht2 : (unitToRandomScalar S.toGroup r).val * S.Generator = B.toStd (r.val • g) := by
    rw [← B.toStd_gen, B.toStd_smul]; rfl
  have ht3 : (unitToRandomScalar S.toGroup r).val * B.toStd comp.M = B.toStd (r.val • comp.M) := by
    rw [B.toStd_smul]; rfl
  unfold Standards.Rfc9497.GenerateProof
  rw [hcomp]
  dsimp only [bind, Option.bind]
  rw [ht2, ht3, hbPk, hbM, hbZ, hb2, hb3]
  simp only [Option.pure_def, Vector.length_toList, hvNe, hch', Option.some.injEq]
  simp only [generateProof, proofToStd, unitToRandomScalar, scalarToStd_sub, scalarToStd_mul]
  rfl

/-- **RFC 9497 `VerifyProof` equivalence (`Section 2.2.2`)**: for any nonempty batch
`0 < m ≤ 65536`, `Standards.Rfc9497.VerifyProof` equals `some (BatchedDLEQ.verifyProof ...)`. -/
theorem rfc9497_verifyProof_equiv {S : Standards.Rfc9497.Ciphersuite} {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {hashes : DLEQHashes S.Order G} (B : DLEQBridge S ctx G g hashes)
    {m : ℕ} [NeZero m] (hm : m ≤ 65536) (pk : G) (C D : Fin m → G) (prf : BatchedProof S.Order) :
    let stmt : BatchedStatement G := ⟨pk, List.ofFn C, List.ofFn D, by simp⟩
    Standards.Rfc9497.VerifyProof S ctx S.Generator (B.toStd pk)
      (Vector.ofFn (fun i => B.toStd (C i)))
      (Vector.ofFn (fun i => B.toStd (D i)))
      (proofToStd S prf) =
      some (verifyProof g hashes.challenge stmt (hashes.weights stmt) prf) := by
  intro stmt
  set comp := computeComposites stmt (hashes.weights stmt)
  set comm := reconstructCommitment g pk comp prf
  have hcomp := rfc9497_computeComposites_equiv B hm pk C D
  obtain ⟨bPk, hbPk⟩ := B.ser_total pk
  obtain ⟨bM, hbM⟩ := B.ser_total comp.M
  obtain ⟨bZ, hbZ⟩ := B.ser_total comp.Z
  obtain ⟨b2, hb2⟩ := B.ser_total comm.t2
  obtain ⟨b3, hb3⟩ := B.ser_total comm.t3
  obtain ⟨vNe, hvNe⟩ := I2OSP2_exists B.ne_lt
  have hch := B.challenge_eq pk comp.M comp.Z comm.t2 comm.t3
    bPk bM bZ b2 b3 hbPk hbM hbZ hb2 hb3
  have hch' : S.HashToScalar ctx (vNe.toList ++ bPk.toList ++ vNe.toList ++ bM.toList ++
      vNe.toList ++ bZ.toList ++ vNe.toList ++ b2.toList ++ vNe.toList ++ b3.toList ++
      Standards.Rfc8032.ascii "Challenge") =
      some (scalarToStd (hashes.challenge pk comp.M comp.Z comm.t2 comm.t3)) := by
    simp only [hvNe, Option.bind_eq_bind, Option.bind_some] at hch
    exact hch
  have ht2 : (proofToStd S prf).2 * S.Generator + (proofToStd S prf).1 * B.toStd pk = B.toStd comm.t2 := by
    simp only [proofToStd, comm, reconstructCommitment, B.toStd_add, B.toStd_smul, B.toStd_gen]
    rfl
  have ht3 : (proofToStd S prf).2 * B.toStd comp.M + (proofToStd S prf).1 * B.toStd comp.Z = B.toStd comm.t3 := by
    simp only [proofToStd, comm, reconstructCommitment, B.toStd_add, B.toStd_smul]
    rfl
  unfold Standards.Rfc9497.VerifyProof
  rw [hcomp]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ht2, ht3, hbPk, hbM, hbZ, hb2, hb3]
  simp only [Option.bind_some, Option.pure_def, Vector.length_toList, hvNe, hch', Option.some.injEq]
  simp only [verifyProof, proofToStd, stmt, comp, comm]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => (scalarToStd_injective h).symm, fun h => congrArg scalarToStd h.symm⟩

/-- **RFC 9497 `OPRF.Blind` / `VOPRF.Blind` equivalence (`Sections 3.3.1-3.3.2`)**. -/
theorem rfc9497_oprf_blind_equiv {S : Standards.Rfc9497.Ciphersuite} [Nontrivial (ZMod S.Order)]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (input : Standards.Rfc9497.PrivateInput) (r : (ZMod S.Order)ˣ) :
    (RFC9497.blind H1 (stdToBytes input.val) r).map (fun b => (unitToRandomScalar S.toGroup r, B.toStd b)) =
      Standards.Rfc9497.OPRF.Blind S ctx input (unitToRandomScalar S.toGroup r) := by
  unfold RFC9497.blind Standards.Rfc9497.OPRF.Blind
  rw [B.h1_eq input]
  have hid : (B.toStd (H1 (stdToBytes input.val)) == S.Identity) = decide (H1 (stdToBytes input.val) = 0) := by
    rw [← B.toStd_zero]
    exact B.equal_iff _ 0
  simp only [Option.bind_eq_bind, Option.bind_some, hid]
  by_cases hx : H1 (stdToBytes input.val) = 0
  · simp only [hx, decide_true, ↓reduceIte, Option.map_none]
    rfl
  · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [Units.smul_def, B.toStd_smul]
    rfl

/-- **RFC 9497 `OPRF.BlindEvaluate` equivalence (`Section 3.3.1`)** under nonzero `blinded ≠ 0`. -/
theorem rfc9497_oprf_blindEvaluate_equiv {S : Standards.Rfc9497.Ciphersuite} {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (sk : ZMod S.Order) {blinded : G} (hblinded : blinded ≠ 0) :
    (RFC9497.blindEvaluate sk blinded).map B.toStd =
      some (Standards.Rfc9497.OPRF.BlindEvaluate S (scalarToStd sk) (B.toStd blinded)) := by
  simp [RFC9497.blindEvaluate, Standards.Rfc9497.OPRF.BlindEvaluate, hblinded, B.toStd_smul, HMul.hMul]

/-- **RFC 9497 `OPRF.Finalize` equivalence (`Section 3.3.1`)** for prime `S.Order` and nonzero
`evaluated ≠ 0`. -/
theorem rfc9497_oprf_finalize_equiv {S : Standards.Rfc9497.Ciphersuite} [Fact S.Order.Prime]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (input : Standards.Rfc9497.PrivateInput) (r : (ZMod S.Order)ˣ)
    {evaluated : G} (heval : evaluated ≠ 0) :
    (RFC9497.finalize H2 (stdToBytes input.val) r evaluated).map bytesToStd =
      (Standards.Rfc9497.OPRF.Finalize S input (unitToRandomScalar S.toGroup r) (B.toStd evaluated)).map
        Vector.toList := by
  unfold RFC9497.finalize Standards.Rfc9497.OPRF.Finalize
  simp only [heval, ↓reduceIte, Option.map_some]
  have hN : S.ScalarInverse (unitToRandomScalar S.toGroup r) (unitToRandomScalar S.toGroup r).2 *
      B.toStd evaluated = B.toStd (r⁻¹ • evaluated) := by
    rw [Units.smul_def, Units.val_inv_eq_inv_val, B.toStd_smul, scalarToStd_inv r.ne_zero]
    rfl
  rw [hN]
  obtain ⟨bN, hbN⟩ := B.ser_total (r⁻¹ • evaluated)
  have h2 := B.h2_eq input (r⁻¹ • evaluated) bN hbN
  rw [hbN]
  simpa [Option.bind_eq_bind, Option.bind_some, Option.map_bind, Vector.length_toList,
    List.append_assoc] using h2.symm

/-- **RFC 9497 `OPRF.Evaluate` / `VOPRF.Evaluate` equivalence (`Sections 3.3.1-3.3.2`)**. -/
theorem rfc9497_oprf_evaluate_equiv {S : Standards.Rfc9497.Ciphersuite} {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (sk : ZMod S.Order) (input : Standards.Rfc9497.PrivateInput) :
    (RFC9497.evaluate H1 H2 sk (stdToBytes input.val)).map bytesToStd =
      (Standards.Rfc9497.OPRF.Evaluate S ctx (scalarToStd sk) input).map Vector.toList := by
  unfold RFC9497.evaluate Standards.Rfc9497.OPRF.Evaluate
  rw [B.h1_eq input]
  have hid : (B.toStd (H1 (stdToBytes input.val)) == S.Identity) = decide (H1 (stdToBytes input.val) = 0) := by
    rw [← B.toStd_zero]; exact B.equal_iff _ 0
  simp only [Option.bind_eq_bind, Option.bind_some, hid]
  by_cases hx : H1 (stdToBytes input.val) = 0
  · simp only [hx, decide_true, ↓reduceIte, Option.map_none]
    rfl
  · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    have hev : scalarToStd sk * B.toStd (H1 (stdToBytes input.val)) =
        B.toStd (sk • H1 (stdToBytes input.val)) := (B.toStd_smul sk _).symm
    rw [hev]
    obtain ⟨bN, hbN⟩ := B.ser_total (sk • H1 (stdToBytes input.val))
    have h2 := B.h2_eq input (sk • H1 (stdToBytes input.val)) bN hbN
    rw [hbN]
    simpa [Option.bind_eq_bind, Option.bind_some, Option.map_bind, Vector.length_toList,
      List.append_assoc] using h2.symm

/-- **RFC 9497 `VOPRF.BlindEvaluate` equivalence (`Section 3.3.2`)** under nonzero `blinded ≠ 0`,
honest public key `pk = sk • g`, and nonzero proof nonce `r : (ZMod S.Order)ˣ`. -/
theorem rfc9497_voprf_blindEvaluate_equiv {S : Standards.Rfc9497.Ciphersuite}
    [Nontrivial (ZMod S.Order)] {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (sk : ZMod S.Order) {blinded : G} (hblinded : blinded ≠ 0) (r : (ZMod S.Order)ˣ) :
    (RFC9497.voprfBlindEvaluate g hashes sk blinded r.val).map
        (fun resp => (B.toStd resp.evaluatedElement, proofToStd S resp.proof)) =
      Standards.Rfc9497.VOPRF.BlindEvaluate S ctx (scalarToStd sk) (B.toStd (sk • g))
        (B.toStd blinded) (unitToRandomScalar S.toGroup r) := by
  unfold RFC9497.voprfBlindEvaluate Standards.Rfc9497.VOPRF.BlindEvaluate
  simp only [hblinded, ↓reduceIte, Option.map_some]
  have hev : scalarToStd sk * B.toStd blinded = B.toStd (sk • blinded) := (B.toStd_smul sk blinded).symm
  rw [hev]
  have hgen := rfc9497_generateProof_equiv B.toDLEQBridge (m := 1) (by decide) sk (sk • g)
    (fun _ => blinded) (fun _ => sk • blinded) (fun _ => rfl) r
  have hvec1 : #v[B.toStd blinded] = Vector.ofFn (fun _ : Fin 1 => B.toStd blinded) := by
    apply Vector.toList_inj.mp; rfl
  have hvec2 : #v[B.toStd (sk • blinded)] = Vector.ofFn (fun _ : Fin 1 => B.toStd (sk • blinded)) := by
    apply Vector.toList_inj.mp; rfl
  rw [hvec1, hvec2, hgen]
  rfl

/-- **RFC 9497 `VOPRF.Finalize` equivalence (`Section 3.3.2`)** for prime `S.Order` under nonzero
`blinded ≠ 0`, `pk ≠ 0`, and `resp.evaluatedElement ≠ 0`. -/
theorem rfc9497_voprf_finalize_equiv {S : Standards.Rfc9497.Ciphersuite} [Fact S.Order.Prime]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (pk : G) (input : Standards.Rfc9497.PrivateInput) (r : (ZMod S.Order)ˣ)
    (blinded : G) (resp : VerifiableEvaluation S.Order G)
    (hblinded : blinded ≠ 0) (hpk : pk ≠ 0) (heval : resp.evaluatedElement ≠ 0) :
    (RFC9497.voprfFinalize g hashes H2 pk (stdToBytes input.val) r blinded resp).map bytesToStd =
      (Standards.Rfc9497.VOPRF.Finalize S ctx input (unitToRandomScalar S.toGroup r)
        (B.toStd resp.evaluatedElement) (B.toStd blinded) (B.toStd pk)
        (proofToStd S resp.proof)).map Vector.toList := by
  unfold RFC9497.voprfFinalize Standards.Rfc9497.VOPRF.Finalize
  have hguard : ¬(blinded = 0 ∨ pk = 0 ∨ resp.evaluatedElement = 0) := by tauto
  simp only [hguard, ↓reduceIte]
  have hver := rfc9497_verifyProof_equiv B.toDLEQBridge (m := 1) (by decide) pk
    (fun _ => blinded) (fun _ => resp.evaluatedElement) resp.proof
  have hvec1 : #v[B.toStd blinded] = Vector.ofFn (fun _ : Fin 1 => B.toStd blinded) := by
    apply Vector.toList_inj.mp; rfl
  have hvec2 : #v[B.toStd resp.evaluatedElement] =
      Vector.ofFn (fun _ : Fin 1 => B.toStd resp.evaluatedElement) := by
    apply Vector.toList_inj.mp; rfl
  rw [hvec1, hvec2, hver]
  have hstmt : (⟨pk, List.ofFn (fun _ : Fin 1 => blinded),
      List.ofFn (fun _ : Fin 1 => resp.evaluatedElement), by simp⟩ : BatchedStatement G) =
      BatchedStatement.singleton pk blinded resp.evaluatedElement := rfl
  rw [hstmt]
  cases hv : verifyProof g hashes.challenge
      (BatchedStatement.singleton pk blinded resp.evaluatedElement)
      (hashes.weights (BatchedStatement.singleton pk blinded resp.evaluatedElement)) resp.proof with
  | false => simp [failure, Alternative.failure]
  | true =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
    exact rfc9497_oprf_finalize_equiv B input r heval

/-- **RFC 9497 `POPRF.BlindEvaluate` equivalence (`Section 3.3.3`)** for prime `S.Order`, nonzero
`blinded ≠ 0`, and nonzero proof nonce `r : (ZMod S.Order)ˣ`. -/
theorem rfc9497_poprf_blindEvaluate_equiv {S : Standards.Rfc9497.Ciphersuite} [Fact S.Order.Prime]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (sk : ZMod S.Order) (info : Standards.Rfc9497.PublicInput)
    {blinded : G} (hblinded : blinded ≠ 0) (r : (ZMod S.Order)ˣ) :
    (RFC9497.poprfBlindEvaluate g hashes H3 sk (stdToBytes info.val) blinded r.val).map
        (fun resp => (B.toStd resp.evaluatedElement, proofToStd S resp.proof)) =
      Standards.Rfc9497.POPRF.BlindEvaluate S ctx (scalarToStd sk) (B.toStd blinded) info
        (unitToRandomScalar S.toGroup r) := by
  unfold RFC9497.poprfBlindEvaluate Standards.Rfc9497.POPRF.BlindEvaluate
  obtain ⟨vi, hvi⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
  have hh3 : S.HashToScalar ctx (Standards.Rfc8032.ascii "Info" ++ vi.toList ++ info.val) =
      some (scalarToStd (H3 (stdToBytes info.val))) := by
    simpa [hvi, Option.bind_eq_bind, Option.bind_some] using B.h3_eq info
  simp only [hvi, Option.bind_eq_bind, Option.bind_some, hh3]
  have htk : scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)) =
      scalarToStd (RFC9497.tweakedKey H3 sk (stdToBytes info.val)) := by
    simp [RFC9497.tweakedKey, scalarToStd_add]
  by_cases h0 : RFC9497.tweakedKey H3 sk (stdToBytes info.val) = 0
  · have h0std : scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)) = 0 := by
      rw [htk, h0, scalarToStd_zero]
    simp only [h0, or_true, ↓reduceIte, h0std, ↓reduceDIte, Option.map_none]
    rfl
  · have h0std : scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)) ≠ 0 := by
      rw [htk]
      intro hc
      exact h0 (scalarToStd_injective (by simpa using hc))
    simp only [hblinded, h0, or_self, ↓reduceIte, h0std, ↓reduceDIte, Option.map_some]
    set tk := RFC9497.tweakedKey H3 sk (stdToBytes info.val)
    have hev : S.ScalarInverse (scalarToStd sk + scalarToStd (H3 (stdToBytes info.val))) h0std *
        B.toStd blinded = B.toStd (tk⁻¹ • blinded) := by
      change (scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)))⁻¹ * B.toStd blinded = _
      rw [htk, B.toStd_smul, scalarToStd_inv h0]
      rfl
    have htpk : S.ScalarMultGen (scalarToStd sk + scalarToStd (H3 (stdToBytes info.val))) =
        B.toStd (tk • g) := by
      rw [htk]
      exact (B.toStd_scalarMultGen tk).symm
    have hgen : Standards.Rfc9497.GenerateProof S ctx
        (scalarToStd sk + scalarToStd (H3 (stdToBytes info.val))) S.Generator (B.toStd (tk • g))
        #v[B.toStd (tk⁻¹ • blinded)] #v[B.toStd blinded] (unitToRandomScalar S.toGroup r) =
        some (proofToStd S (generateProof g hashes.challenge
          (BatchedStatement.singleton (tk • g) (tk⁻¹ • blinded) blinded)
          (hashes.weights (BatchedStatement.singleton (tk • g) (tk⁻¹ • blinded) blinded)) tk r.val)) := by
      have hvec1 : #v[B.toStd (tk⁻¹ • blinded)] =
          Vector.ofFn (fun _ : Fin 1 => B.toStd (tk⁻¹ • blinded)) := by
        apply Vector.toList_inj.mp; rfl
      have hvec2 : #v[B.toStd blinded] = Vector.ofFn (fun _ : Fin 1 => B.toStd blinded) := by
        apply Vector.toList_inj.mp; rfl
      rw [htk, hvec1, hvec2]
      exact rfc9497_generateProof_equiv B.toDLEQBridge (m := 1) (by decide) tk (tk • g)
        (fun _ => tk⁻¹ • blinded) (fun _ => blinded)
        (fun _ => by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]) r
    rw [hev, htpk, hgen]
    rfl

/-- **RFC 9497 `POPRF.Finalize` equivalence (`Section 3.3.3`)** for prime `S.Order` under nonzero
`blinded ≠ 0`, `resp.evaluatedElement ≠ 0`, and `tweakedPublicKey g H3 pk info ≠ 0`. -/
theorem rfc9497_poprf_finalize_equiv {S : Standards.Rfc9497.Ciphersuite} [Fact S.Order.Prime]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (pk : G) (input : Standards.Rfc9497.PrivateInput) (info : Standards.Rfc9497.PublicInput)
    (r : (ZMod S.Order)ˣ) (blinded : G) (resp : VerifiableEvaluation S.Order G)
    (hblinded : blinded ≠ 0) (heval : resp.evaluatedElement ≠ 0)
    (htpk : RFC9497.tweakedPublicKey g H3 pk (stdToBytes info.val) ≠ 0) :
    (RFC9497.poprfFinalize g hashes H2p H3 pk (stdToBytes input.val) (stdToBytes info.val)
        r blinded resp).map bytesToStd =
      (Standards.Rfc9497.POPRF.Finalize S ctx input (unitToRandomScalar S.toGroup r)
        (B.toStd resp.evaluatedElement) (B.toStd blinded) (proofToStd S resp.proof) info
        (B.toStd (RFC9497.tweakedPublicKey g H3 pk (stdToBytes info.val)))).map Vector.toList := by
  unfold RFC9497.poprfFinalize Standards.Rfc9497.POPRF.Finalize Standards.Rfc9497.POPRF.unblind
  set tpk := RFC9497.tweakedPublicKey g H3 pk (stdToBytes info.val)
  have hguard : ¬(blinded = 0 ∨ tpk = 0 ∨ resp.evaluatedElement = 0) := by tauto
  simp only [hguard, ↓reduceIte]
  have hver := rfc9497_verifyProof_equiv B.toDLEQBridge (m := 1) (by decide) tpk
    (fun _ => resp.evaluatedElement) (fun _ => blinded) resp.proof
  have hvec1 : #v[B.toStd resp.evaluatedElement] =
      Vector.ofFn (fun _ : Fin 1 => B.toStd resp.evaluatedElement) := by
    apply Vector.toList_inj.mp; rfl
  have hvec2 : #v[B.toStd blinded] = Vector.ofFn (fun _ : Fin 1 => B.toStd blinded) := by
    apply Vector.toList_inj.mp; rfl
  rw [hvec1, hvec2, hver]
  have hstmt : (⟨tpk, List.ofFn (fun _ : Fin 1 => resp.evaluatedElement),
      List.ofFn (fun _ : Fin 1 => blinded), by simp⟩ : BatchedStatement G) =
      BatchedStatement.singleton tpk resp.evaluatedElement blinded := rfl
  rw [hstmt]
  cases hv : verifyProof g hashes.challenge
      (BatchedStatement.singleton tpk resp.evaluatedElement blinded)
      (hashes.weights (BatchedStatement.singleton tpk resp.evaluatedElement blinded)) resp.proof with
  | false => simp [failure, Alternative.failure]
  | true =>
    simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.map_some]
    have hN : S.ScalarInverse (unitToRandomScalar S.toGroup r) (unitToRandomScalar S.toGroup r).2 *
        B.toStd resp.evaluatedElement = B.toStd (r⁻¹ • resp.evaluatedElement) := by
      rw [Units.smul_def, Units.val_inv_eq_inv_val, B.toStd_smul, scalarToStd_inv r.ne_zero]
      rfl
    rw [hN]
    obtain ⟨bN, hbN⟩ := B.ser_total (r⁻¹ • resp.evaluatedElement)
    have h2p := B.h2_poprf_eq input info (r⁻¹ • resp.evaluatedElement) bN hbN
    rw [hbN]
    simpa [Option.bind_eq_bind, Option.bind_some, Option.map_bind, Vector.length_toList,
      List.append_assoc] using h2p.symm

/-- **RFC 9497 `POPRF.Evaluate` equivalence (`Section 3.3.3`)** for prime `S.Order`. -/
theorem rfc9497_poprf_evaluate_equiv {S : Standards.Rfc9497.Ciphersuite} [Fact S.Order.Prime]
    {ctx : Standards.Bytes}
    {G : Type} [AddCommGroup G] [Module (ZMod S.Order) G] [DecidableEq G] {g : G}
    {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod S.Order}
    {hashes : DLEQHashes S.Order G} (B : OPRFBridge S ctx G g H1 H2 H2p H3 hashes)
    (sk : ZMod S.Order) (input : Standards.Rfc9497.PrivateInput)
    (info : Standards.Rfc9497.PublicInput) :
    (RFC9497.poprfEvaluate H1 H2p H3 sk (stdToBytes input.val) (stdToBytes info.val)).map bytesToStd =
      (Standards.Rfc9497.POPRF.Evaluate S ctx (scalarToStd sk) input info).map Vector.toList := by
  unfold RFC9497.poprfEvaluate Standards.Rfc9497.POPRF.Evaluate
  rw [B.h1_eq input]
  have hid : (B.toStd (H1 (stdToBytes input.val)) == S.Identity) = decide (H1 (stdToBytes input.val) = 0) := by
    rw [← B.toStd_zero]; exact B.equal_iff _ 0
  simp only [Option.bind_eq_bind, Option.bind_some, hid]
  by_cases hx : H1 (stdToBytes input.val) = 0
  · simp only [hx, decide_true, true_or, ↓reduceIte, Option.map_none]
    rfl
  · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨vi, hvi⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
    have hh3 : S.HashToScalar ctx (Standards.Rfc8032.ascii "Info" ++ vi.toList ++ info.val) =
        some (scalarToStd (H3 (stdToBytes info.val))) := by
      simpa [hvi, Option.bind_eq_bind, Option.bind_some] using B.h3_eq info
    simp only [hvi, Option.bind_some, hh3]
    have htk : scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)) =
        scalarToStd (RFC9497.tweakedKey H3 sk (stdToBytes info.val)) := by
      simp [RFC9497.tweakedKey, scalarToStd_add]
    generalize htkGen : scalarToStd sk + scalarToStd (H3 (stdToBytes info.val)) = tkStd
    have htkEq : tkStd = scalarToStd (RFC9497.tweakedKey H3 sk (stdToBytes info.val)) :=
      htkGen.symm.trans htk
    subst htkEq
    by_cases h0 : RFC9497.tweakedKey H3 sk (stdToBytes info.val) = 0
    · simp only [h0, or_true, ↓reduceIte, Option.map_none, scalarToStd_zero, ↓reduceDIte]
      rfl
    · have h0std : scalarToStd (RFC9497.tweakedKey H3 sk (stdToBytes info.val)) ≠ 0 := by
        intro hc; exact h0 (scalarToStd_injective (by simpa using hc))
      simp only [h0, or_self, ↓reduceIte, h0std, ↓reduceDIte, Option.map_some]
      set tk := RFC9497.tweakedKey H3 sk (stdToBytes info.val)
      have hev : S.ScalarInverse (scalarToStd tk) h0std * B.toStd (H1 (stdToBytes input.val)) =
          B.toStd (tk⁻¹ • H1 (stdToBytes input.val)) := by
        rw [B.toStd_smul, scalarToStd_inv h0]; rfl
      rw [hev]
      obtain ⟨bN, hbN⟩ := B.ser_total (tk⁻¹ • H1 (stdToBytes input.val))
      have h2p := B.h2_poprf_eq input info (tk⁻¹ • H1 (stdToBytes input.val)) bN hbN
      rw [hbN]
      simp only [hvi, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Vector.length_toList,
        List.append_assoc] at h2p ⊢
      exact h2p.symm

/-! ## Section 5: RFC 9497 Word-Level Protocol Equivalence (`Protocol.lean` ↔ `Standards.Rfc9497`) -/

/-- Construct a `Standards.Rfc9497.Ciphersuite` directly from a `DecodablePrimeOrderGroupFamily`,
`GroupWireConfig`, and `HashOracles` with fixed serialized element length `Ne` and hash length `Nh`. -/
abbrev stdSuiteOfWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (Ne Nh : ℕ) :
    Standards.Rfc9497.Ciphersuite where
  Order := F.order d
  nonzero := ⟨(F.prime_order d).ne_zero⟩
  Element := F.Carrier d
  add := fun x y => @HAdd.hAdd (F.Carrier d) (F.Carrier d) (F.Carrier d)
    (letI := F.addCommGroup d; inferInstance) x y
  neg := fun x => @Neg.neg (F.Carrier d) (letI := F.addCommGroup d; inferInstance) x
  mul := fun k x => @HSMul.hSMul (ZMod (F.order d)) (F.Carrier d) (F.Carrier d)
    (letI := F.addCommGroup d; letI := F.module d; inferInstance) (k.val : ZMod (F.order d)) x
  equal := fun x y => F.encode d x == F.encode d y
  Identity := @Zero.zero (F.Carrier d) (letI := F.addCommGroup d; inferInstance)
  Generator := F.generator d
  hashToGroup := fun x dst => F.decode d (H.hashToGroup (stdToBytes dst) (stdToBytes x))
  hashToScalar := fun x dst =>
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    some (Standards.GF.ofNat (F.order d) (H.hashToScalar (stdToBytes dst) (stdToBytes x)))
  Ne := Ne
  Ns := cfg.suite.params.Ns
  SerializeElement := fun x =>
    match cfg.serializeElem (F.encode d x) with
    | none => none
    | some bs =>
      if h : bs.length = Ne then some ⟨(bytesToStd bs).toArray, by simp [h]⟩ else none
  DeserializeElement := fun _ => none
  SerializeScalar := fun _ => Vector.replicate cfg.suite.params.Ns 0
  DeserializeScalar := fun _ => none
  identifier := bytesToStd cfg.suite.params.suiteIDBytes
  Nh := Nh
  Hash := fun x =>
    let out := H.hash (stdToBytes x)
    if h : out.length = Nh then some ⟨(bytesToStd out).toArray, by simp [h]⟩ else none

/-- Build the `OPRFBridge` witnessing exact alignment between `Protocol.lean`'s `(F, d, cfg, H)`
and `stdSuiteOfWord F d cfg H Ne Nh`. -/
def wordOPRFBridge (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e) :
    letI := F.addCommGroup d
    letI := F.module d
    letI : DecidableEq (F.Carrier d) := fun x y =>
      decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    let H1 : List Cslib.Crypto.Byte → F.Carrier d := fun x =>
      (F.decode d (H.hashToGroup cfg.hashToGroupDST x)).getD 0
    let H2 : List Cslib.Crypto.Byte → F.Carrier d → List Cslib.Crypto.Byte := fun input u =>
      match cfg.serializeElem (F.encode d u) with
      | some b =>
        match Wire.finalizeInput input b with
        | some finIn => H.hash finIn
        | none => []
      | none => []
    let H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → F.Carrier d → List Cslib.Crypto.Byte :=
      fun input info u =>
        match cfg.serializeElem (F.encode d u) with
        | some b =>
          match Wire.poprfFinalizeInput input info b with
          | some finIn => H.hash finIn
          | none => []
        | none => []
    let H3 : List Cslib.Crypto.Byte → ZMod (F.order d) := fun info =>
      match Wire.framedInfo info with
      | some infoIn => (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d))
      | none => 0
    OPRFBridge (stdSuiteOfWord F d cfg H Ne Nh) ctx (F.Carrier d) (F.generator d)
      H1 H2 H2p H3 (cfg.toDLEQHashes F d H) := by
  letI := F.addCommGroup d
  letI := F.module d
  letI : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hSeedDstLt : (Standards.Rfc8032.ascii "Seed-" ++
      Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
        (bytesToStd cfg.suite.params.suiteIDBytes)).length < 65536 := by
    rw [← (rfc9497_dsts_eq cfg.mode.toByte cfg.suite.params.suiteIDBytes).2.2.2, bytesToStd_length]
    exact Wire.lenPrefixed_isSome_iff.mp (Wire.ciphersuite_seedDST_fit_lenPrefixed cfg.suite cfg.mode.toByte)
  have hDSTGroup : stdToBytes (Standards.Rfc8032.ascii "HashToGroup-" ++
      Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
        (bytesToStd cfg.suite.params.suiteIDBytes)) = cfg.hashToGroupDST := by
    rw [← (rfc9497_dsts_eq cfg.mode.toByte cfg.suite.params.suiteIDBytes).1, stdToBytes_bytesToStd]
    rfl
  have hDSTScalar : stdToBytes (Standards.Rfc8032.ascii "HashToScalar-" ++
      Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
        (bytesToStd cfg.suite.params.suiteIDBytes)) = cfg.hashToScalarDST := by
    rw [← (rfc9497_dsts_eq cfg.mode.toByte cfg.suite.params.suiteIDBytes).2.1, stdToBytes_bytesToStd]
    rfl
  refine
    { toStd := id
      toStd_zero := rfl
      toStd_gen := rfl
      toStd_add := fun _ _ => rfl
      toStd_smul := fun k x => by
        change k • x = ((k.val : ℕ) : ZMod (F.order d)) • x
        rw [ZMod.natCast_zmod_val]
      equal_iff := fun x y => by
        change (F.encode d x == F.encode d y) = decide (x = y)
        apply Bool.eq_iff_iff.mpr
        simp [(F.encode_injective d).eq_iff]
      ne_lt := hNe
      nh_lt := hNh
      seedDST_lt := hSeedDstLt
      ser_total := fun x => by
        obtain ⟨b, hb, hbl⟩ := hSer x
        exact ⟨⟨(bytesToStd b).toArray, by simp [hbl]⟩, by simp [hb, hbl]⟩
      seed_hash_total := fun b => by
        obtain ⟨v1, hv1⟩ := I2OSP2_exists hNe
        obtain ⟨v2, hv2⟩ := I2OSP2_exists hSeedDstLt
        refine ⟨⟨(bytesToStd (H.hash (stdToBytes (v1.toList ++ b.toList ++ v2.toList ++
            (Standards.Rfc8032.ascii "Seed-" ++
              Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
                (bytesToStd cfg.suite.params.suiteIDBytes)))))).toArray,
          by simp [hHash]⟩, ?_⟩
        simp only [hv1, hv2, Option.bind_eq_bind, Option.bind_some, hHash, ↓reduceDIte]
      weight_eq := fun pk c dElem i hi bPk bC bD seed hPk hC hD hSeed => by
        obtain ⟨pkB, hpkB, hpkLen⟩ := hSer pk
        obtain ⟨cB, hcB, hcLen⟩ := hSer c
        obtain ⟨dB, hdB, hdLen⟩ := hSer dElem
        have hbPkEq : bPk.toList = bytesToStd pkB := by
          simp only [id_eq, hpkB, hpkLen, ↓reduceDIte, Option.some.injEq] at hPk
          rw [← hPk]; simp
        have hbCEq : bC.toList = bytesToStd cB := by
          simp only [id_eq, hcB, hcLen, ↓reduceDIte, Option.some.injEq] at hC
          rw [← hC]; simp
        have hbDEq : bD.toList = bytesToStd dB := by
          simp only [id_eq, hdB, hdLen, ↓reduceDIte, Option.some.injEq] at hD
          rw [← hD]; simp
        obtain ⟨seedIn, hSeedIn⟩ := Option.isSome_iff_exists.mp
          (Wire.seedInput_isSome_iff.mpr ⟨hpkLen ▸ hNe,
            Wire.lenPrefixed_isSome_iff.mp (Wire.ciphersuite_seedDST_fit_lenPrefixed cfg.suite cfg.mode.toByte)⟩)
        have hSeedInStd := rfc9497_seedInput_eq pkB cfg.mode.toByte cfg.suite.params.suiteIDBytes
        rw [hSeedIn] at hSeedInStd
        obtain ⟨v1, hv1⟩ := I2OSP2_exists hNe
        obtain ⟨v2, hv2⟩ := I2OSP2_exists hSeedDstLt
        simp only [bytesToStd_length, hpkLen, hv1, hv2, Option.map_some, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq] at hSeedInStd
        have hSeedEq : seed.toList = bytesToStd (H.hash seedIn) := by
          simp only [hv1, hv2, Option.bind_eq_bind, Option.bind_some, hHash,
            ↓reduceDIte, Option.some.injEq] at hSeed
          rw [← hSeed]
          simp only [Vector.toList_mk]
          congr 2
          rw [hbPkEq, ← hSeedInStd, stdToBytes_bytesToStd]
        obtain ⟨compIn, hCompIn⟩ := Option.isSome_iff_exists.mp
          (Wire.compositeInput_isSome_iff.mpr ⟨by rw [hHash seedIn]; exact hNh, hi, hcLen ▸ hNe, hdLen ▸ hNe⟩)
        have hCompStd := rfc9497_compositeInput_eq (H.hash seedIn) i cB dB
        rw [hCompIn] at hCompStd
        obtain ⟨vs, hvs⟩ := I2OSP2_exists hNh
        obtain ⟨vi, hvi⟩ := I2OSP2_exists hi
        simp only [bytesToStd_length, hHash, hcLen, hdLen, hvs, hvi, hv1, Option.map_some,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hCompStd
        simp only [hvs, hvi, hv1, Option.bind_eq_bind, Option.bind_some,
          Standards.Rfc9497.Group.HashToScalar, Option.some.injEq]
        rw [hSeedEq, hbCEq, hbDEq, ← hCompStd, stdToBytes_bytesToStd, hDSTScalar]
        apply Fin.ext
        simp only [Standards.GF.ofNat, Fin.val_ofNat, finVal_scalarToStd,
          GroupWireConfig.toDLEQHashes, GroupWireConfig.compositeWeightNat, hpkB, hcB, hdB,
          hSeedIn, hCompIn, ZMod.val_natCast, Nat.mod_mod]
      challenge_eq := fun pk M Z t2 t3 bPk bM bZ b2 b3 hPk hM hZ h2 h3 => by
        obtain ⟨pkB, hpkB, hpkLen⟩ := hSer pk
        obtain ⟨mB, hmB, hmLen⟩ := hSer M
        obtain ⟨zB, hzB, hzLen⟩ := hSer Z
        obtain ⟨t2B, ht2B, ht2Len⟩ := hSer t2
        obtain ⟨t3B, ht3B, ht3Len⟩ := hSer t3
        have hbPkEq : bPk.toList = bytesToStd pkB := by
          simp only [id_eq, hpkB, hpkLen, ↓reduceDIte, Option.some.injEq] at hPk
          rw [← hPk]; simp
        have hbMEq : bM.toList = bytesToStd mB := by
          simp only [id_eq, hmB, hmLen, ↓reduceDIte, Option.some.injEq] at hM
          rw [← hM]; simp
        have hbZEq : bZ.toList = bytesToStd zB := by
          simp only [id_eq, hzB, hzLen, ↓reduceDIte, Option.some.injEq] at hZ
          rw [← hZ]; simp
        have hb2Eq : b2.toList = bytesToStd t2B := by
          simp only [id_eq, ht2B, ht2Len, ↓reduceDIte, Option.some.injEq] at h2
          rw [← h2]; simp
        have hb3Eq : b3.toList = bytesToStd t3B := by
          simp only [id_eq, ht3B, ht3Len, ↓reduceDIte, Option.some.injEq] at h3
          rw [← h3]; simp
        obtain ⟨chIn, hChIn⟩ := Option.isSome_iff_exists.mp
          (Wire.challengeInput_isSome_iff.mpr ⟨hpkLen ▸ hNe, hmLen ▸ hNe, hzLen ▸ hNe, ht2Len ▸ hNe, ht3Len ▸ hNe⟩)
        have hChStd := rfc9497_challengeInput_eq pkB mB zB t2B t3B
        rw [hChIn] at hChStd
        obtain ⟨v1, hv1⟩ := I2OSP2_exists hNe
        simp only [bytesToStd_length, hpkLen, hmLen, hzLen, ht2Len, ht3Len, hv1, Option.map_some,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hChStd
        simp only [hv1, Option.bind_eq_bind, Option.bind_some,
          Standards.Rfc9497.Group.HashToScalar, Option.some.injEq]
        rw [hbPkEq, hbMEq, hbZEq, hb2Eq, hb3Eq, ← hChStd, stdToBytes_bytesToStd, hDSTScalar]
        apply Fin.ext
        simp only [Standards.GF.ofNat, Fin.val_ofNat, finVal_scalarToStd,
          GroupWireConfig.toDLEQHashes, GroupWireConfig.challengeHash, wordDleqChallenge,
          wireChallengeTranscript, hpkB, hmB, hzB, ht2B, ht3B, hChIn, Option.bind_eq_bind,
          Option.bind_some, Option.map_some, ZMod.val_natCast, Nat.mod_mod]
      h1_eq := fun input => by
        obtain ⟨e, he⟩ := hGroup (stdToBytes input.val)
        simp only [Standards.Rfc9497.Group.HashToGroup, hDSTGroup, he,
          F.decode_encode, Option.getD_some, id_eq]
      h2_eq := fun input N bN hbN => by
        obtain ⟨nB, hnB, hnLen⟩ := hSer N
        have hbNEq : bN.toList = bytesToStd nB := by
          simp only [id_eq, hnB, hnLen, ↓reduceDIte, Option.some.injEq] at hbN
          rw [← hbN]; simp
        have hInLt : (stdToBytes input.val).length < 65536 := by
          rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
        obtain ⟨finIn, hFinIn⟩ := Option.isSome_iff_exists.mp
          (Wire.finalizeInput_isSome_iff.mpr ⟨hInLt, hnLen ▸ hNe⟩)
        have hFinStd := rfc9497_finalizeInput_eq (stdToBytes input.val) nB
        rw [hFinIn] at hFinStd
        simp only [bytesToStd_stdToBytes] at hFinStd
        obtain ⟨v1, hv1⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr input.2)
        obtain ⟨v2, hv2⟩ := I2OSP2_exists hNe
        simp only [bytesToStd_length, hnLen, hv1, hv2, Option.map_some, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq] at hFinStd
        simp only [hv1, hv2, Option.bind_eq_bind, Option.bind_some, hHash,
          ↓reduceDIte, Option.map_some, Option.some.injEq, Vector.toList_mk, hnB, hFinIn]
        congr 2
        rw [hbNEq, ← hFinStd, stdToBytes_bytesToStd]
      h2_poprf_eq := fun input info N bN hbN => by
        obtain ⟨nB, hnB, hnLen⟩ := hSer N
        have hbNEq : bN.toList = bytesToStd nB := by
          simp only [id_eq, hnB, hnLen, ↓reduceDIte, Option.some.injEq] at hbN
          rw [← hbN]; simp
        have hInLt : (stdToBytes input.val).length < 65536 := by
          rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
        have hInfoLt : (stdToBytes info.val).length < 65536 := by
          rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr info.2
        obtain ⟨finIn, hFinIn⟩ := Option.isSome_iff_exists.mp
          (Wire.poprfFinalizeInput_isSome_iff.mpr ⟨hInLt, hInfoLt, hnLen ▸ hNe⟩)
        have hFinStd := rfc9497_poprfFinalizeInput_eq (stdToBytes input.val) (stdToBytes info.val) nB
        rw [hFinIn] at hFinStd
        simp only [bytesToStd_stdToBytes] at hFinStd
        obtain ⟨v1, hv1⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr input.2)
        obtain ⟨v2, hv2⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
        obtain ⟨v3, hv3⟩ := I2OSP2_exists hNe
        simp only [bytesToStd_length, hnLen, hv1, hv2, hv3, Option.map_some, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq] at hFinStd
        simp only [hv1, hv2, hv3, Option.bind_eq_bind, Option.bind_some, hHash,
          ↓reduceDIte, Option.map_some, Option.some.injEq, Vector.toList_mk, hnB, hFinIn]
        congr 2
        rw [hbNEq, ← hFinStd, stdToBytes_bytesToStd]
      h3_eq := fun info => by
        have hInfoLt : (stdToBytes info.val).length < 65536 := by
          rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr info.2
        obtain ⟨infoIn, hInfoIn⟩ := Option.isSome_iff_exists.mp
          (Wire.framedInfo_isSome_iff.mpr hInfoLt)
        have hInfoStd := rfc9497_framedInfo_eq (stdToBytes info.val)
        rw [hInfoIn] at hInfoStd
        simp only [bytesToStd_stdToBytes] at hInfoStd
        obtain ⟨vi, hvi⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
        simp only [hvi, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at hInfoStd
        simp only [hvi, Option.bind_eq_bind, Option.bind_some,
          Standards.Rfc9497.Group.HashToScalar, Option.some.injEq, hInfoIn]
        rw [← hInfoStd, stdToBytes_bytesToStd, hDSTScalar]
        apply Fin.ext
        simp only [Standards.GF.ofNat, Fin.val_ofNat, finVal_scalarToStd, ZMod.val_natCast] }

/-- **Word-level `Protocol.wordDleqVerifyProof` equivalence** against `Standards.Rfc9497.VerifyProof`
for nonempty batches (`0 < m ≤ 65536`) and canonical proof scalars (`< F.order d`). -/
theorem rfc9497_wordDleqVerifyProof_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e)
    (pk : F.Carrier d) {m : ℕ} [NeZero m] (hm : m ≤ 65536)
    (cs ds : Fin m → F.Carrier d) (prf : WordDleqProof)
    (hc : prf.challenge < F.order d) (hs : prf.response < F.order d) :
    let S := stdSuiteOfWord F d cfg H Ne Nh
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    Standards.Rfc9497.VerifyProof S ctx S.Generator pk (Vector.ofFn cs) (Vector.ofFn ds)
      (proofToStd S (prf.toBatchedProof (F.order d))) =
      some (wordDleqVerifyProof F d cfg H (F.encode d pk)
        (List.ofFn fun i => F.encode d (cs i))
        (List.ofFn fun i => F.encode d (ds i)) prf) := by
  let _ := F.addCommGroup d
  let _ := F.module d
  let _ : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  have hSerLt : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536 :=
    fun x => let ⟨b, hb, hbl⟩ := hSer x; ⟨b, hb, hbl ▸ hNe⟩
  have hSeedLt : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length < 65536 :=
    fun x => (hHash x).symm ▸ hNh
  have h1 := rfc9497_verifyProof_equiv (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup).toDLEQBridge
    hm pk cs ds (prf.toBatchedProof (F.order d))
  have h2 := wordDleqVerifyProof_eq_batchedVerifyProof F d cfg H pk hm cs ds prf hc hs hSerLt hSeedLt
  rw [h2]
  simpa [wordOPRFBridge] using h1

/-- **Word-level `Protocol.wordProtocolEvaluate` equivalence (`OPRF`/`VOPRF` modes)** against
`Standards.Rfc9497.OPRF.Evaluate`. -/
theorem rfc9497_wordProtocolEvaluate_oprf_voprf_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (hm : cfg.mode ≠ .poprf) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e)
    (sk : ℕ) (input : Standards.Rfc9497.PrivateInput) (info : List Cslib.Crypto.Byte) :
    let S := stdSuiteOfWord F d cfg H Ne Nh
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    (wordProtocolEvaluate F d cfg H sk (stdToBytes input.val) info).map bytesToStd =
      (Standards.Rfc9497.OPRF.Evaluate S ctx (scalarToStd (sk : ZMod (F.order d))) input).map
        Vector.toList := by
  intro S ctx
  let _ := F.addCommGroup d
  let _ := F.module d
  let _ : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  let H1 : List Cslib.Crypto.Byte → F.Carrier d := fun x =>
    (F.decode d (H.hashToGroup cfg.hashToGroupDST x)).getD 0
  have hGrpEq : H.hashToGroup cfg.hashToGroupDST (stdToBytes input.val) =
      F.encode d (H1 (stdToBytes input.val)) := by
    obtain ⟨e, he⟩ := hGroup (stdToBytes input.val)
    simp [H1, he, F.decode_encode]
  rw [wordProtocolEvaluate_eq_specEvaluate F d cfg hm H sk H1 (stdToBytes input.val) info hGrpEq]
  have hspec := rfc9497_oprf_evaluate_equiv (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup)
    (sk : ZMod (F.order d)) input
  rw [← hspec]
  by_cases hx : H1 (stdToBytes input.val) = 0
  · simp [RFC9497.evaluate, H1] at hx ⊢; simp [hx]
  · obtain ⟨b, hb, hbl⟩ := hSer ((sk : ZMod (F.order d)) • H1 (stdToBytes input.val))
    have hInLt : (stdToBytes input.val).length < 65536 := by
      rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.finalizeInput_isSome_iff.mpr ⟨hInLt, hbl ▸ hNe⟩)
    simp only [RFC9497.evaluate, hx, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some, hb, hFin, H1]

/-- **Word-level `Protocol.wordProtocolEvaluate` equivalence (`POPRF` mode)** against
`Standards.Rfc9497.POPRF.Evaluate`. -/
theorem rfc9497_wordProtocolEvaluate_poprf_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (hm : cfg.mode = .poprf) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e)
    (sk : ℕ) (input : Standards.Rfc9497.PrivateInput) (info : Standards.Rfc9497.PublicInput) :
    let S := stdSuiteOfWord F d cfg H Ne Nh
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    (wordProtocolEvaluate F d cfg H sk (stdToBytes input.val) (stdToBytes info.val)).map bytesToStd =
      (Standards.Rfc9497.POPRF.Evaluate S ctx (scalarToStd (sk : ZMod (F.order d))) input info).map
        Vector.toList := by
  intro S ctx
  let _ := F.addCommGroup d
  let _ := F.module d
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let _ : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  let H1 : List Cslib.Crypto.Byte → F.Carrier d := fun x =>
    (F.decode d (H.hashToGroup cfg.hashToGroupDST x)).getD 0
  have hGrpEq : H.hashToGroup cfg.hashToGroupDST (stdToBytes input.val) =
      F.encode d (H1 (stdToBytes input.val)) := by
    obtain ⟨e, he⟩ := hGroup (stdToBytes input.val)
    simp [H1, he, F.decode_encode]
  rw [wordProtocolEvaluate_poprf_eq_specPoprfEvaluate F d cfg hm H sk H1
    (stdToBytes input.val) (stdToBytes info.val) hGrpEq]
  have hspec := rfc9497_poprf_evaluate_equiv (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup)
    (sk : ZMod (F.order d)) input info
  rw [← hspec]
  have hInfoLt : (stdToBytes info.val).length < 65536 := by
    rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr info.2
  obtain ⟨infoIn, hInfoIn⟩ := Option.isSome_iff_exists.mp (Wire.framedInfo_isSome_iff.mpr hInfoLt)
  simp only [hInfoIn, Option.bind_eq_bind, Option.bind_some]
  by_cases hx : H1 (stdToBytes input.val) = 0
  · simp only [RFC9497.poprfEvaluate, hx, true_or, ↓reduceIte, Option.bind_none, Option.map_none, H1]
  · by_cases htk : (sk : ZMod (F.order d)) + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) = 0
    · simp only [RFC9497.poprfEvaluate, RFC9497.tweakedKey, hInfoIn, hx, htk, or_true, ↓reduceIte,
        Option.bind_none, Option.map_none, H1]
    · obtain ⟨b, hb, hbl⟩ := hSer (((sk : ZMod (F.order d)) +
          (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)))⁻¹ • H1 (stdToBytes input.val))
      have hInLt : (stdToBytes input.val).length < 65536 := by
        rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
      obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
        (Wire.poprfFinalizeInput_isSome_iff.mpr ⟨hInLt, hInfoLt, hbl ▸ hNe⟩)
      simp only [RFC9497.poprfEvaluate, RFC9497.tweakedKey, hInfoIn, hx, htk, or_self, ↓reduceIte,
        Option.bind_some, Option.pure_def, Option.map_some, hb, hFin, H1]

/-- **Word-level `Protocol.wordProtocolFinalize` equivalence (`VOPRF` mode)** against
`Standards.Rfc9497.VOPRF.Finalize`, under nonzero canonical group elements and canonical proof scalars. -/
theorem rfc9497_wordProtocolFinalize_voprf_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (hm : cfg.mode = .voprf) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e)
    (pk blinded evaluated : F.Carrier d) (hpk : pk ≠ 0) (hblinded : blinded ≠ 0)
    (heval : evaluated ≠ 0) (r : (ZMod (F.order d))ˣ)
    (input : Standards.Rfc9497.PrivateInput) (info : List Cslib.Crypto.Byte)
    (prf : WordDleqProof) (hc : prf.challenge < F.order d) (hs : prf.response < F.order d) :
    let S := stdSuiteOfWord F d cfg H Ne Nh
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    (wordProtocolFinalize F d cfg H (F.encode d pk) (stdToBytes input.val) info
        ⟨r.val.val, F.encode d blinded⟩ (F.encode d evaluated) (some prf)).map bytesToStd =
      (letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
       Standards.Rfc9497.VOPRF.Finalize S ctx input (unitToRandomScalar S.toGroup r)
        evaluated blinded pk (proofToStd S (prf.toBatchedProof (F.order d)))).map Vector.toList := by
  intro S ctx
  let _ := F.addCommGroup d
  let _ := F.module d
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let _ : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  have hSerLt : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536 :=
    fun x => let ⟨b, hb, hbl⟩ := hSer x; ⟨b, hb, hbl ▸ hNe⟩
  have hSeedLt : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length < 65536 :=
    fun x => (hHash x).symm ▸ hNh
  have hspec := rfc9497_voprf_finalize_equiv (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup)
    pk input r blinded ⟨evaluated, prf.toBatchedProof (F.order d)⟩ hblinded hpk heval
  have hToStd : (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup).toStd = id := rfl
  simp only [hToStd, id_eq] at hspec
  rw [← hspec]
  have hver := wordDleqVerifyProof_eq_batchedVerifyProof F d cfg H pk (k := 1) (by decide)
    (fun _ => blinded) (fun _ => evaluated) prf hc hs hSerLt hSeedLt
  have hreqNz : WordPPT.wordCheckNonzero F d (F.encode d blinded) = true := by
    simp [WordPPT.wordCheckNonzero_encode, hblinded]
  have hevNz : WordPPT.wordCheckNonzero F d (F.encode d evaluated) = true := by
    simp [WordPPT.wordCheckNonzero_encode, heval]
  have hpkNz : WordPPT.wordCheckNonzero F d (F.encode d pk) = true := by
    simp [WordPPT.wordCheckNonzero_encode, hpk]
  have hrCast : ((r.val.val : ℕ) : ZMod (F.order d)) = r.val := ZMod.natCast_zmod_val r.val
  have hrNe : ((r.val.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rw [hrCast]; exact r.ne_zero
  have hunb : WordPPT.wordUnblind F d r.val.val (F.encode d evaluated) =
      some (F.encode d (r⁻¹ • evaluated)) := by
    rw [WordPPT.wordUnblind_encode]
    simp only [hrNe, ↓reduceIte]
    rw [hrCast, Units.smul_def, Units.val_inv_eq_inv_val]
  have hlist1 : [F.encode d blinded] = List.ofFn (fun _ : Fin 1 => F.encode d blinded) := rfl
  have hlist2 : [F.encode d evaluated] = List.ofFn (fun _ : Fin 1 => F.encode d evaluated) := rfl
  unfold wordProtocolFinalize RFC9497.voprfFinalize RFC9497.finalize
  simp only [hreqNz, hevNz, hpkNz, hm, guard_true, Option.bind_eq_bind, Option.bind_some,
    hblinded, hpk, heval, or_self, ↓reduceIte]
  rw [hlist1, hlist2, hver]
  have hstmt : (⟨pk, List.ofFn (fun _ : Fin 1 => blinded),
      List.ofFn (fun _ : Fin 1 => evaluated), by simp⟩ : BatchedStatement (F.Carrier d)) =
      BatchedStatement.singleton pk blinded evaluated := rfl
  rw [hstmt]
  cases hvf : verifyProof (F.generator d) (cfg.toDLEQHashes F d H).challenge
      (BatchedStatement.singleton pk blinded evaluated)
      ((cfg.toDLEQHashes F d H).weights (BatchedStatement.singleton pk blinded evaluated))
      (prf.toBatchedProof (F.order d)) with
  | false =>
    simp only [Bool.false_eq_true, guard_false, ↓reduceIte]
    rfl
  | true =>
    obtain ⟨b, hb, hbl⟩ := hSer (r⁻¹ • evaluated)
    have hInLt : (stdToBytes input.val).length < 65536 := by
      rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.finalizeInput_isSome_iff.mpr ⟨hInLt, hbl ▸ hNe⟩)
    simp only [↓reduceIte, guard_true, hunb, hb, hFin, Option.bind_some, Option.pure_def,
      Option.map_some]

/-- **Word-level `Protocol.wordProtocolFinalize` equivalence (`POPRF` mode)** against
`Standards.Rfc9497.POPRF.Finalize`, under canonical `pkWord = F.encode d pk`, nonzero elements,
nonzero tweaked public key, and canonical proof scalars. -/
theorem rfc9497_wordProtocolFinalize_poprf_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cfg : GroupWireConfig F d) (hm : cfg.mode = .poprf) (H : HashOracles) (Ne Nh : ℕ)
    (hNe : Ne < 65536) (hNh : Nh < 65536)
    (hSer : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length = Ne)
    (hHash : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length = Nh)
    (hGroup : ∀ x : List Cslib.Crypto.Byte,
      ∃ e : F.Carrier d, H.hashToGroup cfg.hashToGroupDST x = F.encode d e)
    (pk blinded evaluated : F.Carrier d) (hblinded : blinded ≠ 0) (heval : evaluated ≠ 0)
    (r : (ZMod (F.order d))ˣ)
    (input : Standards.Rfc9497.PrivateInput) (info : Standards.Rfc9497.PublicInput)
    (prf : WordDleqProof) (hc : prf.challenge < F.order d) (hs : prf.response < F.order d)
    (htpk : letI := F.addCommGroup d; letI := F.module d
      ∀ infoIn, Wire.framedInfo (stdToBytes info.val) = some infoIn →
        pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d ≠ 0) :
    letI := F.addCommGroup d
    letI := F.module d
    let S := stdSuiteOfWord F d cfg H Ne Nh
    let ctx := Standards.Rfc9497.CreateContextString (byteToStd cfg.mode.toByte)
      (bytesToStd cfg.suite.params.suiteIDBytes)
    let tpk := match Wire.framedInfo (stdToBytes info.val) with
      | some infoIn => pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d
      | none => pk
    (wordProtocolFinalize F d cfg H (F.encode d pk) (stdToBytes input.val) (stdToBytes info.val)
        ⟨r.val.val, F.encode d blinded⟩ (F.encode d evaluated) (some prf)).map bytesToStd =
      (letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
       Standards.Rfc9497.POPRF.Finalize S ctx input (unitToRandomScalar S.toGroup r)
        evaluated blinded (proofToStd S (prf.toBatchedProof (F.order d))) info tpk).map Vector.toList := by
  intro S ctx tpk
  let _ := F.addCommGroup d
  let _ := F.module d
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let _ : DecidableEq (F.Carrier d) := fun x y =>
    decidable_of_iff (F.encode d x = F.encode d y) (F.encode_injective d).eq_iff
  have hSerLt : ∀ x : F.Carrier d, ∃ b, cfg.serializeElem (F.encode d x) = some b ∧ b.length < 65536 :=
    fun x => let ⟨b, hb, hbl⟩ := hSer x; ⟨b, hb, hbl ▸ hNe⟩
  have hSeedLt : ∀ x : List Cslib.Crypto.Byte, (H.hash x).length < 65536 :=
    fun x => (hHash x).symm ▸ hNh
  have hInfoLt : (stdToBytes info.val).length < 65536 := by
    rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr info.2
  obtain ⟨infoIn, hInfoIn⟩ := Option.isSome_iff_exists.mp (Wire.framedInfo_isSome_iff.mpr hInfoLt)
  have htpkNe : pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d ≠ 0 :=
    htpk infoIn hInfoIn
  have hspec := rfc9497_poprf_finalize_equiv (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup)
    pk input info r blinded ⟨evaluated, prf.toBatchedProof (F.order d)⟩ hblinded heval (by
      simpa [RFC9497.tweakedPublicKey, hInfoIn] using htpkNe)
  have hToStd : (wordOPRFBridge F d cfg H Ne Nh hNe hNh hSer hHash hGroup).toStd = id := rfl
  simp only [hToStd, id_eq] at hspec
  have htpkDef : tpk = RFC9497.tweakedPublicKey (F.generator d)
      (fun info' => match Wire.framedInfo info' with
        | some ii => (H.hashToScalar cfg.hashToScalarDST ii : ZMod (F.order d))
        | none => 0) pk (stdToBytes info.val) := by
    simp [tpk, RFC9497.tweakedPublicKey, hInfoIn]
  rw [htpkDef, ← hspec]
  have htpkEq : pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d =
      RFC9497.tweakedPublicKey (F.generator d)
        (fun info' => match Wire.framedInfo info' with
          | some ii => (H.hashToScalar cfg.hashToScalarDST ii : ZMod (F.order d))
          | none => 0) pk (stdToBytes info.val) := by
    simp [RFC9497.tweakedPublicKey, hInfoIn]
  set tpkVal := pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d
  have hver := wordDleqVerifyProof_eq_batchedVerifyProof F d cfg H tpkVal (k := 1) (by decide)
    (fun _ => evaluated) (fun _ => blinded) prf hc hs hSerLt hSeedLt
  have hreqNz : WordPPT.wordCheckNonzero F d (F.encode d blinded) = true := by
    simp [WordPPT.wordCheckNonzero_encode, hblinded]
  have hevNz : WordPPT.wordCheckNonzero F d (F.encode d evaluated) = true := by
    simp [WordPPT.wordCheckNonzero_encode, heval]
  have htpkNz : WordPPT.wordCheckNonzero F d
      (F.encode d (pk + (H.hashToScalar cfg.hashToScalarDST infoIn : ZMod (F.order d)) • F.generator d)) =
      true := by
    simpa [WordPPT.wordCheckNonzero_encode] using htpkNe
  have hrCast : ((r.val.val : ℕ) : ZMod (F.order d)) = r.val := ZMod.natCast_zmod_val r.val
  have hrNe : ((r.val.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rw [hrCast]; exact r.ne_zero
  have hunb : WordPPT.wordUnblind F d r.val.val (F.encode d evaluated) =
      some (F.encode d (r⁻¹ • evaluated)) := by
    rw [WordPPT.wordUnblind_encode]
    simp only [hrNe, ↓reduceIte]
    rw [hrCast, Units.smul_def, Units.val_inv_eq_inv_val]
  have hlist1 : [F.encode d evaluated] = List.ofFn (fun _ : Fin 1 => F.encode d evaluated) := rfl
  have hlist2 : [F.encode d blinded] = List.ofFn (fun _ : Fin 1 => F.encode d blinded) := rfl
  unfold wordProtocolFinalize RFC9497.poprfFinalize
  simp only [hreqNz, hevNz, hm, hInfoIn, WordPPT.wordPoprfTweakedPK_encode, htpkNz, guard_true,
    Option.bind_eq_bind, Option.bind_some, ← htpkEq, hblinded, heval, htpkNe, or_self, ↓reduceIte]
  rw [← htpkEq, hlist1, hlist2, hver]
  have hstmt : (⟨tpkVal, List.ofFn (fun _ : Fin 1 => evaluated),
      List.ofFn (fun _ : Fin 1 => blinded), by simp⟩ : BatchedStatement (F.Carrier d)) =
      BatchedStatement.singleton tpkVal evaluated blinded := rfl
  rw [hstmt]
  cases hvf : verifyProof (F.generator d) (cfg.toDLEQHashes F d H).challenge
      (BatchedStatement.singleton tpkVal evaluated blinded)
      ((cfg.toDLEQHashes F d H).weights (BatchedStatement.singleton tpkVal evaluated blinded))
      (prf.toBatchedProof (F.order d)) with
  | false =>
    simp only [Bool.false_eq_true, guard_false, ↓reduceIte]
    rfl
  | true =>
    obtain ⟨b, hb, hbl⟩ := hSer (r⁻¹ • evaluated)
    have hInLt : (stdToBytes input.val).length < 65536 := by
      rw [stdToBytes_length]; exact Nat.lt_succ_iff.mpr input.2
    obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp
      (Wire.poprfFinalizeInput_isSome_iff.mpr ⟨hInLt, hInfoLt, hbl ▸ hNe⟩)
    simp only [↓reduceIte, guard_true, hunb, hb, hFin, Option.bind_some, Option.pure_def,
      Option.map_some]

/-! ## Section 6: RFC 9578 Privacy Pass Equivalence (`PrivacyPass/Spec.lean` ↔ `Standards.Rfc9578`) -/

open Cslib.Crypto.Protocols.PrivacyPass

private instance : Nontrivial (ZMod Standards.Rfc9578.VOPRF.G.Order) :=
  ZMod.nontrivial_iff.mpr (by decide)

/-- Exact agreement of RFC 9578 Privacy Pass VOPRF (`0x0001`) constants. -/
theorem rfc9578_constants_eq :
    tokenTypeVOPRF = Standards.Rfc9578.VOPRF.tokenType.Value.toNat ∧
    nonceLength = 32 ∧
    challengeDigestLength = 32 ∧
    tokenKeyIdLength = Standards.Rfc9578.VOPRF.tokenType.Nid ∧
    tokenInputLength = 2 + 32 + 32 + Standards.Rfc9578.VOPRF.tokenType.Nid := by
  decide

/-- Exact equivalence of `PrivacyPass.truncatedKeyId` and `Standards.Rfc9578.truncate` on 32-byte
key identifiers (`RFC 9578 Section 5.1`). -/
theorem rfc9578_truncatedKeyId_eq (kid : Vector Standards.Byte 32) :
    byteToStd (truncatedKeyId (stdToBytes kid.toList)) = Standards.Rfc9578.truncate kid := by
  unfold truncatedKeyId Standards.Rfc9578.truncate
  have hlen : (stdToBytes kid.toList).length = 32 := by simp
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen]
  change byteToStd ((stdToBytes kid.toList)[31]?.getD 0) = kid[31]
  rw [List.getElem?_eq_getElem (by omega : 31 < (stdToBytes kid.toList).length)]
  simp [stdToBytes]

/-- Exact equivalence of `PrivacyPass.tokenInput` with `Standards.Rfc9578.AuthenticatorInput.encode`
(`RFC 9578 Sections 5.1, 5.4` / `RFC 9577 Section 2.2.3`). -/
theorem rfc9578_tokenInput_equiv (T : Standards.Rfc9578.TokenType) (hNid : T.Nid = 32)
    (x : Standards.Rfc9578.AuthenticatorInput T) :
    (tokenInput ⟨T.Value.toNat, stdToBytes x.nonce.toList, stdToBytes x.challenge_digest.toList,
        stdToBytes x.token_key_id.toList⟩).map bytesToStd =
      some x.encode.toList := by
  unfold tokenInput Standards.Rfc9578.AuthenticatorInput.encode Standards.Rfc9578.token_type
  have hlt : T.Value.toNat < 256 ^ 2 := by
    have := T.Value.isLt; omega
  obtain ⟨ttBytes, httBytes⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hlt)
  obtain ⟨tt, htt, httList⟩ := I2OSP_toList_of_i2osp httBytes
  have httEq : tt = Standards.bytesBE T.Value := by
    unfold Standards.Rfc8017.I2OSP at htt
    have hng : ¬ T.Value.toNat ≥ 256 ^ 2 := Nat.not_le.mpr hlt
    simp only [hng, ↓reduceDIte, Option.some.injEq] at htt
    rw [← htt]
    congr 1
  rw [httEq] at httList
  simp only [stdToBytes_length, Vector.length_toList, nonceLength, challengeDigestLength,
    tokenKeyIdLength, hNid, and_self, ↓reduceIte, httBytes, Option.map_some,
    bytesToStd_append, bytesToStd_stdToBytes, ← httList, Vector.toList_append, List.append_assoc]

/-- Exact equivalence of `PrivacyPass.serializeTokenChallenge` with
`Standards.Rfc9578.TokenChallenge.encode` on valid RFC 9577 Section 2.1.1 challenges. -/
theorem rfc9578_serializeTokenChallenge_equiv (T : Standards.Rfc9578.TokenType)
    (c : Standards.Rfc9578.TokenChallenge T) :
    (serializeTokenChallenge ⟨T.Value.toNat, stdToBytes c.issuer_name.val,
        stdToBytes c.redemption_context.val, stdToBytes c.origin_info.val⟩).map bytesToStd =
      some c.encode := by
  unfold serializeTokenChallenge Standards.Rfc9578.TokenChallenge.encode Standards.Rfc9578.token_type
    Standards.Rfc9846.Opaque.encode
  have hltT : T.Value.toNat < 256 ^ 2 := by have := T.Value.isLt; omega
  have hltI : c.issuer_name.val.length < 256 ^ 2 := by have := c.issuer_name.2.2; omega
  have hltR : c.redemption_context.val.length < 256 ^ 1 := by have := c.redemption_context.2.2; omega
  have hltO : c.origin_info.val.length < 256 ^ 2 := by have := c.origin_info.2.2; omega
  obtain ⟨tt, htt⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hltT)
  obtain ⟨vt, hvt, hvtL⟩ := I2OSP_toList_of_i2osp htt
  obtain ⟨iss, hiss⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hltI)
  obtain ⟨vi, hvi, hviL⟩ := I2OSP_toList_of_i2osp hiss
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hltR)
  obtain ⟨vr, hvr, hvrL⟩ := I2OSP_toList_of_i2osp hrc
  obtain ⟨ori, hori⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hltO)
  obtain ⟨vo, hvo, hvoL⟩ := I2OSP_toList_of_i2osp hori
  have hEqBE : ∀ {n x : ℕ} {v : Vector Standards.Byte n} (hx : x < 256 ^ n)
      (h : Standards.Rfc8017.I2OSP x n = some v) (hx2 : x < 2 ^ (8 * n)),
      v = Standards.bytesBE (BitVec.ofNatLT x hx2) := by
    intro n x v hx h hx2
    unfold Standards.Rfc8017.I2OSP at h
    simp only [Nat.not_le.mpr hx, ↓reduceDIte, Option.some.injEq] at h
    exact h.symm
  have hvtEq : vt = Standards.bytesBE T.Value := by
    have := hEqBE hltT hvt (by rw [Nat.pow_mul]; exact hltT)
    rw [this]; congr 1
  have hviEq : vi.toList = (Standards.bytesBE (n := Standards.Rfc9846.width (2 ^ 16 - 1))
      (BitVec.ofNatLT c.issuer_name.val.length (Standards.Rfc9846.lt_width c.issuer_name.2.2))).toList := by
    have := hEqBE hltI hvi (by rw [Nat.pow_mul]; exact hltI)
    rw [this]; rfl
  have hvrEq : vr.toList = (Standards.bytesBE (n := Standards.Rfc9846.width 32)
      (BitVec.ofNatLT c.redemption_context.val.length (Standards.Rfc9846.lt_width c.redemption_context.2.2))).toList := by
    have := hEqBE hltR hvr (by rw [Nat.pow_mul]; exact hltR)
    rw [this]; rfl
  have hvoEq : vo.toList = (Standards.bytesBE (n := Standards.Rfc9846.width (2 ^ 16 - 1))
      (BitVec.ofNatLT c.origin_info.val.length (Standards.Rfc9846.lt_width c.origin_info.2.2))).toList := by
    have := hEqBE hltO hvo (by rw [Nat.pow_mul]; exact hltO)
    rw [this]; rfl
  simp only [Wire.lenPrefixed, stdToBytes_length, htt, hiss, hrc, hori,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    bytesToStd_append, bytesToStd_stdToBytes, ← hvtL, ← hviL, ← hvrL, ← hvoL,
    hvtEq, hviEq, hvrEq, hvoEq, List.append_assoc]

/-- Exact equivalence of `PrivacyPass.parseTokenChallenge` and `Standards.Rfc9578.TokenChallenge.read`
on valid `TokenChallenge` encodings. -/
theorem rfc9578_parseTokenChallenge_equiv_on_valid (T : Standards.Rfc9578.TokenType)
    (c : Standards.Rfc9578.TokenChallenge T) :
    parseTokenChallenge (stdToBytes c.encode) =
      some ⟨T.Value.toNat, stdToBytes c.issuer_name.val,
        stdToBytes c.redemption_context.val, stdToBytes c.origin_info.val⟩ := by
  have hser := rfc9578_serializeTokenChallenge_equiv T c
  cases hs : serializeTokenChallenge ⟨T.Value.toNat, stdToBytes c.issuer_name.val,
      stdToBytes c.redemption_context.val, stdToBytes c.origin_info.val⟩ with
  | none => simp [hs] at hser
  | some bs =>
    simp only [hs, Option.map_some, Option.some.injEq] at hser
    rw [← hser, stdToBytes_bytesToStd]
    exact parseTokenChallenge_serialize hs

/-- Exact equivalence of `PrivacyPass.serializeTokenRequest` with
`Standards.Rfc9578.TokenRequest.encode` (`RFC 9578 Section 5.1`). -/
theorem rfc9578_serializeTokenRequest_equiv (T : Standards.Rfc9578.TokenType) (N : ℕ)
    (req : Standards.Rfc9578.TokenRequest T N) :
    (serializeTokenRequest N ⟨T.Value.toNat, stdToByte req.truncated_token_key_id,
        stdToBytes req.blinded_msg.toList⟩).map bytesToStd =
      some req.encode.toList := by
  unfold serializeTokenRequest Standards.Rfc9578.TokenRequest.encode Standards.Rfc9578.token_type
  have hltT : T.Value.toNat < 256 ^ 2 := by have := T.Value.isLt; omega
  obtain ⟨tt, htt⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hltT)
  obtain ⟨vt, hvt, hvtL⟩ := I2OSP_toList_of_i2osp htt
  have hvtEq : vt = Standards.bytesBE T.Value := by
    unfold Standards.Rfc8017.I2OSP at hvt
    simp only [Nat.not_le.mpr hltT, ↓reduceDIte, Option.some.injEq] at hvt
    rw [← hvt]; congr 1
  simp only [stdToBytes_length, Vector.length_toList, ↓reduceIte, htt, Option.map_some,
    Option.some.injEq, bytesToStd_append, bytesToStd_cons, bytesToStd_nil, byteToStd_stdToByte,
    bytesToStd_stdToBytes, ← hvtL, hvtEq, Vector.toList_append, List.append_assoc]
  rfl

/-- Exact equivalence of `PrivacyPass.serializeTokenResponse` and `parseTokenResponse` with
`Standards.Rfc9578.VOPRF.TokenResponse.encode` (`RFC 9578 Section 5.2`). -/
theorem rfc9578_serializeTokenResponse_equiv (resp : Standards.Rfc9578.VOPRF.TokenResponse) :
    (serializeTokenResponse Standards.Rfc9578.VOPRF.G.Ne
        (Standards.Rfc9578.VOPRF.G.Ns + Standards.Rfc9578.VOPRF.G.Ns)
        ⟨stdToBytes resp.evaluate_msg.toList, stdToBytes resp.evaluate_proof.toList⟩).map bytesToStd =
      some resp.encode.toList := by
  unfold serializeTokenResponse Standards.Rfc9578.VOPRF.TokenResponse.encode
  simp [Vector.toList_append]

/-- Exact equivalence of `PrivacyPass.serializeToken` with `Standards.Rfc9578.Token.encode`
(`RFC 9577 Section 2.2.1` / `RFC 9578 Section 5.3`). -/
theorem rfc9578_serializeToken_equiv (T : Standards.Rfc9578.TokenType) (hNid : T.Nid = 32)
    (tok : Standards.Rfc9578.Token T) :
    (serializeToken T.Nk ⟨T.Value.toNat, stdToBytes tok.nonce.toList,
        stdToBytes tok.challenge_digest.toList, stdToBytes tok.token_key_id.toList,
        stdToBytes tok.authenticator.toList⟩).map bytesToStd =
      some tok.encode.toList := by
  unfold serializeToken Standards.Rfc9578.Token.encode
  have hti := rfc9578_tokenInput_equiv T hNid tok.toAuthenticatorInput
  cases h : tokenInput ⟨T.Value.toNat, stdToBytes tok.nonce.toList,
      stdToBytes tok.challenge_digest.toList, stdToBytes tok.token_key_id.toList⟩ with
  | none => simp [h] at hti
  | some bs =>
    simp only [h, Option.map_some, Option.some.injEq] at hti
    simp only [stdToBytes_length, Vector.length_toList, ↓reduceIte, Token.input_eq, h,
      Option.map_some, bytesToStd_append, hti, bytesToStd_stdToBytes, Vector.toList_append]

/-- **RFC 9578 `VOPRF.request` equivalence (`Section 5.1`)**: parameterized over a prime-order
group bridge to `Standards.Rfc9578.VOPRF.G` (`P384.suite`), given the SHA-256 challenge digest
and token key ID, `PrivacyPass.createTokenRequest` produces the exact same `truncated_token_key_id`
and `blinded_element` as `Standards.Rfc9578.VOPRF.request`. -/
theorem rfc9578_createTokenRequest_equiv
    {G : Type} [AddCommGroup G] [Module (ZMod Standards.Rfc9578.VOPRF.G.Order) G] [DecidableEq G]
    {g : G} {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod Standards.Rfc9578.VOPRF.G.Order}
    {hashes : DLEQHashes Standards.Rfc9578.VOPRF.G.Order G}
    (B : OPRFBridge Standards.Rfc9578.VOPRF.G
      (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
        Standards.Rfc9578.VOPRF.G.identifier)
      G g H1 H2 H2p H3 hashes)
    (pkI : G) (challenge : Standards.Bytes)
    (nonce : Vector Standards.Byte 32) (r : (ZMod Standards.Rfc9578.VOPRF.G.Order)ˣ)
    {kid cd : Vector Standards.Byte 32}
    (hkid : Standards.Rfc9578.VOPRF.token_key_id (B.toStd pkI) = some kid)
    (hcd : Standards.Rfc9578.SHA256 challenge = some cd) :
    (createTokenRequest H1 (stdToBytes nonce.toList) (stdToBytes cd.toList) (stdToBytes kid.toList) r).map
        (fun req => (byteToStd req.truncatedTokenKeyId, B.toStd req.blindedElement)) =
      (Standards.Rfc9578.VOPRF.request (B.toStd pkI) challenge (some nonce)
        (unitToRandomScalar Standards.Rfc9578.VOPRF.G.toGroup r)).map
        (fun (req, stored) => (req.truncated_token_key_id, stored.blinded_element)) := by
  let inp : Standards.Rfc9578.AuthenticatorInput Standards.Rfc9578.VOPRF.tokenType := ⟨nonce, cd, kid⟩
  unfold createTokenRequest blindTokenInput Standards.Rfc9578.VOPRF.request
    Standards.Rfc9497.SetupVOPRFClient
  have hti := rfc9578_tokenInput_equiv Standards.Rfc9578.VOPRF.tokenType rfl inp
  have htv : Standards.Rfc9578.VOPRF.tokenType.Value.toNat = tokenTypeVOPRF := rfl
  simp only [htv] at hti
  cases h : tokenInput ⟨tokenTypeVOPRF, stdToBytes nonce.toList, stdToBytes cd.toList,
      stdToBytes kid.toList⟩ with
  | none => rw [h] at hti; cases hti
  | some tiBytes =>
    rw [h] at hti
    simp only [Option.map_some, Option.some.injEq] at hti
    have htiEq : tiBytes = stdToBytes (Standards.Rfc9578.VOPRF.input inp).val := by
      change tiBytes = stdToBytes inp.encode.toList
      rw [← hti, stdToBytes_bytesToStd]
    have hblind := rfc9497_oprf_blind_equiv B (Standards.Rfc9578.VOPRF.input inp) r
    simp only [hkid, hcd, Option.bind_eq_bind, Option.bind_some]
    rw [← hblind, htiEq]
    cases hb : RFC9497.blind H1 (stdToBytes (Standards.Rfc9578.VOPRF.input inp).val) r with
    | none => simp
    | some b =>
      obtain ⟨bSer, hbSer⟩ := B.ser_total b
      simp [hbSer, rfc9578_truncatedKeyId_eq]

/-- **RFC 9578 `VOPRF.respond` equivalence (`Section 5.2`)**: when `keys` maps
`req.truncatedTokenKeyId` to `(skI, skI • g)`, `DeserializeElement` recovers `req.blindedElement`,
and `req.blindedElement ≠ 0`, `PrivacyPass.issueToken` produces the exact same evaluated element
and DLEQ proof as `Standards.Rfc9578.VOPRF.respond`. -/
theorem rfc9578_issueToken_equiv
    {G : Type} [AddCommGroup G] [Module (ZMod Standards.Rfc9578.VOPRF.G.Order) G] [DecidableEq G]
    {g : G} {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod Standards.Rfc9578.VOPRF.G.Order}
    {hashes : DLEQHashes Standards.Rfc9578.VOPRF.G.Order G}
    (B : OPRFBridge Standards.Rfc9578.VOPRF.G
      (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
        Standards.Rfc9578.VOPRF.G.identifier)
      G g H1 H2 H2p H3 hashes)
    (skI : ZMod Standards.Rfc9578.VOPRF.G.Order)
    (keys : List (Standards.Rfc9578.VOPRF.G.Scalar × Standards.Rfc9578.VOPRF.G.Element))
    (req : BlindTokenRequest G) (hType : req.tokenType = tokenTypeVOPRF)
    (hblinded : req.blindedElement ≠ 0)
    (bMsg : Vector Standards.Byte Standards.Rfc9578.VOPRF.G.Ne)
    (hFind : Standards.Rfc9578.findKey Standards.Rfc9578.VOPRF.token_key_id keys
      (byteToStd req.truncatedTokenKeyId) = some (scalarToStd skI, B.toStd (skI • g)))
    (hDec : Standards.Rfc9578.VOPRF.G.DeserializeElement bMsg = some (B.toStd req.blindedElement))
    (hReqDecode : Standards.Rfc9846.decode
      (Standards.Rfc9578.TokenRequest.read Standards.Rfc9578.VOPRF.tokenType
        Standards.Rfc9578.VOPRF.G.Ne)
      (Standards.Rfc9578.TokenRequest.encode
        (T := Standards.Rfc9578.VOPRF.tokenType) ⟨byteToStd req.truncatedTokenKeyId, bMsg⟩).toList =
      some ⟨byteToStd req.truncatedTokenKeyId, bMsg⟩)
    (r : (ZMod Standards.Rfc9578.VOPRF.G.Order)ˣ) :
    (issueToken g hashes skI req r.val).bind (fun resp => do
        let evBytes ← Standards.Rfc9578.VOPRF.G.SerializeElement (B.toStd resp.evaluatedElement)
        pure (Standards.Rfc9578.VOPRF.TokenResponse.mk evBytes
          (Standards.Rfc9497.SerializeProof Standards.Rfc9578.VOPRF.G (proofToStd _ resp.proof)))) =
      Standards.Rfc9578.VOPRF.respond keys
        (Standards.Rfc9578.TokenRequest.encode
          (T := Standards.Rfc9578.VOPRF.tokenType) ⟨byteToStd req.truncatedTokenKeyId, bMsg⟩).toList
        (unitToRandomScalar Standards.Rfc9578.VOPRF.G.toGroup r) := by
  unfold issueToken Standards.Rfc9578.VOPRF.respond Standards.Rfc9497.SetupVOPRFServer
  simp only [hType, ↓reduceIte, hReqDecode, hFind, hDec, Option.bind_eq_bind, Option.bind_some]
  have hbe := rfc9497_voprf_blindEvaluate_equiv B skI hblinded r
  rw [← hbe]
  cases hv : RFC9497.voprfBlindEvaluate g hashes skI req.blindedElement r.val with
  | none => simp
  | some resp => simp

/-- **RFC 9578 `VOPRF.finalize` equivalence (`Section 5.3`)**: under valid `TokenResponse`
deserialization and nonzero group elements, `PrivacyPass.finalizeToken` agrees identically with
`Standards.Rfc9578.VOPRF.finalize`. -/
theorem rfc9578_finalizeToken_equiv
    (hPrime : Standards.Rfc9578.VOPRF.G.Order.Prime)
    {G : Type} [AddCommGroup G] [Module (ZMod Standards.Rfc9578.VOPRF.G.Order) G] [DecidableEq G]
    {g : G} {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod Standards.Rfc9578.VOPRF.G.Order}
    {hashes : DLEQHashes Standards.Rfc9578.VOPRF.G.Order G}
    (B : OPRFBridge Standards.Rfc9578.VOPRF.G
      (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
        Standards.Rfc9578.VOPRF.G.identifier)
      G g H1 H2 H2p H3 hashes)
    (pkI : G) (hpk : pkI ≠ 0)
    (nonce cd kid : Vector Standards.Byte 32)
    (r : (ZMod Standards.Rfc9578.VOPRF.G.Order)ˣ)
    (req : BlindTokenRequest G) (hType : req.tokenType = tokenTypeVOPRF)
    (hblinded : req.blindedElement ≠ 0)
    (resp : VerifiableEvaluation Standards.Rfc9578.VOPRF.G.Order G)
    (heval : resp.evaluatedElement ≠ 0)
    (respBytes : Standards.Bytes) (respWire : Standards.Rfc9578.VOPRF.TokenResponse)
    (hRespDec : Standards.Rfc9846.decode Standards.Rfc9578.VOPRF.TokenResponse.read respBytes =
      some respWire)
    (hEvDec : Standards.Rfc9578.VOPRF.G.DeserializeElement respWire.evaluate_msg =
      some (B.toStd resp.evaluatedElement))
    (hPrfDec : Standards.Rfc9497.DeserializeProof Standards.Rfc9578.VOPRF.G respWire.evaluate_proof =
      some (proofToStd _ resp.proof)) :
    let stored : Standards.Rfc9578.VOPRF.Stored :=
      ⟨⟨nonce, cd, kid⟩, unitToRandomScalar Standards.Rfc9578.VOPRF.G.toGroup r,
        B.toStd req.blindedElement⟩
    (finalizeToken g hashes H2 pkI (stdToBytes nonce.toList) (stdToBytes cd.toList)
        (stdToBytes kid.toList) r req resp).map (fun tok => bytesToStd tok.authenticator) =
      (Standards.Rfc9578.VOPRF.finalize (B.toStd pkI) stored respBytes).map
        (fun tok => tok.authenticator.toList) := by
  let _ : Fact Standards.Rfc9578.VOPRF.G.Order.Prime := ⟨hPrime⟩
  intro stored
  unfold finalizeToken Standards.Rfc9578.VOPRF.finalize Standards.Rfc9497.SetupVOPRFClient
  simp only [hType, ↓reduceIte, hRespDec, hEvDec, hPrfDec, Option.bind_eq_bind, Option.bind_some]
  let inp : Standards.Rfc9578.AuthenticatorInput Standards.Rfc9578.VOPRF.tokenType := ⟨nonce, cd, kid⟩
  have hti := rfc9578_tokenInput_equiv Standards.Rfc9578.VOPRF.tokenType rfl inp
  have htv : Standards.Rfc9578.VOPRF.tokenType.Value.toNat = tokenTypeVOPRF := rfl
  simp only [htv] at hti
  cases h : tokenInput ⟨tokenTypeVOPRF, stdToBytes nonce.toList, stdToBytes cd.toList,
      stdToBytes kid.toList⟩ with
  | none => rw [h] at hti; cases hti
  | some tiBytes =>
    rw [h] at hti
    simp only [Option.map_some, Option.some.injEq] at hti
    have htiEq : tiBytes = stdToBytes (Standards.Rfc9578.VOPRF.input inp).val := by
      change tiBytes = stdToBytes inp.encode.toList
      rw [← hti, stdToBytes_bytesToStd]
    rw [htiEq]
    simp only [Option.bind_some]
    have hfin := rfc9497_voprf_finalize_equiv B pkI (Standards.Rfc9578.VOPRF.input inp) r
      req.blindedElement resp hblinded hpk heval
    cases hv : RFC9497.voprfFinalize g hashes H2 pkI
        (stdToBytes (Standards.Rfc9578.VOPRF.input inp).val) r req.blindedElement resp with
    | none =>
      rw [hv] at hfin
      cases hs : Standards.Rfc9497.VOPRF.Finalize Standards.Rfc9578.VOPRF.G
          (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
            Standards.Rfc9578.VOPRF.G.identifier)
          (Standards.Rfc9578.VOPRF.input inp)
          (unitToRandomScalar Standards.Rfc9578.VOPRF.G.toGroup r)
          (B.toStd resp.evaluatedElement) (B.toStd req.blindedElement) (B.toStd pkI)
          (proofToStd Standards.Rfc9578.VOPRF.G resp.proof) with
      | none => simp [stored]
      | some a => simp [hs] at hfin
    | some auth =>
      rw [hv] at hfin
      cases hs : Standards.Rfc9497.VOPRF.Finalize Standards.Rfc9578.VOPRF.G
          (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
            Standards.Rfc9578.VOPRF.G.identifier)
          (Standards.Rfc9578.VOPRF.input inp)
          (unitToRandomScalar Standards.Rfc9578.VOPRF.G.toGroup r)
          (B.toStd resp.evaluatedElement) (B.toStd req.blindedElement) (B.toStd pkI)
          (proofToStd Standards.Rfc9578.VOPRF.G resp.proof) with
      | none => simp [hs] at hfin
      | some a =>
        simp only [hs, Option.map_some, Option.some.injEq] at hfin
        simp only [stored, Option.bind_some, Option.pure_def, Option.map_some,
          Option.some.injEq]
        exact hfin

/-- **RFC 9578 `VOPRF.verify` equivalence (`Section 5.4`)**: `PrivacyPass.verifyToken` accepts
a `Standards.Rfc9578.Token VOPRF.tokenType` if and only if `Standards.Rfc9578.VOPRF.verify`
returns `some true`. -/
theorem rfc9578_verifyToken_equiv
    {G : Type} [AddCommGroup G] [Module (ZMod Standards.Rfc9578.VOPRF.G.Order) G] [DecidableEq G]
    {g : G} {H1 : List Cslib.Crypto.Byte → G}
    {H2 : List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → G → List Cslib.Crypto.Byte}
    {H3 : List Cslib.Crypto.Byte → ZMod Standards.Rfc9578.VOPRF.G.Order}
    {hashes : DLEQHashes Standards.Rfc9578.VOPRF.G.Order G}
    (B : OPRFBridge Standards.Rfc9578.VOPRF.G
      (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
        Standards.Rfc9578.VOPRF.G.identifier)
      G g H1 H2 H2p H3 hashes)
    (skI : ZMod Standards.Rfc9578.VOPRF.G.Order)
    (tok : Standards.Rfc9578.Token Standards.Rfc9578.VOPRF.tokenType) :
    verifyToken H1 H2 skI
        ⟨tokenTypeVOPRF, stdToBytes tok.nonce.toList, stdToBytes tok.challenge_digest.toList,
          stdToBytes tok.token_key_id.toList, stdToBytes tok.authenticator.toList⟩ = true ↔
      Standards.Rfc9578.VOPRF.verify (scalarToStd skI) tok = some true := by
  rw [verifyToken_eq_true_iff]
  unfold Standards.Rfc9578.VOPRF.verify Standards.Rfc9497.SetupVOPRFServer
  have hti := rfc9578_tokenInput_equiv Standards.Rfc9578.VOPRF.tokenType rfl tok.toAuthenticatorInput
  have htv : Standards.Rfc9578.VOPRF.tokenType.Value.toNat = tokenTypeVOPRF := rfl
  simp only [htv] at hti
  cases h : tokenInput ⟨tokenTypeVOPRF, stdToBytes tok.nonce.toList,
      stdToBytes tok.challenge_digest.toList, stdToBytes tok.token_key_id.toList⟩ with
  | none => rw [h] at hti; cases hti
  | some tiBytes =>
    rw [h] at hti
    simp only [Option.map_some, Option.some.injEq] at hti
    have htiEq : tiBytes = stdToBytes (Standards.Rfc9578.VOPRF.input tok.toAuthenticatorInput).val := by
      change tiBytes = stdToBytes tok.toAuthenticatorInput.encode.toList
      rw [← hti, stdToBytes_bytesToStd]
    have heval := rfc9497_oprf_evaluate_equiv B skI
      (Standards.Rfc9578.VOPRF.input tok.toAuthenticatorInput)
    simp only [Token.input_eq, h, Option.some.injEq, true_and, exists_eq_left', htiEq]
    cases ho : RFC9497.evaluate H1 H2 skI
        (stdToBytes (Standards.Rfc9578.VOPRF.input tok.toAuthenticatorInput).val) with
    | none =>
      rw [ho] at heval
      cases hs : Standards.Rfc9497.OPRF.Evaluate Standards.Rfc9578.VOPRF.G
          (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
            Standards.Rfc9578.VOPRF.G.identifier)
          (scalarToStd skI) (Standards.Rfc9578.VOPRF.input tok.toAuthenticatorInput) with
      | none => simp [Option.bind]
      | some a => simp [hs] at heval
    | some out =>
      rw [ho] at heval
      cases hs : Standards.Rfc9497.OPRF.Evaluate Standards.Rfc9578.VOPRF.G
          (Standards.Rfc9497.CreateContextString Standards.Rfc9497.modeVOPRF
            Standards.Rfc9578.VOPRF.G.identifier)
          (scalarToStd skI) (Standards.Rfc9578.VOPRF.input tok.toAuthenticatorInput) with
      | none => simp [hs] at heval
      | some a =>
        simp only [hs, Option.map_some, Option.some.injEq] at heval
        dsimp only [bind, Option.bind, pure]
        simp only [Option.some.injEq]
        let a' : Vector Standards.Byte 48 := a
        let t' : Vector Standards.Byte 48 := tok.authenticator
        have hbeq : (a' == t') = true ↔ a' = t' := by
          rw [Vector.beq_eq_decide, decide_eq_true_eq]
          exact ⟨fun h => Vector.ext fun i hi => beq_iff_eq.mp (h i hi),
            fun h i _ => by rw [h, beq_iff_eq]⟩
        constructor
        · intro hEq
          exact hbeq.mpr (Vector.toList_inj.mp (by
            change a.toList = tok.authenticator.toList
            rw [← heval, hEq, bytesToStd_stdToBytes]))
        · intro hEq
          have hvec : a' = t' := hbeq.mp hEq
          apply bytesToStd_injective
          rw [heval, show a.toList = a'.toList from rfl, hvec, bytesToStd_stdToBytes]

/-! ## Section 7: Concrete Non-Vacuity Witnesses and Mechanized Divergence Counterexamples -/

section WitnessesAndCounterexamples

/-- Concrete prime-order group `ZMod 7` ciphersuite for non-vacuity and counterexamples. -/
private abbrev toySuite7 : Standards.Rfc9497.Ciphersuite where
  Order := 7
  nonzero := ⟨by decide⟩
  Element := ZMod 7
  add := (· + ·)
  neg := (- ·)
  mul := fun k x => (k.val : ZMod 7) * x
  equal := fun x y => decide (x = y)
  Identity := 0
  Generator := 1
  hashToGroup := fun x _ =>
    some (if x = [] then (0 : ZMod 7) else (1 : ZMod 7))
  hashToScalar := fun x _ =>
    if x = Standards.Rfc8032.ascii "Info" ++ [0x00, 0x01, 0x04] then
      Standards.GF.ofNat 7 4
    else
      Standards.GF.ofNat 7 2
  Ne := 1
  Ns := 1
  SerializeElement := fun x => some #v[BitVec.ofNat 8 x.val]
  DeserializeElement := fun v =>
    let x : ZMod 7 := (v[0].toNat : ZMod 7)
    if x = 0 then none else some x
  SerializeScalar := fun s => #v[BitVec.ofNat 8 s.val]
  DeserializeScalar := fun v => Standards.GF.ofNat? 7 v[0].toNat
  identifier := Standards.Rfc8032.ascii "toy7"
  Nh := 1
  Hash := fun x => some #v[BitVec.ofNat 8 (x.length % 256)]

private def toyCtx7 : Standards.Bytes :=
  Standards.Rfc9497.CreateContextString Standards.Rfc9497.modePOPRF toySuite7.identifier

private def toyH1 : List Cslib.Crypto.Byte → ZMod 7 :=
  fun x => if x = [] then 0 else 1

private def toyH2 : List Cslib.Crypto.Byte → ZMod 7 → List Cslib.Crypto.Byte :=
  fun input _ => [⟨(input.length + 13) % 256, Nat.mod_lt _ (by decide)⟩]

private def toyH2p : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → ZMod 7 → List Cslib.Crypto.Byte :=
  fun input info _ => [⟨(input.length + info.length + 15) % 256, Nat.mod_lt _ (by decide)⟩]

private def toyH3 : List Cslib.Crypto.Byte → ZMod 7 :=
  fun info => if info = [0x04] then 4 else 2

private def toyHashes7 : DLEQHashes 7 (ZMod 7) where
  batchWeight := fun _ _ _ _ => 2
  challenge := fun _ _ _ _ _ => 2

private theorem i2osp_2_1 : Standards.Rfc8017.I2OSP 1 2 = some #v[0x00, 0x01] := by
  obtain ⟨v, hv, hvL⟩ := I2OSP_toList_of_i2osp (by decide : Cslib.Crypto.i2osp 2 1 = some [0x00, 0x01])
  rw [hv]; congr 1; apply Vector.toList_inj.mp; exact hvL

private theorem i2osp_2_18 : Standards.Rfc8017.I2OSP 18 2 = some #v[0x00, 0x12] := by
  obtain ⟨v, hv, hvL⟩ := I2OSP_toList_of_i2osp (by decide : Cslib.Crypto.i2osp 2 18 = some [0x00, 0x12])
  rw [hv]; congr 1; apply Vector.toList_inj.mp; exact hvL

/-- **Non-vacuity witness**: `OPRFBridge` (and `DLEQBridge`, `GroupBridge`) is concretely
inhabited on `toySuite7` with prime order `7`. -/
example : Nonempty (OPRFBridge toySuite7 toyCtx7 (ZMod 7) (1 : ZMod 7)
    toyH1 toyH2 toyH2p toyH3 toyHashes7) := by
  refine ⟨{
    toStd := id
    toStd_zero := rfl
    toStd_gen := rfl
    toStd_add := fun _ _ => rfl
    toStd_smul := fun k x => by simp [toySuite7]
    equal_iff := fun _ _ => rfl
    ne_lt := by decide
    nh_lt := by decide
    seedDST_lt := by decide
    ser_total := fun x => ⟨#v[BitVec.ofNat 8 x.val], rfl⟩
    seed_hash_total := fun b =>
      ⟨#v[BitVec.ofNat 8 ((2 + 1 + 2 + (Standards.Rfc8032.ascii "Seed-" ++ toyCtx7).length) % 256)], by
        have hlen : (Standards.Rfc8032.ascii "Seed-" ++ toyCtx7).length = 18 := by decide
        have h2 : Standards.Rfc8017.I2OSP (Standards.Rfc8032.ascii "Seed-" ++ toyCtx7).length 2 =
            some #v[0x00, 0x12] := hlen ▸ i2osp_2_18
        simp only [i2osp_2_1, h2, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
        apply Vector.toList_inj.mp
        simp [hlen]⟩
    weight_eq := fun pk c d i hi bPk bC bD seed _ _ _ _ => by
      obtain ⟨vi, hvi⟩ := I2OSP2_exists hi
      have hne : (([0x00, 0x01] : Standards.Bytes) ++ seed.toList ++ vi.toList ++
          [0x00, 0x01] ++ bC.toList ++ [0x00, 0x01] ++ bD.toList ++
          Standards.Rfc8032.ascii "Composite") ≠
          Standards.Rfc8032.ascii "Info" ++ [0x00, 0x01, 0x04] := by
        intro heq
        have hlen := congrArg List.length heq
        simp [Standards.Rfc8032.ascii] at hlen
      simp only [i2osp_2_1, hvi, Option.bind_eq_bind, Option.bind_some,
        Standards.Rfc9497.Group.HashToScalar, Vector.toList_mk, hne, ↓reduceIte]
      congr 1
    challenge_eq := fun pk M Z t2 t3 bPk bM bZ b2 b3 _ _ _ _ _ => by
      have hne : (([0x00, 0x01] : Standards.Bytes) ++ bPk.toList ++ [0x00, 0x01] ++ bM.toList ++
          [0x00, 0x01] ++ bZ.toList ++ [0x00, 0x01] ++ b2.toList ++ [0x00, 0x01] ++ b3.toList ++
          Standards.Rfc8032.ascii "Challenge") ≠
          Standards.Rfc8032.ascii "Info" ++ [0x00, 0x01, 0x04] := by
        intro heq
        have hlen := congrArg List.length heq
        simp [Standards.Rfc8032.ascii] at hlen
      simp only [i2osp_2_1, Option.bind_eq_bind, Option.bind_some,
        Standards.Rfc9497.Group.HashToScalar, Vector.toList_mk, hne, ↓reduceIte]
      congr 1
    h1_eq := fun x => by
      simp [Standards.Rfc9497.Group.HashToGroup, toySuite7, toyH1, stdToBytes]
    h2_eq := fun input N bN _ => by
      obtain ⟨v1, hv1⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr input.2)
      simp only [hv1, i2osp_2_1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Option.some.injEq, toyH2, bytesToStd, List.map_cons, List.map_nil, stdToBytes_length]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        apply BitVec.eq_of_toNat_eq
        simp [Standards.Rfc8032.ascii]
        ring_nf
    h2_poprf_eq := fun input info N bN _ => by
      obtain ⟨v1, hv1⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr input.2)
      obtain ⟨v2, hv2⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
      simp only [hv1, hv2, i2osp_2_1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Option.some.injEq, toyH2p, bytesToStd, List.map_cons, List.map_nil, stdToBytes_length]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        apply BitVec.eq_of_toNat_eq
        simp [Standards.Rfc8032.ascii]
        ring_nf
    h3_eq := fun info => by
      obtain ⟨vi, hvi⟩ := I2OSP2_exists (Nat.lt_succ_iff.mpr info.2)
      simp only [hvi, Option.bind_eq_bind, Option.bind_some, Standards.Rfc9497.Group.HashToScalar,
        toyH3]
      by_cases hinfo : info.val = [0x04]
      · have hvi' : vi = #v[0x00, 0x01] := by
          rw [hinfo] at hvi
          exact Option.some.inj (hvi.symm.trans i2osp_2_1)
        simp only [hinfo, hvi', Vector.toList_mk, List.append_assoc,
          List.cons_append, List.nil_append, ↓reduceIte, Option.some.injEq]
        apply Fin.ext; decide
      · have hst : stdToBytes info.val ≠ [0x04] := by
          intro hc
          apply hinfo
          have h1 := congrArg bytesToStd hc
          rw [bytesToStd_stdToBytes] at h1
          exact h1
        have hne : Standards.Rfc8032.ascii "Info" ++ vi.toList ++ info.val ≠
            Standards.Rfc8032.ascii "Info" ++ [0x00, 0x01, 0x04] := by
          intro hc
          have htail : vi.toList ++ info.val = [0x00, 0x01] ++ [0x04] :=
            List.append_cancel_left (as := Standards.Rfc8032.ascii "Info")
              (by simpa [List.append_assoc] using hc)
          have hsplit := List.append_inj htail (by simp)
          exact hinfo hsplit.2
        simp only [hne, hst, ↓reduceIte, Option.some.injEq]
        apply Fin.ext; decide
  }⟩

/-- **Divergence Counterexample 1 (`RFC 9497 Section 3.3.3` POPRF `Blind`)**:
When `sk = 3`, `pk = 3 • 1 = 3`, `H1([0x01]) = 1 ≠ 0`, and `H3([0x04]) = 4 = -3 (mod 7)`,
`tweakedKey = pk + H3(info) • g = 0 = Identity`.
`Standards.Rfc9497.POPRF.Blind` aborts early with `none` (`InvalidInputError`), whereas
`CslibFrontier`'s `RFC9497.blind` (which the docstring claims is shared across OPRF, VOPRF,
and POPRF) returns `some _`. -/
theorem counterexample_poprf_blind_zero_tweak :
    let input : Standards.Rfc9497.PrivateInput := ⟨[0x01], by decide⟩
    let info : Standards.Rfc9497.PublicInput := ⟨[0x04], by decide⟩
    let r : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
    letI : Nontrivial (ZMod 7) := ZMod.nontrivial_iff.mpr (by decide)
    Standards.Rfc9497.POPRF.Blind toySuite7 toyCtx7 input info (3 : ZMod 7)
        (unitToRandomScalar toySuite7.toGroup r) = none ∧
      (RFC9497.blind toyH1 [0x01] r).isSome = true := by
  constructor
  · have hi1 : Standards.Rfc8017.I2OSP ([0x04] : Standards.Bytes).length 2 = some #v[0x00, 0x01] :=
      i2osp_2_1
    simp only [Standards.Rfc9497.POPRF.Blind, Standards.Rfc9497.Group.HashToGroup,
      Standards.Rfc9497.Group.HashToScalar, Standards.Rfc9497.Group.ScalarMultGen,
      hi1, Option.bind_eq_bind, Option.bind_some, Vector.toList_mk, List.append_assoc]
    decide
  · decide

/-- **Divergence Counterexample 2 (`RFC 9577 Section 2.1.1` / `RFC 9578 Section 8.2.1`
`TokenChallenge` length bounds)**: `PrivacyPass.serializeTokenChallenge` and
`parseTokenChallenge` accept `issuerName = []` (violating `opaque issuer_name<1..2^16-1>`) and
`redemptionContext = [0xaa]` (violating `redemption_context.length ∈ {0, 32}` and the
MUST-ignore rule), whereas `Standards.Rfc9846.decode (Standards.Rfc9578.TokenChallenge.read ...)`
returns `none`. -/
theorem counterexample_privpass_tokenChallenge_invalid_lengths :
    let badCh : TokenChallenge := ⟨tokenTypeVOPRF, [], [0xaa], []⟩
    ∃ wire : List Cslib.Crypto.Byte,
      serializeTokenChallenge badCh = some wire ∧
      parseTokenChallenge wire = some badCh ∧
      Standards.Rfc9846.decode
        (Standards.Rfc9578.TokenChallenge.read Standards.Rfc9578.VOPRF.tokenType)
        (bytesToStd wire) = none := by
  refine ⟨[0x00, 0x01, 0x00, 0x00, 0x01, 0xaa, 0x00, 0x00], by decide, by decide, by decide⟩

/-- **Divergence Counterexample 3 (`RFC 9578 Section 5.2`, `issueToken` ignores
`truncatedTokenKeyId`)**: `PrivacyPass.issueToken` accepts `req.truncatedTokenKeyId = 0xff` even
when the issuer's sole key has `truncatedKeyId = 0x21`, whereas `Standards.Rfc9578.findKey`
rejects `0xff` with `none` (HTTP 422). -/
theorem counterexample_privpass_issueToken_ignores_truncatedKeyId :
    let kid : Vector Standards.Byte 32 := Vector.replicate 32 0x21
    let badReq : BlindTokenRequest (ZMod 7) := ⟨tokenTypeVOPRF, 0xff, (3 : ZMod 7)⟩
    (issueToken (1 : ZMod 7) toyHashes7 (3 : ZMod 7) badReq (4 : ZMod 7)).isSome = true ∧
      Standards.Rfc9578.findKey (fun _ : Unit => some kid) [((), ())] 0xff = none := by
  decide

private abbrev d23 : schnorrDecodableGroups.Desc :=
  (⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩ : SchnorrGroup.Desc)

private abbrev d23Cfg (mode : Mode) : GroupWireConfig schnorrDecodableGroups d23 :=
  GroupWireConfig.ofI2osp schnorrDecodableGroups d23 mode .p256Sha256 2

private abbrev d23Cfg384 : GroupWireConfig schnorrDecodableGroups d23 :=
  GroupWireConfig.ofI2osp schnorrDecodableGroups d23 .voprf .p384Sha384 2

/-- **Divergence Counterexample 4 (`RFC 9497 Sections 2.1, 3.1, 4.1-4.5`,
`WireChallengeSpec` omits `HashToScalar` DST)**: `Protocol.wordDleqRomVerify` and
`wordDleqRomProve` are definitionally equal across `.voprf` vs `.poprf` and across
`P256-SHA256` vs `P384-SHA384`, even though their RFC 9497 `HashToScalar` DSTs are distinct. -/
theorem counterexample_protocol_rom_ignores_mode_and_suite :
    wordDleqRomVerify schnorrDecodableGroups d23 (d23Cfg .voprf) =
      wordDleqRomVerify schnorrDecodableGroups d23 (d23Cfg .poprf) ∧
    wordDleqRomVerify schnorrDecodableGroups d23 (d23Cfg .voprf) =
      wordDleqRomVerify schnorrDecodableGroups d23 d23Cfg384 ∧
    (d23Cfg .voprf).hashToScalarDST ≠ (d23Cfg .poprf).hashToScalarDST ∧
    (d23Cfg .voprf).hashToScalarDST ≠ d23Cfg384.hashToScalarDST := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem schnorr_d23_encode_zero :
    letI := schnorrDecodableGroups.addCommGroup d23
    schnorrDecodableGroups.encode d23 0 = [true] := by
  change SchnorrGroup.encode d23 0 = [true]
  unfold SchnorrGroup.encode
  have _ : Fact d23.modulus.Prime := ⟨d23.prime_modulus⟩
  change ((1 : ZMod 23).val).bits = [true]
  rw [ZMod.val_one]
  rfl

private theorem schnorr_d23_encode_gen :
    schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23) = [false, true] := by
  change SchnorrGroup.encode d23 (SchnorrGroup.generator d23) = [false, true]
  rw [SchnorrGroup.encode_generator]
  decide

/-- **Non-vacuity witness**: `wordOPRFBridge` (and the word-level protocol equivalence theorems)
is concretely inhabited on `schnorrDecodableGroups d23` with `GroupWireConfig.ofI2osp`. -/
example :
    let H : HashOracles := ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => [4]⟩
    Nonempty (letI := schnorrDecodableGroups.addCommGroup d23
      letI := schnorrDecodableGroups.module d23
      letI : DecidableEq (schnorrDecodableGroups.Carrier d23) := fun x y =>
        decidable_of_iff (schnorrDecodableGroups.encode d23 x = schnorrDecodableGroups.encode d23 y)
          (schnorrDecodableGroups.encode_injective d23).eq_iff
      OPRFBridge (stdSuiteOfWord schnorrDecodableGroups d23 (d23Cfg .voprf) H 2 1)
        (Standards.Rfc9497.CreateContextString (byteToStd Mode.voprf.toByte)
          (bytesToStd Wire.Ciphersuite.p256Sha256.params.suiteIDBytes))
        (schnorrDecodableGroups.Carrier d23) (schnorrDecodableGroups.generator d23)
        (fun x => (schnorrDecodableGroups.decode d23 (H.hashToGroup (d23Cfg .voprf).hashToGroupDST x)).getD 0)
        (fun input u => match (d23Cfg .voprf).serializeElem (schnorrDecodableGroups.encode d23 u) with
          | some b => match Wire.finalizeInput input b with | some finIn => H.hash finIn | none => []
          | none => [])
        (fun input info u => match (d23Cfg .voprf).serializeElem (schnorrDecodableGroups.encode d23 u) with
          | some b => match Wire.poprfFinalizeInput input info b with | some finIn => H.hash finIn | none => []
          | none => [])
        (fun info => match Wire.framedInfo info with
          | some infoIn => (H.hashToScalar (d23Cfg .voprf).hashToScalarDST infoIn : ZMod (schnorrDecodableGroups.order d23))
          | none => 0)
        ((d23Cfg .voprf).toDLEQHashes schnorrDecodableGroups d23 H)) := by
  let H : HashOracles := ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => [4]⟩
  refine ⟨wordOPRFBridge schnorrDecodableGroups d23 (d23Cfg .voprf) H 2 1 (by decide) (by decide)
    (fun x => ?_) (fun _ => rfl) (fun _ => ⟨schnorrDecodableGroups.generator d23, schnorr_d23_encode_gen.symm⟩)⟩
  have his : SchnorrGroup.isElem (d23, schnorrDecodableGroups.encode d23 x) = true :=
    SchnorrGroup.isElem_encode d23 x
  simp only [SchnorrGroup.isElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at his
  have hlt : Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x) < 256 ^ 2 := by
    have := his.2.2.1; change Turing.MultiTapeTM.ofBits _ < 23 at this; omega
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hlt)
  refine ⟨bs, ?_, Cslib.Crypto.i2osp_length hbs⟩
  have hbits : (Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x)).bits =
      schnorrDecodableGroups.encode d23 x := his.1
  simp [d23Cfg, GroupWireConfig.ofI2osp, i2ospSerializeWord, hbits, hbs]

/-- **Non-vacuity witness**: RFC 9578 wire-codec equivalences are concretely inhabited on
`Standards.Rfc9578.VOPRF.tokenType`. -/
example :
    ∃ (c : Standards.Rfc9578.TokenChallenge Standards.Rfc9578.VOPRF.tokenType)
      (req : Standards.Rfc9578.TokenRequest Standards.Rfc9578.VOPRF.tokenType Standards.Rfc9578.VOPRF.G.Ne)
      (resp : Standards.Rfc9578.VOPRF.TokenResponse)
      (tok : Standards.Rfc9578.Token Standards.Rfc9578.VOPRF.tokenType),
      (serializeTokenChallenge ⟨0x0001, stdToBytes c.issuer_name.val,
        stdToBytes c.redemption_context.val, stdToBytes c.origin_info.val⟩).map bytesToStd = some c.encode ∧
      (serializeTokenRequest Standards.Rfc9578.VOPRF.G.Ne
        ⟨0x0001, stdToByte req.truncated_token_key_id, stdToBytes req.blinded_msg.toList⟩).map bytesToStd =
        some req.encode.toList ∧
      (serializeTokenResponse Standards.Rfc9578.VOPRF.G.Ne
        (Standards.Rfc9578.VOPRF.G.Ns + Standards.Rfc9578.VOPRF.G.Ns)
        ⟨stdToBytes resp.evaluate_msg.toList, stdToBytes resp.evaluate_proof.toList⟩).map bytesToStd =
        some resp.encode.toList ∧
      (serializeToken Standards.Rfc9578.VOPRF.tokenType.Nk
        ⟨0x0001, stdToBytes tok.nonce.toList, stdToBytes tok.challenge_digest.toList,
          stdToBytes tok.token_key_id.toList, stdToBytes tok.authenticator.toList⟩).map bytesToStd =
        some tok.encode.toList := by
  let c : Standards.Rfc9578.TokenChallenge Standards.Rfc9578.VOPRF.tokenType :=
    ⟨⟨Standards.Rfc8032.ascii "issuer.example", by decide⟩,
     ⟨[], by decide⟩,
     ⟨[], by decide⟩,
     Or.inl rfl⟩
  let req : Standards.Rfc9578.TokenRequest Standards.Rfc9578.VOPRF.tokenType Standards.Rfc9578.VOPRF.G.Ne :=
    ⟨0x21, Vector.replicate _ 0x02⟩
  let resp : Standards.Rfc9578.VOPRF.TokenResponse :=
    ⟨Vector.replicate _ 0x03, Vector.replicate _ 0x04⟩
  let tok : Standards.Rfc9578.Token Standards.Rfc9578.VOPRF.tokenType :=
    ⟨⟨Vector.replicate 32 0x05, Vector.replicate 32 0x06, Vector.replicate 32 0x07⟩,
     Vector.replicate _ 0x08⟩
  exact ⟨c, req, resp, tok,
    rfc9578_serializeTokenChallenge_equiv _ c,
    rfc9578_serializeTokenRequest_equiv _ _ req,
    rfc9578_serializeTokenResponse_equiv resp,
    rfc9578_serializeToken_equiv _ rfl tok⟩

/-- **Divergence Counterexample 5 (`RFC 9497 Section 3.3`, `.poprf`
`wordProtocolFinalize` skips `F.isElem` / `wordCheckNonzero` on `pkWord`)**:
On `schnorrDecodableGroups d23`, non-canonical `pkWord = [false, true, false]` (trailing `false`)
and out-of-range `pkWord = (25 : ℕ).bits` both fail `schnorrDecodableGroups.isElem`, yet
`wordPoprfTweakedPK` maps them to valid nonzero `encode d23 (4 • g)` and `wordProtocolFinalize`
returns `some _`! -/
theorem counterexample_protocol_poprf_finalize_skips_pk_check :
    let H : HashOracles := ⟨fun _ _ => [false, true], fun _ _ => 3, fun _ => [4]⟩
    let nonCanonPk : List Bool := [false, true, false]
    let outOfRangePk : List Bool := (25 : ℕ).bits
    let st : OPRF1BlindState := ⟨1, [false, true]⟩
    let evalWord : List Bool := (8 : ℕ).bits
    let prf : WordDleqProof := ⟨3, 2⟩
    schnorrDecodableGroups.isElem (d23, nonCanonPk) = false ∧
    schnorrDecodableGroups.isElem (d23, outOfRangePk) = false ∧
    wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) H nonCanonPk
      [1] [1, 2] st evalWord (some prf) = some [4] ∧
    wordProtocolFinalize schnorrDecodableGroups d23 (d23Cfg .poprf) H outOfRangePk
      [1] [1, 2] st evalWord (some prf) = some [4] := by
  intro H nonCanonPk outOfRangePk st evalWord prf
  let _ := schnorrDecodableGroups.addCommGroup d23
  let _ := schnorrDecodableGroups.module d23
  let g := schnorrDecodableGroups.generator d23
  have h1 : schnorrDecodableGroups.isElem (d23, [false, true, false]) = false := by
    simp [schnorrDecodableGroups_isElem]; decide
  have h2 : schnorrDecodableGroups.isElem (d23, (25 : ℕ).bits) = false := by
    simp [schnorrDecodableGroups_isElem]; decide
  have hSer : ∀ x : schnorrDecodableGroups.Carrier d23,
      ∃ b, (d23Cfg .poprf).serializeElem (schnorrDecodableGroups.encode d23 x) = some b ∧
        b.length < 65536 := fun x => by
    have his : SchnorrGroup.isElem (d23, schnorrDecodableGroups.encode d23 x) = true :=
      SchnorrGroup.isElem_encode d23 x
    simp only [SchnorrGroup.isElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at his
    have hlt : Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x) < 256 ^ 2 := by
      have := his.2.2.1; change Turing.MultiTapeTM.ofBits _ < 23 at this; omega
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (Cslib.Crypto.i2osp_isSome_iff.mpr hlt)
    refine ⟨bs, ?_, by rw [Cslib.Crypto.i2osp_length hbs]; decide⟩
    have hbits : (Turing.MultiTapeTM.ofBits (schnorrDecodableGroups.encode d23 x)).bits =
        schnorrDecodableGroups.encode d23 x := his.1
    simp [d23Cfg, GroupWireConfig.ofI2osp, i2ospSerializeWord, hbits, hbs]
  have hEncode : ∀ a : ℕ,
      schnorrDecodableGroups.encode d23 ((a : ZMod (schnorrDecodableGroups.order d23)) • g) =
        (2 ^ a % 23).bits := by
    intro a
    have hsm : schnorrDecodableGroups.encode d23 ((a : ZMod (schnorrDecodableGroups.order d23)) • g) =
        SchnorrGroup.smul (d23, a, SchnorrGroup.encode d23 (SchnorrGroup.generator d23)) :=
      (SchnorrGroup.smul_encode d23 a (SchnorrGroup.generator d23)).symm
    rw [hsm, SchnorrGroup.encode_generator]
    simp [SchnorrGroup.smul]
  have hEvalEnc : (8 : ℕ).bits =
      schnorrDecodableGroups.encode d23 ((3 : ZMod (schnorrDecodableGroups.order d23)) • g) :=
    (by decide : (8 : ℕ).bits = (2 ^ 3 % 23).bits).trans (hEncode 3).symm
  have hReqEnc : [false, true] =
      schnorrDecodableGroups.encode d23 ((1 : ZMod (schnorrDecodableGroups.order d23)) • g) :=
    (by decide : [false, true] = (2 ^ 1 % 23).bits).trans (hEncode 1).symm
  have hTpkEnc : (16 : ℕ).bits =
      schnorrDecodableGroups.encode d23 ((4 : ZMod (schnorrDecodableGroups.order d23)) • g) :=
    (by decide : (16 : ℕ).bits = (2 ^ 4 % 23).bits).trans (hEncode 4).symm
  have hTpk1 : WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
      [false, true, false] 3 =
      schnorrDecodableGroups.encode d23 ((4 : ZMod (schnorrDecodableGroups.order d23)) • g) := by
    rw [← hTpkEnc]
    change SchnorrGroup.add (d23, [false, true, false], SchnorrGroup.smul (d23, 3, SchnorrGroup.encode d23 (SchnorrGroup.generator d23))) = _
    rw [SchnorrGroup.encode_generator]; decide
  have hTpk2 : WordPPT.wordPoprfTweakedPK schnorrDecodableGroups.toPrimeOrderGroupFamily d23
      (25 : ℕ).bits 3 =
      schnorrDecodableGroups.encode d23 ((4 : ZMod (schnorrDecodableGroups.order d23)) • g) := by
    rw [← hTpkEnc]
    change SchnorrGroup.add (d23, (25 : ℕ).bits, SchnorrGroup.smul (d23, 3, SchnorrGroup.encode d23 (SchnorrGroup.generator d23))) = _
    rw [SchnorrGroup.encode_generator]; decide
  have hChall : ∀ (a b c d e : schnorrDecodableGroups.Carrier d23),
      ((d23Cfg .poprf).toDLEQHashes schnorrDecodableGroups d23 H).challenge a b c d e =
        (3 : ZMod (schnorrDecodableGroups.order d23)) := by
    intro a b c d e
    obtain ⟨ba, hba, haL⟩ := hSer a
    obtain ⟨bb, hbb, hbL⟩ := hSer b
    obtain ⟨bc, hbc, hcL⟩ := hSer c
    obtain ⟨bd, hbd, hdL⟩ := hSer d
    obtain ⟨be, hbe, heL⟩ := hSer e
    obtain ⟨chIn, hChIn⟩ := Option.isSome_iff_exists.mp
      (Wire.challengeInput_isSome_iff.mpr ⟨haL, hbL, hcL, hdL, heL⟩)
    simp only [GroupWireConfig.toDLEQHashes, GroupWireConfig.challengeHash, wordDleqChallenge,
      wireChallengeTranscript, hba, hbb, hbc, hbd, hbe, hChIn, Option.bind_eq_bind,
      Option.bind_some, Option.map_some, H]
    rfl
  have hVerify : wordDleqVerifyProof schnorrDecodableGroups d23 (d23Cfg .poprf) H
      (schnorrDecodableGroups.encode d23 ((4 : ZMod (schnorrDecodableGroups.order d23)) • g))
      [(8 : ℕ).bits] [[false, true]] ⟨3, 2⟩ = true := by
    have hlist1 : [(8 : ℕ).bits] =
        List.ofFn (fun _ : Fin 1 => schnorrDecodableGroups.encode d23 ((3 : ZMod (schnorrDecodableGroups.order d23)) • g)) :=
      congrArg (· :: []) hEvalEnc
    have hlist2 : [[false, true]] =
        List.ofFn (fun _ : Fin 1 => schnorrDecodableGroups.encode d23 ((1 : ZMod (schnorrDecodableGroups.order d23)) • g)) :=
      congrArg (· :: []) hReqEnc
    rw [hlist1, hlist2, wordDleqVerifyProof_eq_batchedVerifyProof schnorrDecodableGroups d23
      (d23Cfg .poprf) H ((4 : ZMod (schnorrDecodableGroups.order d23)) • g) (k := 1) (by decide)
      (fun _ => (3 : ZMod (schnorrDecodableGroups.order d23)) • g)
      (fun _ => (1 : ZMod (schnorrDecodableGroups.order d23)) • g) ⟨3, 2⟩
      (by decide) (by decide) hSer (fun _ => by simp [H])]
    unfold verifyProof
    simp only [hChall]
    rfl
  have hReqNz : WordPPT.wordCheckNonzero schnorrDecodableGroups d23 [false, true] = true := by
    simp [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem, schnorr_d23_encode_zero]; decide
  have hEvalNz : WordPPT.wordCheckNonzero schnorrDecodableGroups d23 (8 : ℕ).bits = true := by
    simp [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem, schnorr_d23_encode_zero]; decide
  have hTpkNz : WordPPT.wordCheckNonzero schnorrDecodableGroups d23
      (schnorrDecodableGroups.encode d23 ((4 : ZMod (schnorrDecodableGroups.order d23)) • g)) = true := by
    rw [← hTpkEnc]
    simp [WordPPT.wordCheckNonzero, schnorrDecodableGroups_isElem, schnorr_d23_encode_zero]; decide
  have hUnb : WordPPT.wordUnblind schnorrDecodableGroups d23 1 (8 : ℕ).bits =
      some (schnorrDecodableGroups.encode d23 ((3 : ZMod (schnorrDecodableGroups.order d23)) • g)) := by
    rw [hEvalEnc, WordPPT.wordUnblind_encode]
    simp
  have hInfo : Wire.framedInfo [1, 2] = some [0x49, 0x6e, 0x66, 0x6f, 0x00, 0x02, 1, 2] := by decide
  have hSerEval : (d23Cfg .poprf).serializeElem
      (schnorrDecodableGroups.encode d23 ((3 : ZMod (schnorrDecodableGroups.order d23)) • g)) =
      some [0x00, 0x08] := by
    rw [← hEvalEnc]; decide
  have hFinIn : (Wire.poprfFinalizeInput [1] [1, 2] [0x00, 0x08]).isSome = true := by decide
  obtain ⟨finIn, hFin⟩ := Option.isSome_iff_exists.mp hFinIn
  have hMode : (d23Cfg .poprf).mode = .poprf := rfl
  have hHs : H.hashToScalar (d23Cfg .poprf).hashToScalarDST
      [0x49, 0x6e, 0x66, 0x6f, 0x00, 0x02, 1, 2] = 3 := rfl
  have hHashFin : H.hash finIn = [4] := rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · dsimp only [nonCanonPk, st, evalWord, prf]
    unfold wordProtocolFinalize
    simp only [hReqNz, hEvalNz, hMode, hInfo, hHs, hTpk1, hTpkNz, hVerify,
      hUnb, hSerEval, hFin, hHashFin, guard_true, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  · dsimp only [outOfRangePk, st, evalWord, prf]
    unfold wordProtocolFinalize
    simp only [hReqNz, hEvalNz, hMode, hInfo, hHs, hTpk2, hTpkNz, hVerify,
      hUnb, hSerEval, hFin, hHashFin, guard_true, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

/-- **Divergence Counterexample 6 (`RFC 9497 Sections 2.2.1-2.2.2` nonempty batch precondition)**:
`BatchedDLEQ.verifyProof` accepts an empty batch `([], [])`, whereas RFC 9497 Sections 2.2.1-2.2.2
and `Standards.Rfc9497.VerifyProof` (`[NeZero m]`) require nonempty lists. -/
theorem counterexample_empty_batch_accepted :
    let emptyStmt : BatchedStatement (ZMod 7) := ⟨(3 : ZMod 7), [], [], rfl⟩
    verifyProof (1 : ZMod 7) toyHashes7.challenge emptyStmt (toyHashes7.weights emptyStmt)
      ⟨2, 0⟩ = true := by
  decide

end WitnessesAndCounterexamples

end SpecEquiv.Rfc9497OprfRfc9578PrivPass
