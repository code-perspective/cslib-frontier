/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger

Equivalence proofs comparing `CslibFrontier.Crypto.Protocols.Argon2.Spec`
(and `hPrime` in `CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b`) against
the reference specification `Standards.Rfc9106` (Copyright (c) 2026 Anthropic PBC,
MIT OR CC0-1.0, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).
-/

import CslibFrontier.Crypto.Protocols.Argon2.Spec
import Standards.Rfc9106.Lemmas

namespace SpecEquiv.Rfc9106Argon2

open Cslib.Crypto.Protocols.Argon2
open scoped Standards

/-! ### 1. Representation bridges: bytes, variants, and RFC 9106 Section 3.1 inputs -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a reference `Standards.Byte` (`BitVec 8`). -/
def byteToRef (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a reference `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def refToByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

@[simp] theorem refToByte_byteToRef (b : Cslib.Crypto.Byte) :
    refToByte (byteToRef b) = b := by
  simp [byteToRef, refToByte]

@[simp] theorem byteToRef_refToByte (b : Standards.Byte) :
    byteToRef (refToByte b) = b := by
  simp [byteToRef, refToByte]

@[simp] theorem toNat_byteToRef (b : Cslib.Crypto.Byte) :
    (byteToRef b).toNat = b.val := rfl

@[simp] theorem val_refToByte (b : Standards.Byte) :
    (refToByte b).val = b.toNat := rfl

/-- Convert a `Cslib` byte list to a reference `Standards.Bytes` list. -/
def bytesToRef (xs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  xs.map byteToRef

/-- Convert a reference `Standards.Bytes` list to a `Cslib` byte list. -/
def refToBytes (xs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  xs.map refToByte

@[simp] theorem refToBytes_bytesToRef (xs : List Cslib.Crypto.Byte) :
    refToBytes (bytesToRef xs) = xs := by
  simp [bytesToRef, refToBytes, Function.comp_def]

@[simp] theorem bytesToRef_refToBytes (xs : Standards.Bytes) :
    bytesToRef (refToBytes xs) = xs := by
  simp [bytesToRef, refToBytes, Function.comp_def]

@[simp] theorem bytesToRef_length (xs : List Cslib.Crypto.Byte) :
    (bytesToRef xs).length = xs.length := by
  simp [bytesToRef]

@[simp] theorem refToBytes_length (xs : Standards.Bytes) :
    (refToBytes xs).length = xs.length := by
  simp [refToBytes]

@[simp] theorem bytesToRef_append (xs ys : List Cslib.Crypto.Byte) :
    bytesToRef (xs ++ ys) = bytesToRef xs ++ bytesToRef ys := by
  simp [bytesToRef]

@[simp] theorem refToBytes_append (xs ys : Standards.Bytes) :
    refToBytes (xs ++ ys) = refToBytes xs ++ refToBytes ys := by
  simp [refToBytes]

@[simp] theorem bytesToRef_take (n : Nat) (xs : List Cslib.Crypto.Byte) :
    bytesToRef (xs.take n) = (bytesToRef xs).take n := by
  simp [bytesToRef]

@[simp] theorem refToBytes_take (n : Nat) (xs : Standards.Bytes) :
    refToBytes (xs.take n) = (refToBytes xs).take n := by
  simp [refToBytes]

theorem bytesToRef_injective : Function.Injective bytesToRef := by
  intro xs ys h
  have := congrArg refToBytes h
  simpa using this

/-- Convert RFC 9106 numeric type `y : Fin 3` to `Argon2Type`. -/
def argon2TypeOfFin : Fin 3 → Argon2Type
  | ⟨0, _⟩ => .argon2d
  | ⟨1, _⟩ => .argon2i
  | ⟨2, _⟩ => .argon2id

/-- Convert `Argon2Type` to RFC 9106 numeric type `y : Fin 3`. -/
def argon2TypeToFin : Argon2Type → Fin 3
  | .argon2d => Standards.Rfc9106.Argon2d
  | .argon2i => Standards.Rfc9106.Argon2i
  | .argon2id => Standards.Rfc9106.Argon2id

@[simp] theorem argon2TypeOfFin_toFin (t : Argon2Type) :
    argon2TypeOfFin (argon2TypeToFin t) = t := by
  cases t <;> rfl

@[simp] theorem argon2TypeToFin_ofFin (y : Fin 3) :
    argon2TypeToFin (argon2TypeOfFin y) = y := by
  match y with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

@[simp] theorem toNat_argon2TypeOfFin (y : Fin 3) :
    (argon2TypeOfFin y).toNat = y.val := by
  match y with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- RFC 9106 Section 3.1 byte-length preconditions on `Argon2Input` (`≤ 2^32 - 1` bytes each).
Note: `CslibFrontier/Crypto/Protocols/Argon2/Spec.lean` omits this predicate on `Argon2Input`,
so inputs exceeding `2^32 - 1` bytes wrap modulo `2^32` in `initialHash`. -/
def Argon2InputValid (inp : Argon2Input) : Prop :=
  inp.password.length < 2 ^ 32 ∧
  inp.salt.length < 2 ^ 32 ∧
  inp.secret.length < 2 ^ 32 ∧
  inp.associatedData.length < 2 ^ 32

instance (inp : Argon2Input) : Decidable (Argon2InputValid inp) := by
  unfold Argon2InputValid
  infer_instance

/-- Extract `Argon2Params` from a reference `Standards.Rfc9106.Inputs` record. -/
def paramsOfInputs (I : Standards.Rfc9106.Inputs) : Argon2Params where
  lanes := I.p
  tagLen := I.T
  memKiB := I.m
  passes := I.t
  version := I.v.toNat
  variant := argon2TypeOfFin I.y

/-- Extract `Argon2Input` from a reference `Standards.Rfc9106.Inputs` record. -/
def inputOfInputs (I : Standards.Rfc9106.Inputs) : Argon2Input where
  password := refToBytes I.P
  salt := refToBytes I.S
  secret := refToBytes I.K
  associatedData := refToBytes I.X

theorem paramsOfInputs_valid (I : Standards.Rfc9106.Inputs) :
    (paramsOfInputs I).Valid := by
  have hr := I.range
  rcases hr with ⟨_, _, ⟨hp1, hp2⟩, ⟨hT1, hT2⟩, ⟨hm1, hm2⟩, ⟨ht1, ht2⟩, hv, _, _⟩
  simp only [Argon2Params.Valid, paramsOfInputs, hv]
  exact ⟨hp1, by omega, hT1, by omega, hm1, by omega, ht1, by omega, rfl⟩

theorem inputOfInputs_valid (I : Standards.Rfc9106.Inputs) :
    Argon2InputValid (inputOfInputs I) := by
  have hr := I.range
  rcases hr with ⟨hP, hS, _, _, _, _, _, hK, hX⟩
  simp only [Argon2InputValid, inputOfInputs, refToBytes_length]
  omega

/-- Construct a reference `Standards.Rfc9106.Inputs` record from valid `Argon2Params` and
valid `Argon2Input`. -/
@[reducible] def inputsOfParamsInput (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input) : Standards.Rfc9106.Inputs where
  P := bytesToRef input.password
  S := bytesToRef input.salt
  p := params.lanes
  T := params.tagLen
  m := params.memKiB
  t := params.passes
  v := 0x13
  K := bytesToRef input.secret
  X := bytesToRef input.associatedData
  y := argon2TypeToFin params.variant
  range := by
    rcases hp with ⟨hp1, hp2, hT1, hT2, hm1, hm2, ht1, ht2, _⟩
    rcases hi with ⟨hP, hS, hK, hX⟩
    simp only [bytesToRef_length]
    exact ⟨by omega, by omega, ⟨hp1, by omega⟩, ⟨hT1, by omega⟩,
      ⟨hm1, by omega⟩, ⟨ht1, by omega⟩, trivial, by omega, by omega⟩

@[simp] theorem paramsOfInputs_inputsOfParamsInput (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input) :
    paramsOfInputs (inputsOfParamsInput params input hp hi) = params := by
  have hv : params.version = 0x13 := hp.2.2.2.2.2.2.2.2
  cases params with
  | mk lanes tagLen memKiB passes version variant =>
    dsimp only at hv
    subst hv
    cases variant <;> rfl

@[simp] theorem inputOfInputs_inputsOfParamsInput (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input) :
    inputOfInputs (inputsOfParamsInput params input hp hi) = input := by
  cases input with
  | mk password salt secret associatedData =>
    change Argon2Input.mk (refToBytes (bytesToRef password)) (refToBytes (bytesToRef salt))
      (refToBytes (bytesToRef secret)) (refToBytes (bytesToRef associatedData)) = _
    simp only [refToBytes_bytesToRef]

theorem memoryBlocks_eq_m' (I : Standards.Rfc9106.Inputs) :
    (paramsOfInputs I).memoryBlocks = @Standards.Rfc9106.m' I := rfl

theorem laneLength_eq_q (I : Standards.Rfc9106.Inputs) :
    (paramsOfInputs I).laneLength = @Standards.Rfc9106.q I := rfl

theorem segmentLength_eq_q_div_4 (I : Standards.Rfc9106.Inputs) :
    (paramsOfInputs I).segmentLength = @Standards.Rfc9106.q I / 4 := rfl

/-! ### 2. Little-endian codecs (`le32Bytes`/`LE32`, `le64Bytes`/`LE64`) -/

private theorem extractLsb'_toNat {w : Nat} (x : BitVec w) (s n : Nat) :
    (x.extractLsb' s n).toNat = (x.toNat / 2 ^ s) % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, Nat.add_comm]

private theorem byteToRef_byteOfNat (n : Nat) :
    byteToRef (byteOfNat n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [byteToRef, byteOfNat]

theorem bytesToRef_le32Bytes (a : Nat) (h : a < 2 ^ 32) :
    bytesToRef (le32Bytes a) = (Standards.Rfc9106.LE32 a h).toList := by
  simp only [le32Bytes, bytesToRef, List.map_cons, List.map_nil, byteToRef_byteOfNat,
    Standards.Rfc9106.LE32, Standards.bytesLE, Vector.toList_ofFn,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_ofNat, extractLsb'_toNat, BitVec.toNat_ofNatLT]
     omega)

theorem bytesToRef_le64Bytes_ofNat (w : BitVec 64) :
    bytesToRef (le64Bytes w.toNat) = (Standards.bytesLE (n := 8) w).toList := by
  have hw : w.toNat < 2 ^ 64 := w.isLt
  simp only [le64Bytes, bytesToRef, List.map_cons, List.map_nil, byteToRef_byteOfNat,
    Standards.bytesLE, Vector.toList_ofFn,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_ofNat, extractLsb'_toNat]
     omega)

theorem bytesToRef_le64Bytes (a : Nat) (h : a < 2 ^ 64) :
    bytesToRef (le64Bytes a) = (Standards.Rfc9106.LE64 a h).toList := by
  simpa [Standards.Rfc9106.LE64] using bytesToRef_le64Bytes_ofNat (BitVec.ofNatLT a h)

/-! ### 3. Parameterized BLAKE2b hypothesis, `H'` (`hPrime`), and `H_0` (`initialHash`) -/

/-- Unkeyed BLAKE2b equivalence assumption (discharged by RFC 7693 BLAKE2b equivalence):
for `1 ≤ x ≤ 64` and `A.length < 2^128`, `blake2b x []` matches `Standards.Rfc9106.H x`. -/
def Blake2bUnkeyedEquiv : Prop :=
  ∀ (x : Nat) (A : Standards.Bytes) (h : (1 ≤ x ∧ x ≤ 64) ∧ A.length < 2 ^ 128),
    bytesToRef (blake2b x [] (refToBytes A)) = (Standards.Rfc9106.H x A h).toList

theorem blake2b_eq_H_of_bytesToRef (h_blake2b : Blake2bUnkeyedEquiv)
    (x : Nat) (A : List Cslib.Crypto.Byte)
    (h : (1 ≤ x ∧ x ≤ 64) ∧ (bytesToRef A).length < 2 ^ 128) :
    bytesToRef (blake2b x [] A) = (Standards.Rfc9106.H x (bytesToRef A) h).toList := by
  have := h_blake2b x (bytesToRef A) h
  simpa using this

private theorem hPrimeChain_eq_V (h_blake2b : Blake2bUnkeyedEquiv)
    (V1 : Vector Standards.Byte 64) (r : Nat) (hr : 0 < r)
    (tailLen : Nat) (htail : 1 ≤ tailLen ∧ tailLen ≤ 64) :
    ∀ (steps i : Nat) (hsum : i + steps + 1 = r),
      bytesToRef (hPrimeChain steps tailLen (refToBytes ((Standards.Rfc9106.V V1 r)[i]'(by omega)).toList)) =
        ((Standards.Rfc9106.V V1 r).toList.drop i).flatMap (·.toList.take 32) ++
          (Standards.Rfc9106.H tailLen ((Standards.Rfc9106.V V1 r)[r - 1]'(by omega)).toList
            ⟨htail, by simp⟩).toList := by
  intro steps
  induction steps with
  | zero =>
    intro i hsum
    have hi_eq : i = r - 1 := by omega
    have hdrop : (Standards.Rfc9106.V V1 r).toList.drop i =
        [(Standards.Rfc9106.V V1 r)[i]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.length_singleton] at hk2
        have hk0 : k = 0 := by omega
        subst hk0
        simp
    rw [hdrop]
    simp only [hPrimeChain, bytesToRef_append, bytesToRef_take, bytesToRef_refToBytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    subst hi_eq
    exact h_blake2b tailLen _ ⟨htail, by simp⟩
  | succ steps ih =>
    intro i hsum
    have hdrop : (Standards.Rfc9106.V V1 r).toList.drop i =
        ((Standards.Rfc9106.V V1 r)[i]'(by omega)) :: (Standards.Rfc9106.V V1 r).toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      rfl
    rw [hdrop]
    simp only [hPrimeChain, bytesToRef_append, bytesToRef_take, bytesToRef_refToBytes,
      List.flatMap_cons, List.append_assoc]
    congr 1
    have hnext :
        blake2b 64 [] (refToBytes ((Standards.Rfc9106.V V1 r)[i]'(by omega)).toList) =
          refToBytes ((Standards.Rfc9106.V V1 r)[i + 1]'(by omega)).toList := by
      apply bytesToRef_injective
      rw [bytesToRef_refToBytes, Standards.Rfc9106.getElem_V_succ V1 r i (by omega)]
      exact h_blake2b 64 _ ⟨by omega, by simp⟩
    rw [hnext]
    exact ih (i + 1) (by omega)

/-- Equivalence of RFC 9106 Section 3.3 variable-length hash `H'` (`hPrime` vs `Standards.Rfc9106.H'`). -/
theorem hPrime_eq_H' (h_blake2b : Blake2bUnkeyedEquiv) (T : Nat) (A : Standards.Bytes)
    (h : (1 ≤ T ∧ T < 2 ^ 32) ∧ 4 + A.length < 2 ^ 128) :
    bytesToRef (hPrime T (refToBytes A)) = (Standards.Rfc9106.H' T A h).toList := by
  have hpref : bytesToRef (le32Bytes T ++ refToBytes A) =
      (Standards.Rfc9106.LE32 T h.1.2).toList ++ A := by
    rw [bytesToRef_append, bytesToRef_le32Bytes T h.1.2, bytesToRef_refToBytes]
  by_cases hT : T ≤ 64
  · rw [hPrime_le64_eq hT, Standards.Rfc9106.H'_short T A ⟨⟨h.1.1, hT⟩, h.2⟩]
    have hlen : (bytesToRef (le32Bytes T ++ refToBytes A)).length < 2 ^ 128 := by
      rw [hpref]; simp; exact h.2
    rw [blake2b_eq_H_of_bytesToRef h_blake2b T _ ⟨⟨h.1.1, hT⟩, hlen⟩]
    congr 2
  · have hTgt : 64 < T := by omega
    obtain ⟨r, hr, hlong⟩ := Standards.Rfc9106.H'_long T A ⟨⟨hTgt, h.1.2⟩, h.2⟩
    have hr_eq : (T + 31) / 32 - 2 = r := by omega
    rw [hlong]
    simp only [hPrime, hT, ↓reduceIte, hr_eq]
    have hv1 : blake2b 64 [] (le32Bytes T ++ refToBytes A) =
        refToBytes (Standards.Rfc9106.H 64 ((Standards.Rfc9106.LE32 T h.1.2).toList ++ A)
          ⟨by omega, by simp; exact h.2⟩).toList := by
      apply bytesToRef_injective
      rw [bytesToRef_refToBytes]
      have hlen : (bytesToRef (le32Bytes T ++ refToBytes A)).length < 2 ^ 128 := by
        rw [hpref]; simp; exact h.2
      rw [blake2b_eq_H_of_bytesToRef h_blake2b 64 _ ⟨by omega, hlen⟩]
      congr 2
    rw [hv1]
    set V1 := Standards.Rfc9106.H 64 ((Standards.Rfc9106.LE32 T h.1.2).toList ++ A)
      ⟨by omega, by simp; exact h.2⟩
    have hv0 : (Standards.Rfc9106.V V1 r)[0]'(hr.1) = V1 :=
      Standards.Rfc9106.getElem_V_zero V1 r hr.1
    have hchain := hPrimeChain_eq_V h_blake2b V1 r hr.1 (T - 32 * r) ⟨by omega, hr.2.2⟩
      (r - 1) 0 (by omega)
    rw [hv0] at hchain
    simpa using hchain

/-- Equivalence of RFC 9106 Section 3.2 Step 1 pre-hashing digest `H_0`
(`initialHash` vs `Standards.Rfc9106.H0`). -/
theorem initialHash_eq_H0 (h_blake2b : Blake2bUnkeyedEquiv) (I : Standards.Rfc9106.Inputs) :
    bytesToRef (initialHash (paramsOfInputs I) (inputOfInputs I)) =
      (@Standards.Rfc9106.H0 I).toList := by
  have hr := I.range
  rcases hr with ⟨hP, hS, ⟨hp1, hp2⟩, ⟨hT1, hT2⟩, ⟨hm1, hm2⟩, ⟨ht1, ht2⟩, hv, hK, hX⟩
  let msgCs : List Cslib.Crypto.Byte :=
    le32Bytes (paramsOfInputs I).lanes ++
    le32Bytes (paramsOfInputs I).tagLen ++
    le32Bytes (paramsOfInputs I).memKiB ++
    le32Bytes (paramsOfInputs I).passes ++
    le32Bytes (paramsOfInputs I).version ++
    le32Bytes (paramsOfInputs I).variant.toNat ++
    le32Bytes (inputOfInputs I).password.length ++ (inputOfInputs I).password ++
    le32Bytes (inputOfInputs I).salt.length ++ (inputOfInputs I).salt ++
    le32Bytes (inputOfInputs I).secret.length ++ (inputOfInputs I).secret ++
    le32Bytes (inputOfInputs I).associatedData.length ++ (inputOfInputs I).associatedData
  have hmsg :
      bytesToRef msgCs =
      (Standards.Rfc9106.LE32 I.p (by omega)).toList ++
      (Standards.Rfc9106.LE32 I.T (by omega)).toList ++
      (Standards.Rfc9106.LE32 I.m (by omega)).toList ++
      (Standards.Rfc9106.LE32 I.t (by omega)).toList ++
      (Standards.Rfc9106.LE32 I.v.toNat (by have := I.v.isLt; omega)).toList ++
      (Standards.Rfc9106.LE32 I.y.val (by have := I.y.isLt; omega)).toList ++
      (Standards.Rfc9106.LE32 I.P.length (by omega)).toList ++ I.P ++
      (Standards.Rfc9106.LE32 I.S.length (by omega)).toList ++ I.S ++
      (Standards.Rfc9106.LE32 I.K.length (by omega)).toList ++ I.K ++
      (Standards.Rfc9106.LE32 I.X.length (by omega)).toList ++ I.X := by
    simp only [msgCs, paramsOfInputs, inputOfInputs, toNat_argon2TypeOfFin, refToBytes_length,
      bytesToRef_append, bytesToRef_refToBytes]
    rw [bytesToRef_le32Bytes I.p (by omega),
        bytesToRef_le32Bytes I.T (by omega),
        bytesToRef_le32Bytes I.m (by omega),
        bytesToRef_le32Bytes I.t (by omega),
        bytesToRef_le32Bytes I.v.toNat (by have := I.v.isLt; omega),
        bytesToRef_le32Bytes I.y.val (by have := I.y.isLt; omega),
        bytesToRef_le32Bytes I.P.length (by omega),
        bytesToRef_le32Bytes I.S.length (by omega),
        bytesToRef_le32Bytes I.K.length (by omega),
        bytesToRef_le32Bytes I.X.length (by omega)]
  change bytesToRef (blake2b 64 [] msgCs) = (@Standards.Rfc9106.H0 I).toList
  have hlen : (bytesToRef msgCs).length < 2 ^ 128 := by
    rw [hmsg]
    simp only [List.length_append, Vector.length_toList]
    omega
  rw [blake2b_eq_H_of_bytesToRef h_blake2b 64 msgCs ⟨by omega, hlen⟩]
  unfold Standards.Rfc9106.H0
  dsimp only
  congr 2

/-! ### 4. Compression function `G`, permutation `P`, mixing `GB`, and `Block` bridge -/

/-- Decode 8 16-byte registers into a `Row16` of 16 64-bit natural numbers. -/
def rowOfRegs (S : Vector Standards.Rfc9106.Register 8) : Row16 where
  w0 := (Standards.Rfc9106.halves S[0]).1.toNat
  w1 := (Standards.Rfc9106.halves S[0]).2.toNat
  w2 := (Standards.Rfc9106.halves S[1]).1.toNat
  w3 := (Standards.Rfc9106.halves S[1]).2.toNat
  w4 := (Standards.Rfc9106.halves S[2]).1.toNat
  w5 := (Standards.Rfc9106.halves S[2]).2.toNat
  w6 := (Standards.Rfc9106.halves S[3]).1.toNat
  w7 := (Standards.Rfc9106.halves S[3]).2.toNat
  w8 := (Standards.Rfc9106.halves S[4]).1.toNat
  w9 := (Standards.Rfc9106.halves S[4]).2.toNat
  w10 := (Standards.Rfc9106.halves S[5]).1.toNat
  w11 := (Standards.Rfc9106.halves S[5]).2.toNat
  w12 := (Standards.Rfc9106.halves S[6]).1.toNat
  w13 := (Standards.Rfc9106.halves S[6]).2.toNat
  w14 := (Standards.Rfc9106.halves S[7]).1.toNat
  w15 := (Standards.Rfc9106.halves S[7]).2.toNat

/-- Extract row `i` (`0 ≤ i < 8`) of 8 registers from a 64-register block view. -/
def rowRegs (Z : Vector Standards.Rfc9106.Register 64) (i : Fin 8) :
    Vector Standards.Rfc9106.Register 8 :=
  Vector.ofFn fun j : Fin 8 => Z[8 * i.val + j.val]'(by omega)

/-- Convert a 64-register vector to a `Cslib` `Block`. -/
def blockOfRegs (Z : Vector Standards.Rfc9106.Register 64) : Block where
  r0 := rowOfRegs (rowRegs Z 0)
  r1 := rowOfRegs (rowRegs Z 1)
  r2 := rowOfRegs (rowRegs Z 2)
  r3 := rowOfRegs (rowRegs Z 3)
  r4 := rowOfRegs (rowRegs Z 4)
  r5 := rowOfRegs (rowRegs Z 5)
  r6 := rowOfRegs (rowRegs Z 6)
  r7 := rowOfRegs (rowRegs Z 7)

/-- Convert a reference `Standards.Rfc9106.Block` (1024 bytes) to a `Cslib` `Block`. -/
def blockOfRef (R : Standards.Rfc9106.Block) : Block :=
  blockOfRegs (Standards.Rfc9106.registers R)

private theorem vec8_toList {α : Type} (S : Vector α 8) :
    S.toList = [S[0], S[1], S[2], S[3], S[4], S[5], S[6], S[7]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Vector.length_toList] at hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

private theorem vector_toList_flatten {α : Type} {m n : Nat} (v : Vector (Vector α n) m) :
    v.flatten.toList = (v.toList.map Vector.toList).flatten := by
  rcases v with ⟨⟨xs⟩, rfl⟩
  simp [Vector.flatten, Vector.toList, Function.comp_def]
  rfl

private theorem bytesLE_register_eq_halves (S : Standards.Rfc9106.Register) :
    (Standards.bytesLE (n := 16) S).toList =
      (Standards.bytesLE (n := 8) (Standards.Rfc9106.halves S).1).toList ++
      (Standards.bytesLE (n := 8) (Standards.Rfc9106.halves S).2).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [Vector.length_toList] at hi
  rw [Vector.getElem_toList, List.getElem_append]
  by_cases h8 : i < 8
  · simp only [Vector.length_toList, h8, ↓reduceDIte, Vector.getElem_toList,
      Standards.bytesLE, Vector.getElem_ofFn, Standards.Rfc9106.halves]
    ext b hb
    simp [show 8 * i + b < 64 by omega]
  · simp only [Vector.length_toList, h8, ↓reduceDIte, Vector.getElem_toList,
      Standards.bytesLE, Vector.getElem_ofFn, Standards.Rfc9106.halves]
    ext b hb
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
    have hlt : 8 * (i - 8) + b < 64 := by omega
    simp only [hlt, decide_true, Bool.true_and]
    congr 1
    omega

private theorem map_bytesLE16_flatten (S : Vector Standards.Rfc9106.Register 8) :
    (S.map (Standards.bytesLE (n := 16))).flatten.toList =
      (Standards.bytesLE (n := 16) S[0]).toList ++
      (Standards.bytesLE (n := 16) S[1]).toList ++
      (Standards.bytesLE (n := 16) S[2]).toList ++
      (Standards.bytesLE (n := 16) S[3]).toList ++
      (Standards.bytesLE (n := 16) S[4]).toList ++
      (Standards.bytesLE (n := 16) S[5]).toList ++
      (Standards.bytesLE (n := 16) S[6]).toList ++
      (Standards.bytesLE (n := 16) S[7]).toList := by
  rw [vector_toList_flatten, Vector.toList_map, vec8_toList S]
  simp [List.append_assoc]

private theorem bytesToRef_rowOfRegs_toBytes (S : Vector Standards.Rfc9106.Register 8) :
    bytesToRef (rowOfRegs S).toBytes =
      (S.map (Standards.bytesLE (n := 16))).flatten.toList := by
  rw [map_bytesLE16_flatten]
  simp only [rowOfRegs, Row16.toBytes, bytesToRef_append, bytesToRef_le64Bytes_ofNat,
    bytesLE_register_eq_halves, List.append_assoc]

private theorem ofRegisters_toList_eq_rows (Z : Vector Standards.Rfc9106.Register 64) :
    (Standards.Rfc9106.ofRegisters Z).toList =
      ((rowRegs Z 0).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 1).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 2).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 3).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 4).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 5).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 6).map (Standards.bytesLE (n := 16))).flatten.toList ++
      ((rowRegs Z 7).map (Standards.bytesLE (n := 16))).flatten.toList := by
  have hZ : Z.toList =
      (rowRegs Z 0).toList ++ (rowRegs Z 1).toList ++ (rowRegs Z 2).toList ++
      (rowRegs Z 3).toList ++ (rowRegs Z 4).toList ++ (rowRegs Z 5).toList ++
      (rowRegs Z 6).toList ++ (rowRegs Z 7).toList := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [Vector.length_toList] at hi
    rw [Vector.getElem_toList]
    have hsplit : ∀ (r : Nat) (hr : r < 8) (j : Nat) (hj : j < 8), i = 8 * r + j →
        Z[i] = ((rowRegs Z 0).toList ++ (rowRegs Z 1).toList ++ (rowRegs Z 2).toList ++
          (rowRegs Z 3).toList ++ (rowRegs Z 4).toList ++ (rowRegs Z 5).toList ++
          (rowRegs Z 6).toList ++ (rowRegs Z 7).toList)[i]'(by simp; omega) := by
      intro r hr j hj heq
      subst heq
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
      all_goals try omega
      all_goals
        simp only [List.getElem_append, List.length_append, Vector.length_toList]
        split_ifs <;> try omega
        simp [rowRegs]
    exact hsplit (i / 8) (by omega) (i % 8) (by omega) (by omega)
  simp only [Standards.Rfc9106.ofRegisters, vector_toList_flatten, Vector.toList_map]
  rw [hZ]
  simp only [List.map_append, List.flatten_append, List.append_assoc]

/-- Serializing `blockOfRef R` to bytes recovers `R` identically. -/
theorem bytesToRef_toBytes_blockOfRef (R : Standards.Rfc9106.Block) :
    bytesToRef (blockOfRef R).toBytes = R.toList := by
  have h := Standards.Rfc9106.ofRegisters_registers R
  conv_rhs => rw [← h]
  rw [ofRegisters_toList_eq_rows]
  simp only [blockOfRef, blockOfRegs, Block.toBytes, bytesToRef_append,
    bytesToRef_rowOfRegs_toBytes]

private theorem takeLE64Nat_bytesLE (w : BitVec 64) (rest : List Cslib.Crypto.Byte) :
    takeLE64Nat (refToBytes (Standards.bytesLE (n := 8) w).toList ++ rest) = (w.toNat, rest) := by
  have hw : w.toNat < 2 ^ 64 := w.isLt
  have hadd : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : Nat, a.mul b = a * b := fun _ _ => rfl
  simp only [Standards.bytesLE, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, refToBytes, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, takeLE64Nat, val_refToByte, extractLsb'_toNat,
    Prod.mk.injEq, and_true, hadd, hmul]
  omega

private theorem takeRow16_regs (S : Vector Standards.Rfc9106.Register 8)
    (rest : List Cslib.Crypto.Byte) :
    takeRow16 (refToBytes ((S.map (Standards.bytesLE (n := 16))).flatten.toList) ++ rest) =
      (rowOfRegs S, rest) := by
  rw [map_bytesLE16_flatten]
  simp only [bytesLE_register_eq_halves, refToBytes_append, List.append_assoc,
    takeRow16, takeBlock16Nat, takeLE64Nat_bytesLE, rowOfRegs]

/-- Parsing `refToBytes R.toList` into a `Cslib` `Block` yields `blockOfRef R`. -/
theorem blockOfBytes_refToBytes (R : Standards.Rfc9106.Block) :
    Block.ofBytes (refToBytes R.toList) = blockOfRef R := by
  have h := Standards.Rfc9106.ofRegisters_registers R
  conv_lhs => rw [← h]
  rw [ofRegisters_toList_eq_rows]
  simp only [refToBytes_append, List.append_assoc]
  have htake7 :
      takeRow16 (refToBytes ((rowRegs (Standards.Rfc9106.registers R) 7).map
        (Standards.bytesLE (n := 16))).flatten.toList) =
        (rowOfRegs (rowRegs (Standards.Rfc9106.registers R) 7), []) := by
    simpa using takeRow16_regs (rowRegs (Standards.Rfc9106.registers R) 7) []
  unfold Block.ofBytes blockOfRef blockOfRegs
  dsimp only
  rw [takeRow16_regs, takeRow16_regs, takeRow16_regs, takeRow16_regs,
      takeRow16_regs, takeRow16_regs, takeRow16_regs, htake7]

theorem blockOfRef_zero :
    blockOfRef (Standards.Rfc9106.ZERO 1024) = Block.zero := by
  have hreg : Standards.Rfc9106.registers (Standards.Rfc9106.ZERO 1024) = Vector.replicate 64 0#128 := by
    refine Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [Standards.Rfc9106.getLsbD_registers _ _ _ hk hi]
    simp [Standards.Rfc9106.ZERO]
  have hrow : ∀ i : Fin 8,
      rowOfRegs (rowRegs (Vector.replicate 64 (0#128 : Standards.Rfc9106.Register)) i) = Row16.zero := by
    intro i
    simp [rowOfRegs, rowRegs, Row16.zero, Standards.Rfc9106.halves]
  simp [blockOfRef, blockOfRegs, hreg, hrow, Block.zero]

private theorem registers_xor (X Y : Standards.Rfc9106.Block) :
    Standards.Rfc9106.registers (X ^^^ Y) =
      Vector.zipWith (· ^^^ ·) (Standards.Rfc9106.registers X) (Standards.Rfc9106.registers Y) := by
  refine Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [Standards.Rfc9106.getLsbD_registers _ _ _ hk hi, Vector.getElem_zipWith,
    BitVec.getLsbD_xor, Standards.Rfc9106.getLsbD_registers _ _ _ hk hi,
    Standards.Rfc9106.getLsbD_registers _ _ _ hk hi]
  change (Vector.zipWith (· ^^^ ·) X Y)[16 * k + i / 8].getLsbD (i % 8) = _
  rw [Vector.getElem_zipWith, BitVec.getLsbD_xor]

private theorem halves_xor (a b : Standards.Rfc9106.Register) :
    (Standards.Rfc9106.halves (a ^^^ b)).1 = (Standards.Rfc9106.halves a).1 ^^^ (Standards.Rfc9106.halves b).1 ∧
    (Standards.Rfc9106.halves (a ^^^ b)).2 = (Standards.Rfc9106.halves a).2 ^^^ (Standards.Rfc9106.halves b).2 := by
  constructor <;> (ext i hi; simp [Standards.Rfc9106.halves])

theorem blockOfRef_xor (X Y : Standards.Rfc9106.Block) :
    blockOfRef (X ^^^ Y) = blockXor (blockOfRef X) (blockOfRef Y) := by
  have hxor : ∀ x y : Nat, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  have hrow : ∀ i : Fin 8,
      rowOfRegs (rowRegs (Standards.Rfc9106.registers (X ^^^ Y)) i) =
        (rowOfRegs (rowRegs (Standards.Rfc9106.registers X) i)).xor
          (rowOfRegs (rowRegs (Standards.Rfc9106.registers Y) i)) := by
    intro i
    simp only [registers_xor, rowOfRegs, rowRegs, Row16.xor, Vector.getElem_ofFn,
      Vector.getElem_zipWith, halves_xor, BitVec.toNat_xor, hxor]
  simp only [blockOfRef, blockOfRegs, blockXor, hrow]

/-! #### `fBlaMka`, `gb`/`GB`, `blake2bRoundP`/`P`, and `compressG`/`G` -/

theorem fBlaMka_eq_toNat (a b : BitVec 64) :
    fBlaMka a.toNat b.toNat =
      (a + b + 2 * Standards.Rfc9106.trunc a * Standards.Rfc9106.trunc b).toNat := by
  rw [Standards.Rfc9106.toNat_add_mul, Standards.Rfc9106.toNat_trunc, Standards.Rfc9106.toNat_trunc]
  change (a.toNat + b.toNat + 2 * (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32))) % 2 ^ 64 = _
  rw [Nat.mul_assoc]

private theorem testBit_add_mul_two_pow_helper (lo hi k i : Nat) (hlo : lo < 2 ^ k) :
    (lo + hi * 2 ^ k).testBit i = if i < k then lo.testBit i else hi.testBit (i - k) := by
  rw [Nat.add_comm, Nat.mul_comm]
  exact Nat.testBit_two_pow_mul_add hi hlo i

private theorem rotr64_toNat (x : BitVec 64) (r : Nat) (hr : 0 < r ∧ r < 64) :
    (Standards.Rfc7693.rotr x r hr.2).toNat =
      x.toNat / 2 ^ r + (x.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hlo : x.toNat / 2 ^ r < 2 ^ (64 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat]
  by_cases hi64 : i < 64
  · rw [Standards.Rfc7693.rotr_eq_rotateRight, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr.2]
    simp only [hi64, decide_true, Bool.true_and]
    rw [testBit_add_mul_two_pow_helper _ _ _ _ hlo]
    by_cases hi : i < 64 - r
    · simp only [hi, ↓reduceIte, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
      congr 1
      omega
    · simp only [hi, ↓reduceIte, Nat.testBit_mod_two_pow, show i - (64 - r) < r by omega,
        decide_true, Bool.true_and, BitVec.testBit_toNat]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    symm
    apply Nat.testBit_lt_two_pow
    have hmod : x.toNat % 2 ^ r ≤ 2 ^ r - 1 := by
      have := Nat.mod_lt x.toNat (Nat.two_pow_pos r); omega
    have hmul : (x.toNat % 2 ^ r) * 2 ^ (64 - r) ≤ (2 ^ r - 1) * 2 ^ (64 - r) :=
      Nat.mul_le_mul_right _ hmod
    have hpow : 2 ^ r * 2 ^ (64 - r) = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hle : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hsub : (2 ^ r - 1) * 2 ^ (64 - r) + 2 ^ (64 - r) = 2 ^ 64 := by
      rw [Nat.sub_mul, Nat.one_mul, hpow]
      exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (by omega))
    omega

/-- Equivalence of RFC 9106 Figure 19 mixing function `GB` (`gb` vs `Standards.Rfc9106.GB`). -/
theorem gb_eq_GB (a b c d : BitVec 64) :
    gb a.toNat b.toNat c.toNat d.toNat =
      let r := Standards.Rfc9106.GB a b c d
      ⟨r.1.toNat, r.2.1.toNat, r.2.2.1.toNat, r.2.2.2.toNat⟩ := by
  have hxor : ∀ x y : BitVec 64, Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := fun x y =>
    (BitVec.toNat_xor x y).symm
  have hr32 : ∀ x : BitVec 64,
      Nat.add (Nat.div x.toNat 0x100000000) (Nat.mul (Nat.mod x.toNat 0x100000000) 0x100000000) =
        (Standards.Rfc7693.rotr x 32).toNat := fun x =>
    (rotr64_toNat x 32 ⟨by omega, by omega⟩).symm
  have hr24 : ∀ x : BitVec 64,
      Nat.add (Nat.div x.toNat 0x1000000) (Nat.mul (Nat.mod x.toNat 0x1000000) 0x10000000000) =
        (Standards.Rfc7693.rotr x 24).toNat := fun x =>
    (rotr64_toNat x 24 ⟨by omega, by omega⟩).symm
  have hr16 : ∀ x : BitVec 64,
      Nat.add (Nat.div x.toNat 0x10000) (Nat.mul (Nat.mod x.toNat 0x10000) 0x1000000000000) =
        (Standards.Rfc7693.rotr x 16).toNat := fun x =>
    (rotr64_toNat x 16 ⟨by omega, by omega⟩).symm
  have hr63 : ∀ x : BitVec 64,
      Nat.add (Nat.div x.toNat 0x8000000000000000) (Nat.mul (Nat.mod x.toNat 0x8000000000000000) 2) =
        (Standards.Rfc7693.rotr x 63).toNat := fun x =>
    (rotr64_toNat x 63 ⟨by omega, by omega⟩).symm
  unfold gb Standards.Rfc9106.GB
  simp only [Id.run, pure, fBlaMka_eq_toNat, hxor, hr32, hr24, hr16, hr63]

/-- Equivalence of RFC 9106 Section 3.6 permutation `P` (`blake2bRoundP` vs `Standards.Rfc9106.P`). -/
theorem blake2bRoundP_eq_P (S : Vector Standards.Rfc9106.Register 8) :
    blake2bRoundP (rowOfRegs S) = rowOfRegs (Standards.Rfc9106.P S) := by
  rw [Standards.Rfc9106.P_eq_words]
  simp only [blake2bRoundP, rowOfRegs, gb_eq_GB, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, Standards.Rfc9106.halves_append]

private theorem blockOfRegs_row (Z : Vector Standards.Rfc9106.Register 64) (i : Fin 8) :
    (match i.val with
      | 0 => (blockOfRegs Z).r0 | 1 => (blockOfRegs Z).r1
      | 2 => (blockOfRegs Z).r2 | 3 => (blockOfRegs Z).r3
      | 4 => (blockOfRegs Z).r4 | 5 => (blockOfRegs Z).r5
      | 6 => (blockOfRegs Z).r6 | _ => (blockOfRegs Z).r7) =
      rowOfRegs (rowRegs Z i) := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

private theorem rowOfRegs_ofFn (f : Fin 8 → Standards.Rfc9106.Register) :
    rowOfRegs (Vector.ofFn f) =
      Row16.mk
        (Standards.Rfc9106.halves (f 0)).1.toNat (Standards.Rfc9106.halves (f 0)).2.toNat
        (Standards.Rfc9106.halves (f 1)).1.toNat (Standards.Rfc9106.halves (f 1)).2.toNat
        (Standards.Rfc9106.halves (f 2)).1.toNat (Standards.Rfc9106.halves (f 2)).2.toNat
        (Standards.Rfc9106.halves (f 3)).1.toNat (Standards.Rfc9106.halves (f 3)).2.toNat
        (Standards.Rfc9106.halves (f 4)).1.toNat (Standards.Rfc9106.halves (f 4)).2.toNat
        (Standards.Rfc9106.halves (f 5)).1.toNat (Standards.Rfc9106.halves (f 5)).2.toNat
        (Standards.Rfc9106.halves (f 6)).1.toNat (Standards.Rfc9106.halves (f 6)).2.toNat
        (Standards.Rfc9106.halves (f 7)).1.toNat (Standards.Rfc9106.halves (f 7)).2.toNat := by
  simp only [rowOfRegs, Vector.getElem_ofFn]
  rfl

private theorem compressG_core_eq (r : Block)
    (q0 q1 q2 q3 q4 q5 q6 q7 c0 c1 c2 c3 c4 c5 c6 c7 : Row16) (z : Block)
    (hq0 : blake2bRoundP r.r0 = q0) (hq1 : blake2bRoundP r.r1 = q1)
    (hq2 : blake2bRoundP r.r2 = q2) (hq3 : blake2bRoundP r.r3 = q3)
    (hq4 : blake2bRoundP r.r4 = q4) (hq5 : blake2bRoundP r.r5 = q5)
    (hq6 : blake2bRoundP r.r6 = q6) (hq7 : blake2bRoundP r.r7 = q7)
    (hc0 : blake2bRoundP
      ⟨q0.w0, q0.w1, q1.w0, q1.w1, q2.w0, q2.w1, q3.w0, q3.w1,
       q4.w0, q4.w1, q5.w0, q5.w1, q6.w0, q6.w1, q7.w0, q7.w1⟩ = c0)
    (hc1 : blake2bRoundP
      ⟨q0.w2, q0.w3, q1.w2, q1.w3, q2.w2, q2.w3, q3.w2, q3.w3,
       q4.w2, q4.w3, q5.w2, q5.w3, q6.w2, q6.w3, q7.w2, q7.w3⟩ = c1)
    (hc2 : blake2bRoundP
      ⟨q0.w4, q0.w5, q1.w4, q1.w5, q2.w4, q2.w5, q3.w4, q3.w5,
       q4.w4, q4.w5, q5.w4, q5.w5, q6.w4, q6.w5, q7.w4, q7.w5⟩ = c2)
    (hc3 : blake2bRoundP
      ⟨q0.w6, q0.w7, q1.w6, q1.w7, q2.w6, q2.w7, q3.w6, q3.w7,
       q4.w6, q4.w7, q5.w6, q5.w7, q6.w6, q6.w7, q7.w6, q7.w7⟩ = c3)
    (hc4 : blake2bRoundP
      ⟨q0.w8, q0.w9, q1.w8, q1.w9, q2.w8, q2.w9, q3.w8, q3.w9,
       q4.w8, q4.w9, q5.w8, q5.w9, q6.w8, q6.w9, q7.w8, q7.w9⟩ = c4)
    (hc5 : blake2bRoundP
      ⟨q0.w10, q0.w11, q1.w10, q1.w11, q2.w10, q2.w11, q3.w10, q3.w11,
       q4.w10, q4.w11, q5.w10, q5.w11, q6.w10, q6.w11, q7.w10, q7.w11⟩ = c5)
    (hc6 : blake2bRoundP
      ⟨q0.w12, q0.w13, q1.w12, q1.w13, q2.w12, q2.w13, q3.w12, q3.w13,
       q4.w12, q4.w13, q5.w12, q5.w13, q6.w12, q6.w13, q7.w12, q7.w13⟩ = c6)
    (hc7 : blake2bRoundP
      ⟨q0.w14, q0.w15, q1.w14, q1.w15, q2.w14, q2.w15, q3.w14, q3.w15,
       q4.w14, q4.w15, q5.w14, q5.w15, q6.w14, q6.w15, q7.w14, q7.w15⟩ = c7)
    (hz0 : z.r0 =
      ⟨c0.w0, c0.w1, c1.w0, c1.w1, c2.w0, c2.w1, c3.w0, c3.w1,
       c4.w0, c4.w1, c5.w0, c5.w1, c6.w0, c6.w1, c7.w0, c7.w1⟩)
    (hz1 : z.r1 =
      ⟨c0.w2, c0.w3, c1.w2, c1.w3, c2.w2, c2.w3, c3.w2, c3.w3,
       c4.w2, c4.w3, c5.w2, c5.w3, c6.w2, c6.w3, c7.w2, c7.w3⟩)
    (hz2 : z.r2 =
      ⟨c0.w4, c0.w5, c1.w4, c1.w5, c2.w4, c2.w5, c3.w4, c3.w5,
       c4.w4, c4.w5, c5.w4, c5.w5, c6.w4, c6.w5, c7.w4, c7.w5⟩)
    (hz3 : z.r3 =
      ⟨c0.w6, c0.w7, c1.w6, c1.w7, c2.w6, c2.w7, c3.w6, c3.w7,
       c4.w6, c4.w7, c5.w6, c5.w7, c6.w6, c6.w7, c7.w6, c7.w7⟩)
    (hz4 : z.r4 =
      ⟨c0.w8, c0.w9, c1.w8, c1.w9, c2.w8, c2.w9, c3.w8, c3.w9,
       c4.w8, c4.w9, c5.w8, c5.w9, c6.w8, c6.w9, c7.w8, c7.w9⟩)
    (hz5 : z.r5 =
      ⟨c0.w10, c0.w11, c1.w10, c1.w11, c2.w10, c2.w11, c3.w10, c3.w11,
       c4.w10, c4.w11, c5.w10, c5.w11, c6.w10, c6.w11, c7.w10, c7.w11⟩)
    (hz6 : z.r6 =
      ⟨c0.w12, c0.w13, c1.w12, c1.w13, c2.w12, c2.w13, c3.w12, c3.w13,
       c4.w12, c4.w13, c5.w12, c5.w13, c6.w12, c6.w13, c7.w12, c7.w13⟩)
    (hz7 : z.r7 =
      ⟨c0.w14, c0.w15, c1.w14, c1.w15, c2.w14, c2.w15, c3.w14, c3.w15,
       c4.w14, c4.w15, c5.w14, c5.w15, c6.w14, c6.w15, c7.w14, c7.w15⟩) :
    let q0' := blake2bRoundP r.r0
    let q1' := blake2bRoundP r.r1
    let q2' := blake2bRoundP r.r2
    let q3' := blake2bRoundP r.r3
    let q4' := blake2bRoundP r.r4
    let q5' := blake2bRoundP r.r5
    let q6' := blake2bRoundP r.r6
    let q7' := blake2bRoundP r.r7
    let c0' := blake2bRoundP
      ⟨q0'.w0, q0'.w1, q1'.w0, q1'.w1, q2'.w0, q2'.w1, q3'.w0, q3'.w1,
       q4'.w0, q4'.w1, q5'.w0, q5'.w1, q6'.w0, q6'.w1, q7'.w0, q7'.w1⟩
    let c1' := blake2bRoundP
      ⟨q0'.w2, q0'.w3, q1'.w2, q1'.w3, q2'.w2, q2'.w3, q3'.w2, q3'.w3,
       q4'.w2, q4'.w3, q5'.w2, q5'.w3, q6'.w2, q6'.w3, q7'.w2, q7'.w3⟩
    let c2' := blake2bRoundP
      ⟨q0'.w4, q0'.w5, q1'.w4, q1'.w5, q2'.w4, q2'.w5, q3'.w4, q3'.w5,
       q4'.w4, q4'.w5, q5'.w4, q5'.w5, q6'.w4, q6'.w5, q7'.w4, q7'.w5⟩
    let c3' := blake2bRoundP
      ⟨q0'.w6, q0'.w7, q1'.w6, q1'.w7, q2'.w6, q2'.w7, q3'.w6, q3'.w7,
       q4'.w6, q4'.w7, q5'.w6, q5'.w7, q6'.w6, q6'.w7, q7'.w6, q7'.w7⟩
    let c4' := blake2bRoundP
      ⟨q0'.w8, q0'.w9, q1'.w8, q1'.w9, q2'.w8, q2'.w9, q3'.w8, q3'.w9,
       q4'.w8, q4'.w9, q5'.w8, q5'.w9, q6'.w8, q6'.w9, q7'.w8, q7'.w9⟩
    let c5' := blake2bRoundP
      ⟨q0'.w10, q0'.w11, q1'.w10, q1'.w11, q2'.w10, q2'.w11, q3'.w10, q3'.w11,
       q4'.w10, q4'.w11, q5'.w10, q5'.w11, q6'.w10, q6'.w11, q7'.w10, q7'.w11⟩
    let c6' := blake2bRoundP
      ⟨q0'.w12, q0'.w13, q1'.w12, q1'.w13, q2'.w12, q2'.w13, q3'.w12, q3'.w13,
       q4'.w12, q4'.w13, q5'.w12, q5'.w13, q6'.w12, q6'.w13, q7'.w12, q7'.w13⟩
    let c7' := blake2bRoundP
      ⟨q0'.w14, q0'.w15, q1'.w14, q1'.w15, q2'.w14, q2'.w15, q3'.w14, q3'.w15,
       q4'.w14, q4'.w15, q5'.w14, q5'.w15, q6'.w14, q6'.w15, q7'.w14, q7'.w15⟩
    Block.mk
      ⟨c0'.w0, c0'.w1, c1'.w0, c1'.w1, c2'.w0, c2'.w1, c3'.w0, c3'.w1,
       c4'.w0, c4'.w1, c5'.w0, c5'.w1, c6'.w0, c6'.w1, c7'.w0, c7'.w1⟩
      ⟨c0'.w2, c0'.w3, c1'.w2, c1'.w3, c2'.w2, c2'.w3, c3'.w2, c3'.w3,
       c4'.w2, c4'.w3, c5'.w2, c5'.w3, c6'.w2, c6'.w3, c7'.w2, c7'.w3⟩
      ⟨c0'.w4, c0'.w5, c1'.w4, c1'.w5, c2'.w4, c2'.w5, c3'.w4, c3'.w5,
       c4'.w4, c4'.w5, c5'.w4, c5'.w5, c6'.w4, c6'.w5, c7'.w4, c7'.w5⟩
      ⟨c0'.w6, c0'.w7, c1'.w6, c1'.w7, c2'.w6, c2'.w7, c3'.w6, c3'.w7,
       c4'.w6, c4'.w7, c5'.w6, c5'.w7, c6'.w6, c6'.w7, c7'.w6, c7'.w7⟩
      ⟨c0'.w8, c0'.w9, c1'.w8, c1'.w9, c2'.w8, c2'.w9, c3'.w8, c3'.w9,
       c4'.w8, c4'.w9, c5'.w8, c5'.w9, c6'.w8, c6'.w9, c7'.w8, c7'.w9⟩
      ⟨c0'.w10, c0'.w11, c1'.w10, c1'.w11, c2'.w10, c2'.w11, c3'.w10, c3'.w11,
       c4'.w10, c4'.w11, c5'.w10, c5'.w11, c6'.w10, c6'.w11, c7'.w10, c7'.w11⟩
      ⟨c0'.w12, c0'.w13, c1'.w12, c1'.w13, c2'.w12, c2'.w13, c3'.w12, c3'.w13,
       c4'.w12, c4'.w13, c5'.w12, c5'.w13, c6'.w12, c6'.w13, c7'.w12, c7'.w13⟩
      ⟨c0'.w14, c0'.w15, c1'.w14, c1'.w15, c2'.w14, c2'.w15, c3'.w14, c3'.w15,
       c4'.w14, c4'.w15, c5'.w14, c5'.w15, c6'.w14, c6'.w15, c7'.w14, c7'.w15⟩ = z := by
  dsimp only
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  cases z
  dsimp only at hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]

/-- Equivalence of RFC 9106 Section 3.5 compression function `G`
(`compressG` vs `Standards.Rfc9106.G`). -/
theorem compressG_eq_G (X Y : Standards.Rfc9106.Block) :
    compressG (blockOfRef X) (blockOfRef Y) = blockOfRef (Standards.Rfc9106.G X Y) := by
  unfold compressG Standards.Rfc9106.G
  dsimp only
  rw [← blockOfRef_xor X Y]
  set R := X ^^^ Y
  set regsR := Standards.Rfc9106.registers R
  set rows : Vector (Vector Standards.Rfc9106.Register 8) 8 :=
    Vector.ofFn fun i : Fin 8 => Standards.Rfc9106.P (rowRegs regsR i)
  set Q : Vector Standards.Rfc9106.Register 64 :=
    Vector.ofFn fun k => rows[k.val / 8][k.val % 8]
  set cols : Vector (Vector Standards.Rfc9106.Register 8) 8 :=
    Vector.ofFn fun j : Fin 8 => Standards.Rfc9106.P (Vector.ofFn fun i : Fin 8 => Q[8 * i.val + j.val])
  have hcore : Standards.Rfc9106.core regsR =
      Vector.ofFn fun k => cols[k.val % 8][k.val / 8] := rfl
  have hq : ∀ i : Fin 8, blake2bRoundP
      (match i.val with
        | 0 => (blockOfRef R).r0 | 1 => (blockOfRef R).r1
        | 2 => (blockOfRef R).r2 | 3 => (blockOfRef R).r3
        | 4 => (blockOfRef R).r4 | 5 => (blockOfRef R).r5
        | 6 => (blockOfRef R).r6 | _ => (blockOfRef R).r7) = rowOfRegs rows[i.val] := by
    intro i
    change blake2bRoundP (match i.val with
      | 0 => (blockOfRegs regsR).r0 | 1 => (blockOfRegs regsR).r1
      | 2 => (blockOfRegs regsR).r2 | 3 => (blockOfRegs regsR).r3
      | 4 => (blockOfRegs regsR).r4 | 5 => (blockOfRegs regsR).r5
      | 6 => (blockOfRegs regsR).r6 | _ => (blockOfRegs regsR).r7) = _
    rw [blockOfRegs_row regsR i, blake2bRoundP_eq_P]
    simp only [rows, Vector.getElem_ofFn]
  have hc_vec : ∀ j : Fin 8,
      blake2bRoundP (rowOfRegs (Vector.ofFn fun i : Fin 8 => rows[i.val][j.val])) =
        rowOfRegs cols[j.val] := by
    intro j
    have hQ : (Vector.ofFn fun i : Fin 8 => rows[i.val][j.val]) =
        (Vector.ofFn fun i : Fin 8 => Q[8 * i.val + j.val]) := by
      ext i hi
      simp only [Q, Vector.getElem_ofFn, show (8 * i + j.val) / 8 = i by omega,
        show (8 * i + j.val) % 8 = j.val by omega]
    rw [hQ, blake2bRoundP_eq_P]
    simp only [cols, Vector.getElem_ofFn]
  have hz_vec : ∀ i : Fin 8,
      (match i.val with
        | 0 => (blockOfRegs (Standards.Rfc9106.core regsR)).r0
        | 1 => (blockOfRegs (Standards.Rfc9106.core regsR)).r1
        | 2 => (blockOfRegs (Standards.Rfc9106.core regsR)).r2
        | 3 => (blockOfRegs (Standards.Rfc9106.core regsR)).r3
        | 4 => (blockOfRegs (Standards.Rfc9106.core regsR)).r4
        | 5 => (blockOfRegs (Standards.Rfc9106.core regsR)).r5
        | 6 => (blockOfRegs (Standards.Rfc9106.core regsR)).r6
        | _ => (blockOfRegs (Standards.Rfc9106.core regsR)).r7) =
      rowOfRegs (Vector.ofFn fun j : Fin 8 => cols[j.val][i.val]) := by
    intro i
    rw [blockOfRegs_row (Standards.Rfc9106.core regsR) i]
    refine congrArg rowOfRegs ?_
    ext j hj
    simp only [rowRegs, hcore, Vector.getElem_ofFn,
      show (8 * i.val + j) % 8 = j by omega,
      show (8 * i.val + j) / 8 = i.val by omega]
  conv_rhs => rw [blockOfRef_xor, blockOfRef, Standards.Rfc9106.registers_ofRegisters]
  refine congrArg (fun z => blockXor z (blockOfRef R))
    (compressG_core_eq (blockOfRef R)
      (rowOfRegs rows[0]) (rowOfRegs rows[1]) (rowOfRegs rows[2]) (rowOfRegs rows[3])
      (rowOfRegs rows[4]) (rowOfRegs rows[5]) (rowOfRegs rows[6]) (rowOfRegs rows[7])
      (rowOfRegs cols[0]) (rowOfRegs cols[1]) (rowOfRegs cols[2]) (rowOfRegs cols[3])
      (rowOfRegs cols[4]) (rowOfRegs cols[5]) (rowOfRegs cols[6]) (rowOfRegs cols[7])
      (blockOfRegs (Standards.Rfc9106.core regsR))
      (hq 0) (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7)
      (by have h := hc_vec 0; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 1; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 2; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 3; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 4; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 5; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 6; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hc_vec 7; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 0; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 1; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 2; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 3; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 4; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 5; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 6; rw [rowOfRegs_ofFn] at h; exact h)
      (by have h := hz_vec 7; rw [rowOfRegs_ofFn] at h; exact h))

/-! ### 5. Word extraction and Section 3.4 reference indexing equivalence -/

private theorem row16_getWordNat_rowOfRegs (S : Vector Standards.Rfc9106.Register 8)
    (lo : Nat) (hlo : lo < 16) :
    (rowOfRegs S).getWordNat lo =
      (if lo % 2 = 0 then (Standards.Rfc9106.halves (S[lo / 2]'(by omega))).1
       else (Standards.Rfc9106.halves (S[lo / 2]'(by omega))).2).toNat := by
  rcases lo with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | lo <;>
    first | rfl | omega

theorem block_getWordNat_blockOfRef (R : Standards.Rfc9106.Block) (k : Nat) (hk : k < 128) :
    (blockOfRef R).getWordNat k =
      (if k % 2 = 0 then
        (Standards.Rfc9106.halves ((Standards.Rfc9106.registers R)[k / 2]'(by omega))).1
       else
        (Standards.Rfc9106.halves ((Standards.Rfc9106.registers R)[k / 2]'(by omega))).2).toNat := by
  have hdiv : k / 16 < 8 := by omega
  have hmod : k % 16 < 16 := by omega
  let Z := Standards.Rfc9106.registers R
  have hstep : (blockOfRegs Z).getWordNat k =
      (match (⟨k / 16, hdiv⟩ : Fin 8).val with
        | 0 => (blockOfRegs Z).r0 | 1 => (blockOfRegs Z).r1
        | 2 => (blockOfRegs Z).r2 | 3 => (blockOfRegs Z).r3
        | 4 => (blockOfRegs Z).r4 | 5 => (blockOfRegs Z).r5
        | 6 => (blockOfRegs Z).r6 | _ => (blockOfRegs Z).r7).getWordNat (k % 16) := by
    unfold Block.getWordNat
    change (match k / 16 with
      | 0 => (blockOfRegs Z).r0.getWordNat (k % 16)
      | 1 => (blockOfRegs Z).r1.getWordNat (k % 16)
      | 2 => (blockOfRegs Z).r2.getWordNat (k % 16)
      | 3 => (blockOfRegs Z).r3.getWordNat (k % 16)
      | 4 => (blockOfRegs Z).r4.getWordNat (k % 16)
      | 5 => (blockOfRegs Z).r5.getWordNat (k % 16)
      | 6 => (blockOfRegs Z).r6.getWordNat (k % 16)
      | _ => (blockOfRegs Z).r7.getWordNat (k % 16)) =
      (match k / 16 with
        | 0 => (blockOfRegs Z).r0 | 1 => (blockOfRegs Z).r1
        | 2 => (blockOfRegs Z).r2 | 3 => (blockOfRegs Z).r3
        | 4 => (blockOfRegs Z).r4 | 5 => (blockOfRegs Z).r5
        | 6 => (blockOfRegs Z).r6 | _ => (blockOfRegs Z).r7).getWordNat (k % 16)
    cases k / 16 with
    | zero => rfl
    | succ n =>
      rcases n with _ | _ | _ | _ | _ | _ | _ <;> rfl
  change (blockOfRegs Z).getWordNat k = _
  rw [hstep, blockOfRegs_row Z ⟨k / 16, hdiv⟩, row16_getWordNat_rowOfRegs _ _ hmod]
  simp only [rowRegs, Vector.getElem_ofFn,
    show (k % 16) % 2 = k % 2 by omega,
    show 8 * (k / 16) + (k % 16) / 2 = k / 2 by omega]
  rfl

private theorem getWordNat_blockOfRef_testBit (R : Standards.Rfc9106.Block)
    (k : Nat) (hk : k < 128) (b : Nat) :
    ((blockOfRef R).getWordNat k).testBit b =
      (decide (b < 64) && ((R.toList[8 * k + b / 8]?.getD 0).getLsbD (b % 8))) := by
  rw [block_getWordNat_blockOfRef R k hk]
  by_cases hb : b < 64
  · simp only [hb, decide_true, Bool.true_and,
      List.getElem?_eq_getElem (show 8 * k + b / 8 < R.toList.length by simp; omega),
      Option.getD_some, Vector.getElem_toList]
    split_ifs with hev
    · rw [BitVec.testBit_toNat, Standards.Rfc9106.halves, BitVec.getLsbD_extractLsb']
      simp only [hb, decide_true, Bool.true_and, Nat.zero_add]
      rw [Standards.Rfc9106.getLsbD_registers _ _ _ (by omega) (by omega)]
      have h1 : 16 * (k / 2) + b / 8 = 8 * k + b / 8 := by omega
      simp only [h1]
    · rw [BitVec.testBit_toNat, Standards.Rfc9106.halves, BitVec.getLsbD_extractLsb']
      simp only [hb, decide_true, Bool.true_and]
      rw [Standards.Rfc9106.getLsbD_registers _ _ _ (by omega) (by omega)]
      have h1 : 16 * (k / 2) + (64 + b) / 8 = 8 * k + b / 8 := by omega
      have h2 : (64 + b) % 8 = b % 8 := by omega
      simp only [h1, h2]
  · simp only [hb, decide_false, Bool.false_and]
    apply Nat.testBit_lt_two_pow
    split_ifs <;>
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem word_split_eq_Argon2i_J (R : Standards.Rfc9106.Block) (k : Nat) (hk : k < 128) :
    let w := (blockOfRef R).getWordNat k
    (w % 0x100000000, w / 0x100000000) =
      Standards.Rfc9106.Argon2i.J (Standards.block 8 R.toList ⟨k, by simp; omega⟩) := by
  dsimp only
  simp only [Standards.Rfc9106.Argon2i.J, Standards.Rfc9106.int32, Standards.Rfc9106.extract,
    Prod.mk.injEq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro b
    rw [show (0x100000000 : Nat) = 2 ^ 32 by decide, Nat.testBit_mod_two_pow,
      getWordNat_blockOfRef_testBit R k hk b, Standards.Rfc7693.testBit_natOfBytesLE]
    by_cases hb : b < 32
    · have hb64 : b < 64 := by omega
      have hb4 : b / 8 < 4 := by omega
      have h1 : 8 * k + b / 8 < R.toList.length := by simp; omega
      simp only [hb, hb64, decide_true, Bool.true_and, Standards.toList_block,
        List.getElem?_take, List.getElem?_drop, hb4, ↓reduceIte,
        show 4 * 0 + b / 8 = b / 8 by omega, show b / 8 < 8 by omega,
        List.getElem?_eq_getElem h1, Option.getD_some]
    · have hb4 : ¬ (b / 8 < 4) := by omega
      simp [hb, hb4]
  · apply Nat.eq_of_testBit_eq
    intro b
    rw [show (0x100000000 : Nat) = 2 ^ 32 by decide, Nat.testBit_div_two_pow,
      getWordNat_blockOfRef_testBit R k hk (b + 32), Standards.Rfc7693.testBit_natOfBytesLE]
    by_cases hb : b < 32
    · have hb64 : b + 32 < 64 := by omega
      have hb4 : b / 8 < 4 := by omega
      have h1 : 8 * k + (b + 32) / 8 < R.toList.length := by simp; omega
      have hidx : 8 * k + (b + 32) / 8 = 8 * k + (4 + b / 8) := by omega
      have hmod : (b + 32) % 8 = b % 8 := by omega
      simp only [hb64, decide_true, Bool.true_and, Standards.toList_block,
        List.getElem?_take, List.getElem?_drop, hb4, ↓reduceIte,
        show 4 * 1 + b / 8 = 4 + b / 8 by omega, show 4 + b / 8 < 8 by omega,
        hidx, hmod, List.getElem?_eq_getElem (hidx ▸ h1), Option.getD_some]
    · have hb64 : ¬ (b + 32 < 64) := by omega
      have hlt4 : ¬ (b / 8 < 4) := by omega
      rw [Standards.toList_block, List.getElem?_take]
      simp [hb64, hlt4]

theorem word0_split_eq_Argon2d_J (R : Standards.Rfc9106.Block) :
    let w := (blockOfRef R).r0.w0
    (w % 0x100000000, w / 0x100000000) = Standards.Rfc9106.Argon2d.J R := by
  dsimp only
  have h := word_split_eq_Argon2i_J R 0 (by decide)
  dsimp only at h
  have hw0 : (blockOfRef R).getWordNat 0 = (blockOfRef R).r0.w0 := rfl
  rw [hw0] at h
  rw [h]
  simp only [Standards.Rfc9106.Argon2i.J, Standards.Rfc9106.Argon2d.J,
    Standards.Rfc9106.int32, Standards.Rfc9106.extract, Prod.mk.injEq]
  constructor
  · refine congrArg (fun v : Vector Standards.Byte 4 => Standards.natOfBytesLE v.toList)
      (Vector.ext fun i hi => ?_)
    simp only [Standards.block, Standards.getElem_first, List.getElem_drop,
      Vector.getElem_toList, Nat.mul_zero, Nat.zero_add]
  · refine congrArg (fun v : Vector Standards.Byte 4 => Standards.natOfBytesLE v.toList)
      (Vector.ext fun i hi => ?_)
    simp only [Standards.block, Standards.getElem_first, List.getElem_drop,
      Vector.getElem_toList, Nat.mul_zero, Nat.zero_add]

/-! ### 5b. Parameter-dependent indexing and memory-loop equivalence -/

theorem addressInputBlock_eq_blockOfRef (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (l : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (counter : Nat) (hc : counter < 2 ^ 64) :
    addressInputBlock (paramsOfInputs I) r.val l.val sl.val counter =
      blockOfRef (((@Standards.Rfc9106.Argon2i.Z I r l sl ++
        Standards.Rfc9106.LE64 counter hc ++ Standards.Rfc9106.ZERO 968).cast
          (by decide : 48 + 8 + 968 = 1024))) := by
  let _ : Standards.Rfc9106.Inputs := I
  have hr := I.range
  have hs := @Standards.Rfc9106.sizes I
  have hsl : sl.val < 4 := sl.isLt
  let target : Standards.Rfc9106.Block :=
    (@Standards.Rfc9106.Argon2i.Z I r l sl ++
      Standards.Rfc9106.LE64 counter hc ++ Standards.Rfc9106.ZERO 968).cast
        (by decide : 48 + 8 + 968 = 1024)
  have hbytes :
      bytesToRef (addressInputBlock (paramsOfInputs I) r.val l.val sl.val counter).toBytes =
        target.toList := by
    have hzero8 : bytesToRef (le64Bytes 0) = List.replicate 8 (0 : Standards.Byte) := by decide
    have hzero128 : bytesToRef Row16.zero.toBytes = List.replicate 128 (0 : Standards.Byte) := by
      simp only [Row16.zero, Row16.toBytes, bytesToRef_append, hzero8, ← List.replicate_add]
    unfold addressInputBlock Block.toBytes
    rw [memoryBlocks_eq_m']
    simp only [bytesToRef_append, hzero128]
    simp only [Row16.toBytes, bytesToRef_append, hzero8, paramsOfInputs,
      toNat_argon2TypeOfFin, List.append_assoc, ← List.replicate_add]
    rw [bytesToRef_le64Bytes r.val (by have := r.isLt; omega),
        bytesToRef_le64Bytes l.val (by have := l.isLt; omega),
        bytesToRef_le64Bytes sl.val (by omega),
        bytesToRef_le64Bytes (@Standards.Rfc9106.m' I) (by omega),
        bytesToRef_le64Bytes I.t (by omega),
        bytesToRef_le64Bytes I.y.val (by have := I.y.isLt; omega),
        bytesToRef_le64Bytes counter hc]
    simp only [target, Standards.Rfc9106.Argon2i.Z, Standards.Rfc9106.ZERO,
      Vector.toList_cast, Vector.toList_append, Vector.toList_replicate, List.append_assoc]
  have h1 := congrArg (fun bs => Block.ofBytes (refToBytes bs)) hbytes
  rw [refToBytes_bytesToRef, blockOfBytes_refToBytes] at h1
  have hround : Block.ofBytes (addressInputBlock (paramsOfInputs I) r.val l.val sl.val counter).toBytes =
      addressInputBlock (paramsOfInputs I) r.val l.val sl.val counter := by
    have hlt_r : r.val < 2 ^ 64 := by have := r.isLt; omega
    have hlt_l : l.val < 2 ^ 64 := by have := l.isLt; omega
    have hlt_sl : sl.val < 2 ^ 64 := by omega
    have hlt_m' : (paramsOfInputs I).memoryBlocks < 2 ^ 64 := by rw [memoryBlocks_eq_m']; omega
    have hlt_t : (paramsOfInputs I).passes < 2 ^ 64 := by simp [paramsOfInputs]; omega
    have hlt_y : (paramsOfInputs I).variant.toNat < 2 ^ 64 := by
      simp [paramsOfInputs, toNat_argon2TypeOfFin]; have := I.y.isLt; omega
    have htake : ∀ (n : Nat) (hn : n < 2 ^ 64) (rest : List Cslib.Crypto.Byte),
        takeLE64Nat (le64Bytes n ++ rest) = (n, rest) := by
      intro n hn rest
      have hle := takeLE64Nat_bytesLE (BitVec.ofNatLT n hn) rest
      have hconv : refToBytes (Standards.bytesLE (n := 8) (BitVec.ofNatLT n hn)).toList = le64Bytes n := by
        apply bytesToRef_injective
        rw [bytesToRef_refToBytes, bytesToRef_le64Bytes n hn]
        rfl
      simpa [hconv] using hle
    have htake0 : ∀ rest : List Cslib.Crypto.Byte,
        takeRow16 (Row16.zero.toBytes ++ rest) = (Row16.zero, rest) := by
      intro rest
      simp only [Row16.zero, Row16.toBytes, takeRow16, takeBlock16Nat, List.append_assoc,
        htake 0 (by decide)]
    have htake0_nil : takeRow16 Row16.zero.toBytes = (Row16.zero, []) := by
      simpa using htake0 []
    have htake_r0 : ∀ rest : List Cslib.Crypto.Byte,
        takeRow16 (Row16.toBytes
          ⟨r.val, l.val, sl.val, (paramsOfInputs I).memoryBlocks, (paramsOfInputs I).passes,
           (paramsOfInputs I).variant.toNat, counter, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ++ rest) =
          (⟨r.val, l.val, sl.val, (paramsOfInputs I).memoryBlocks, (paramsOfInputs I).passes,
            (paramsOfInputs I).variant.toNat, counter, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, rest) := by
      intro rest
      simp only [Row16.toBytes, takeRow16, takeBlock16Nat, List.append_assoc,
        htake r.val hlt_r, htake l.val hlt_l, htake sl.val hlt_sl,
        htake (paramsOfInputs I).memoryBlocks hlt_m', htake (paramsOfInputs I).passes hlt_t,
        htake (paramsOfInputs I).variant.toNat hlt_y, htake counter hc, htake 0 (by decide)]
    unfold addressInputBlock Block.ofBytes Block.toBytes
    dsimp only
    simp only [List.append_assoc]
    rw [htake_r0, htake0, htake0, htake0, htake0, htake0, htake0, htake0_nil]
  rw [← hround]
  exact h1

theorem nextAddresses_eq_blockOfRef (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (l : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (counter : Nat) (hc : counter < 2 ^ 64) :
    nextAddresses (paramsOfInputs I) r.val l.val sl.val counter =
      blockOfRef (Standards.Rfc9106.G (Standards.Rfc9106.ZERO 1024)
        (Standards.Rfc9106.G (Standards.Rfc9106.ZERO 1024)
          ((@Standards.Rfc9106.Argon2i.Z I r l sl ++
            Standards.Rfc9106.LE64 counter hc ++ Standards.Rfc9106.ZERO 968).cast
              (by decide : 48 + 8 + 968 = 1024)))) := by
  unfold nextAddresses
  rw [addressInputBlock_eq_blockOfRef I r l sl counter hc, ← blockOfRef_zero,
    compressG_eq_G, compressG_eq_G]

theorem dataIndependentWord_split_eq_J (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (l : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (k : Fin (@Standards.Rfc9106.q I / Standards.Rfc9106.SL)) :
    let w := dataIndependentWord (paramsOfInputs I) r.val sl.val l.val k.val
    (w % 0x100000000, w / 0x100000000) =
      Standards.Rfc9106.Argon2i.J (@Standards.Rfc9106.Argon2i.X I r l sl)[k] := by
  let _ : Standards.Rfc9106.Inputs := I
  have hr := I.range
  have hs := @Standards.Rfc9106.sizes I
  have hk : k.val < @Standards.Rfc9106.q I / 4 := k.isLt
  have hc : k.val / 128 + 1 < 2 ^ 64 := by omega
  dsimp only [dataIndependentWord]
  rw [nextAddresses_eq_blockOfRef I r l sl (k.val / 128 + 1) hc,
    word_split_eq_Argon2i_J _ (k.val % 128) (Nat.mod_lt _ (by decide)),
    Fin.getElem_fin, @Standards.Rfc9106.getElem_X I r l sl k.val hk]
  rfl

theorem refAreaSize_eq_size (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (i : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (k : Fin (@Standards.Rfc9106.q I / Standards.Rfc9106.SL)) (l : Fin I.p)
    (h0 : r.val = 0 → sl.val = 0 → l = i) :
    refAreaSize (paramsOfInputs I) r.val sl.val (l.val == i.val) k.val =
      @Standards.Rfc9106.size I r i sl k l := by
  have hs := @Standards.Rfc9106.sizes I
  have hsl : sl.val < 4 := sl.isLt
  unfold refAreaSize Standards.Rfc9106.size
  simp only [laneLength_eq_q, segmentLength_eq_q_div_4]
  have hsub : @Standards.Rfc9106.q I - @Standards.Rfc9106.q I / 4 =
      3 * (@Standards.Rfc9106.q I / 4) := by omega
  by_cases hr0 : r.val = 0
  · by_cases hsl0 : sl.val = 0
    · have hli : l = i := h0 hr0 hsl0
      subst hli
      simp [hr0, hsl0]
    · have hmin : min 3 (4 * r.val + sl.val) = sl.val := by omega
      have hbf : (sl.val == 0) = false := beq_false_of_ne hsl0
      rw [hmin]
      by_cases hli : l = i
      · subst hli
        simp [hr0, hbf, Nat.mul_comm]
      · have hne : l.val ≠ i.val := fun h => hli (Fin.ext h)
        have hbf_l : (l.val == i.val) = false := beq_false_of_ne hne
        by_cases hk0 : k.val = 0
        · simp [hr0, hbf, hli, hbf_l, hk0, Nat.mul_comm]
        · have hbf_k : (k.val == 0) = false := beq_false_of_ne hk0
          simp [hr0, hbf, hli, hbf_l, hk0, hbf_k, Nat.mul_comm]
  · have hmin : min 3 (4 * r.val + sl.val) = 3 := by omega
    have hbf_r : (r.val == 0) = false := beq_false_of_ne hr0
    rw [hmin]
    by_cases hli : l = i
    · subst hli
      simp [hbf_r, hsub, Nat.mul_comm]
    · have hne : l.val ≠ i.val := fun h => hli (Fin.ext h)
      have hbf_l : (l.val == i.val) = false := beq_false_of_ne hne
      by_cases hk0 : k.val = 0
      · simp [hbf_r, hsub, hli, hbf_l, hk0, Nat.mul_comm]
      · have hbf_k : (k.val == 0) = false := beq_false_of_ne hk0
        simp [hbf_r, hsub, hli, hbf_l, hk0, hbf_k, Nat.mul_comm]

theorem refStartPos_mod_eq (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (sl : Fin Standards.Rfc9106.SL) (z : Nat) :
    (refStartPos (paramsOfInputs I) r.val sl.val + z) % @Standards.Rfc9106.q I =
      (@Standards.Rfc9106.q I / 4 * (4 * r.val + sl.val - 3) + z) % @Standards.Rfc9106.q I := by
  have hs := @Standards.Rfc9106.sizes I
  have hsl : sl.val < 4 := sl.isLt
  unfold refStartPos
  simp only [segmentLength_eq_q_div_4]
  by_cases hr0 : r.val = 0
  · have hsub : 4 * r.val + sl.val - 3 = 0 := by omega
    rw [hsub]
    simp [hr0]
  · have hbf_r : (r.val == 0) = false := beq_false_of_ne hr0
    by_cases hsl3 : sl.val = 3
    · have hsub : 4 * r.val + sl.val - 3 = 4 * r.val := by omega
      have hmul : @Standards.Rfc9106.q I / 4 * (4 * r.val) = @Standards.Rfc9106.q I * r.val := by
        have := @Standards.Rfc9106.q_mul I r.val 0
        simpa using this
      rw [hsub, hmul]
      simp [hbf_r, hsl3]
    · have hbf_s : (sl.val == 3) = false := beq_false_of_ne hsl3
      have hsub : 4 * r.val + sl.val - 3 = 4 * (r.val - 1) + (sl.val + 1) := by omega
      have hmul : @Standards.Rfc9106.q I / 4 * (4 * (r.val - 1) + (sl.val + 1)) =
          @Standards.Rfc9106.q I * (r.val - 1) + @Standards.Rfc9106.q I / 4 * (sl.val + 1) :=
        @Standards.Rfc9106.q_mul I (r.val - 1) (sl.val + 1)
      rw [hsub, hmul]
      simp only [hbf_r, hbf_s, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, Nat.mul_add_mod]
      rw [Nat.mul_comm]

theorem lane_val_eq (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (i : Fin I.p) (sl : Fin Standards.Rfc9106.SL) (J2 : Nat) :
    (@Standards.Rfc9106.lane I r i sl J2).val =
      if r.val == 0 && sl.val == 0 then i.val else J2 % (paramsOfInputs I).lanes := by
  let _ : Standards.Rfc9106.Inputs := I
  unfold Standards.Rfc9106.lane
  have hp : 0 < I.p := by have := I.range; omega
  have hmod : (↑J2 mod I.p).val = J2 % I.p := by
    simp only [Standards.val_mod]
    rw [← Int.natCast_emod, Int.toNat_natCast]
  by_cases hr0 : r.val = 0
  · by_cases hsl0 : sl.val = 0
    · have hsl : sl = 0 := Fin.ext hsl0
      simp [hr0, hsl]
    · have hsl : sl ≠ 0 := fun h => hsl0 (congrArg Fin.val h)
      have hbf : (sl.val == 0) = false := beq_false_of_ne hsl0
      simp only [hr0, hsl, and_false, ↓reduceIte, beq_self_eq_true, hbf, Bool.true_and,
        Bool.false_eq_true, paramsOfInputs]
      exact hmod
  · have hbf : (r.val == 0) = false := beq_false_of_ne hr0
    simp only [hr0, false_and, ↓reduceIte, hbf, Bool.false_and, Bool.false_eq_true, paramsOfInputs]
    exact hmod

/-- Equivalence of RFC 9106 Section 3.4.2 reference index mapping
(`mapIndices` vs `Standards.Rfc9106.reference`). -/
theorem mapIndices_eq_reference (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (i : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (k : Fin (@Standards.Rfc9106.q I / Standards.Rfc9106.SL)) (J : Nat × Nat)
    (h : r.val = 0 → 2 ≤ (@Standards.Rfc9106.column I sl k).val) :
    let ref := @Standards.Rfc9106.reference I r i sl k J h
    mapIndices (paramsOfInputs I) r.val sl.val i.val k.val J.1 J.2 = ⟨ref.1.val, ref.2.val⟩ := by
  let _ : Standards.Rfc9106.Inputs := I
  obtain ⟨h', href⟩ := @Standards.Rfc9106.reference_eq I r i sl k J h
  dsimp only
  rw [href]
  unfold mapIndices
  dsimp only
  have hlane : (if r.val == 0 && sl.val == 0 then i.val else J.2 % (paramsOfInputs I).lanes) =
      (@Standards.Rfc9106.lane I r i sl J.2).val := (lane_val_eq I r i sl J.2).symm
  simp only [hlane]
  have h0 : r.val = 0 → sl.val = 0 → @Standards.Rfc9106.lane I r i sl J.2 = i := by
    intro hr0 hsl0
    have hsl : sl = 0 := Fin.ext hsl0
    simp [Standards.Rfc9106.lane, hr0, hsl]
  rw [refAreaSize_eq_size I r i sl k (@Standards.Rfc9106.lane I r i sl J.2) h0]
  congr 1
  rw [laneLength_eq_q, refStartPos_mod_eq I]
  simp only [Fin.val_ofNat, Standards.Rfc9106.zz, Nat.pow_two]

theorem isDataIndependent_iff_J (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (sl : Fin Standards.Rfc9106.SL)
    (prev : Standards.Rfc9106.Block) (X : Vector Standards.Byte 8) :
    @Standards.Rfc9106.J I r sl prev X =
      if isDataIndependent (paramsOfInputs I).variant r.val sl.val then
        Standards.Rfc9106.Argon2i.J X
      else
        Standards.Rfc9106.Argon2d.J prev := by
  let _ : Standards.Rfc9106.Inputs := I
  have hy : I.y = Standards.Rfc9106.Argon2d ∨ I.y = Standards.Rfc9106.Argon2i ∨
      I.y = Standards.Rfc9106.Argon2id := by
    have := I.y.isLt
    simp only [Fin.ext_iff, Standards.Rfc9106.Argon2d, Standards.Rfc9106.Argon2i,
      Standards.Rfc9106.Argon2id]
    omega
  have hsl : sl.val < 4 := sl.isLt
  rcases hy with h0 | h1 | h2
  · simp [Standards.Rfc9106.J, paramsOfInputs, h0, argon2TypeOfFin, isDataIndependent]
  · simp [Standards.Rfc9106.J, paramsOfInputs, h1, argon2TypeOfFin, isDataIndependent]
  · simp only [Standards.Rfc9106.J, paramsOfInputs, h2, argon2TypeOfFin, isDataIndependent,
      show Standards.Rfc9106.Argon2id ≠ Standards.Rfc9106.Argon2d by decide,
      show Standards.Rfc9106.Argon2id ≠ Standards.Rfc9106.Argon2i by decide,
      ↓reduceIte, beq_self_eq_true, Bool.true_and]
    by_cases hr0 : r.val = 0
    · by_cases hs2 : sl.val < 2
      · have hor : sl = 0 ∨ sl = 1 := by
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
        simp [hr0, hs2, hor]
      · have hnor : ¬ (sl = 0 ∨ sl = 1) := by
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
        simp [hr0, hs2, hnor]
    · simp [hr0]

/-- Unified RFC 9106 Section 3.4 reference target equivalence across all three variants
(`Argon2d`, `Argon2i`, `Argon2id`). -/
theorem stepRefTarget_eq_reference (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (i : Fin I.p) (sl : Fin Standards.Rfc9106.SL)
    (k : Fin (@Standards.Rfc9106.q I / Standards.Rfc9106.SL))
    (prev : Standards.Rfc9106.Block)
    (h : r.val = 0 → 2 ≤ (@Standards.Rfc9106.column I sl k).val) :
    let ref := @Standards.Rfc9106.reference I r i sl k
      (@Standards.Rfc9106.J I r sl prev (@Standards.Rfc9106.Argon2i.X I r i sl)[k]) h
    stepRefTarget (paramsOfInputs I) r.val sl.val i.val k.val (blockOfRef prev) =
      ⟨ref.1.val, ref.2.val⟩ := by
  dsimp only
  rw [isDataIndependent_iff_J I]
  unfold stepRefTarget
  split_ifs with hind
  · unfold dataIndependentRefTarget
    dsimp only
    have hJ := dataIndependentWord_split_eq_J I r i sl k
    dsimp only at hJ
    have h1 := congrArg Prod.fst hJ
    have h2 := congrArg Prod.snd hJ
    dsimp only at h1 h2
    rw [h1, h2]
    exact mapIndices_eq_reference I r i sl k _ h
  · unfold dataDependentRefTarget
    dsimp only
    have hJ := word0_split_eq_Argon2d_J prev
    dsimp only at hJ
    have h1 := congrArg Prod.fst hJ
    have h2 := congrArg Prod.snd hJ
    dsimp only at h1 h2
    rw [h1, h2]
    exact mapIndices_eq_reference I r i sl k _ h

/-! ### 6. Memory matrix bridge, segment/pass loops, and finalization -/

/-- Convert a reference `Standards.Rfc9106.Memory` (`p × q` vector of blocks) to a `Cslib` `Memory`. -/
def memOfRef {I : Standards.Rfc9106.Inputs} (B : @Standards.Rfc9106.Memory I) : Memory :=
  B.toList.map fun lane => lane.toList.map blockOfRef

theorem memOfRef_length {I : Standards.Rfc9106.Inputs} (B : @Standards.Rfc9106.Memory I) :
    (memOfRef B).length = I.p := by
  simp [memOfRef]

theorem getBlock_memOfRef {I : Standards.Rfc9106.Inputs} (B : @Standards.Rfc9106.Memory I)
    (i : Fin I.p) (j : Fin (@Standards.Rfc9106.q I)) :
    getBlock (memOfRef B) i.val j.val = blockOfRef B[i][j] := by
  simp [getBlock, memOfRef, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

theorem setBlock_memOfRef {I : Standards.Rfc9106.Inputs} (B : @Standards.Rfc9106.Memory I)
    (i : Fin I.p) (j : Fin (@Standards.Rfc9106.q I)) (X : Standards.Rfc9106.Block) :
    setBlock (memOfRef B) i.val j.val (blockOfRef X) =
      memOfRef (@Standards.Rfc9106.Memory.put I B i j X) := by
  apply List.ext_getElem
  · simp [setBlock, memOfRef]
  · intro l hl1 hl2
    simp only [setBlock, memOfRef, List.length_set, List.length_map, Vector.length_toList] at hl1 hl2
    simp only [setBlock, memOfRef, List.getElem_set, List.getElem_map, Vector.getElem_toList]
    by_cases hli : i.val = l
    · subst hli
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        Vector.getElem?_toList, i.isLt, getElem?_pos, Option.map_some, Option.getD_some]
      apply List.ext_getElem
      · simp [Standards.Rfc9106.Memory.put]
      · intro z hz1 hz2
        simp only [List.length_set, List.length_map, Vector.length_toList] at hz1 hz2
        simp only [List.getElem_set, List.getElem_map, Vector.getElem_toList,
          Standards.Rfc9106.Memory.put, Fin.getElem_fin, Vector.getElem_set]
        by_cases hzj : j.val = z
        · subst hzj; simp
        · simp [hzj]
    · simp [hli, Standards.Rfc9106.Memory.put]

/-- Equivalence of RFC 9106 Section 3.2 Steps 2–4 memory initialization
(`initMemory` vs `Standards.Rfc9106.start`). -/
theorem initMemory_eq_start (h_blake2b : Blake2bUnkeyedEquiv) (I : Standards.Rfc9106.Inputs) :
    initMemory (paramsOfInputs I) (inputOfInputs I) =
      memOfRef (@Standards.Rfc9106.start I (@Standards.Rfc9106.H0 I)) := by
  let _ : Standards.Rfc9106.Inputs := I
  have hr := I.range
  have hs := @Standards.Rfc9106.sizes I
  have hh0 : initialHash (paramsOfInputs I) (inputOfInputs I) =
      refToBytes (@Standards.Rfc9106.H0 I).toList := by
    apply bytesToRef_injective
    rw [bytesToRef_refToBytes]
    exact initialHash_eq_H0 h_blake2b I
  have hinitBlk : ∀ (i : Fin I.p) (b : Nat) (hb : b < 2),
      initialBlock (refToBytes (@Standards.Rfc9106.H0 I).toList) i.val b =
        blockOfRef (Standards.Rfc9106.H' 1024
          ((@Standards.Rfc9106.H0 I).toList ++
            (Standards.Rfc9106.LE32 b (by omega)).toList ++
            (Standards.Rfc9106.LE32 i.val (by have := i.isLt; omega)).toList)
          ⟨by omega, by simp⟩) := by
    intro i b hb
    unfold initialBlock
    have harg :
        refToBytes (@Standards.Rfc9106.H0 I).toList ++ le32Bytes b ++ le32Bytes i.val =
          refToBytes ((@Standards.Rfc9106.H0 I).toList ++
            (Standards.Rfc9106.LE32 b (by omega)).toList ++
            (Standards.Rfc9106.LE32 i.val (by have := i.isLt; omega)).toList) := by
      apply bytesToRef_injective
      rw [bytesToRef_append, bytesToRef_append, bytesToRef_refToBytes, bytesToRef_refToBytes,
        bytesToRef_le32Bytes b (by omega),
        bytesToRef_le32Bytes i.val (by have := i.isLt; omega)]
    rw [harg]
    have hh' : hPrime 1024 (refToBytes ((@Standards.Rfc9106.H0 I).toList ++
          (Standards.Rfc9106.LE32 b (by omega)).toList ++
          (Standards.Rfc9106.LE32 i.val (by have := i.isLt; omega)).toList)) =
        refToBytes (Standards.Rfc9106.H' 1024
          ((@Standards.Rfc9106.H0 I).toList ++
            (Standards.Rfc9106.LE32 b (by omega)).toList ++
            (Standards.Rfc9106.LE32 i.val (by have := i.isLt; omega)).toList)
          ⟨by omega, by simp⟩).toList := by
      apply bytesToRef_injective
      rw [bytesToRef_refToBytes]
      exact hPrime_eq_H' h_blake2b 1024 _ ⟨by omega, by simp⟩
    rw [hh', blockOfBytes_refToBytes]
  apply List.ext_getElem
  · simp [initMemory, memOfRef, paramsOfInputs]
  · intro i hi1 hi2
    simp only [initMemory, memOfRef, List.length_ofFn, List.length_map, Vector.length_toList,
      paramsOfInputs] at hi1 hi2
    simp only [initMemory, memOfRef, List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
      hh0, laneLength_eq_q]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.length_cons, List.length_replicate, List.length_map, Vector.length_toList] at hj1 hj2
      simp only [List.getElem_map, Vector.getElem_toList]
      have hstart := @Standards.Rfc9106.getElem_start I (@Standards.Rfc9106.H0 I) ⟨i, hi1⟩ ⟨j, hj2⟩
      simp only [Fin.getElem_fin] at hstart
      rw [hstart]
      rcases j with _ | _ | j
      · simp [hinitBlk ⟨i, hi1⟩ 0 (by decide)]
      · simp [hinitBlk ⟨i, hi1⟩ 1 (by decide)]
      · simp [show ¬ (j + 2 < 2) by omega, blockOfRef_zero]

private theorem traceSegmentLoop_eq_foldl (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (sl : Fin Standards.Rfc9106.SL) (i : Fin I.p) :
    ∀ (rem idx : Nat) (_hbound : idx + rem ≤ @Standards.Rfc9106.q I / 4)
      (_hstart : r.val = 0 → sl.val = 0 → 2 ≤ idx)
      (B : @Standards.Rfc9106.Memory I),
      (traceSegmentLoop (paramsOfInputs I) r.val sl.val i.val rem idx (memOfRef B)).1 =
        memOfRef ((((List.finRange (@Standards.Rfc9106.q I / 4)).drop idx).take rem).foldl
          (@Standards.Rfc9106.fillBlock I r sl i (@Standards.Rfc9106.Argon2i.X I r i sl)) B) := by
  let _ : Standards.Rfc9106.Inputs := I
  have hs := @Standards.Rfc9106.sizes I
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ B
    simp [traceSegmentLoop]
  | succ rem ih =>
    intro idx hbound hstart B
    have hidx : idx < @Standards.Rfc9106.q I / 4 := by omega
    have htake : ((List.finRange (@Standards.Rfc9106.q I / 4)).drop idx).take (rem + 1) =
        ⟨idx, hidx⟩ :: ((List.finRange (@Standards.Rfc9106.q I / 4)).drop (idx + 1)).take rem := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons]
      simp
    rw [htake, List.foldl_cons]
    unfold traceSegmentLoop
    dsimp only
    set k : Fin (@Standards.Rfc9106.q I / Standards.Rfc9106.SL) := ⟨idx, hidx⟩
    set j : Fin (@Standards.Rfc9106.q I) := @Standards.Rfc9106.column I sl k
    have hj_val : sl.val * (paramsOfInputs I).segmentLength + idx = j.val := by
      simp only [j, Standards.Rfc9106.column, k, segmentLength_eq_q_div_4, Standards.Rfc9106.SL]
      rw [Nat.mul_comm]
    have hpcol : prevCol (paramsOfInputs I).laneLength j.val =
        (@Standards.Rfc9106.previous I j).val := by
      rw [laneLength_eq_q, @Standards.Rfc9106.val_previous I]
      unfold prevCol
      by_cases h0 : j.val = 0 <;> simp [h0]
    have hcond : r.val = 0 → 2 ≤ j.val := by
      intro hr0
      by_cases hsl0 : sl.val = 0
      · have := hstart hr0 hsl0
        simp only [j, Standards.Rfc9106.column, k, hsl0]
        omega
      · have hpos : 1 ≤ sl.val := by omega
        have hmul : @Standards.Rfc9106.q I / 4 ≤ @Standards.Rfc9106.q I / 4 * sl.val :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [j, Standards.Rfc9106.column, k, Standards.Rfc9106.SL]
        omega
    have hstep :
        setBlock (memOfRef B) i.val (sl.val * (paramsOfInputs I).segmentLength + idx)
          (if r.val == 0 then
            compressG (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
              (sl.val * (paramsOfInputs I).segmentLength + idx)))
              (getBlock (memOfRef B)
                (stepRefTarget (paramsOfInputs I) r.val sl.val i.val idx
                  (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
                    (sl.val * (paramsOfInputs I).segmentLength + idx)))).lane
                (stepRefTarget (paramsOfInputs I) r.val sl.val i.val idx
                  (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
                    (sl.val * (paramsOfInputs I).segmentLength + idx)))).col)
          else
            blockXor (getBlock (memOfRef B) i.val (sl.val * (paramsOfInputs I).segmentLength + idx))
              (compressG (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
                (sl.val * (paramsOfInputs I).segmentLength + idx)))
                (getBlock (memOfRef B)
                  (stepRefTarget (paramsOfInputs I) r.val sl.val i.val idx
                    (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
                      (sl.val * (paramsOfInputs I).segmentLength + idx)))).lane
                  (stepRefTarget (paramsOfInputs I) r.val sl.val i.val idx
                    (getBlock (memOfRef B) i.val (prevCol (paramsOfInputs I).laneLength
                      (sl.val * (paramsOfInputs I).segmentLength + idx)))).col))) =
        memOfRef (@Standards.Rfc9106.fillBlock I r sl i (@Standards.Rfc9106.Argon2i.X I r i sl) B k) := by
      rw [hj_val, hpcol, getBlock_memOfRef B i (@Standards.Rfc9106.previous I j),
        stepRefTarget_eq_reference I r i sl k B[i][@Standards.Rfc9106.previous I j] hcond]
      set ref := @Standards.Rfc9106.reference I r i sl k
        (@Standards.Rfc9106.J I r sl B[i][@Standards.Rfc9106.previous I j]
          (@Standards.Rfc9106.Argon2i.X I r i sl)[k]) hcond
      rw [getBlock_memOfRef B ref.1 ref.2, compressG_eq_G]
      unfold Standards.Rfc9106.fillBlock
      dsimp only
      change setBlock (memOfRef B) i.val j.val _ =
        memOfRef (if h : r.val = 0 → 2 ≤ j.val then
          let Y := Standards.Rfc9106.G B[i][@Standards.Rfc9106.previous I j]
            (@Standards.Rfc9106.Memory.at I B
              (@Standards.Rfc9106.reference I r i sl k
                (@Standards.Rfc9106.J I r sl B[i][@Standards.Rfc9106.previous I j]
                  (@Standards.Rfc9106.Argon2i.X I r i sl)[k]) h))
          @Standards.Rfc9106.Memory.put I B i j (if r.val = 0 then Y else Y ^^^ B[i][j])
        else B)
      rw [Standards.dif_yes hcond]
      simp only [Standards.Rfc9106.Memory.at]
      by_cases hr0 : r.val = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        exact setBlock_memOfRef B i j _
      · have hbf : (r.val == 0) = false := beq_false_of_ne hr0
        simp only [hbf, Bool.false_eq_true, hr0, ↓reduceIte]
        rw [getBlock_memOfRef B i j, ← blockOfRef_xor]
        have hcomm :
            B[i][j] ^^^ Standards.Rfc9106.G B[i][@Standards.Rfc9106.previous I j] B[ref.1][ref.2] =
              Standards.Rfc9106.G B[i][@Standards.Rfc9106.previous I j] B[ref.1][ref.2] ^^^ B[i][j] := by
          apply Vector.ext
          intro b hb
          simp only [HXor.hXor, XorOp.xor, Vector.getElem_zipWith]
          exact BitVec.xor_comm ..
        rw [hcomm]
        exact setBlock_memOfRef B i j _
    rw [hstep]
    exact ih (idx + 1) (by omega) (fun hr0 hsl0 => by have := hstart hr0 hsl0; omega) _

theorem traceSegment_eq_fillSegment (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (sl : Fin Standards.Rfc9106.SL) (i : Fin I.p)
    (B : @Standards.Rfc9106.Memory I) :
    (traceSegment (paramsOfInputs I) r.val sl.val i.val (memOfRef B)).1 =
      memOfRef (@Standards.Rfc9106.fillSegment I B r sl i) := by
  let _ : Standards.Rfc9106.Inputs := I
  have hs := @Standards.Rfc9106.sizes I
  rw [@Standards.Rfc9106.fillSegment_eq I]
  unfold traceSegment segmentStartIdx
  simp only [segmentLength_eq_q_div_4, Standards.Rfc9106.SL]
  by_cases h00 : r.val = 0 ∧ sl.val = 0
  · rcases h00 with ⟨hr0, hsl0⟩
    have hbt : (r.val == 0 && sl.val == 0) = true := by simp [hr0, hsl0]
    rw [Standards.if_yes hbt]
    rw [traceSegmentLoop_eq_foldl I r sl i (@Standards.Rfc9106.q I / 4 - 2) 2 (by omega)
      (fun _ _ => Nat.le_refl 2) B]
    congr 1
    have htake : ((List.finRange (@Standards.Rfc9106.q I / 4)).drop 2).take
        (@Standards.Rfc9106.q I / 4 - 2) =
        (List.finRange (@Standards.Rfc9106.q I / 4)).drop 2 :=
      List.take_of_length_le (by simp)
    rw [htake]
    have hsplit : List.finRange (@Standards.Rfc9106.q I / 4) =
        ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange (@Standards.Rfc9106.q I / 4)).drop 2 := by
      have h0 := List.drop_eq_getElem_cons (l := List.finRange (@Standards.Rfc9106.q I / 4))
        (i := 0) (by simp; omega)
      have h1 := List.drop_eq_getElem_cons (l := List.finRange (@Standards.Rfc9106.q I / 4))
        (i := 1) (by simp; omega)
      simp only [List.drop_zero, List.getElem_finRange] at h0
      simp only [List.getElem_finRange] at h1
      rw [h0, h1]
      rfl
    conv_rhs => rw [hsplit]
    have hskip0 : @Standards.Rfc9106.fillBlock I r sl i (@Standards.Rfc9106.Argon2i.X I r i sl) B
        (⟨0, by omega⟩ : Fin (@Standards.Rfc9106.q I / 4)) = B := by
      unfold Standards.Rfc9106.fillBlock
      have hnot : ¬ (r.val = 0 → 2 ≤ (@Standards.Rfc9106.column I sl
          (⟨0, by omega⟩ : Fin (@Standards.Rfc9106.q I / 4))).val) := by
        simp [Standards.Rfc9106.column, hr0, hsl0]
      simp [hnot]
    have hskip1 : @Standards.Rfc9106.fillBlock I r sl i (@Standards.Rfc9106.Argon2i.X I r i sl) B
        (⟨1, by omega⟩ : Fin (@Standards.Rfc9106.q I / 4)) = B := by
      unfold Standards.Rfc9106.fillBlock
      have hnot : ¬ (r.val = 0 → 2 ≤ (@Standards.Rfc9106.column I sl
          (⟨1, by omega⟩ : Fin (@Standards.Rfc9106.q I / 4))).val) := by
        simp [Standards.Rfc9106.column, hr0, hsl0]
      simp [hnot]
    simp only [List.foldl_cons, hskip0, hskip1]
  · have hbf : (r.val == 0 && sl.val == 0) = false := by
      by_cases hr0 : r.val = 0
      · have hsl0 : sl.val ≠ 0 := fun h => h00 ⟨hr0, h⟩
        simp [hr0, hsl0]
      · simp [hr0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    rw [traceSegmentLoop_eq_foldl I r sl i (@Standards.Rfc9106.q I / 4) 0 (by omega)
      (fun hr0 hsl0 => absurd ⟨hr0, hsl0⟩ h00) B]
    congr 1
    simp [List.take_of_length_le]

private theorem traceSliceLoop_eq_foldl (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (sl : Fin Standards.Rfc9106.SL) :
    ∀ (rem lane : Nat) (_hbound : lane + rem ≤ I.p) (B : @Standards.Rfc9106.Memory I),
      (traceSliceLoop (paramsOfInputs I) r.val sl.val rem lane (memOfRef B)).1 =
        memOfRef ((((List.finRange I.p).drop lane).take rem).foldl
          (fun B i => @Standards.Rfc9106.fillSegment I B r sl i) B) := by
  intro rem
  induction rem with
  | zero =>
    intro lane _ B
    simp [traceSliceLoop]
  | succ rem ih =>
    intro lane hbound B
    have hlane : lane < I.p := by omega
    have htake : ((List.finRange I.p).drop lane).take (rem + 1) =
        ⟨lane, hlane⟩ :: ((List.finRange I.p).drop (lane + 1)).take rem := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons]
      simp
    rw [htake, List.foldl_cons]
    unfold traceSliceLoop
    dsimp only
    rw [traceSegment_eq_fillSegment I r sl ⟨lane, hlane⟩ B]
    exact ih (lane + 1) (by omega) _

theorem tracePass_eq_pass (I : Standards.Rfc9106.Inputs)
    (r : Fin I.t) (B : @Standards.Rfc9106.Memory I) :
    (tracePass (paramsOfInputs I) r.val (memOfRef B)).1 =
      memOfRef (@Standards.Rfc9106.pass I B r) := by
  let _ : Standards.Rfc9106.Inputs := I
  rw [@Standards.Rfc9106.pass_eq I]
  have hfin4 : List.finRange Standards.Rfc9106.SL = [0, 1, 2, 3] := rfl
  rw [hfin4]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold tracePass
  dsimp only
  have hslice : ∀ (sl : Fin Standards.Rfc9106.SL) (M : @Standards.Rfc9106.Memory I),
      (traceSliceLoop (paramsOfInputs I) r.val sl.val (paramsOfInputs I).lanes 0 (memOfRef M)).1 =
        memOfRef ((List.finRange I.p).foldl (fun M i => @Standards.Rfc9106.fillSegment I M r sl i) M) := by
    intro sl M
    have h := traceSliceLoop_eq_foldl I r sl I.p 0 (by omega) M
    simpa [paramsOfInputs, List.take_of_length_le] using h
  have hs0 := hslice 0; simp only [Fin.val_zero] at hs0
  have hs1 := hslice 1; simp only [show (1 : Fin Standards.Rfc9106.SL).val = 1 by rfl] at hs1
  have hs2 := hslice 2; simp only [show (2 : Fin Standards.Rfc9106.SL).val = 2 by rfl] at hs2
  have hs3 := hslice 3; simp only [show (3 : Fin Standards.Rfc9106.SL).val = 3 by rfl] at hs3
  rw [hs0, hs1, hs2, hs3]

private theorem tracePassesLoop_eq_foldl (I : Standards.Rfc9106.Inputs) :
    ∀ (rem pass : Nat) (_hbound : pass + rem ≤ I.t) (B : @Standards.Rfc9106.Memory I),
      (tracePassesLoop (paramsOfInputs I) rem pass (memOfRef B)).1 =
        memOfRef ((((List.finRange I.t).drop pass).take rem).foldl (@Standards.Rfc9106.pass I) B) := by
  intro rem
  induction rem with
  | zero =>
    intro pass _ B
    simp [tracePassesLoop]
  | succ rem ih =>
    intro pass hbound B
    have hpass : pass < I.t := by omega
    have htake : ((List.finRange I.t).drop pass).take (rem + 1) =
        ⟨pass, hpass⟩ :: ((List.finRange I.t).drop (pass + 1)).take rem := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons]
      simp
    rw [htake, List.foldl_cons]
    unfold tracePassesLoop
    dsimp only
    rw [tracePass_eq_pass I ⟨pass, hpass⟩ B]
    exact ih (pass + 1) (by omega) _

/-- Equivalence of RFC 9106 Section 3.2 Steps 2–6 full memory filling
(`fillMemory` vs `(List.finRange t).foldl pass (start H0)`). -/
theorem fillMemory_eq_passes (h_blake2b : Blake2bUnkeyedEquiv) (I : Standards.Rfc9106.Inputs) :
    fillMemory (paramsOfInputs I) (inputOfInputs I) =
      memOfRef ((List.finRange I.t).foldl (@Standards.Rfc9106.pass I)
        (@Standards.Rfc9106.start I (@Standards.Rfc9106.H0 I))) := by
  rw [fillMemory_eq_trace, initMemory_eq_start h_blake2b I]
  have h := tracePassesLoop_eq_foldl I I.t 0 (by omega)
    (@Standards.Rfc9106.start I (@Standards.Rfc9106.H0 I))
  simpa [paramsOfInputs, List.take_of_length_le] using h

private theorem finalBlockLoop_eq_foldl (I : Standards.Rfc9106.Inputs)
    (B : @Standards.Rfc9106.Memory I) :
    ∀ (rem lane : Nat) (_hbound : lane + rem ≤ I.p) (acc : Standards.Rfc9106.Block),
      finalBlockLoop (memOfRef B) (@Standards.Rfc9106.q I - 1) rem lane (blockOfRef acc) =
        blockOfRef ((((List.finRange I.p).drop lane).take rem).foldl
          (fun C i => C ^^^ B[i][@Standards.Rfc9106.previous I 0]) acc) := by
  let _ : Standards.Rfc9106.Inputs := I
  have hs := @Standards.Rfc9106.sizes I
  intro rem
  induction rem with
  | zero =>
    intro lane _ acc
    simp [finalBlockLoop]
  | succ rem ih =>
    intro lane hbound acc
    have hlane : lane < I.p := by omega
    have htake : ((List.finRange I.p).drop lane).take (rem + 1) =
        ⟨lane, hlane⟩ :: ((List.finRange I.p).drop (lane + 1)).take rem := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons]
      simp
    rw [htake, List.foldl_cons]
    unfold finalBlockLoop
    have hprev0 : (@Standards.Rfc9106.previous I 0).val = @Standards.Rfc9106.q I - 1 := by
      simp [@Standards.Rfc9106.val_previous I]
    let laneFin : Fin I.p := ⟨lane, hlane⟩
    have hgb : getBlock (memOfRef B) lane (@Standards.Rfc9106.q I - 1) =
        blockOfRef B[laneFin][@Standards.Rfc9106.previous I 0] := by
      rw [← hprev0]
      exact getBlock_memOfRef B laneFin (@Standards.Rfc9106.previous I 0)
    rw [hgb, ← blockOfRef_xor]
    exact ih (lane + 1) (by omega) _

/-- Equivalence of RFC 9106 Section 3.2 Step 7 finalization XOR
(`finalBlock` vs `Standards.Rfc9106.C`). -/
theorem finalBlock_eq_C (I : Standards.Rfc9106.Inputs) (B : @Standards.Rfc9106.Memory I) :
    finalBlock (paramsOfInputs I) (memOfRef B) =
      blockOfRef (@Standards.Rfc9106.C I B) := by
  rw [@Standards.Rfc9106.C_eq I]
  unfold finalBlock
  rw [laneLength_eq_q I]
  simp only [paramsOfInputs, ← blockOfRef_zero]
  have h := finalBlockLoop_eq_foldl I B I.p 0 (by omega) (Standards.Rfc9106.ZERO 1024)
  simpa [List.take_of_length_le] using h

/-! ### 7. Main end-to-end equivalence theorems (Argon2d, Argon2i, Argon2id) -/

/-- **Main RFC 9106 Equivalence Theorem (all three variants: Argon2d, Argon2i, Argon2id):**
For any RFC 9106 `Inputs` instance `I`, assuming unkeyed BLAKE2b equivalence `h_blake2b`,
`Cslib.Crypto.Protocols.Argon2.argon2` produces the exact same `T`-byte tag as
`Standards.Rfc9106.Argon2 I`. -/
theorem argon2_eq_rfc9106 (h_blake2b : Blake2bUnkeyedEquiv) (I : Standards.Rfc9106.Inputs) :
    bytesToRef (argon2 (paramsOfInputs I) (inputOfInputs I)) =
      (Standards.Rfc9106.Argon2 I).toList := by
  let _ : Standards.Rfc9106.Inputs := I
  have hr := I.range
  rw [@Standards.Rfc9106.Argon2_eq I]
  unfold argon2
  dsimp only
  rw [fillMemory_eq_passes h_blake2b I, finalBlock_eq_C I]
  have hbytes : (blockOfRef (@Standards.Rfc9106.C I
      ((List.finRange I.t).foldl (@Standards.Rfc9106.pass I)
        (@Standards.Rfc9106.start I (@Standards.Rfc9106.H0 I))))).toBytes =
      refToBytes (@Standards.Rfc9106.C I
        ((List.finRange I.t).foldl (@Standards.Rfc9106.pass I)
          (@Standards.Rfc9106.start I (@Standards.Rfc9106.H0 I)))).toList := by
    apply bytesToRef_injective
    rw [bytesToRef_refToBytes, bytesToRef_toBytes_blockOfRef]
  rw [hbytes]
  exact hPrime_eq_H' h_blake2b I.T _ ⟨⟨by omega, by omega⟩, by simp⟩

/-- **Main RFC 9106 Equivalence Theorem from `Argon2Params` and `Argon2Input`:**
Under RFC 9106 Section 3.1 parameter validity `params.Valid`, input length bounds
`Argon2InputValid input`, and unkeyed BLAKE2b equivalence `h_blake2b`,
`Cslib.Crypto.Protocols.Argon2.argon2 params input` matches `Standards.Rfc9106.Argon2`. -/
theorem argon2_eq_rfc9106_of_valid (h_blake2b : Blake2bUnkeyedEquiv)
    (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input) :
    bytesToRef (argon2 params input) =
      (Standards.Rfc9106.Argon2 (inputsOfParamsInput params input hp hi)).toList := by
  have h := argon2_eq_rfc9106 h_blake2b (inputsOfParamsInput params input hp hi)
  simpa using h

/-- Variant corollary for `Argon2d` (`y = 0`). -/
theorem argon2d_eq_rfc9106 (h_blake2b : Blake2bUnkeyedEquiv)
    (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input)
    (_hv : params.variant = .argon2d) :
    bytesToRef (argon2 params input) =
      (Standards.Rfc9106.Argon2 (inputsOfParamsInput params input hp hi)).toList :=
  argon2_eq_rfc9106_of_valid h_blake2b params input hp hi

/-- Variant corollary for `Argon2i` (`y = 1`). -/
theorem argon2i_eq_rfc9106 (h_blake2b : Blake2bUnkeyedEquiv)
    (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input)
    (_hv : params.variant = .argon2i) :
    bytesToRef (argon2 params input) =
      (Standards.Rfc9106.Argon2 (inputsOfParamsInput params input hp hi)).toList :=
  argon2_eq_rfc9106_of_valid h_blake2b params input hp hi

/-- Variant corollary for `Argon2id` (`y = 2`). -/
theorem argon2id_eq_rfc9106 (h_blake2b : Blake2bUnkeyedEquiv)
    (params : Argon2Params) (input : Argon2Input)
    (hp : params.Valid) (hi : Argon2InputValid input)
    (_hv : params.variant = .argon2id) :
    bytesToRef (argon2 params input) =
      (Standards.Rfc9106.Argon2 (inputsOfParamsInput params input hp hi)).toList :=
  argon2_eq_rfc9106_of_valid h_blake2b params input hp hi

/-! ### 8. Non-vacuity witnesses and RFC 9106 Section 3.1 domain-boundary counterexample -/

/-- Non-vacuity witness: RFC 9106 Section 5 parameters and input satisfy all preconditions
(`params.Valid ∧ Argon2InputValid input`) for all three variants (`Argon2d`, `Argon2i`, `Argon2id`),
and yield valid `Standards.Rfc9106.Inputs` instances. -/
example :
    ∃ (pd pi pid : Argon2Params) (inp : Argon2Input),
      pd.variant = .argon2d ∧ pi.variant = .argon2i ∧ pid.variant = .argon2id ∧
      pd.Valid ∧ pi.Valid ∧ pid.Valid ∧ Argon2InputValid inp := by
  refine ⟨{ lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2d },
          { lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2i },
          { lanes := 4, tagLen := 32, memKiB := 32, passes := 3, variant := .argon2id },
          { password := List.replicate 32 ⟨0x01, by decide⟩
            salt := List.replicate 16 ⟨0x02, by decide⟩
            secret := List.replicate 8 ⟨0x03, by decide⟩
            associatedData := List.replicate 12 ⟨0x04, by decide⟩ }, ?_⟩
  decide

/-- Non-vacuity witness for `hPrime_eq_H'` preconditions (`1 ≤ T < 2^32` and `4 + A.length < 2^128`)
in both the short (`T ≤ 64`) and long (`T > 64`) regimes. -/
example :
    ∃ (T1 T2 : Nat) (A : Standards.Bytes),
      T1 ≤ 64 ∧ 64 < T2 ∧
      ((1 ≤ T1 ∧ T1 < 2 ^ 32) ∧ 4 + A.length < 2 ^ 128) ∧
      ((1 ≤ T2 ∧ T2 < 2 ^ 32) ∧ 4 + A.length < 2 ^ 128) := by
  refine ⟨32, 1024, [], ?_⟩
  decide

/-- Concrete counterexample for missing `Argon2Input` length validation (RFC 9106 Section 3.1):
for any `params` (including RFC-valid parameters), an oversized `Argon2Input` with
`password.length = 2^32` collides byte-for-byte in `initialHash` and `argon2` with a distinct
RFC-valid `Argon2Input`, because `le32Bytes` silently truncates lengths modulo `2^32`. -/
theorem oversized_password_collides_with_valid_input (params : Argon2Params) :
    ∃ inpInvalid inpValid : Argon2Input,
      inpInvalid ≠ inpValid ∧
      ¬ Argon2InputValid inpInvalid ∧
      Argon2InputValid inpValid ∧
      initialHash params inpInvalid = initialHash params inpValid ∧
      argon2 params inpInvalid = argon2 params inpValid := by
  suffices ∀ (N : Nat), N = 2 ^ 32 - 8 →
      ∃ inpInvalid inpValid : Argon2Input,
        inpInvalid ≠ inpValid ∧
        ¬ Argon2InputValid inpInvalid ∧
        Argon2InputValid inpValid ∧
        initialHash params inpInvalid = initialHash params inpValid ∧
        argon2 params inpInvalid = argon2 params inpValid by
    exact this (2 ^ 32 - 8) rfl
  intro N hN
  let inpInvalid : Argon2Input :=
    { password := le32Bytes N ++ List.replicate N 0 ++ le32Bytes 8
      salt := []
      secret := []
      associatedData := [] }
  let inpValid : Argon2Input :=
    { password := []
      salt := List.replicate N 0
      secret := List.replicate 8 0
      associatedData := [] }
  have hlenInv : inpInvalid.password.length = 2 ^ 32 := by
    simp only [inpInvalid, List.length_append, le32Bytes_length, List.length_replicate]
    omega
  have hle0 : le32Bytes (2 ^ 32) = le32Bytes 0 := by decide
  have hne : inpInvalid ≠ inpValid := by
    intro h
    have := congrArg (fun x => x.password.length) h
    have h0 : inpValid.password.length = 0 := rfl
    omega
  have hnotval : ¬ Argon2InputValid inpInvalid := by
    intro h
    have := h.1
    omega
  have hval : Argon2InputValid inpValid := by
    simp only [Argon2InputValid, inpValid, List.length_nil, List.length_replicate]
    omega
  have hinit : initialHash params inpInvalid = initialHash params inpValid := by
    unfold initialHash
    refine congrArg (blake2b 64 []) ?_
    have h4N4 : 4 + (N + 4) = 2 ^ 32 := by omega
    have htail : le32Bytes 0 ++ (le32Bytes 0 ++ le32Bytes 0) =
        List.replicate 8 (0 : Cslib.Crypto.Byte) ++ le32Bytes 0 := by decide
    simp only [inpInvalid, inpValid, List.length_append, le32Bytes_length, List.length_replicate,
      List.length_nil, List.append_nil, List.append_assoc, h4N4, hle0, htail]
  refine ⟨inpInvalid, inpValid, hne, hnotval, hval, hinit, ?_⟩
  have hmem : initMemory params inpInvalid = initMemory params inpValid := by
    unfold initMemory
    rw [hinit]
  unfold argon2 fillMemory
  rw [hmem]

end SpecEquiv.Rfc9106Argon2
