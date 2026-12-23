/-
Specification equivalence proof for RFC 8032 plain Ed25519 (cofactored verification):
- `CslibFrontier` (`Cslib.Crypto.Ed25519`, Apache-2.0)
- `Standards.Rfc8032` (`Copyright (c) 2026 Anthropic PBC`, `MIT OR CC0-1.0`,
  upstream commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`)
-/

import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import Standards.Rfc8032

namespace SpecEquiv.Rfc8032Ed25519

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519
open Standards Standards.Rfc8032

/-! ## Section 1: Byte and Little-Endian Representation Bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToRef (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofNatLT b.val b.isLt

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def refToByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

@[simp] theorem toNat_byteToRef (b : Cslib.Crypto.Byte) : (byteToRef b).toNat = b.val := rfl

@[simp] theorem val_refToByte (b : Standards.Byte) : (refToByte b).val = b.toNat := rfl

@[simp] theorem refToByte_byteToRef (b : Cslib.Crypto.Byte) : refToByte (byteToRef b) = b := by
  ext; rfl

@[simp] theorem byteToRef_refToByte (b : Standards.Byte) : byteToRef (refToByte b) = b := by
  apply BitVec.eq_of_toNat_eq; rfl

/-- Convert a list of `Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def bytesToRef (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map byteToRef

/-- Convert `Standards.Bytes` to a list of `Cslib.Crypto.Byte`. -/
def refToBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map refToByte

/-- Convert a fixed-length reference byte vector to `List Cslib.Crypto.Byte`. -/
def vecToBytes {n : Nat} (v : Vector Standards.Byte n) : List Cslib.Crypto.Byte :=
  refToBytes v.toList

/-- Convert a `List Cslib.Crypto.Byte` of length `n` to `Vector Standards.Byte n`. -/
def bytesToVec {n : Nat} (bs : List Cslib.Crypto.Byte) (h : bs.length = n) :
    Vector Standards.Byte n :=
  ⟨(bytesToRef bs).toArray, by simp [bytesToRef, h]⟩

@[simp] theorem length_bytesToRef (bs : List Cslib.Crypto.Byte) :
    (bytesToRef bs).length = bs.length := by simp [bytesToRef]

@[simp] theorem length_refToBytes (bs : Standards.Bytes) :
    (refToBytes bs).length = bs.length := by simp [refToBytes]

@[simp] theorem length_vecToBytes {n : Nat} (v : Vector Standards.Byte n) :
    (vecToBytes v).length = n := by simp [vecToBytes]

@[simp] theorem refToBytes_bytesToRef (bs : List Cslib.Crypto.Byte) :
    refToBytes (bytesToRef bs) = bs := by
  simp [refToBytes, bytesToRef, List.map_map, Function.comp_def]

@[simp] theorem bytesToRef_refToBytes (bs : Standards.Bytes) :
    bytesToRef (refToBytes bs) = bs := by
  simp [refToBytes, bytesToRef, List.map_map, Function.comp_def]

@[simp] theorem bytesToRef_vecToBytes {n : Nat} (v : Vector Standards.Byte n) :
    bytesToRef (vecToBytes v) = v.toList := by
  simp [vecToBytes]

@[simp] theorem bytesToRef_append (xs ys : List Cslib.Crypto.Byte) :
    bytesToRef (xs ++ ys) = bytesToRef xs ++ bytesToRef ys := by
  simp [bytesToRef]

@[simp] theorem refToBytes_append (xs ys : Standards.Bytes) :
    refToBytes (xs ++ ys) = refToBytes xs ++ refToBytes ys := by
  simp [refToBytes]

@[simp] theorem refToBytes_take (k : Nat) (bs : Standards.Bytes) :
    refToBytes (bs.take k) = (refToBytes bs).take k := by
  simp [refToBytes, List.map_take]

@[simp] theorem refToBytes_drop (k : Nat) (bs : Standards.Bytes) :
    refToBytes (bs.drop k) = (refToBytes bs).drop k := by
  simp [refToBytes, List.map_drop]

theorem bytesToRef_injective : Function.Injective bytesToRef := by
  intro xs ys h
  have := congrArg refToBytes h
  simpa using this

theorem refToBytes_injective : Function.Injective refToBytes := by
  intro xs ys h
  have := congrArg bytesToRef h
  simpa using this

/-- `bytesToNatLE` on `refToBytes bs` equals `Standards.natOfBytesLE bs`. -/
theorem bytesToNatLE_refToBytes (bs : Standards.Bytes) :
    Cslib.Crypto.bytesToNatLE (refToBytes bs) = Standards.natOfBytesLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [refToBytes, List.map_cons, Cslib.Crypto.bytesToNatLE_cons, val_refToByte]
    rw [show Cslib.Crypto.bytesToNatLE (List.map refToByte bs) =
        Standards.natOfBytesLE bs from ih]
    rfl

theorem bytesToNatLE_vecToBytes {n : Nat} (v : Vector Standards.Byte n) :
    Cslib.Crypto.bytesToNatLE (vecToBytes v) = Standards.natOfBytesLE v.toList :=
  bytesToNatLE_refToBytes v.toList

theorem getElem_natToBytesLE :
    ∀ (n x i : Nat) (hi : i < n),
      ((Cslib.Crypto.natToBytesLE n x)[i]'(by simp [hi])).val = (x / 2 ^ (8 * i)) % 256
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, 0, _ => by simp [Cslib.Crypto.natToBytesLE]
  | n + 1, x, i + 1, hi => by
    have ih := getElem_natToBytesLE n (x / 256) i (by omega)
    simp only [Cslib.Crypto.natToBytesLE, List.getElem_cons_succ, ih]
    rw [Nat.div_div_eq_div_mul, show 256 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]]

/-- `Cslib.Crypto.natToBytesLE n x` agrees with `Standards.bytesLE` for `x < 2 ^ (8 * n)`. -/
theorem bytesToRef_natToBytesLE (n x : Nat) (hx : x < 2 ^ (8 * n)) :
    bytesToRef (Cslib.Crypto.natToBytesLE n x) =
      (Standards.bytesLE (n := n) (BitVec.ofNatLT x hx)).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < n := by simpa using hi
  apply BitVec.eq_of_toNat_eq
  simp only [bytesToRef, List.getElem_map, toNat_byteToRef, Vector.getElem_toList,
    Standards.bytesLE, Vector.getElem_ofFn, BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT]
  rw [getElem_natToBytesLE n x i hi', Nat.shiftRight_eq_div_pow]

/-! ## Section 2: Field Bridge (`Fp25519` ↔ `Standards.Rfc8032.Ed25519.F`) -/

/-- Exact equality of the Ed25519 field prime `p = 2^255 - 19`. -/
theorem p25519_eq : Cslib.Crypto.Curve25519.p25519 = Standards.Rfc8032.Ed25519.p := rfl

/-- Exact equality of the Ed25519 prime subgroup order `L`. -/
theorem ell25519_eq : Cslib.Crypto.Ed25519.ell25519 = Standards.Rfc8032.Ed25519.L := by decide

/-- Convert an element of `Fp25519` (`ZMod p25519`) to `Ed25519.F` (`GF p25519`). -/
def fpToRef (x : Fp25519) : Standards.Rfc8032.Ed25519.F :=
  ⟨x.val, x.val_lt⟩

/-- Convert an element of `Ed25519.F` (`GF p25519`) to `Fp25519` (`ZMod p25519`). -/
def refToFp (x : Standards.Rfc8032.Ed25519.F) : Fp25519 :=
  (x.val : Fp25519)

@[simp] theorem val_fpToRef (x : Fp25519) : (fpToRef x).val = x.val := rfl

@[simp] theorem val_refToFp (x : Standards.Rfc8032.Ed25519.F) : (refToFp x).val = x.val := by
  change (x.val : Fp25519).val = x.val
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Fin.isLt x)

@[simp] theorem refToFp_fpToRef (x : Fp25519) : refToFp (fpToRef x) = x := by
  change ((x.val : Nat) : Fp25519) = x
  exact ZMod.natCast_zmod_val x

@[simp] theorem fpToRef_refToFp (x : Standards.Rfc8032.Ed25519.F) : fpToRef (refToFp x) = x := by
  exact Fin.ext (val_refToFp x)

theorem fpToRef_injective : Function.Injective fpToRef := by
  intro x y h
  have := congrArg refToFp h
  simpa using this

@[simp] theorem fpToRef_zero : fpToRef 0 = (0 : Standards.Rfc8032.Ed25519.F) := by
  apply Fin.ext; rfl

@[simp] theorem fpToRef_one : fpToRef 1 = (1 : Standards.Rfc8032.Ed25519.F) := by
  apply Fin.ext
  change (1 : Fp25519).val = (1 % p25519)
  rw [ZMod.val_one]
  decide

theorem fpToRef_natCast (n : Nat) :
    fpToRef (n : Fp25519) = Standards.GF.ofNat Standards.Rfc8032.Ed25519.p n := by
  apply Fin.ext
  change ((n : Fp25519)).val = n % p25519
  exact ZMod.val_natCast p25519 n

@[simp] theorem fpToRef_add (x y : Fp25519) :
    fpToRef (x + y) = fpToRef x + fpToRef y := by
  apply Fin.ext
  change (x + y).val = (x.val + y.val) % p25519
  exact ZMod.val_add x y

@[simp] theorem fpToRef_mul (x y : Fp25519) :
    fpToRef (x * y) = fpToRef x * fpToRef y := by
  apply Fin.ext
  change (x * y).val = (x.val * y.val) % p25519
  exact ZMod.val_mul x y

@[simp] theorem fpToRef_sub (x y : Fp25519) :
    fpToRef (x - y) = fpToRef x - fpToRef y := by
  apply Fin.ext
  change (x - y).val = (p25519 - y.val + x.val) % p25519
  have hle : y.val ≤ p25519 := Nat.le_of_lt y.val_lt
  have hcast : ((p25519 - y.val + x.val : Nat) : Fp25519) = x - y := by
    push_cast [Nat.cast_sub hle]
    simp [sub_eq_add_neg, add_comm]
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hv
  exact hv.symm

@[simp] theorem fpToRef_neg (x : Fp25519) :
    fpToRef (-x) = -fpToRef x := by
  change fpToRef (-x) = (0 : Standards.Rfc8032.Ed25519.F) - fpToRef x
  rw [← fpToRef_zero, ← fpToRef_sub, zero_sub]

/-- `Standards.iterate` on a commutative monoid computes standard exponentiation. -/
private theorem iterate_mul_eq_pow (x : Fp25519) :
    ∀ k : Nat, Standards.iterate (· * ·) (1 : Standards.Rfc8032.Ed25519.F) (fpToRef x) k =
      fpToRef (x ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold Standards.iterate
    split
    · next hk0 => subst hk0; simp
    · next hk0 =>
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      rw [ih (k / 2) hlt]
      split
      · next heven =>
        rw [← fpToRef_mul, ← pow_add, show k / 2 + k / 2 = k by omega]
      · next hodd =>
        dsimp only
        rw [← fpToRef_mul, ← fpToRef_mul, ← pow_add, ← pow_succ,
          show k / 2 + k / 2 + 1 = k by omega]

@[simp] theorem fpToRef_pow (x : Fp25519) (k : Nat) :
    fpToRef (x ^ k) = fpToRef x ^ k :=
  (iterate_mul_eq_pow x k).symm

@[simp] theorem fpToRef_inv (x : Fp25519) :
    fpToRef x⁻¹ = (fpToRef x)⁻¹ := by
  change fpToRef x⁻¹ = fpToRef x ^ (p25519 - 2)
  rw [← fpToRef_pow]
  apply congrArg fpToRef
  by_cases hx : x = 0
  · subst hx
    rw [inv_zero, zero_pow (by decide : p25519 - 2 ≠ 0)]
  · have h1 : x * x ^ (p25519 - 2) = 1 := by
      rw [← pow_succ', show p25519 - 2 + 1 = p25519 - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hx
    exact inv_eq_of_mul_eq_one_right h1

@[simp] theorem fpToRef_div (x y : Fp25519) :
    fpToRef (x / y) = fpToRef x / fpToRef y := by
  change fpToRef (x * y⁻¹) = fpToRef x * (fpToRef y)⁻¹
  rw [fpToRef_mul, fpToRef_inv]

theorem fpToRef_d25519 : fpToRef Cslib.Crypto.Ed25519.d25519 = Standards.Rfc8032.Ed25519.d := by
  apply Fin.ext
  change (Cslib.Crypto.Ed25519.d25519Nat : Fp25519).val = _
  rw [ZMod.val_natCast]
  rfl

theorem fpToRef_sqrtMinusOne :
    fpToRef Cslib.Crypto.Ed25519.sqrtMinusOne =
      (2 : Standards.Rfc8032.Ed25519.F) ^ ((Standards.Rfc8032.Ed25519.p - 1) / 4) := by
  have h2 : fpToRef (2 : Fp25519) = (2 : Standards.Rfc8032.Ed25519.F) := fpToRef_natCast 2
  have hexp : (Standards.Rfc8032.Ed25519.p - 1) / 4 = (p25519 - 1) / 4 := rfl
  have hpow := natCast_fpPow 2 ((p25519 - 1) / 4)
  rw [fpPow, Nat.cast_ofNat] at hpow
  rw [hexp, ← h2, ← fpToRef_pow]
  apply congrArg fpToRef
  rw [Cslib.Crypto.Ed25519.sqrtMinusOne, Cslib.Crypto.Ed25519.sqrtMinusOneNat_eq_powMod]
  exact hpow

/-! ## Section 3: Curve Point, Extended Coordinate, and Scalar Multiplication Equivalence -/

/-- Map an affine `Ed25519Point` to its coordinate pair in `Ed25519.F × Ed25519.F`. -/
def pointToRef (P : Ed25519Point) :
    Standards.Rfc8032.Ed25519.F × Standards.Rfc8032.Ed25519.F :=
  (fpToRef P.x, fpToRef P.y)

theorem pointToRef_injective : Function.Injective pointToRef := by
  intro P Q h
  simp only [pointToRef, Prod.mk.injEq] at h
  exact Ed25519Point.ext (fpToRef_injective h.1) (fpToRef_injective h.2)

/-- Every `Ed25519Point` satisfies `Standards.Rfc7748.edwards25519.OnCurve`. -/
theorem pointToRef_onCurve (P : Ed25519Point) :
    Standards.Rfc7748.edwards25519.OnCurve (pointToRef P) := by
  have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  have h := congrArg fpToRef heq
  change (-1 : Standards.Rfc8032.Ed25519.F) * fpToRef P.x ^ 2 + fpToRef P.y ^ 2 =
    1 + Standards.Rfc8032.Ed25519.d * fpToRef P.x ^ 2 * fpToRef P.y ^ 2
  rw [← fpToRef_one, ← fpToRef_neg, ← fpToRef_d25519, ← fpToRef_pow, ← fpToRef_pow,
    ← fpToRef_mul, ← fpToRef_add, ← fpToRef_mul, ← fpToRef_mul, ← fpToRef_add]
  simpa only [neg_one_mul] using h

/-- The curve points of `Standards.Rfc7748.edwards25519` are precisely the image of `Ed25519Point`. -/
theorem onCurve_iff_exists_point
    (Q : Standards.Rfc8032.Ed25519.F × Standards.Rfc8032.Ed25519.F) :
    Standards.Rfc7748.edwards25519.OnCurve Q ↔ ∃ P : Ed25519Point, pointToRef P = Q := by
  constructor
  · intro hQ
    rcases Q with ⟨qx, qy⟩
    have hEq : Cslib.Crypto.Ed25519.Equation (refToFp qx) (refToFp qy) := by
      apply fpToRef_injective
      change (-1 : Standards.Rfc8032.Ed25519.F) * qx ^ 2 + qy ^ 2 =
        1 + Standards.Rfc8032.Ed25519.d * qx ^ 2 * qy ^ 2 at hQ
      rw [fpToRef_add, fpToRef_neg, fpToRef_pow, fpToRef_pow, fpToRef_refToFp, fpToRef_refToFp,
        fpToRef_add, fpToRef_one, fpToRef_mul, fpToRef_mul, fpToRef_d25519, fpToRef_pow,
        fpToRef_pow, fpToRef_refToFp, fpToRef_refToFp]
      have hneg : (-1 : Standards.Rfc8032.Ed25519.F) * qx ^ 2 = -(qx ^ 2) := by
        rw [← fpToRef_refToFp qx, ← fpToRef_one, ← fpToRef_neg, ← fpToRef_pow, ← fpToRef_mul,
          ← fpToRef_neg, neg_one_mul]
      rwa [← hneg]
    exact ⟨⟨refToFp qx, refToFp qy, hEq⟩, by simp [pointToRef]⟩
  · rintro ⟨P, rfl⟩
    exact pointToRef_onCurve P

theorem pointToRef_zero : pointToRef (0 : Ed25519Point) = (0, 1) := by
  simp [pointToRef]

theorem pointToRef_basePoint :
    pointToRef Cslib.Crypto.Ed25519.basePoint = Standards.Rfc8032.Ed25519.B := by
  simp only [pointToRef, Cslib.Crypto.Ed25519.basePoint, Standards.Rfc8032.Ed25519.B,
    Standards.Rfc7748.edwards25519.P, Prod.mk.injEq]
  constructor <;> (apply Fin.ext; simp [Cslib.Crypto.Ed25519.basePointXNat,
    Cslib.Crypto.Ed25519.basePointYNat]; rfl)

theorem pointToRef_neg (P : Ed25519Point) :
    pointToRef (-P) = Standards.Edwards.neg (pointToRef P) := by
  simp [pointToRef, Standards.Edwards.neg]

/-- Exact equivalence of the affine twisted Edwards group addition law (RFC 8032 Section 3). -/
theorem pointToRef_add (P Q : Ed25519Point) :
    pointToRef (P + Q) =
      Standards.Rfc7748.edwards25519.add (pointToRef P) (pointToRef Q) := by
  simp only [pointToRef, Standards.Edwards.add, add_x, add_y, Prod.mk.injEq]
  change _ = (fpToRef P.x * fpToRef Q.y + fpToRef Q.x * fpToRef P.y) /
      (1 + Standards.Rfc8032.Ed25519.d * fpToRef P.x * fpToRef Q.x * fpToRef P.y * fpToRef Q.y) ∧
    _ = (fpToRef P.y * fpToRef Q.y - (-1 : Standards.Rfc8032.Ed25519.F) * fpToRef P.x * fpToRef Q.x) /
      (1 - Standards.Rfc8032.Ed25519.d * fpToRef P.x * fpToRef Q.x * fpToRef P.y * fpToRef Q.y)
  constructor
  · rw [fpToRef_div, fpToRef_add, fpToRef_mul, fpToRef_mul, fpToRef_add, fpToRef_one,
      fpToRef_mul, fpToRef_mul, fpToRef_mul, fpToRef_mul, fpToRef_d25519]
  · rw [fpToRef_div, fpToRef_sub, fpToRef_one,
      fpToRef_mul, fpToRef_mul, fpToRef_mul, fpToRef_mul, fpToRef_d25519]
    congr 1
    rw [← fpToRef_one, ← fpToRef_neg, ← fpToRef_mul, ← fpToRef_mul, ← fpToRef_mul,
      ← fpToRef_sub]
    congr 1
    ring

/-- Map `Cslib.Crypto.Ed25519.ExtPoint` to `Standards.Extended Ed25519.F`. -/
def extToRef (E : ExtPoint) : Standards.Extended Standards.Rfc8032.Ed25519.F :=
  ⟨fpToRef (E.X : Fp25519), fpToRef (E.Y : Fp25519),
    fpToRef (E.Z : Fp25519), fpToRef (E.T : Fp25519)⟩

/-- Convert `Standards.Extended Ed25519.F` to canonical `Cslib.Crypto.Ed25519.ExtPoint`. -/
def refToExt (E : Standards.Extended Standards.Rfc8032.Ed25519.F) : ExtPoint :=
  ⟨E.x.val, E.y.val, E.z.val, E.t.val⟩

@[simp] theorem extToRef_refToExt (E : Standards.Extended Standards.Rfc8032.Ed25519.F) :
    extToRef (refToExt E) = E := by
  rcases E with ⟨x, y, z, t⟩
  simp only [extToRef, refToExt]
  change Standards.Extended.mk (fpToRef (refToFp x)) (fpToRef (refToFp y))
    (fpToRef (refToFp z)) (fpToRef (refToFp t)) = ⟨x, y, z, t⟩
  simp

theorem extToRef_extZero :
    extToRef extZero = Standards.Extended.ofAffine (0, 1) := by
  simp only [extToRef, extZero, Standards.Extended.ofAffine, Nat.cast_zero, Nat.cast_one,
    fpToRef_zero, fpToRef_one]
  exact congrArg (Standards.Extended.mk 0 1 1)
    (by rw [← fpToRef_zero, ← fpToRef_one, ← fpToRef_mul, zero_mul])

theorem extToRef_extOfAffine (P : Ed25519Point) :
    extToRef (extOfAffine P) = Standards.Extended.ofAffine (pointToRef P) := by
  simp [extToRef, extOfAffine, Standards.Extended.ofAffine, pointToRef]

/-- Exact equivalence of RFC 8032 Section 5.1.4 extended-coordinate addition. -/
theorem extToRef_extAdd (E₁ E₂ : ExtPoint) :
    extToRef (extAdd E₁ E₂) =
      Standards.Rfc8032.Ed25519.add (extToRef E₁) (extToRef E₂) := by
  have h2 : fpToRef (2 : Fp25519) = (2 : Standards.Rfc8032.Ed25519.F) := fpToRef_natCast 2
  simp only [extToRef, extAdd, Standards.Rfc8032.Ed25519.add, natCast_fpAdd, natCast_fpSub,
    natCast_fpMul, Nat.cast_ofNat, fpToRef_add, fpToRef_sub, fpToRef_mul, h2,
    show fpToRef (d25519Nat : Fp25519) = Standards.Rfc8032.Ed25519.d from fpToRef_d25519]

/-- Reference extended-coordinate representation predicate matching `ExtPoint.Represents`. -/
def RefRepresents (E : Standards.Extended Standards.Rfc8032.Ed25519.F) (P : Ed25519Point) : Prop :=
  (refToExt E).Represents P

theorem refRepresents_ofAffine (P : Ed25519Point) :
    RefRepresents (.ofAffine (pointToRef P)) P := by
  unfold RefRepresents ExtPoint.Represents
  change refToFp (1 : Standards.Rfc8032.Ed25519.F) ≠ 0 ∧
    refToFp (fpToRef P.x) = P.x * refToFp (1 : Standards.Rfc8032.Ed25519.F) ∧
    refToFp (fpToRef P.y) = P.y * refToFp (1 : Standards.Rfc8032.Ed25519.F) ∧
    refToFp (fpToRef P.x * fpToRef P.y) = P.x * P.y * refToFp (1 : Standards.Rfc8032.Ed25519.F)
  have h1 : refToFp (1 : Standards.Rfc8032.Ed25519.F) = 1 := by
    rw [← fpToRef_one, refToFp_fpToRef]
  rw [h1, refToFp_fpToRef, refToFp_fpToRef, ← fpToRef_mul, refToFp_fpToRef]
  simp

theorem refRepresents_extToRef {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    RefRepresents (extToRef E) P := by
  rcases h with ⟨hZ, hX, hY, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [refToExt, extToRef, val_fpToRef, ZMod.natCast_zmod_val] using hZ
  · simpa only [refToExt, extToRef, val_fpToRef, ZMod.natCast_zmod_val] using hX
  · simpa only [refToExt, extToRef, val_fpToRef, ZMod.natCast_zmod_val] using hY
  · simpa only [refToExt, extToRef, val_fpToRef, ZMod.natCast_zmod_val] using hT

theorem refRepresents_add {E₁ E₂ : Standards.Extended Standards.Rfc8032.Ed25519.F}
    {P Q : Ed25519Point} (h₁ : RefRepresents E₁ P) (h₂ : RefRepresents E₂ Q) :
    RefRepresents (Standards.Rfc8032.Ed25519.add E₁ E₂) (P + Q) := by
  have hadd := extAdd_represents h₁ h₂
  have heq : extToRef (extAdd (refToExt E₁) (refToExt E₂)) =
      Standards.Rfc8032.Ed25519.add E₁ E₂ := by
    rw [extToRef_extAdd, extToRef_refToExt, extToRef_refToExt]
  rw [← heq]
  exact refRepresents_extToRef hadd

/-- `Standards.Rfc8032.Ed25519.double` represents `P + P` (agreeing projectively with `extAdd E E`). -/
theorem refRepresents_double {E : Standards.Extended Standards.Rfc8032.Ed25519.F}
    {P : Ed25519Point} (h : RefRepresents E P) :
    RefRepresents (Standards.Rfc8032.Ed25519.double E) (P + P) := by
  rcases E with ⟨X1, Y1, Z1, T1⟩
  rcases h with ⟨hZ, hX, hY, hT⟩
  simp only [refToExt] at hZ hX hY hT
  have hX' : refToFp X1 = P.x * refToFp Z1 := hX
  have hY' : refToFp Y1 = P.y * refToFp Z1 := hY
  have hZ' : refToFp Z1 ≠ 0 := hZ
  have hden := denom_ne_zero P P
  have heqP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  have hd1 : 1 + d25519 * P.x * P.x * P.y * P.y = P.y ^ 2 - P.x ^ 2 := by linear_combination -heqP
  have hd2 : 1 - d25519 * P.x * P.x * P.y * P.y = 2 - P.y ^ 2 + P.x ^ 2 := by
    linear_combination heqP
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hcast : ∀ a : Standards.Rfc8032.Ed25519.F, (a.val : Fp25519) = refToFp a := fun _ => rfl
  have href_add : ∀ a b, refToFp (a + b) = refToFp a + refToFp b := fun a b => by
    apply fpToRef_injective; simp
  have href_sub : ∀ a b, refToFp (a - b) = refToFp a - refToFp b := fun a b => by
    apply fpToRef_injective; simp
  have href_mul : ∀ a b, refToFp (a * b) = refToFp a * refToFp b := fun a b => by
    apply fpToRef_injective; simp
  have href_pow : ∀ a k, refToFp (a ^ k) = refToFp a ^ k := fun a k => by
    apply fpToRef_injective; simp
  have href_two : refToFp (2 : Standards.Rfc8032.Ed25519.F) = 2 := by
    apply fpToRef_injective
    rw [fpToRef_refToFp]
    exact (fpToRef_natCast 2).symm
  unfold RefRepresents ExtPoint.Represents
  simp only [Standards.Rfc8032.Ed25519.double, refToExt, hcast, href_add, href_sub, href_mul,
    href_pow, href_two, hX', hY', add_x, add_y]
  have hden1 : P.y ^ 2 - P.x ^ 2 ≠ 0 := hd1 ▸ hden.1
  have hden2 : 2 - P.y ^ 2 + P.x ^ 2 ≠ 0 := hd2 ▸ hden.2
  have hF_eq : 2 * refToFp Z1 ^ 2 + ((P.x * refToFp Z1) ^ 2 - (P.y * refToFp Z1) ^ 2) =
      (2 - P.y ^ 2 + P.x ^ 2) * refToFp Z1 ^ 2 := by ring
  have hG_eq : (P.x * refToFp Z1) ^ 2 - (P.y * refToFp Z1) ^ 2 =
      -(P.y ^ 2 - P.x ^ 2) * refToFp Z1 ^ 2 := by ring
  have hE_eq : (P.x * refToFp Z1) ^ 2 + (P.y * refToFp Z1) ^ 2 -
      (P.x * refToFp Z1 + P.y * refToFp Z1) ^ 2 =
      -(2 * P.x * P.y) * refToFp Z1 ^ 2 := by ring
  have hH_eq : (P.x * refToFp Z1) ^ 2 + (P.y * refToFp Z1) ^ 2 =
      (P.y ^ 2 + P.x ^ 2) * refToFp Z1 ^ 2 := by ring
  rw [hd1, hd2, hE_eq, hF_eq, hG_eq, hH_eq]
  refine ⟨mul_ne_zero (mul_ne_zero hden2 (pow_ne_zero 2 hZ'))
      (mul_ne_zero (neg_ne_zero.mpr hden1) (pow_ne_zero 2 hZ')), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hden1]; ring
  · rw [div_mul_eq_mul_div, eq_div_iff hden2]; ring
  · rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden1 hden2)]; ring

theorem refRepresents_toAffine {E : Standards.Extended Standards.Rfc8032.Ed25519.F}
    {P : Ed25519Point} (h : RefRepresents E P) :
    E.toAffine = pointToRef P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  simp only [Standards.Extended.toAffine, pointToRef, Prod.mk.injEq]
  have hZ' : (refToFp E.z) ≠ 0 := hZ
  have hX' : refToFp E.x = P.x * refToFp E.z := hX
  have hY' : refToFp E.y = P.y * refToFp E.z := hY
  constructor
  · rw [← fpToRef_refToFp E.x, ← fpToRef_refToFp E.z, ← fpToRef_div, hX', mul_div_cancel_right₀ _ hZ']
  · rw [← fpToRef_refToFp E.y, ← fpToRef_refToFp E.z, ← fpToRef_div, hY', mul_div_cancel_right₀ _ hZ']

/-- Exact equivalence of RFC 8032 Section 5.1.4 scalar multiplication `Ed25519.mul` with `nsmul`. -/
theorem ref_mul_eq (n : Nat) (P : Ed25519Point) :
    Standards.Rfc8032.Ed25519.mul n (pointToRef P) = pointToRef (n • P) := by
  have hiter : ∀ k : Nat,
      RefRepresents
        (Standards.iterate Standards.Rfc8032.Ed25519.add (.ofAffine (0, 1))
          (.ofAffine (pointToRef P)) k)
        (k • P) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      unfold Standards.iterate
      split
      · next hk0 =>
        subst hk0
        simpa [pointToRef_zero] using refRepresents_ofAffine (0 : Ed25519Point)
      · next hk0 =>
        have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
        have hy := ih (k / 2) hlt
        split
        · next heven =>
          have hsum := refRepresents_add hy hy
          rwa [← add_nsmul, show k / 2 + k / 2 = k by omega] at hsum
        · next hodd =>
          have hsum := refRepresents_add (refRepresents_add hy hy) (refRepresents_ofAffine P)
          rwa [← add_nsmul, ← succ_nsmul, show k / 2 + k / 2 + 1 = k by omega] at hsum
  exact refRepresents_toAffine (hiter n)

/-- Exact equivalence of affine scalar multiplication `edwards25519.mul` with `nsmul`. -/
theorem ref_edwards_mul_eq (n : Nat) (P : Ed25519Point) :
    Standards.Rfc7748.edwards25519.mul n (pointToRef P) = pointToRef (n • P) := by
  unfold Standards.Edwards.mul
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    unfold Standards.iterate
    split
    · next hk0 => subst hk0; simp [pointToRef_zero]
    · next hk0 =>
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      rw [ih (k / 2) hlt]
      split
      · next heven =>
        rw [← pointToRef_add, ← add_nsmul, show k / 2 + k / 2 = k by omega]
      · next hodd =>
        dsimp only
        rw [← pointToRef_add, ← pointToRef_add, ← add_nsmul, ← succ_nsmul,
          show k / 2 + k / 2 + 1 = k by omega]

/-- Our executable `extScalarMulBits` matches `Standards.Rfc8032.Ed25519.mul` when `k < 2 ^ bits`. -/
theorem extScalarMulBits_toAffine_eq_ref_mul {bits k : Nat} (hk : k < 2 ^ bits)
    (P : Ed25519Point) :
    (extToRef (extScalarMulBits bits k (extOfAffine P))).toAffine =
      Standards.Rfc8032.Ed25519.mul k (pointToRef P) := by
  have hrep := extScalarMulBits_represents hk (extOfAffine_represents P)
  rw [ref_mul_eq]
  exact refRepresents_toAffine (refRepresents_extToRef hrep)

/-! ## Section 4: Point Encoding and Decoding Equivalence (RFC 8032 Sections 5.1.2–5.1.3) -/

private theorem toNat_getElem_gf_bytesLE (y : Standards.Rfc8032.Ed25519.F) (i : Nat) (hi : i < 32) :
    ((y.bytesLE 32)[i]).toNat = (y.val / 2 ^ (8 * i)) % 256 := by
  unfold Standards.GF.bytesLE Standards.bytesLE
  rw [Vector.getElem_ofFn, BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]

/-- Exact equivalence of RFC 8032 Section 5.1.2 point encoding (`encodePoint` ↔ `Ed25519.encode`). -/
theorem encodePoint_equiv (P : Ed25519Point) :
    bytesToRef (Cslib.Crypto.Ed25519.encodePoint P) =
      (Standards.Rfc8032.Ed25519.encode (pointToRef P)).toList := by
  have hy_lt : P.y.val < 2 ^ 255 := lt_trans P.y.val_lt p25519_lt_two_pow_255
  have hx_lt : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcomb_lt : P.y.val + (P.x.val % 2) * 2 ^ 255 < 2 ^ (8 * 32) := by
    have h256 : (2 : Nat) ^ (8 * 32) = 2 ^ 255 + 2 ^ 255 := by decide
    rcases (show P.x.val % 2 = 0 ∨ P.x.val % 2 = 1 by omega) with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero, h256]; exact Nat.lt_add_right _ hy_lt
    · rw [h1, Nat.one_mul, h256]; exact Nat.add_lt_add_right hy_lt _
  rw [Cslib.Crypto.Ed25519.encodePoint, bytesToRef_natToBytesLE 32 _ hcomb_lt]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < 32 := by simpa using hi
  apply BitVec.eq_of_toNat_eq
  rw [Vector.getElem_toList, Vector.getElem_toList]
  have hlhs : ((Standards.bytesLE (n := 32) (BitVec.ofNatLT (P.y.val + (P.x.val % 2) * 2 ^ 255) hcomb_lt))[i]).toNat =
      ((P.y.val + (P.x.val % 2) * 2 ^ 255) / 2 ^ (8 * i)) % 256 := by
    unfold Standards.bytesLE
    rw [Vector.getElem_ofFn, BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]
  rw [hlhs]
  unfold Standards.Rfc8032.Ed25519.encode
  dsimp only [pointToRef]
  rw [Vector.getElem_set]
  by_cases h31 : i = 31
  · subst h31
    simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      toNat_getElem_gf_bytesLE, val_fpToRef]
    have hpow : (2 : Nat) ^ 255 = 128 * 2 ^ (8 * 31) := by decide
    have hy31 : P.y.val / 2 ^ (8 * 31) < 128 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [← hpow]
    have hdiv : (P.y.val + (P.x.val % 2) * 2 ^ 255) / 2 ^ (8 * 31) =
        P.y.val / 2 ^ (8 * 31) + (P.x.val % 2) * 128 := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have hmod1 : (P.y.val / 2 ^ (8 * 31) + (P.x.val % 2) * 128) % 256 =
        P.y.val / 2 ^ (8 * 31) + (P.x.val % 2) * 128 :=
      Nat.mod_eq_of_lt (by omega)
    have hmod2 : (P.y.val / 2 ^ (8 * 31)) % 256 = P.y.val / 2 ^ (8 * 31) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hdiv, hmod1, hmod2]
    rcases (show P.x.val % 2 = 0 ∨ P.x.val % 2 = 1 by omega) with h0 | h1
    · simp [h0]
    · simp only [h1, Nat.one_mul]
      have hor : ∀ a : Fin 128, a.val ||| 128 = a.val + 128 := by decide
      exact (hor ⟨P.y.val / 2 ^ (8 * 31), hy31⟩).symm
  · have hne : ¬ (31 = i) := fun h => h31 h.symm
    simp only [hne, ↓reduceIte, toNat_getElem_gf_bytesLE, val_fpToRef]
    have hpow : (2 : Nat) ^ 255 = 2 ^ (255 - 8 * i) * 2 ^ (8 * i) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (P.y.val + (P.x.val % 2) * 2 ^ 255) / 2 ^ (8 * i) =
        P.y.val / 2 ^ (8 * i) + (P.x.val % 2) * 2 ^ (255 - 8 * i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have h256 : 256 ∣ 2 ^ (255 - 8 * i) := by
      change 2 ^ 8 ∣ 2 ^ (255 - 8 * i)
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [hdiv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h256, Nat.mul_zero,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem encodePoint_eq_vecToBytes (P : Ed25519Point) :
    Cslib.Crypto.Ed25519.encodePoint P =
      vecToBytes (Standards.Rfc8032.Ed25519.encode (pointToRef P)) := by
  apply bytesToRef_injective
  rw [encodePoint_equiv, bytesToRef_vecToBytes]

/-- Unfolding `Standards.Rfc8032.Ed25519.decode` in the non-canonical `y ≥ p` branch. -/
private theorem ref_decode_of_ge (s : Vector Standards.Byte 32)
    (hy : ¬ Standards.natOfBytesLE s.toList % 2 ^ 255 < Standards.Rfc8032.Ed25519.p) :
    Standards.Rfc8032.Ed25519.decode s = none := by
  unfold Standards.Rfc8032.Ed25519.decode
  have hof : Standards.GF.ofNat? Standards.Rfc8032.Ed25519.p
      (Standards.natOfBytesLE s.toList % 2 ^ 255) = none := by
    unfold Standards.GF.ofNat?; exact dite_eq_right hy
  change (Standards.GF.ofNat? Standards.Rfc8032.Ed25519.p
      (Standards.natOfBytesLE s.toList % 2 ^ 255) >>= _) = none
  rw [hof]
  rfl

/-- Unfolding `Standards.Rfc8032.Ed25519.decode` in the canonical `y < p` branch. -/
private theorem ref_decode_of_lt (s : Vector Standards.Byte 32)
    (hy : Standards.natOfBytesLE s.toList % 2 ^ 255 < Standards.Rfc8032.Ed25519.p) :
    let n := Standards.natOfBytesLE s.toList
    let x_0 := (n.testBit 255).toNat
    let y : Standards.GF Standards.Rfc8032.Ed25519.p := ⟨n % 2 ^ 255, hy⟩
    let u : Standards.GF Standards.Rfc8032.Ed25519.p := y ^ 2 - 1
    let v : Standards.Rfc8032.Ed25519.F := Standards.Rfc8032.Ed25519.d * y ^ 2 + 1
    let x : Standards.Rfc8032.Ed25519.F :=
      u * v ^ 3 * (u * v ^ 7) ^ ((Standards.Rfc8032.Ed25519.p - 5) / 8)
    let x2 : Standards.Rfc8032.Ed25519.F :=
      x * (2 : Standards.Rfc8032.Ed25519.F) ^ ((Standards.Rfc8032.Ed25519.p - 1) / 4)
    Standards.Rfc8032.Ed25519.decode s =
      if v * x ^ 2 = u then
        if x = 0 ∧ x_0 = 1 then none
        else some (if x_0 ≠ x.val % 2 then -x else x, y)
      else if v * x ^ 2 = -u then
        if x2 = 0 ∧ x_0 = 1 then none
        else some (if x_0 ≠ x2.val % 2 then -x2 else x2, y)
      else none := by
  intro n x_0 y u v x x2
  unfold Standards.Rfc8032.Ed25519.decode
  have hof : Standards.GF.ofNat? Standards.Rfc8032.Ed25519.p (n % 2 ^ 255) =
      (some y : Option (Standards.GF Standards.Rfc8032.Ed25519.p)) := by
    unfold Standards.GF.ofNat?; exact dite_eq_left hy
  change (Standards.GF.ofNat? Standards.Rfc8032.Ed25519.p (n % 2 ^ 255) >>= _) = _
  rw [hof]
  have hstep : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
  have hnone : ∀ {α β : Type} (f : α → Option β), (none >>= f) = none := fun _ => rfl
  rw [hstep]
  dsimp only
  by_cases h1 : v * x ^ 2 = u
  · rw [ite_eq_left h1, ite_eq_left h1, hstep]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : v * x ^ 2 = -u
    · rw [ite_eq_left h2, ite_eq_left h2, hstep]
    · rw [ite_eq_right h2, ite_eq_right h2, hnone]

/-- Exact equivalence of RFC 8032 Section 5.1.3 point decoding (`decodePoint` ↔ `Ed25519.decode`). -/
theorem decodePoint_equiv (s : Vector Standards.Byte 32) :
    (Cslib.Crypto.Ed25519.decodePoint (vecToBytes s)).map pointToRef =
      Standards.Rfc8032.Ed25519.decode s := by
  have hlen : (vecToBytes s).length = 32 := length_vecToBytes s
  have hn_eq : Cslib.Crypto.bytesToNatLE (vecToBytes s) = Standards.natOfBytesLE s.toList :=
    bytesToNatLE_vecToBytes s
  have hn_lt : Standards.natOfBytesLE s.toList < 2 ^ 256 := by
    have := Cslib.Crypto.bytesToNatLE_lt_pow (vecToBytes s)
    rw [hlen, hn_eq] at this
    simpa [show (256 : Nat) ^ 32 = 2 ^ 256 by decide] using this
  have hsign : ((Standards.natOfBytesLE s.toList).testBit 255).toNat =
      Standards.natOfBytesLE s.toList / 2 ^ 255 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt2 : Standards.natOfBytesLE s.toList / 2 ^ 255 < 2 := by
      have h256 : (2 : Nat) ^ 256 = 2 * 2 ^ 255 := by decide
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [← h256]
    rcases (show Standards.natOfBytesLE s.toList / 2 ^ 255 = 0 ∨
        Standards.natOfBytesLE s.toList / 2 ^ 255 = 1 by omega) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  set n := Standards.natOfBytesLE s.toList
  set xSign := n / 2 ^ 255
  set yNat := n % 2 ^ 255
  by_cases hy : p25519 ≤ yNat
  · have hy' : ¬ yNat < Standards.Rfc8032.Ed25519.p := by
      rw [← p25519_eq]; omega
    rw [ref_decode_of_ge s hy']
    unfold Cslib.Crypto.Ed25519.decodePoint
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn_eq]
    rw [dite_eq_left (hy : p25519 ≤ n % 2 ^ 255)]
    rfl
  · have hy_lt' : yNat < p25519 := by omega
    have hy_lt : yNat < Standards.Rfc8032.Ed25519.p := by
      rw [← p25519_eq]; exact hy_lt'
    rw [ref_decode_of_lt s hy_lt]
    set yF : Fp25519 := (yNat : Fp25519)
    set yR : Standards.GF Standards.Rfc8032.Ed25519.p := ⟨yNat, hy_lt⟩
    set uR : Standards.GF Standards.Rfc8032.Ed25519.p := yR ^ 2 - 1
    set vR : Standards.Rfc8032.Ed25519.F := Standards.Rfc8032.Ed25519.d * yR ^ 2 + 1
    set xR : Standards.Rfc8032.Ed25519.F :=
      uR * vR ^ 3 * (uR * vR ^ 7) ^ ((Standards.Rfc8032.Ed25519.p - 5) / 8)
    set x2R : Standards.Rfc8032.Ed25519.F :=
      xR * (2 : Standards.Rfc8032.Ed25519.F) ^ ((Standards.Rfc8032.Ed25519.p - 1) / 4)
    have hyF_ref : fpToRef yF = yR := by
      apply Fin.ext
      change (yNat : Fp25519).val = yNat
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt']
    set ySq := fpSq yNat
    set u := fpSub ySq 1
    set v := fpAdd (fpMul d25519Nat ySq) 1
    set v3 := fpPow v 3
    set v7 := fpMul (fpMul v3 v3) v
    set xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
    set vx2 := fpMul v (fpSq xCand)
    have hu_cast : fpToRef (u : Fp25519) = uR := by
      change fpToRef (u : Fp25519) = yR ^ 2 - 1
      rw [← hyF_ref, ← fpToRef_one, ← fpToRef_pow, ← fpToRef_sub]
      apply congrArg fpToRef
      simp only [u, ySq, yF, natCast_fpSub, natCast_fpSq, Nat.cast_one]
    have hv_cast : fpToRef (v : Fp25519) = vR := by
      change fpToRef (v : Fp25519) = Standards.Rfc8032.Ed25519.d * yR ^ 2 + 1
      rw [← hyF_ref, ← fpToRef_d25519, ← fpToRef_one, ← fpToRef_pow, ← fpToRef_mul, ← fpToRef_add]
      apply congrArg fpToRef
      simp only [v, ySq, yF, d25519, natCast_fpAdd, natCast_fpMul, natCast_fpSq, Nat.cast_one]
    have hdecExp : (Standards.Rfc8032.Ed25519.p - 5) / 8 = decodeExp := rfl
    have hxCand_cast : fpToRef (xCand : Fp25519) = xR := by
      change fpToRef (xCand : Fp25519) =
        uR * vR ^ 3 * (uR * vR ^ 7) ^ ((Standards.Rfc8032.Ed25519.p - 5) / 8)
      rw [hdecExp, ← hu_cast, ← hv_cast,
        ← fpToRef_pow, ← fpToRef_pow, ← fpToRef_mul, ← fpToRef_mul, ← fpToRef_pow, ← fpToRef_mul]
      apply congrArg fpToRef
      have hv7 : ((v7 : Nat) : Fp25519) = (v : Fp25519) ^ 7 := by
        simp only [v7, v3, natCast_fpMul, natCast_fpPow]; ring
      simp only [xCand, v3, natCast_fpMul, natCast_fpPow, hv7]
    have hvx2_cast : fpToRef (vx2 : Fp25519) = vR * xR ^ 2 := by
      rw [← hv_cast, ← hxCand_cast, ← fpToRef_pow, ← fpToRef_mul]
      apply congrArg fpToRef
      simp only [vx2, natCast_fpMul, natCast_fpSq]
    have hneg_u_cast : fpToRef ((fpSub 0 u : Nat) : Fp25519) = -uR := by
      rw [← hu_cast, ← fpToRef_neg]
      apply congrArg fpToRef
      simp only [natCast_fpSub, Nat.cast_zero, zero_sub]
    have hfin : ∀ (xC : Nat) (hxC_lt : xC < p25519)
        (heqF : Cslib.Crypto.Ed25519.Equation
          ((if xC % 2 != xSign then fpSub 0 xC else xC : Nat) : Fp25519) yF),
        Option.map pointToRef
          (if xC = 0 && xSign = 1 then none
            else some ⟨((if xC % 2 != xSign then fpSub 0 xC else xC : Nat) : Fp25519), yF, heqF⟩) =
        if fpToRef (xC : Fp25519) = 0 ∧ xSign = 1 then none
        else some (if xSign ≠ (fpToRef (xC : Fp25519)).val % 2 then -fpToRef (xC : Fp25519)
            else fpToRef (xC : Fp25519), yR) := by
      intro xC hxC_lt heqF
      have hxC_val : (fpToRef (xC : Fp25519)).val = xC := by
        rw [val_fpToRef, ZMod.val_natCast, Nat.mod_eq_of_lt hxC_lt]
      have hxC_zero : (fpToRef (xC : Fp25519) = 0) ↔ xC = 0 := by
        constructor
        · intro h0
          have hv := congrArg Standards.GF.val h0
          have h0val : Standards.GF.val (0 : Standards.Rfc8032.Ed25519.F) = 0 := rfl
          simpa only [hxC_val, h0val] using hv
        · intro h0; subst h0; simp only [Nat.cast_zero, fpToRef_zero]
      by_cases hbad : xC = 0 ∧ xSign = 1
      · have hbad' : fpToRef (xC : Fp25519) = 0 ∧ xSign = 1 := ⟨hxC_zero.mpr hbad.1, hbad.2⟩
        rw [ite_eq_left hbad']
        simp only [hbad.1, hbad.2, decide_true, Bool.and_self, ↓reduceIte]
        rfl
      · have hbad' : ¬ (fpToRef (xC : Fp25519) = 0 ∧ xSign = 1) := by
          rw [hxC_zero]; exact hbad
        have hbadB : (xC = 0 && xSign = 1) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact not_and_or.mp hbad
        simp only [hbadB, Bool.false_eq_true, ↓reduceIte, hbad', Option.map_some, Option.some.injEq,
          pointToRef, hyF_ref, Prod.mk.injEq, and_true, hxC_val]
        by_cases hpar : xSign ≠ xC % 2
        · have hbne : (xC % 2 != xSign) = true := bne_iff_ne.mpr hpar.symm
          rw [ite_eq_left hpar]
          simp only [hbne, ↓reduceIte, natCast_fpSub, Nat.cast_zero, zero_sub, fpToRef_neg]
        · have hpar_eq : xSign = xC % 2 := not_ne_iff.mp hpar
          have hbne : (xC % 2 != xSign) = false := bne_eq_false_iff_eq.mpr hpar_eq.symm
          rw [ite_eq_right hpar]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    have hnat_eq : ∀ {a b : Nat}, a < p25519 → b < p25519 →
        (a = b ↔ fpToRef (a : Fp25519) = fpToRef (b : Fp25519)) := by
      intro a b ha hb
      constructor
      · intro h; rw [h]
      · intro h
        have hv := congrArg Standards.GF.val h
        simpa only [val_fpToRef, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
    have h1_iff : vx2 = u ↔ vR * xR ^ 2 = uR := by
      rw [hnat_eq (fpMul_lt _ _) (fpSub_lt _ _), hvx2_cast, hu_cast]
    have h2_iff : vx2 = fpSub 0 u ↔ vR * xR ^ 2 = -uR := by
      rw [hnat_eq (fpMul_lt _ _) (fpSub_lt _ _), hvx2_cast, hneg_u_cast]
    have hmul_cast : fpToRef ((fpMul xCand sqrtMinusOneNat : Nat) : Fp25519) = x2R := by
      change fpToRef ((fpMul xCand sqrtMinusOneNat : Nat) : Fp25519) =
        xR * (2 : Standards.Rfc8032.Ed25519.F) ^ ((Standards.Rfc8032.Ed25519.p - 1) / 4)
      rw [natCast_fpMul, fpToRef_mul, hxCand_cast,
        show fpToRef (sqrtMinusOneNat : Fp25519) = _ from fpToRef_sqrtMinusOne]
    rw [hsign]
    conv_lhs =>
      arg 2
      unfold Cslib.Crypto.Ed25519.decodePoint
      simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn_eq]
      rw [dite_eq_right (hy : ¬ p25519 ≤ n % 2 ^ 255)]
    split
    · rename_i h1
      rw [ite_eq_left (h1_iff.mp h1), ← hxCand_cast]
      exact hfin xCand (fpMul_lt _ _) _
    · rename_i h1
      rw [ite_eq_right (mt h1_iff.mpr h1)]
      split
      · rename_i h2
        rw [ite_eq_left (h2_iff.mp h2), ← hmul_cast]
        exact hfin (fpMul xCand sqrtMinusOneNat) (fpMul_lt _ _) _
      · rename_i h2
        rw [ite_eq_right (mt h2_iff.mpr h2)]
        rfl

/-! ### Decoding Edge-Case Verification -/

/-- Non-canonical `y ≥ p25519` is rejected by both `Cslib.Crypto.Ed25519.decodePoint` and
`Standards.Rfc8032.Ed25519.decode` (RFC 8032 Section 5.1.3 step 1). -/
theorem decodePoint_rejects_noncanonical_y {y sign : Nat} (hy_ge : p25519 ≤ y) (hy_lt : y < 2 ^ 255)
    (hsign : sign < 2) :
    let s : Vector Standards.Byte 32 :=
      Standards.bytesLE (BitVec.ofNatLT (y + sign * 2 ^ 255) (by
        have h256 : (2 : Nat) ^ (8 * 32) = 2 ^ 255 + 2 ^ 255 := by decide
        rcases (show sign = 0 ∨ sign = 1 by omega) with rfl | rfl
        · rw [Nat.zero_mul, Nat.add_zero, h256]; exact Nat.lt_add_right _ hy_lt
        · rw [Nat.one_mul, h256]; exact Nat.add_lt_add_right hy_lt _))
    Cslib.Crypto.Ed25519.decodePoint (vecToBytes s) = none ∧
      Standards.Rfc8032.Ed25519.decode s = none := by
  intro s
  have hs_eq : vecToBytes s = Cslib.Crypto.natToBytesLE 32 (y + sign * 2 ^ 255) := by
    apply bytesToRef_injective
    rw [bytesToRef_vecToBytes, bytesToRef_natToBytesLE]
  have h1 : Cslib.Crypto.Ed25519.decodePoint (vecToBytes s) = none := by
    rw [hs_eq]
    exact Cslib.Crypto.Ed25519.decodePoint_none_of_y_ge hy_ge hy_lt
  have h2 : Standards.Rfc8032.Ed25519.decode s = none := by
    rw [← decodePoint_equiv s, h1]
    rfl
  exact ⟨h1, h2⟩

/-- Any 32-byte encoding with `y ∈ {1, p - 1}` and sign bit `1` (negative zero) is rejected by
both `decodePoint` and `Ed25519.decode` (RFC 8032 Section 5.1.3 step 4). -/
private theorem decodePoint_none_of_y_sq_one_sign_one {y : Nat} (hy_lt : y < p25519)
    (hy_sq : (y : Fp25519) ^ 2 = 1) :
    Cslib.Crypto.Ed25519.decodePoint (Cslib.Crypto.natToBytesLE 32 (y + 2 ^ 255)) = none := by
  cases h : Cslib.Crypto.Ed25519.decodePoint (Cslib.Crypto.natToBytesLE 32 (y + 2 ^ 255)) with
  | none => rfl
  | some P =>
    exfalso
    have henc := Cslib.Crypto.Ed25519.encodePoint_of_decodePoint_eq_some h
    have hnat := congrArg Cslib.Crypto.bytesToNatLE henc
    have hy255 : P.y.val < 2 ^ 255 := lt_trans P.y.val_lt p25519_lt_two_pow_255
    have hlt1 : P.y.val + (P.x.val % 2) * 2 ^ 255 < 256 ^ 32 := by
      have hx : P.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
      have h256 : (256 : Nat) ^ 32 = 2 * 2 ^ 255 := by decide
      omega
    have hlt2 : y + 2 ^ 255 < 256 ^ 32 := by
      have hp : p25519 < 2 ^ 255 := p25519_lt_two_pow_255
      have h256 : (256 : Nat) ^ 32 = 2 * 2 ^ 255 := by decide
      omega
    simp only [Cslib.Crypto.Ed25519.encodePoint, bytesToNatLE_natToBytesLE,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
    have hy_eq : P.y.val = y := by
      have hmod := congrArg (· % 2 ^ 255) hnat
      have hy_lt255 : y < 2 ^ 255 := lt_trans hy_lt p25519_lt_two_pow_255
      rw [Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_eq_of_lt hy255,
        Nat.mod_eq_of_lt hy_lt255] at hmod
      exact hmod
    have hPy : P.y = (y : Fp25519) := by rw [← hy_eq, ZMod.natCast_zmod_val]
    have hPx0 : P.x = 0 := x_eq_zero_of_y_sq_eq_one (by rw [hPy, hy_sq])
    simp only [hPx0, ZMod.val_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, hy_eq] at hnat
    omega

/-- Negative zero `(x = 0, sign = 1)` for `y = p - 1` (`Standards.Rfc8032.Illustration.extra`,
which the RFC 8032 Section 6 Python illustration mistakenly accepted) is rejected by both
`Cslib.Crypto.Ed25519.decodePoint` and `Standards.Rfc8032.Ed25519.decode`
(RFC 8032 Section 5.1.3 step 4). -/
theorem decodePoint_rejects_illustration_extra :
    Cslib.Crypto.Ed25519.decodePoint (vecToBytes Standards.Rfc8032.Illustration.extra) = none ∧
      Standards.Rfc8032.Ed25519.decode Standards.Rfc8032.Illustration.extra = none := by
  have hlt : p25519 - 1 + 2 ^ 255 < 2 ^ (8 * 32) := by decide
  have hextra : vecToBytes Standards.Rfc8032.Illustration.extra =
      Cslib.Crypto.natToBytesLE 32 (p25519 - 1 + 2 ^ 255) := by
    apply bytesToRef_injective
    rw [bytesToRef_vecToBytes, bytesToRef_natToBytesLE 32 _ hlt]
    unfold Standards.Rfc8032.Illustration.extra
    apply congrArg (Vector.toList ∘ Standards.bytesLE)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT, ← p25519_eq]
    rw [Nat.add_comm, Nat.mod_eq_of_lt hlt]
  have hysq : ((p25519 - 1 : Nat) : Fp25519) ^ 2 = 1 := by
    rw [Nat.cast_sub (by decide : 1 ≤ p25519), ZMod.natCast_self, Nat.cast_one, zero_sub,
      neg_sq, one_pow]
  have h1 : Cslib.Crypto.Ed25519.decodePoint (vecToBytes Standards.Rfc8032.Illustration.extra) =
      none := by
    rw [hextra]
    exact decodePoint_none_of_y_sq_one_sign_one (by decide) hysq
  have h2 : Standards.Rfc8032.Ed25519.decode Standards.Rfc8032.Illustration.extra = none := by
    rw [← decodePoint_equiv, h1]; rfl
  exact ⟨h1, h2⟩

/-- Negative zero `(x = 0, sign = 1)` for `y = 1` is rejected by both `decodePoint` and
`Ed25519.decode` (RFC 8032 Section 5.1.3 step 4). -/
theorem decodePoint_rejects_neg_zero_y_one :
    let s : Vector Standards.Byte 32 :=
      Standards.bytesLE (BitVec.ofNat (8 * 32) (2 ^ 255 + 1))
    Cslib.Crypto.Ed25519.decodePoint (vecToBytes s) = none ∧
      Standards.Rfc8032.Ed25519.decode s = none := by
  intro s
  have hlt : 1 + 2 ^ 255 < 2 ^ (8 * 32) := by decide
  have hs : vecToBytes s = Cslib.Crypto.natToBytesLE 32 (1 + 2 ^ 255) := by
    apply bytesToRef_injective
    rw [bytesToRef_vecToBytes, bytesToRef_natToBytesLE 32 _ hlt]
    apply congrArg (Vector.toList ∘ Standards.bytesLE)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNatLT]
    rw [Nat.add_comm, Nat.mod_eq_of_lt hlt]
  have h1 : Cslib.Crypto.Ed25519.decodePoint (vecToBytes s) = none := by
    rw [hs]
    exact decodePoint_none_of_y_sq_one_sign_one (by decide) (by simp)
  have h2 : Standards.Rfc8032.Ed25519.decode s = none := by
    rw [← decodePoint_equiv, h1]; rfl
  exact ⟨h1, h2⟩

/-! ## Section 5: Clamping, Keygen, Signing, and Cofactored Verification Equivalence -/

/-- Local helper matching `Cslib.Crypto.Ed25519`'s private `encodeExt_eq_encodePoint`. -/
private theorem encodeExt_eq_encodePoint {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    Cslib.Crypto.natToBytesLE 32
      (fpMul E.Y (fpInv E.Z) + (fpMul E.X (fpInv E.Z) % 2) * 2 ^ 255) =
      Cslib.Crypto.Ed25519.encodePoint P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  have hcoord : ∀ {n : Nat} {a : Fp25519}, (n : Fp25519) = a * (E.Z : Fp25519) →
      fpMul n (fpInv E.Z) = a.val := by
    intro n a hn
    have hcast : ((fpMul n (fpInv E.Z) : Nat) : Fp25519) = a := by
      simp [hn, mul_inv_cancel_right₀ hZ]
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at this
  rw [hcoord hX, hcoord hY]
  rfl

/-- Unconditional clamping equivalence: on any 32-byte little-endian buffer `buf`, applying
RFC 8032 Section 5.1.5 byte clamping matches `Cslib.Crypto.Curve25519.clampScalar`. -/
theorem clampScalar_equiv (buf : Vector Standards.Byte 32) :
    let b1 := buf.set 0 (buf[0] &&& 0xF8)
    let b2 := b1.set 31 (b1[31] &&& 0x7F)
    let b3 := b2.set 31 (b2[31] ||| 0x40)
    Cslib.Crypto.Curve25519.clampScalar (Cslib.Crypto.bytesToNatLE (vecToBytes buf)) =
      Standards.natOfBytesLE b3.toList := by
  intro b1 b2 b3
  rw [← bytesToNatLE_clampScalarBytes (length_vecToBytes buf), ← bytesToNatLE_vecToBytes b3]
  congr 1
  refine List.ext_getElem (by simp [vecToBytes]) fun i hi _ => ?_
  have hi32 : i < 32 := by simpa [vecToBytes] using hi
  simp only [clampScalarBytes, List.getElem_mapIdx, vecToBytes, refToBytes, List.getElem_map,
    Vector.getElem_toList]
  by_cases h0 : i = 0
  · subst h0
    apply Fin.ext
    simp only [↓reduceIte, clampByte0_val_eq_land, val_refToByte, b3, b2, b1, Vector.getElem_set,
      show (31 : Nat) ≠ 0 by decide, BitVec.toNat_and]
    rfl
  · by_cases h31 : i = 31
    · subst h31
      apply Fin.ext
      simp only [h0, ↓reduceIte, clampByte31_val_eq_land_lor, val_refToByte, b3, b2, b1,
        Vector.getElem_set, show (0 : Nat) ≠ 31 by decide, BitVec.toNat_or, BitVec.toNat_and]
      rfl
    · have h0' : ¬ (0 = i) := fun h => h0 h.symm
      have h31' : ¬ (31 = i) := fun h => h31 h.symm
      simp [h0, h31, b3, b2, b1, h0', h31']

/-- Pointwise SHA-512 agreement between `Cslib.Crypto.SHA2.sha512Bytes` and
`Standards.Fips180.SHA512.bytes` on a single message `M`. -/
def Sha512AgreesAt (M : Standards.Bytes) (hM : M.length < 2 ^ 125) : Prop :=
  bytesToRef (Cslib.Crypto.SHA2.sha512Bytes (refToBytes M)) =
    (Standards.Rfc8032.Ed25519.SHA512 M hM).toList

/-- Universal SHA-512 agreement hypothesis across all inputs within FIPS 180-4's length bound
(discharged independently by the SHA-2 equivalence proof). -/
def Sha512Equiv : Prop :=
  ∀ (M : Standards.Bytes) (hM : M.length < 2 ^ 125), Sha512AgreesAt M hM

private theorem sha512_vecToBytes_of_agrees {M : Standards.Bytes} {hM : M.length < 2 ^ 125}
    (h : Sha512AgreesAt M hM) :
    Cslib.Crypto.SHA2.sha512Bytes (refToBytes M) =
      vecToBytes (Standards.Rfc8032.Ed25519.SHA512 M hM) := by
  apply bytesToRef_injective
  rw [bytesToRef_vecToBytes]
  exact h

private theorem take_vecToBytes_eq_first {n k : Nat} (v : Vector Standards.Byte n) (hk : k ≤ n) :
    (vecToBytes v).take k = vecToBytes (Standards.first k v.toList (by simp [hk])) := by
  rw [vecToBytes, vecToBytes, ← refToBytes_take]
  rfl

private theorem drop32_vecToBytes64_eq_first (v : Vector Standards.Byte 64) :
    (vecToBytes v).drop 32 = vecToBytes (Standards.first 32 (v.toList.drop 32) (by simp)) := by
  rw [vecToBytes, vecToBytes, ← refToBytes_drop]
  apply congrArg refToBytes
  simp only [Standards.first, Vector.toList_mk]
  exact (List.take_of_length_le (by simp)).symm

/-- Helper: extracting the clamped secret scalar agrees pointwise when SHA-512 agrees on `sk`. -/
theorem secretScalar_equiv_at (sk : Vector Standards.Byte 32)
    (h_sha : Sha512AgreesAt sk.toList (by simp)) :
    Cslib.Crypto.Curve25519.clampScalar
      (Cslib.Crypto.bytesToNatLE ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).take 32)) =
      Standards.Rfc8032.Ed25519.secretScalar sk := by
  have hhash : Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk) =
      vecToBytes (Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)) :=
    sha512_vecToBytes_of_agrees h_sha
  rw [hhash, take_vecToBytes_eq_first _ (by decide)]
  unfold Standards.Rfc8032.Ed25519.secretScalar
  dsimp only [Id.run, Pure.pure]
  exact clampScalar_equiv _

/-- Pointwise key-generation equivalence (RFC 8032 Section 5.1.5) assuming SHA-512 agreement on `sk`. -/
theorem keygen_equiv_at (sk : Vector Standards.Byte 32)
    (h_sha : Sha512AgreesAt sk.toList (by simp)) :
    bytesToRef (Cslib.Crypto.Ed25519.keygen (vecToBytes sk)) =
      (Standards.Rfc8032.Ed25519.publicKey sk).toList := by
  unfold Cslib.Crypto.Ed25519.keygen Standards.Rfc8032.Ed25519.publicKey
  set k0 := Cslib.Crypto.bytesToNatLE ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).take 32)
  have hs_eq : Cslib.Crypto.Curve25519.clampScalar k0 = Standards.Rfc8032.Ed25519.secretScalar sk :=
    secretScalar_equiv_at sk h_sha
  have hA_rep := extScalarMulBits_represents (clampScalar_lt_two_pow_255 k0) extBasePoint_represents
  dsimp only
  rw [encodeExt_eq_encodePoint hA_rep, encodePoint_equiv, hs_eq, ← pointToRef_basePoint,
    ← ref_mul_eq]

/-- Key-generation equivalence (RFC 8032 Section 5.1.5) parameterized by `Sha512Equiv`. -/
theorem keygen_equiv (h_sha512 : Sha512Equiv) (sk : Vector Standards.Byte 32) :
    bytesToRef (Cslib.Crypto.Ed25519.keygen (vecToBytes sk)) =
      (Standards.Rfc8032.Ed25519.publicKey sk).toList :=
  keygen_equiv_at sk (h_sha512 sk.toList (by simp))

/-- Clean unfolding of `Standards.Rfc8032.Ed25519.sign` for plain Ed25519. -/
private theorem ref_sign_eq (sk : Vector Standards.Byte 32) (M : Standards.Bytes)
    (hM : Standards.Rfc8032.Ed25519.Short M) :
    Standards.Rfc8032.Ed25519.sign .Ed25519 sk M hM =
      let h := Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)
      let s := Standards.Rfc8032.Ed25519.secretScalar sk
      let A := Standards.Rfc8032.Ed25519.publicKey sk
      let prefix' := Standards.first 32 (h.toList.drop 32) (by simp)
      let r := Standards.natOfBytesLE
        (Standards.Rfc8032.Ed25519.SHA512 (prefix'.toList ++ M) (by simp; omega)).toList
      let R := Standards.Rfc8032.Ed25519.encode
        (Standards.Rfc8032.Ed25519.mul (r % Standards.Rfc8032.Ed25519.L)
          Standards.Rfc8032.Ed25519.B)
      let k := Standards.natOfBytesLE
        (Standards.Rfc8032.Ed25519.SHA512 (R.toList ++ A.toList ++ M) (by simp; omega)).toList
      let S := Standards.GF.ofNat Standards.Rfc8032.Ed25519.L
        (r + k % Standards.Rfc8032.Ed25519.L * s)
      R ++ S.bytesLE 32 := by
  unfold Standards.Rfc8032.Ed25519.sign Standards.Rfc8032.Ed25519.Scheme.H
    Standards.Rfc8032.Ed25519.Scheme.dom2 Standards.Rfc8032.Ed25519.Scheme.PH
  dsimp only [List.nil_append]

/-- Pointwise plain Ed25519 signing equivalence (RFC 8032 Section 5.1.6) assuming SHA-512
agreement on the three hashed inputs (private key, nonce preimage, and challenge preimage). -/
theorem sign_equiv_at (sk : Vector Standards.Byte 32) (M : Standards.Bytes)
    (hM : Standards.Rfc8032.Ed25519.Short M)
    (h_sha_sk : Sha512AgreesAt sk.toList (by simp))
    (h_sha_r :
      let h := Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)
      let prefix' := Standards.first 32 (h.toList.drop 32) (by simp)
      Sha512AgreesAt (prefix'.toList ++ M) (by simp; omega))
    (h_sha_k :
      let h := Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)
      let prefix' := Standards.first 32 (h.toList.drop 32) (by simp)
      let r := Standards.natOfBytesLE
        (Standards.Rfc8032.Ed25519.SHA512 (prefix'.toList ++ M) (by simp; omega)).toList
      let R := Standards.Rfc8032.Ed25519.encode
        (Standards.Rfc8032.Ed25519.mul (r % Standards.Rfc8032.Ed25519.L)
          Standards.Rfc8032.Ed25519.B)
      let A := Standards.Rfc8032.Ed25519.publicKey sk
      Sha512AgreesAt (R.toList ++ A.toList ++ M) (by simp; omega)) :
    bytesToRef (Cslib.Crypto.Ed25519.sign (vecToBytes sk) (refToBytes M)) =
      (Standards.Rfc8032.Ed25519.sign .Ed25519 sk M hM).toList := by
  have hhash_sk : Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk) =
      vecToBytes (Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)) :=
    sha512_vecToBytes_of_agrees h_sha_sk
  set h_ref := Standards.Rfc8032.Ed25519.SHA512 sk.toList (by simp)
  set prefix_ref := Standards.first 32 (h_ref.toList.drop 32) (by simp)
  have hprefix_eq : (Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).drop 32 =
      vecToBytes prefix_ref := by
    rw [hhash_sk]
    exact drop32_vecToBytes64_eq_first h_ref
  set k0 := Cslib.Crypto.bytesToNatLE ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).take 32)
  have hs_eq : Cslib.Crypto.Curve25519.clampScalar k0 = Standards.Rfc8032.Ed25519.secretScalar sk :=
    secretScalar_equiv_at sk h_sha_sk
  have hA_rep := extScalarMulBits_represents (clampScalar_lt_two_pow_255 k0) extBasePoint_represents
  have hpk_eq :
      let Aext := extScalarMulBits 255 (Cslib.Crypto.Curve25519.clampScalar k0) extBasePoint
      let AzInv := fpInv Aext.Z
      Cslib.Crypto.natToBytesLE 32
        (fpMul Aext.Y AzInv + (fpMul Aext.X AzInv % 2) * 2 ^ 255) =
      vecToBytes (Standards.Rfc8032.Ed25519.publicKey sk) := by
    dsimp only
    unfold Standards.Rfc8032.Ed25519.publicKey
    rw [encodeExt_eq_encodePoint hA_rep, encodePoint_eq_vecToBytes, hs_eq, ← pointToRef_basePoint,
      ← ref_mul_eq]
  set r_ref := Standards.natOfBytesLE
    (Standards.Rfc8032.Ed25519.SHA512 (prefix_ref.toList ++ M) (by simp; omega)).toList
  have hhash_r : Cslib.Crypto.SHA2.sha512Bytes
      ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).drop 32 ++ refToBytes M) =
      vecToBytes (Standards.Rfc8032.Ed25519.SHA512 (prefix_ref.toList ++ M) (by simp; omega)) := by
    rw [hprefix_eq, vecToBytes, ← refToBytes_append]
    exact sha512_vecToBytes_of_agrees h_sha_r
  have hr_eq :
      Cslib.Crypto.bytesToNatLE
        (Cslib.Crypto.SHA2.sha512Bytes
          ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).drop 32 ++ refToBytes M)) % ell25519 =
      r_ref % Standards.Rfc8032.Ed25519.L := by
    rw [hhash_r, bytesToNatLE_vecToBytes, ell25519_eq]
  have hr_lt : r_ref % Standards.Rfc8032.Ed25519.L < 2 ^ 253 := by
    rw [← ell25519_eq]
    exact lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  set R_ref := Standards.Rfc8032.Ed25519.encode
    (Standards.Rfc8032.Ed25519.mul (r_ref % Standards.Rfc8032.Ed25519.L)
      Standards.Rfc8032.Ed25519.B)
  have hR_rep := extScalarMulBits_represents hr_lt extBasePoint_represents
  have hR_eq :
      let Rext := extScalarMulBits 253 (r_ref % Standards.Rfc8032.Ed25519.L) extBasePoint
      let RzInv := fpInv Rext.Z
      Cslib.Crypto.natToBytesLE 32
        (fpMul Rext.Y RzInv + (fpMul Rext.X RzInv % 2) * 2 ^ 255) =
      vecToBytes R_ref := by
    dsimp only [R_ref]
    rw [encodeExt_eq_encodePoint hR_rep, encodePoint_eq_vecToBytes, ← pointToRef_basePoint,
      ← ref_mul_eq]
  set A_ref := Standards.Rfc8032.Ed25519.publicKey sk
  set k_ref := Standards.natOfBytesLE
    (Standards.Rfc8032.Ed25519.SHA512 (R_ref.toList ++ A_ref.toList ++ M) (by simp; omega)).toList
  have hhash_k : Cslib.Crypto.SHA2.sha512Bytes (vecToBytes R_ref ++ vecToBytes A_ref ++ refToBytes M) =
      vecToBytes (Standards.Rfc8032.Ed25519.SHA512 (R_ref.toList ++ A_ref.toList ++ M)
        (by simp; omega)) := by
    rw [vecToBytes, vecToBytes, ← refToBytes_append, ← refToBytes_append]
    exact sha512_vecToBytes_of_agrees h_sha_k
  have hk_eq :
      Cslib.Crypto.bytesToNatLE
        (Cslib.Crypto.SHA2.sha512Bytes (vecToBytes R_ref ++ vecToBytes A_ref ++ refToBytes M)) %
        ell25519 =
      k_ref % Standards.Rfc8032.Ed25519.L := by
    rw [hhash_k, bytesToNatLE_vecToBytes, ell25519_eq]
  rw [ref_sign_eq]
  unfold Cslib.Crypto.Ed25519.sign
  dsimp only
  rw [show Cslib.Crypto.bytesToNatLE ((Cslib.Crypto.SHA2.sha512Bytes (vecToBytes sk)).take 32) = k0
      from rfl]
  rw [hpk_eq, hr_eq, hR_eq, hk_eq, hs_eq, ell25519_eq]
  rw [bytesToRef_append, bytesToRef_vecToBytes, Vector.toList_append]
  apply congrArg (R_ref.toList ++ ·)
  have hS_mod :
      (r_ref % Standards.Rfc8032.Ed25519.L +
          k_ref % Standards.Rfc8032.Ed25519.L * Standards.Rfc8032.Ed25519.secretScalar sk) %
        Standards.Rfc8032.Ed25519.L =
      (r_ref +
          k_ref % Standards.Rfc8032.Ed25519.L * Standards.Rfc8032.Ed25519.secretScalar sk) %
        Standards.Rfc8032.Ed25519.L := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hS_mod]
  have hS_lt : (r_ref + k_ref % Standards.Rfc8032.Ed25519.L *
      Standards.Rfc8032.Ed25519.secretScalar sk) % Standards.Rfc8032.Ed25519.L < 2 ^ (8 * 32) := by
    have hL : Standards.Rfc8032.Ed25519.L < 2 ^ (8 * 32) := by decide
    have hpos : 0 < Standards.Rfc8032.Ed25519.L := by decide
    exact lt_trans (Nat.mod_lt _ hpos) hL
  rw [bytesToRef_natToBytesLE 32 _ hS_lt]
  rfl

/-- Plain Ed25519 signing equivalence (RFC 8032 Section 5.1.6) parameterized by `Sha512Equiv`. -/
theorem sign_equiv (h_sha512 : Sha512Equiv) (sk : Vector Standards.Byte 32)
    (M : Standards.Bytes) (hM : Standards.Rfc8032.Ed25519.Short M) :
    bytesToRef (Cslib.Crypto.Ed25519.sign (vecToBytes sk) (refToBytes M)) =
      (Standards.Rfc8032.Ed25519.sign .Ed25519 sk M hM).toList :=
  sign_equiv_at sk M hM (h_sha512 _ _) (h_sha512 _ _) (h_sha512 _ _)

/-- Clean match-form unfolding of `Standards.Rfc8032.Ed25519.verify` for plain Ed25519. -/
private theorem ref_verify_eq (e : Standards.Rfc8032.Equation) (A : Vector Standards.Byte 32)
    (M : Standards.Bytes) (sig : Vector Standards.Byte 64)
    (hM : Standards.Rfc8032.Ed25519.Short M) :
    Standards.Rfc8032.Ed25519.verify e .Ed25519 A M sig hM =
      match Standards.Rfc8032.Ed25519.decode (Standards.first 32 sig.toList (by simp)) with
      | none => false
      | some R' =>
        match Standards.GF.ofNat? Standards.Rfc8032.Ed25519.L
            (Standards.natOfBytesLE (Standards.first 32 (sig.toList.drop 32) (by simp)).toList) with
        | none => false
        | some S =>
          match Standards.Rfc8032.Ed25519.decode A with
          | none => false
          | some A' =>
            let k := Standards.natOfBytesLE
              (Standards.Rfc8032.Ed25519.SHA512
                ((Standards.first 32 sig.toList (by simp)).toList ++ A.toList ++ M)
                (by simp; omega)).toList
            match e with
            | .multiplied =>
              decide (Standards.Rfc8032.Ed25519.mul 8
                  (Standards.Rfc8032.Ed25519.mul S.val Standards.Rfc8032.Ed25519.B) =
                Standards.Rfc7748.edwards25519.add
                  (Standards.Rfc8032.Ed25519.mul 8 R')
                  (Standards.Rfc8032.Ed25519.mul 8 (Standards.Rfc8032.Ed25519.mul k A')))
            | .plain =>
              decide (Standards.Rfc8032.Ed25519.mul S.val Standards.Rfc8032.Ed25519.B =
                Standards.Rfc7748.edwards25519.add R' (Standards.Rfc8032.Ed25519.mul k A')) := by
  unfold Standards.Rfc8032.Ed25519.verify
  simp only [Standards.Rfc8032.Ed25519.Scheme.H, Standards.Rfc8032.Ed25519.Scheme.dom2,
    Standards.Rfc8032.Ed25519.Scheme.PH, List.nil_append]
  cases Standards.Rfc8032.Ed25519.decode (Standards.first 32 sig.toList (by simp)) with
  | none => rfl
  | some R' =>
    cases Standards.GF.ofNat? Standards.Rfc8032.Ed25519.L
        (Standards.natOfBytesLE (Standards.first 32 (sig.toList.drop 32) (by simp)).toList) with
    | none => rfl
    | some S =>
      cases Standards.Rfc8032.Ed25519.decode A with
      | none => rfl
      | some A' => cases e <;> rfl

/-- Pointwise plain Ed25519 cofactored verification equivalence (RFC 8032 Section 5.1.7)
assuming SHA-512 agreement on the challenge input `R || A || M`. -/
theorem verify_cofactored_equiv_at (A : Vector Standards.Byte 32) (M : Standards.Bytes)
    (sig : Vector Standards.Byte 64) (hM : Standards.Rfc8032.Ed25519.Short M)
    (h_sha : Sha512AgreesAt ((Standards.first 32 sig.toList (by simp)).toList ++ A.toList ++ M)
      (by simp; omega)) :
    Cslib.Crypto.Ed25519.verify (vecToBytes A) (refToBytes M) (vecToBytes sig) =
      Standards.Rfc8032.Ed25519.verify .multiplied .Ed25519 A M sig hM := by
  rw [ref_verify_eq]
  unfold Cslib.Crypto.Ed25519.verify
  have hlenA : (vecToBytes A).length = 32 := length_vecToBytes A
  have hlenSig : (vecToBytes sig).length = 64 := length_vecToBytes sig
  simp only [hlenA, hlenSig, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [take_vecToBytes_eq_first sig (by decide), drop32_vecToBytes64_eq_first sig]
  set R_vec : Vector Standards.Byte 32 := Standards.first 32 sig.toList (by simp)
  set S_vec : Vector Standards.Byte 32 := Standards.first 32 (sig.toList.drop 32) (by simp)
  have hdecR := decodePoint_equiv R_vec
  have hdecA := decodePoint_equiv A
  cases hR : Cslib.Crypto.Ed25519.decodePoint (vecToBytes R_vec) with
  | none =>
    rw [hR, Option.map_none] at hdecR
    rw [← hdecR]
    cases Cslib.Crypto.Ed25519.decodePoint (vecToBytes A) <;> rfl
  | some R_pt =>
    rw [hR, Option.map_some] at hdecR
    rw [← hdecR, bytesToNatLE_vecToBytes S_vec]
    set S_nat := Standards.natOfBytesLE S_vec.toList
    by_cases hS_ge : ell25519 ≤ S_nat
    · have hS_not_lt : ¬ S_nat < Standards.Rfc8032.Ed25519.L := by
        rw [← ell25519_eq]; omega
      simp only [hS_ge, ↓reduceIte, Standards.GF.ofNat?, hS_not_lt, ↓reduceDIte]
      cases Cslib.Crypto.Ed25519.decodePoint (vecToBytes A) <;> rfl
    · have hS_lt_ell : S_nat < ell25519 := by omega
      have hS_lt_L : S_nat < Standards.Rfc8032.Ed25519.L := by rw [← ell25519_eq]; exact hS_lt_ell
      cases hA : Cslib.Crypto.Ed25519.decodePoint (vecToBytes A) with
      | none =>
        rw [hA, Option.map_none] at hdecA
        simp only [Standards.GF.ofNat?, hS_lt_L, ↓reduceDIte, ← hdecA]
      | some A_pt =>
        rw [hA, Option.map_some] at hdecA
        simp only [hS_ge, ↓reduceIte, Standards.GF.ofNat?, hS_lt_L, ↓reduceDIte, ← hdecA]
        have hhash_k : Cslib.Crypto.SHA2.sha512Bytes (vecToBytes R_vec ++ vecToBytes A ++ refToBytes M) =
            vecToBytes (Standards.Rfc8032.Ed25519.SHA512 (R_vec.toList ++ A.toList ++ M)
              (by simp; omega)) := by
          rw [vecToBytes, vecToBytes, ← refToBytes_append, ← refToBytes_append]
          exact sha512_vecToBytes_of_agrees h_sha
        rw [hhash_k, bytesToNatLE_vecToBytes]
        set k_nat := Standards.natOfBytesLE
          (Standards.Rfc8032.Ed25519.SHA512 (R_vec.toList ++ A.toList ++ M) (by simp; omega)).toList
        have hS_lt_253 : S_nat < 2 ^ 253 := lt_trans hS_lt_ell ell25519_lt_two_pow_253
        have hk_lt_253 : k_nat % ell25519 < 2 ^ 253 :=
          lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
        have hlhs_rep : (extMul8 (extScalarMulBits 253 S_nat extBasePoint)).Represents
            (8 • (S_nat • Ed25519.basePoint)) :=
          extMul8_represents (extScalarMulBits_represents hS_lt_253 extBasePoint_represents)
        have hrhs_rep : (extAdd (extMul8 (extOfAffine R_pt))
            (extMul8 (extScalarMulBits 253 (k_nat % ell25519) (extOfAffine A_pt)))).Represents
            (8 • R_pt + 8 • ((k_nat % ell25519) • A_pt)) :=
          extAdd_represents (extMul8_represents (extOfAffine_represents R_pt))
            (extMul8_represents (extScalarMulBits_represents hk_lt_253 (extOfAffine_represents A_pt)))
        rw [Bool.eq_iff_iff, extEq_iff_eq hlhs_rep hrhs_rep, eight_smul_mod_ell25519,
          decide_eq_true_iff]
        change 8 • (S_nat • Ed25519.basePoint) = 8 • R_pt + 8 • (k_nat • A_pt) ↔
          Standards.Rfc8032.Ed25519.mul 8
            (Standards.Rfc8032.Ed25519.mul S_nat Standards.Rfc8032.Ed25519.B) =
          Standards.Rfc7748.edwards25519.add
            (Standards.Rfc8032.Ed25519.mul 8 (pointToRef R_pt))
            (Standards.Rfc8032.Ed25519.mul 8
              (Standards.Rfc8032.Ed25519.mul k_nat (pointToRef A_pt)))
        rw [← pointToRef_basePoint, ref_mul_eq, ref_mul_eq, ref_mul_eq,
          ref_mul_eq, ref_mul_eq, ← pointToRef_add]
        exact ⟨congrArg pointToRef, fun h => pointToRef_injective h⟩

/-- Plain Ed25519 cofactored verification equivalence (RFC 8032 Section 5.1.7) parameterized by
`Sha512Equiv`. -/
theorem verify_cofactored_equiv (h_sha512 : Sha512Equiv) (A : Vector Standards.Byte 32)
    (M : Standards.Bytes) (sig : Vector Standards.Byte 64)
    (hM : Standards.Rfc8032.Ed25519.Short M) :
    Cslib.Crypto.Ed25519.verify (vecToBytes A) (refToBytes M) (vecToBytes sig) =
      Standards.Rfc8032.Ed25519.verify .multiplied .Ed25519 A M sig hM :=
  verify_cofactored_equiv_at A M sig hM (h_sha512 _ _)

/-! ## Section 6: Verification Edge Cases and Cofactored vs Cofactorless Comparison -/

/-- `S ≥ L` is unconditionally rejected by both `Cslib.Crypto.Ed25519.verify` and
`Standards.Rfc8032.Ed25519.verify` (RFC 8032 Section 5.1.7 step 1 + Erratum 5519),
independent of SHA-512. -/
theorem verify_rejects_S_ge_L (e : Standards.Rfc8032.Equation)
    (A : Vector Standards.Byte 32) (M : Standards.Bytes) (sig : Vector Standards.Byte 64)
    (hM : Standards.Rfc8032.Ed25519.Short M)
    (hS : Standards.Rfc8032.Ed25519.L ≤
      Standards.natOfBytesLE (Standards.first 32 (sig.toList.drop 32) (by simp)).toList) :
    Cslib.Crypto.Ed25519.verify (vecToBytes A) (refToBytes M) (vecToBytes sig) = false ∧
      Standards.Rfc8032.Ed25519.verify e .Ed25519 A M sig hM = false := by
  have hS_ell : ell25519 ≤ Cslib.Crypto.bytesToNatLE ((vecToBytes sig).drop 32) := by
    rw [drop32_vecToBytes64_eq_first sig, bytesToNatLE_vecToBytes, ell25519_eq]
    exact hS
  have hnotlt : ¬ Standards.natOfBytesLE (Standards.first 32 (sig.toList.drop 32) (by simp)).toList <
      Standards.Rfc8032.Ed25519.L := by omega
  constructor
  · unfold Cslib.Crypto.Ed25519.verify
    simp only [length_vecToBytes, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases Cslib.Crypto.Ed25519.decodePoint (vecToBytes A) <;>
      cases Cslib.Crypto.Ed25519.decodePoint ((vecToBytes sig).take 32) <;>
      simp [hS_ell]
  · rw [ref_verify_eq]
    cases Standards.Rfc8032.Ed25519.decode (Standards.first 32 sig.toList (by simp)) with
    | none => rfl
    | some R' => simp only [Standards.GF.ofNat?, hnotlt, ↓reduceDIte]

/-- Every signature accepted by the cofactorless equation (`Equation.plain`) is also accepted
by our cofactored `Cslib.Crypto.Ed25519.verify` (RFC 8032 Sections 5.1.7 and 8.8). -/
theorem verify_cofactored_of_plain (A : Vector Standards.Byte 32) (M : Standards.Bytes)
    (sig : Vector Standards.Byte 64) (hM : Standards.Rfc8032.Ed25519.Short M)
    (h_sha : Sha512AgreesAt ((Standards.first 32 sig.toList (by simp)).toList ++ A.toList ++ M)
      (by simp; omega))
    (hplain : Standards.Rfc8032.Ed25519.verify .plain .Ed25519 A M sig hM = true) :
    Cslib.Crypto.Ed25519.verify (vecToBytes A) (refToBytes M) (vecToBytes sig) = true := by
  rw [verify_cofactored_equiv_at A M sig hM h_sha, ref_verify_eq]
  rw [ref_verify_eq] at hplain
  cases hR : Standards.Rfc8032.Ed25519.decode (Standards.first 32 sig.toList (by simp)) with
  | none =>
    rw [hR] at hplain
    cases hplain
  | some R' =>
    rw [hR] at hplain
    cases hS : Standards.GF.ofNat? Standards.Rfc8032.Ed25519.L
        (Standards.natOfBytesLE (Standards.first 32 (sig.toList.drop 32) (by simp)).toList) with
    | none =>
      rw [hS] at hplain
      cases hplain
    | some S =>
      rw [hS] at hplain
      cases hA : Standards.Rfc8032.Ed25519.decode A with
      | none =>
        rw [hA] at hplain
        cases hplain
      | some A' =>
        rw [hA] at hplain
        have hR_pt : ∃ R_pt : Ed25519Point, pointToRef R_pt = R' := by
          rw [← decodePoint_equiv (Standards.first 32 sig.toList (by simp))] at hR
          cases hd : Cslib.Crypto.Ed25519.decodePoint (vecToBytes (Standards.first 32 sig.toList (by simp))) with
          | none => simp [hd] at hR
          | some p => exact ⟨p, by simpa [hd] using hR⟩
        have hA_pt : ∃ A_pt : Ed25519Point, pointToRef A_pt = A' := by
          rw [← decodePoint_equiv A] at hA
          cases hd : Cslib.Crypto.Ed25519.decodePoint (vecToBytes A) with
          | none => simp [hd] at hA
          | some p => exact ⟨p, by simpa [hd] using hA⟩
        obtain ⟨R_pt, rfl⟩ := hR_pt
        obtain ⟨A_pt, rfl⟩ := hA_pt
        dsimp only at hplain ⊢
        rw [decide_eq_true_iff] at hplain ⊢
        rw [← pointToRef_basePoint, ref_mul_eq, ref_mul_eq, ← pointToRef_add] at hplain
        have hEq : S.val • Ed25519.basePoint = R_pt + _ • A_pt := pointToRef_injective hplain
        rw [← pointToRef_basePoint, ref_mul_eq, ref_mul_eq, ref_mul_eq, ref_mul_eq, ref_mul_eq,
          ← pointToRef_add, hEq, smul_add]

/-- Concrete, hash-independent separation between cofactored verification (`.multiplied`,
implemented by `Cslib.Crypto.Ed25519.verify`) and cofactorless verification (`.plain`):
with public key `A = encode (0, 1)`, commitment `R = encode (0, -1)` (order-2 torsion point),
scalar `S = 0`, and message `M = []`, cofactored verification returns `true` while cofactorless
verification returns `false` (RFC 8032 Section 5.1.7). -/
theorem verify_cofactored_ne_plain_counterexample :
    let A : Vector Standards.Byte 32 := Standards.Rfc8032.Ed25519.encode (pointToRef (0 : Ed25519Point))
    let R : Vector Standards.Byte 32 := Standards.Rfc8032.Ed25519.encode (pointToRef order2Point)
    let S : Vector Standards.Byte 32 := Vector.replicate 32 0
    let sig : Vector Standards.Byte 64 := R ++ S
    let M : Standards.Bytes := []
    Cslib.Crypto.Ed25519.verify (vecToBytes A) (refToBytes M) (vecToBytes sig) = true ∧
      Standards.Rfc8032.Ed25519.verify .multiplied .Ed25519 A M sig (by decide) = true ∧
      Standards.Rfc8032.Ed25519.verify .plain .Ed25519 A M sig (by decide) = false := by
  intro A R S sig M
  have hA_vec : vecToBytes A = Cslib.Crypto.Ed25519.encodePoint (0 : Ed25519Point) :=
    (encodePoint_eq_vecToBytes 0).symm
  have hR_vec : vecToBytes R = Cslib.Crypto.Ed25519.encodePoint order2Point :=
    (encodePoint_eq_vecToBytes order2Point).symm
  have hsig_toList : sig.toList = R.toList ++ S.toList := Vector.toList_append (xs := R) (ys := S)
  have htake : (vecToBytes sig).take 32 = Cslib.Crypto.Ed25519.encodePoint order2Point := by
    rw [vecToBytes, hsig_toList, refToBytes_append,
      List.take_left' (by simp : (refToBytes R.toList).length = 32)]
    exact hR_vec
  have hdrop : (vecToBytes sig).drop 32 = vecToBytes S := by
    rw [vecToBytes, hsig_toList, refToBytes_append,
      List.drop_left' (by simp : (refToBytes R.toList).length = 32)]
    rfl
  have hS0 : Cslib.Crypto.bytesToNatLE (vecToBytes S) = 0 := by decide
  have hS0_ref : Standards.natOfBytesLE S.toList = 0 := by
    rw [← bytesToNatLE_vecToBytes S, hS0]
  have hfirstR : Standards.first 32 sig.toList (by simp) = R := by
    apply Vector.toList_inj.mp
    simp only [Standards.first, Vector.toList_mk, hsig_toList,
      List.take_left' (by simp : R.toList.length = 32)]
  have hfirstS : Standards.first 32 (sig.toList.drop 32) (by simp) = S := by
    apply Vector.toList_inj.mp
    simp only [Standards.first, Vector.toList_mk, hsig_toList,
      List.drop_left' (by simp : R.toList.length = 32),
      List.take_of_length_le (by simp : S.toList.length ≤ 32)]
  have hdecA_ref : Standards.Rfc8032.Ed25519.decode A = some (pointToRef (0 : Ed25519Point)) := by
    rw [← decodePoint_equiv A, hA_vec, decodePoint_encodePoint]; rfl
  have hdecR_ref : Standards.Rfc8032.Ed25519.decode R = some (pointToRef order2Point) := by
    rw [← decodePoint_equiv R, hR_vec, decodePoint_encodePoint]; rfl
  have h8_ord2 : (8 : Nat) • order2Point = 0 := by
    have h2 : (2 : Nat) • order2Point = 0 := by
      rw [two_nsmul]; ext <;> simp [order2Point]
    rw [show (8 : Nat) = 4 * 2 by rfl, mul_nsmul', h2, smul_zero]
  have hord2_ne : order2Point ≠ (0 : Ed25519Point) := by
    intro h
    have hy := congrArg Ed25519Point.y h
    simp only [order2Point, zero_y] at hy
    exact two_ne_zero_fp25519 (by linear_combination -hy)
  refine ⟨?_, ?_, ?_⟩
  · unfold Cslib.Crypto.Ed25519.verify
    simp only [length_vecToBytes, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hA_vec, htake, hdrop, decodePoint_encodePoint, decodePoint_encodePoint, hS0]
    simp only [not_le.mpr ell25519_prime.pos, ↓reduceIte]
    have h0_lt : 0 < 2 ^ 253 := by positivity
    have hk_lt : Cslib.Crypto.bytesToNatLE
        (Cslib.Crypto.SHA2.sha512Bytes
          (Cslib.Crypto.Ed25519.encodePoint order2Point ++
            Cslib.Crypto.Ed25519.encodePoint 0 ++ refToBytes M)) % ell25519 < 2 ^ 253 :=
      lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
    have hlhs := extMul8_represents (extScalarMulBits_represents h0_lt extBasePoint_represents)
    have hrhs := extAdd_represents (extMul8_represents (extOfAffine_represents order2Point))
      (extMul8_represents (extScalarMulBits_represents hk_lt (extOfAffine_represents 0)))
    rw [extEq_iff_eq hlhs hrhs, zero_smul, smul_zero, h8_ord2, smul_zero, smul_zero, add_zero]
  · have h0L : (0 : Nat) < Standards.Rfc8032.Ed25519.L := by
      rw [← ell25519_eq]; exact ell25519_prime.pos
    have hof0 : Standards.GF.ofNat? Standards.Rfc8032.Ed25519.L 0 =
        some (⟨0, h0L⟩ : Standards.GF Standards.Rfc8032.Ed25519.L) := dite_eq_left h0L
    have hval0 : Standards.GF.val (⟨0, h0L⟩ : Standards.GF Standards.Rfc8032.Ed25519.L) = 0 := rfl
    rw [ref_verify_eq]
    generalize Standards.natOfBytesLE (Standards.Rfc8032.Ed25519.SHA512 _ _).toList = k_opaque
    rw [hfirstR, hfirstS, hdecR_ref, hS0_ref, hof0, hdecA_ref]
    dsimp only
    rw [decide_eq_true_iff, hval0, ← pointToRef_basePoint, ref_mul_eq, ref_mul_eq, ref_mul_eq,
      ref_mul_eq, ref_mul_eq, ← pointToRef_add, zero_smul, smul_zero, h8_ord2, smul_zero,
      smul_zero, add_zero]
  · have h0L : (0 : Nat) < Standards.Rfc8032.Ed25519.L := by
      rw [← ell25519_eq]; exact ell25519_prime.pos
    have hof0 : Standards.GF.ofNat? Standards.Rfc8032.Ed25519.L 0 =
        some (⟨0, h0L⟩ : Standards.GF Standards.Rfc8032.Ed25519.L) := dite_eq_left h0L
    have hval0 : Standards.GF.val (⟨0, h0L⟩ : Standards.GF Standards.Rfc8032.Ed25519.L) = 0 := rfl
    rw [ref_verify_eq]
    generalize Standards.natOfBytesLE (Standards.Rfc8032.Ed25519.SHA512 _ _).toList = k_opaque
    rw [hfirstR, hfirstS, hdecR_ref, hS0_ref, hof0, hdecA_ref]
    dsimp only
    rw [decide_eq_false_iff_not, hval0, ← pointToRef_basePoint, ref_mul_eq, ref_mul_eq,
      ← pointToRef_add, zero_smul, smul_zero, add_zero]
    intro h
    exact hord2_ne (pointToRef_injective h).symm

/-! ## Section 7: Concrete Non-Vacuity Witnesses (Standard Axioms Only) -/

private theorem hash_toList_eq_of_eq {H₁ H₂ : Standards.Hash} (h : H₁ = H₂) (M : Standards.Bytes)
    (h1 : M.length < H₁.max) (h2 : M.length < H₂.max) :
    (H₁.hash M h1).toList = (H₂.hash M h2).toList := by
  cases h
  rfl

/-- Non-vacuity witness for `Ed25519.Short` and pointwise `Sha512AgreesAt` on the empty message
and RFC 8032 Section 7.1 TEST 1 private key (proving all preconditions of `keygen_equiv_at`,
`sign_equiv_at`, and `verify_cofactored_equiv_at` are satisfiable). -/
def rfc8032Test1SecretKey : Vector Standards.Byte 32 :=
  #v[0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
     0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
     0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
     0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60]

example : Standards.Rfc8032.Ed25519.Short [] := by decide

example : Sha512AgreesAt rfc8032Test1SecretKey.toList (by simp) := by
  unfold Sha512AgreesAt
  rw [hash_toList_eq_of_eq Standards.Fips180.Fast.SHA512.bytes_eq _ _
    (by simp [Standards.Fips180.Fast.SHA512.bytes])]
  decide +kernel

example :
    ∃ (sk : Vector Standards.Byte 32) (M : Standards.Bytes),
      Standards.Rfc8032.Ed25519.Short M ∧
      Sha512AgreesAt sk.toList (by simp) ∧
      bytesToRef (Cslib.Crypto.Ed25519.keygen (vecToBytes sk)) =
        (Standards.Rfc8032.Ed25519.publicKey sk).toList := by
  have hsha : Sha512AgreesAt rfc8032Test1SecretKey.toList (by simp) := by
    unfold Sha512AgreesAt
    rw [hash_toList_eq_of_eq Standards.Fips180.Fast.SHA512.bytes_eq _ _
      (by simp [Standards.Fips180.Fast.SHA512.bytes])]
    decide +kernel
  exact ⟨rfc8032Test1SecretKey, [], by decide, hsha, keygen_equiv_at rfc8032Test1SecretKey hsha⟩

end SpecEquiv.Rfc8032Ed25519
