/-
Equivalence proof between `CslibFrontier`'s ristretto255 specification
(`Cslib.Crypto.Ristretto255`, `Cslib.Crypto.Ed25519`, `Cslib.Crypto.Curve25519`)
and the reference RFC 9496 specification `Standards.Rfc9496.ristretto255`
(Copyright (c) 2026 Anthropic PBC, MIT OR CC0-1.0,
commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import Standards.Rfc9496
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SpecEquiv.Rfc9496Ristretto255

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Ristretto255
open Standards (GF)

/-! ## Byte and Little-Endian Serialization Bridge -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def byteToStd (b : Cslib.Crypto.Byte) : Standards.Byte := BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def byteFromStd (b : Standards.Byte) : Cslib.Crypto.Byte := b.toFin

/-- Convert a `List Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def bytesToStd (bs : List Cslib.Crypto.Byte) : Standards.Bytes := bs.map byteToStd

/-- Convert `Standards.Bytes` to a `List Cslib.Crypto.Byte`. -/
def bytesFromStd (bs : Standards.Bytes) : List Cslib.Crypto.Byte := bs.map byteFromStd

@[simp] theorem byteFromStd_byteToStd (b : Cslib.Crypto.Byte) :
    byteFromStd (byteToStd b) = b := BitVec.toFin_ofFin b

@[simp] theorem byteToStd_byteFromStd (b : Standards.Byte) :
    byteToStd (byteFromStd b) = b := BitVec.ofFin_toFin b

@[simp] theorem bytesFromStd_bytesToStd (bs : List Cslib.Crypto.Byte) :
    bytesFromStd (bytesToStd bs) = bs := by
  simp [bytesFromStd, bytesToStd, Function.comp_def]

@[simp] theorem bytesToStd_bytesFromStd (bs : Standards.Bytes) :
    bytesToStd (bytesFromStd bs) = bs := by
  simp [bytesFromStd, bytesToStd, Function.comp_def]

@[simp] theorem length_bytesToStd (bs : List Cslib.Crypto.Byte) :
    (bytesToStd bs).length = bs.length := List.length_map _

@[simp] theorem length_bytesFromStd (bs : Standards.Bytes) :
    (bytesFromStd bs).length = bs.length := List.length_map _

theorem natOfBytesLE_bytesToStd (bs : List Cslib.Crypto.Byte) :
    Standards.natOfBytesLE (bytesToStd bs) = Cslib.Crypto.bytesToNatLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToStd, List.map_cons, Standards.natOfBytesLE, List.foldr_cons,
      Cslib.Crypto.bytesToNatLE_cons]
    change (byteToStd b).toNat + 256 * Standards.natOfBytesLE (bytesToStd bs) =
      b.val + 256 * Cslib.Crypto.bytesToNatLE bs
    rw [ih, byteToStd, BitVec.toNat_ofFin]

private theorem getElem_natToBytesLE : ∀ (k n i : ℕ) (hi : i < k),
    ((Cslib.Crypto.natToBytesLE k n)[i]'(by rw [length_natToBytesLE]; exact hi)).val =
      (n / 256 ^ i) % 256
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, n, 0, _ => by
    simp [Cslib.Crypto.natToBytesLE]
  | k + 1, n, i + 1, hi => by
    simp only [Cslib.Crypto.natToBytesLE, List.getElem_cons_succ]
    rw [getElem_natToBytesLE k (n / 256) i (Nat.lt_of_succ_lt_succ hi), Nat.div_div_eq_div_mul,
      Nat.pow_succ']

theorem bytesFromStd_gf_bytesLE (x : Standards.Rfc7748.F25519) :
    bytesFromStd (x.bytesLE 32).toList = Cslib.Crypto.natToBytesLE 32 x.val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < 32 := by simpa using h2
    apply Fin.ext
    rw [getElem_natToBytesLE 32 x.val i hi]
    simp only [bytesFromStd, List.getElem_map, Vector.getElem_toList, Standards.GF.bytesLE,
      Standards.bytesLE, Vector.getElem_ofFn, byteFromStd, BitVec.val_toFin,
      BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]
    rw [show (256 : ℕ) ^ i = 2 ^ (8 * i) by rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_mul]]

theorem bytesToStd_natToBytesLE (x : Standards.Rfc7748.F25519) :
    bytesToStd (Cslib.Crypto.natToBytesLE 32 x.val) = (x.bytesLE 32).toList := by
  rw [← bytesFromStd_gf_bytesLE x, bytesToStd_bytesFromStd]

/-! ## Prime Field Bridge (`F25519` ↔ `Fp25519`) and RFC 9496 Section 4.1 Constants -/

/-- Prime modulus `p = 2 ^ 255 - 19` agrees definitionally. -/
theorem p25519_eq : Standards.Rfc7748.p25519 = Curve25519.p25519 := rfl

/-- Prime subgroup order `l = 2 ^ 252 + 27742317777372353535851937790883648493` agrees
definitionally. -/
theorem order_eq : Standards.Rfc9496.ristretto255.l = Ed25519.ell25519 := rfl

/-- Map a reference field element `Standards.Rfc7748.F25519` to `Cslib.Crypto.Curve25519.Fp25519`. -/
def gfToFp (x : Standards.Rfc7748.F25519) : Fp25519 :=
  (x.val : Fp25519)

/-- Map a `Cslib.Crypto.Curve25519.Fp25519` element to `Standards.Rfc7748.F25519`. -/
def fpToGF (x : Fp25519) : Standards.Rfc7748.F25519 :=
  ⟨x.val, x.val_lt⟩

theorem gf_val_lt (x : Standards.Rfc7748.F25519) : x.val < p25519 :=
  Fin.isLt x

@[simp] theorem gfToFp_val (x : Standards.Rfc7748.F25519) : (gfToFp x).val = x.val := by
  rw [gfToFp, ZMod.val_natCast, Nat.mod_eq_of_lt (gf_val_lt x)]

theorem gfToFp_injective : Function.Injective gfToFp := by
  intro a b h
  have hv : a.val = b.val := by
    have := congrArg ZMod.val h
    simpa [gfToFp_val] using this
  exact Fin.ext hv

@[simp] theorem gfToFp_fpToGF (x : Fp25519) : gfToFp (fpToGF x) = x := by
  rw [gfToFp]
  exact ZMod.natCast_zmod_val x

@[simp] theorem fpToGF_gfToFp (x : Standards.Rfc7748.F25519) : fpToGF (gfToFp x) = x := by
  apply Fin.ext
  exact gfToFp_val x

theorem nat_eq_gf_val_of_cast_eq {a : ℕ} {x : Standards.Rfc7748.F25519}
    (ha : a < p25519) (h : (a : Fp25519) = gfToFp x) :
    a = x.val := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, gfToFp_val] at hv

@[simp] theorem gfToFp_ofNat (n : ℕ) :
    gfToFp (GF.ofNat Standards.Rfc7748.p25519 n) = (n : Fp25519) := by
  change (((Fin.ofNat Standards.Rfc7748.p25519 n).val : ℕ) : Fp25519) = (n : Fp25519)
  rw [Fin.val_ofNat]
  exact ZMod.natCast_mod n p25519

@[simp] theorem gfToFp_zero : gfToFp (0 : Standards.Rfc7748.F25519) = 0 := by
  change gfToFp (GF.ofNat Standards.Rfc7748.p25519 0) = 0
  rw [gfToFp_ofNat, Nat.cast_zero]

@[simp] theorem gfToFp_one : gfToFp (1 : Standards.Rfc7748.F25519) = 1 := by
  change gfToFp (GF.ofNat Standards.Rfc7748.p25519 1) = 1
  rw [gfToFp_ofNat, Nat.cast_one]

@[simp] theorem gfToFp_ofNat_lit (n : ℕ) :
    gfToFp (OfNat.ofNat n : Standards.Rfc7748.F25519) = (n : Fp25519) :=
  gfToFp_ofNat n

@[simp] theorem gfToFp_add (a b : Standards.Rfc7748.F25519) :
    gfToFp (a + b) = gfToFp a + gfToFp b := by
  let a' : Fin Standards.Rfc7748.p25519 := a
  let b' : Fin Standards.Rfc7748.p25519 := b
  change (((a' + b').val : ℕ) : Fp25519) = (a'.val : Fp25519) + (b'.val : Fp25519)
  rw [Fin.val_add]
  exact (ZMod.natCast_mod (a'.val + b'.val) p25519).trans (Nat.cast_add a'.val b'.val)

@[simp] theorem gfToFp_sub (a b : Standards.Rfc7748.F25519) :
    gfToFp (a - b) = gfToFp a - gfToFp b := by
  let a' : Fin Standards.Rfc7748.p25519 := a
  let b' : Fin Standards.Rfc7748.p25519 := b
  change (((a' - b').val : ℕ) : Fp25519) = (a'.val : Fp25519) - (b'.val : Fp25519)
  rw [Fin.val_sub]
  change (((p25519 - b'.val + a'.val) % p25519 : ℕ) : Fp25519) = (a'.val : Fp25519) - (b'.val : Fp25519)
  have hb : b'.val ≤ p25519 := Nat.le_of_lt b'.isLt
  have hcast : (((p25519 - b'.val + a'.val) % p25519 : ℕ) : Fp25519) =
      ((p25519 - b'.val + a'.val : ℕ) : Fp25519) := ZMod.natCast_mod _ p25519
  rw [hcast, Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self]
  ring

@[simp] theorem gfToFp_neg (a : Standards.Rfc7748.F25519) :
    gfToFp (-a) = -gfToFp a := by
  change gfToFp (0 - a) = -gfToFp a
  rw [gfToFp_sub, gfToFp_zero, zero_sub]

@[simp] theorem gfToFp_mul (a b : Standards.Rfc7748.F25519) :
    gfToFp (a * b) = gfToFp a * gfToFp b := by
  let a' : Fin Standards.Rfc7748.p25519 := a
  let b' : Fin Standards.Rfc7748.p25519 := b
  change (((a' * b').val : ℕ) : Fp25519) = (a'.val : Fp25519) * (b'.val : Fp25519)
  rw [Fin.val_mul]
  exact (ZMod.natCast_mod (a'.val * b'.val) p25519).trans (Nat.cast_mul a'.val b'.val)

private theorem gfToFp_iterate_mul (a : Standards.Rfc7748.F25519) :
    ∀ k : ℕ, gfToFp (Standards.iterate (· * ·) 1 a k) = (gfToFp a) ^ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold Standards.iterate
    split_ifs with hk0 heven
    · subst hk0
      simp
    · have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      rw [gfToFp_mul, ih (k / 2) hlt, ← pow_add, show k / 2 + k / 2 = k by omega]
    · have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      rw [gfToFp_mul, gfToFp_mul, ih (k / 2) hlt, ← pow_add, ← pow_succ,
        show k / 2 + k / 2 + 1 = k by omega]

@[simp] theorem gfToFp_pow (a : Standards.Rfc7748.F25519) (k : ℕ) :
    gfToFp (a ^ k) = (gfToFp a) ^ k :=
  gfToFp_iterate_mul a k

/-- RFC 9496 Section 4.1 constant `D` agrees with `Cslib.Crypto.Ed25519.d25519`. -/
theorem const_D_eq : gfToFp Standards.Rfc9496.ristretto255.D = Ed25519.d25519 := by
  change gfToFp (GF.ofNat _ Ed25519.d25519Nat) = _
  rw [gfToFp_ofNat]
  rfl

/-- RFC 9496 Section 4.1 constant `SQRT_M1` agrees with `Cslib.Crypto.Ed25519.sqrtMinusOne`. -/
theorem const_SQRT_M1_eq :
    gfToFp Standards.Rfc9496.ristretto255.SQRT_M1 = Ed25519.sqrtMinusOne := by
  change gfToFp (GF.ofNat _ Ed25519.sqrtMinusOneNat) = _
  rw [gfToFp_ofNat]
  rfl

/-- RFC 9496 Section 4.1 constant `INVSQRT_A_MINUS_D` agrees with
`Cslib.Crypto.Ristretto255.invSqrtAMinusD`. -/
theorem const_INVSQRT_A_MINUS_D_eq :
    gfToFp Standards.Rfc9496.ristretto255.INVSQRT_A_MINUS_D = Ristretto255.invSqrtAMinusD := by
  change gfToFp (GF.ofNat _ Ristretto255.invSqrtAMinusDNat) = _
  rw [gfToFp_ofNat]
  rfl

/-- RFC 9496 Section 4 base point coordinates agree with `Cslib.Crypto.Ed25519.basePoint`. -/
theorem const_basePoint_eq :
    gfToFp Standards.Rfc7748.edwards25519.P.1 = Ed25519.basePoint.x ∧
      gfToFp Standards.Rfc7748.edwards25519.P.2 = Ed25519.basePoint.y := by
  constructor
  · change gfToFp (GF.ofNat _ Ed25519.basePointXNat) = _
    rw [gfToFp_ofNat]
    rfl
  · change gfToFp (GF.ofNat _ Ed25519.basePointYNat) = _
    rw [gfToFp_ofNat]
    rfl

/-! ## RFC 9496 Section 2 Helper Functions (`IS_NEGATIVE`, `CT_EQ`, `CT_SELECT`, `CT_ABS`) -/

/-- `Standards.Rfc9496.IS_NEGATIVE` agrees unconditionally with `Cslib.Crypto.Ristretto255.isNeg`. -/
theorem isNegative_eq (e : Standards.Rfc7748.F25519) :
    Standards.Rfc9496.IS_NEGATIVE e = Ristretto255.isNeg (gfToFp e) := by
  simp [Standards.Rfc9496.IS_NEGATIVE, Ristretto255.isNeg, gfToFp_val, beq_eq_decide]

theorem ctEq_eq (u v : Standards.Rfc7748.F25519) :
    Standards.Rfc9496.CT_EQ u v = decide (gfToFp u = gfToFp v) := by
  simp only [Standards.Rfc9496.CT_EQ, decide_eq_decide]
  exact ⟨fun h => congrArg gfToFp h, fun h => gfToFp_injective h⟩

private theorem ctEq_eq_beq_of_cast {a b : ℕ} {u v : Standards.Rfc7748.F25519}
    (ha : a < p25519) (hb : b < p25519)
    (hu : (a : Fp25519) = gfToFp u) (hv : (b : Fp25519) = gfToFp v) :
    Standards.Rfc9496.CT_EQ u v = (a == b) := by
  rw [ctEq_eq, ← hu, ← hv, beq_eq_decide, decide_eq_decide, natCast_fp25519_eq_iff,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ctAbs_gf_eq (e : Standards.Rfc7748.F25519) :
    (Standards.Rfc9496.CT_ABS e).val = Ristretto255.fpAbsNat e.val := by
  unfold Standards.Rfc9496.CT_ABS Standards.Rfc9496.IS_NEGATIVE Ristretto255.fpAbsNat
  rw [Nat.mod_eq_of_lt (gf_val_lt e)]
  by_cases hodd : e.val % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte]
    symm
    apply nat_eq_gf_val_of_cast_eq (fpSub_lt 0 e.val)
    rw [natCast_fpSub, Nat.cast_zero, zero_sub, gfToFp_neg, gfToFp]
  · simp [hodd]

/-- `Standards.Rfc9496.CT_ABS` agrees unconditionally with `Cslib.Crypto.Ristretto255.fpAbsNat`. -/
theorem ctAbs_eq (u : ℕ) :
    (Standards.Rfc9496.CT_ABS (GF.ofNat Standards.Rfc7748.p25519 u)).val =
      Ristretto255.fpAbsNat u := by
  rw [ctAbs_gf_eq]
  unfold Ristretto255.fpAbsNat
  have hval : (GF.ofNat Standards.Rfc7748.p25519 u).val = u % p25519 :=
    Fin.val_ofNat Standards.Rfc7748.p25519 u
  rw [hval, Nat.mod_mod]

/-! ## RFC 9496 Section 4.2 `SQRT_RATIO_M1` Equivalence -/

/-- Unconditional equivalence of RFC 9496 Section 4.2 `SQRT_RATIO_M1` and
`Cslib.Crypto.Ristretto255.sqrtRatioM1Nat` for all natural inputs `u, v : ℕ`. -/
theorem sqrtRatioM1_eq (u v : ℕ) :
    let std := Standards.Rfc9496.ristretto255.SQRT_RATIO_M1
      (GF.ofNat Standards.Rfc7748.p25519 u)
      (GF.ofNat Standards.Rfc7748.p25519 v)
    let ours := Ristretto255.sqrtRatioM1Nat u v
    std.1 = ours.1 ∧ std.2.val = ours.2 := by
  set uS : Standards.Rfc7748.F25519 := GF.ofNat Standards.Rfc7748.p25519 u
  set vS : Standards.Rfc7748.F25519 := GF.ofNat Standards.Rfc7748.p25519 v
  set uMod := u % p25519
  set vMod := v % p25519
  set v3 := fpMul (fpSq vMod) vMod
  set v7 := fpMul (fpMul v3 v3) vMod
  set rO := fpMul (fpMul uMod v3) (fpPow (fpMul uMod v7) decodeExp)
  set chkO := fpMul vMod (fpSq rO)
  set rS : Standards.Rfc7748.F25519 :=
    (uS * vS ^ 3) * (uS * vS ^ 7) ^ ((Standards.Rfc7748.p25519 - 5) / 8)
  set chkS : Standards.Rfc7748.F25519 := vS * rS ^ 2
  have hu : (uMod : Fp25519) = gfToFp uS := by
    simp only [uMod, uS, ZMod.natCast_mod, gfToFp_ofNat]
  have hv : (vMod : Fp25519) = gfToFp vS := by
    simp only [vMod, vS, ZMod.natCast_mod, gfToFp_ofNat]
  have hv3 : (v3 : Fp25519) = (gfToFp vS) ^ 3 := by
    simp only [v3, natCast_fpMul, natCast_fpSq, hv]; ring
  have hv7 : (v7 : Fp25519) = (gfToFp vS) ^ 7 := by
    simp only [v7, natCast_fpMul, hv3, hv]; ring
  have hr : (rO : Fp25519) = gfToFp rS := by
    simp only [rO, rS, natCast_fpMul, natCast_fpPow, gfToFp_mul, gfToFp_pow, hu, hv3, hv7,
      decodeExp, p25519_eq]
  have hchk : (chkO : Fp25519) = gfToFp chkS := by
    simp only [chkO, chkS, natCast_fpMul, natCast_fpSq, gfToFp_mul, gfToFp_pow, hv, hr]
  have hnu : ((fpSub 0 uMod : ℕ) : Fp25519) = gfToFp (-uS) := by
    rw [natCast_fpSub, Nat.cast_zero, zero_sub, hu, gfToFp_neg]
  have hnui : ((fpMul (fpSub 0 uMod) sqrtMinusOneNat : ℕ) : Fp25519) =
      gfToFp (-uS * Standards.Rfc9496.ristretto255.SQRT_M1) := by
    rw [natCast_fpMul, hnu, gfToFp_mul, const_SQRT_M1_eq]
    rfl
  have h1 : Standards.Rfc9496.CT_EQ chkS uS = (chkO == uMod) :=
    ctEq_eq_beq_of_cast (fpMul_lt _ _) (Nat.mod_lt _ p25519_pos) hchk hu
  have h2 : Standards.Rfc9496.CT_EQ chkS (-uS) = (chkO == fpSub 0 uMod) :=
    ctEq_eq_beq_of_cast (fpMul_lt _ _) (fpSub_lt _ _) hchk hnu
  have h3 : Standards.Rfc9496.CT_EQ chkS (-uS * Standards.Rfc9496.ristretto255.SQRT_M1) =
      (chkO == fpMul (fpSub 0 uMod) sqrtMinusOneNat) :=
    ctEq_eq_beq_of_cast (fpMul_lt _ _) (fpMul_lt _ _) hchk hnui
  have hstd_eq : Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 uS vS =
      (Standards.Rfc9496.CT_EQ chkS uS || Standards.Rfc9496.CT_EQ chkS (-uS),
       Standards.Rfc9496.CT_ABS
        (if Standards.Rfc9496.CT_EQ chkS (-uS) ||
            Standards.Rfc9496.CT_EQ chkS (-uS * Standards.Rfc9496.ristretto255.SQRT_M1)
          then Standards.Rfc9496.ristretto255.SQRT_M1 * rS
          else rS)) := rfl
  have hours_eq : Ristretto255.sqrtRatioM1Nat u v =
      ((chkO == uMod) || (chkO == fpSub 0 uMod),
       fpAbsNat (if (chkO == fpSub 0 uMod) || (chkO == fpMul (fpSub 0 uMod) sqrtMinusOneNat)
          then fpMul sqrtMinusOneNat rO
          else rO)) := rfl
  rw [hstd_eq, hours_eq]
  dsimp only
  rw [h1, h2, h3]
  refine ⟨rfl, ?_⟩
  rw [ctAbs_gf_eq]
  split_ifs
  · have hrp : ((fpMul sqrtMinusOneNat rO : ℕ) : Fp25519) =
        gfToFp (Standards.Rfc9496.ristretto255.SQRT_M1 * rS) := by
      rw [natCast_fpMul, hr, show (sqrtMinusOneNat : Fp25519) =
        gfToFp Standards.Rfc9496.ristretto255.SQRT_M1 from const_SQRT_M1_eq.symm]
      exact (gfToFp_mul _ _).symm
    exact congrArg fpAbsNat (nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hrp).symm
  · exact congrArg fpAbsNat (nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hr).symm

/-- Field-level corollary of `sqrtRatioM1_eq`. -/
theorem sqrtRatioM1_gf_eq (u v : Standards.Rfc7748.F25519) :
    (Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 u v).1 =
      (Ristretto255.sqrtRatioM1Nat u.val v.val).1 ∧
    (Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 u v).2.val =
      (Ristretto255.sqrtRatioM1Nat u.val v.val).2 := by
  have hu : GF.ofNat Standards.Rfc7748.p25519 u.val = u := by
    apply gfToFp_injective
    rw [gfToFp_ofNat, gfToFp]
  have hv : GF.ofNat Standards.Rfc7748.p25519 v.val = v := by
    apply gfToFp_injective
    rw [gfToFp_ofNat, gfToFp]
  simpa only [hu, hv] using sqrtRatioM1_eq u.val v.val

/-! ## Extended-Coordinate Representation Bridge -/

/-- Forget field typing on a `Standards.Rfc9496.ristretto255.Element` to obtain an
`Cslib.Crypto.Ed25519.ExtPoint`. -/
def extFromStd (E : Standards.Rfc9496.ristretto255.Element) : ExtPoint :=
  ⟨E.x.val, E.y.val, E.z.val, E.t.val⟩

/-- Reduce a `Cslib.Crypto.Ed25519.ExtPoint` modulo `p25519` into a
`Standards.Rfc9496.ristretto255.Element`. -/
def extToStd (E : ExtPoint) : Standards.Rfc9496.ristretto255.Element :=
  ⟨GF.ofNat Standards.Rfc7748.p25519 E.X,
   GF.ofNat Standards.Rfc7748.p25519 E.Y,
   GF.ofNat Standards.Rfc7748.p25519 E.Z,
   GF.ofNat Standards.Rfc7748.p25519 E.T⟩

/-- A `Standards` extended point `E` represents an affine `Ed25519Point` `P`. -/
def StdRepresentsAffine (E : Standards.Rfc9496.ristretto255.Element) (P : Ed25519Point) : Prop :=
  (extFromStd E).Represents P

/-- RFC 9496 Section 8 validity invariant paired with quotient projection: a `Standards` extended
point `E` represents the `RistrettoPoint` `x` iff it is an extended representation of some point
`P ∈ evenSubgroup` whose quotient class is `x`. -/
def StdRepresents (E : Standards.Rfc9496.ristretto255.Element) (x : RistrettoPoint) : Prop :=
  ∃ P : evenSubgroup, StdRepresentsAffine E P.val ∧ quotientMk P = x

private theorem stdRepresents_unique {E : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint} (h₁ : StdRepresents E x₁) (h₂ : StdRepresents E x₂) :
    x₁ = x₂ := by
  rcases h₁ with ⟨P₁, ⟨hZ₁, hX₁, hY₁, _⟩, rfl⟩
  rcases h₂ with ⟨P₂, ⟨_, hX₂, hY₂, _⟩, rfl⟩
  have hP : P₁ = P₂ := Subtype.ext (Ed25519Point.ext
    (mul_right_cancel₀ hZ₁ (hX₁.symm.trans hX₂))
    (mul_right_cancel₀ hZ₁ (hY₁.symm.trans hY₂)))
  rw [hP]

/-! ## RFC 9496 Section 4.3.2 `Encode` Equivalence -/

/-- Unconditional extended-coordinate equivalence between `Standards.Rfc9496.ristretto255.Encode`
and `Cslib.Crypto.Ristretto255.encodeExtNat` for EVERY `E : Extended F25519` (no validity
precondition required). -/
theorem encode_ext_eq (E : Standards.Rfc9496.ristretto255.Element) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode E).toList =
      natToBytesLE 32 (encodeExtNat (extFromStd E)) := by
  rcases E with ⟨x0, y0, z0, t0⟩
  set u1S := (z0 + y0) * (z0 - y0)
  set u2S := x0 * y0
  set invS := (Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1 (u1S * u2S ^ 2)).2
  set den1S := invS * u1S
  set den2S := invS * u2S
  set zInvS := den1S * den2S * t0
  set ix0S := x0 * Standards.Rfc9496.ristretto255.SQRT_M1
  set iy0S := y0 * Standards.Rfc9496.ristretto255.SQRT_M1
  set enchS := den1S * Standards.Rfc9496.ristretto255.INVSQRT_A_MINUS_D
  set rotS := Standards.Rfc9496.IS_NEGATIVE (t0 * zInvS)
  set xS := Standards.Rfc9496.CT_SELECT iy0S rotS x0
  set y0S := Standards.Rfc9496.CT_SELECT ix0S rotS y0
  set denInvS := Standards.Rfc9496.CT_SELECT enchS rotS den2S
  set yS := Standards.Rfc9496.CT_SELECT (-y0S) (Standards.Rfc9496.IS_NEGATIVE (xS * zInvS)) y0S
  set sS := Standards.Rfc9496.CT_ABS (denInvS * (z0 - yS))
  set u1O := fpMul (fpAdd z0.val y0.val) (fpSub z0.val y0.val)
  set u2O := fpMul x0.val y0.val
  set invO := (sqrtRatioM1Nat 1 (fpMul u1O (fpSq u2O))).2
  set den1O := fpMul invO u1O
  set den2O := fpMul invO u2O
  set zInvO := fpMul (fpMul den1O den2O) t0.val
  set ix0O := fpMul x0.val sqrtMinusOneNat
  set iy0O := fpMul y0.val sqrtMinusOneNat
  set enchO := fpMul den1O invSqrtAMinusDNat
  set rotO := fpMul t0.val zInvO % 2 == 1
  set xO := if rotO then iy0O else x0.val
  set y0O := if rotO then ix0O else y0.val
  set denInvO := if rotO then enchO else den2O
  set yO := if fpMul xO zInvO % 2 == 1 then fpSub 0 y0O else y0O
  set sO := fpAbsNat (fpMul denInvO (fpSub z0.val yO))
  have hu1 : (u1O : Fp25519) = gfToFp u1S := by
    simp only [u1O, u1S, natCast_fpMul, natCast_fpAdd, natCast_fpSub, gfToFp_mul, gfToFp_add,
      gfToFp_sub]; rfl
  have hu2 : (u2O : Fp25519) = gfToFp u2S := by
    simp only [u2O, u2S, natCast_fpMul, gfToFp_mul]; rfl
  have hu1u2 : ((fpMul u1O (fpSq u2O) : ℕ) : Fp25519) = gfToFp (u1S * u2S ^ 2) := by
    rw [natCast_fpMul, natCast_fpSq, hu1, hu2, ← gfToFp_pow, ← gfToFp_mul]
  have hu1u2_val : fpMul u1O (fpSq u2O) = (u1S * u2S ^ 2).val :=
    nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hu1u2
  have hinv_val : invO = invS.val := by
    have hsr := (sqrtRatioM1_gf_eq 1 (u1S * u2S ^ 2)).2
    have h1val : (1 : Standards.Rfc7748.F25519).val = 1 := by decide
    simpa [invO, invS, hu1u2_val, h1val] using hsr.symm
  have hinv : (invO : Fp25519) = gfToFp invS := by rw [hinv_val]; rfl
  have hden1 : (den1O : Fp25519) = gfToFp den1S := by
    simp only [den1O, den1S, natCast_fpMul, hinv, hu1, gfToFp_mul]
  have hden2 : (den2O : Fp25519) = gfToFp den2S := by
    simp only [den2O, den2S, natCast_fpMul, hinv, hu2, gfToFp_mul]
  have hzInv : (zInvO : Fp25519) = gfToFp zInvS := by
    simp only [zInvO, zInvS, natCast_fpMul, hden1, hden2, gfToFp_mul]; rfl
  have hix0 : (ix0O : Fp25519) = gfToFp ix0S := by
    simp only [ix0O, ix0S, natCast_fpMul, gfToFp_mul, const_SQRT_M1_eq]; rfl
  have hiy0 : (iy0O : Fp25519) = gfToFp iy0S := by
    simp only [iy0O, iy0S, natCast_fpMul, gfToFp_mul, const_SQRT_M1_eq]; rfl
  have hench : (enchO : Fp25519) = gfToFp enchS := by
    simp only [enchO, enchS, natCast_fpMul, hden1, gfToFp_mul, const_INVSQRT_A_MINUS_D_eq]; rfl
  have hrot : rotO = rotS := by
    have htz : ((fpMul t0.val zInvO : ℕ) : Fp25519) = gfToFp (t0 * zInvS) := by
      rw [natCast_fpMul, hzInv]
      exact (gfToFp_mul _ _).symm
    have hval := nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) htz
    simp [rotO, rotS, Standards.Rfc9496.IS_NEGATIVE, hval, beq_eq_decide]
  have hx : (xO : Fp25519) = gfToFp xS := by
    simp only [xO, xS, Standards.Rfc9496.CT_SELECT, hrot]
    split_ifs
    · exact hiy0
    · rfl
  have hy0 : (y0O : Fp25519) = gfToFp y0S := by
    simp only [y0O, y0S, Standards.Rfc9496.CT_SELECT, hrot]
    split_ifs
    · exact hix0
    · rfl
  have hdenInv : (denInvO : Fp25519) = gfToFp denInvS := by
    simp only [denInvO, denInvS, Standards.Rfc9496.CT_SELECT, hrot]
    split_ifs
    · exact hench
    · exact hden2
  have hnegx : (fpMul xO zInvO % 2 == 1) = Standards.Rfc9496.IS_NEGATIVE (xS * zInvS) := by
    have hxz : ((fpMul xO zInvO : ℕ) : Fp25519) = gfToFp (xS * zInvS) := by
      rw [natCast_fpMul, hx, hzInv]
      exact (gfToFp_mul _ _).symm
    have hval := nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hxz
    simp [Standards.Rfc9496.IS_NEGATIVE, hval, beq_eq_decide]
  have hy : (yO : Fp25519) = gfToFp yS := by
    simp only [yO, yS, Standards.Rfc9496.CT_SELECT, hnegx]
    split_ifs
    · rw [natCast_fpSub, Nat.cast_zero, zero_sub, hy0, gfToFp_neg]
    · exact hy0
  have hprod : ((fpMul denInvO (fpSub z0.val yO) : ℕ) : Fp25519) = gfToFp (denInvS * (z0 - yS)) := by
    rw [natCast_fpMul, natCast_fpSub, hdenInv, hy, gfToFp_mul, gfToFp_sub]; rfl
  have hs_eq : sO = sS.val := by
    dsimp only [sO, sS]
    rw [ctAbs_gf_eq, nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hprod]
  change bytesFromStd (sS.bytesLE 32).toList = natToBytesLE 32 sO
  rw [bytesFromStd_gf_bytesLE, hs_eq]

/-- Group-level equivalence for RFC 9496 Section 4.3.2 `Encode`: for any valid `Standards`
extended representation `E` of `x : RistrettoPoint`, `Standards.Rfc9496.ristretto255.Encode E`
produces the exact same 32-byte encoding as `Cslib.Crypto.Ristretto255.encode x`. -/
theorem encode_eq {E : Standards.Rfc9496.ristretto255.Element} {x : RistrettoPoint}
    (h : StdRepresents E x) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode E).toList = Ristretto255.encode x := by
  rcases h with ⟨P, hrep, rfl⟩
  rw [encode_ext_eq, encode_quotientMk_of_represents hrep]

/-- Dual direction of `encode_eq` returning `Standards.Bytes`. -/
theorem encode_eq_toStd {E : Standards.Rfc9496.ristretto255.Element} {x : RistrettoPoint}
    (h : StdRepresents E x) :
    (Standards.Rfc9496.ristretto255.Encode E).toList = bytesToStd (Ristretto255.encode x) := by
  rw [← encode_eq h, bytesToStd_bytesFromStd]

/-! ## RFC 9496 Section 4.3.1 `Decode` Equivalence -/

private theorem decode_core_bridge (s : Standards.Rfc7748.F25519)
    (hs_even : Standards.Rfc9496.IS_NEGATIVE s = false) :
    let ss := s ^ 2
    let u1 := 1 - ss
    let u2 := 1 + ss
    let u2_sqr := u2 ^ 2
    let v := -(Standards.Rfc9496.ristretto255.D * u1 ^ 2) - u2_sqr
    let (was_square, invsqrt) := Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1 (v * u2_sqr)
    let den_x := invsqrt * u2
    let den_y := invsqrt * den_x * v
    let x := Standards.Rfc9496.CT_ABS (2 * s * den_x)
    let y := u1 * den_y
    let t := x * y
    let r := Ristretto255.decodeCore s.val
    r.ok = !(!was_square || Standards.Rfc9496.IS_NEGATIVE t || decide (y = 0)) ∧
      r.x = x.val ∧ r.y = y.val ∧ r.t = t.val := by
  set ssS := s ^ 2
  set u1S := 1 - ssS
  set u2S := 1 + ssS
  set u2SqS := u2S ^ 2
  set vS := -(Standards.Rfc9496.ristretto255.D * u1S ^ 2) - u2SqS
  set srS := Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1 (vS * u2SqS)
  set invS := srS.2
  set denXS := invS * u2S
  set denYS := invS * denXS * vS
  set xS := Standards.Rfc9496.CT_ABS (2 * s * denXS)
  set yS := u1S * denYS
  set tS := xS * yS
  set ssO := fpSq s.val
  set u1O := fpSub 1 ssO
  set u2O := fpAdd 1 ssO
  set u2SqO := fpSq u2O
  set vO := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1O))) u2SqO
  set srO := sqrtRatioM1Nat 1 (fpMul vO u2SqO)
  set invO := srO.2
  set denXO := fpMul invO u2O
  set denYO := fpMul (fpMul invO denXO) vO
  set xO := fpAbsNat (fpMul (fpMul 2 s.val) denXO)
  set yO := fpMul u1O denYO
  set tO := fpMul xO yO
  have hss : (ssO : Fp25519) = gfToFp ssS := by
    simp only [ssO, ssS, natCast_fpSq, gfToFp_pow]; rfl
  have hu1 : (u1O : Fp25519) = gfToFp u1S := by
    simp only [u1O, u1S, natCast_fpSub, Nat.cast_one, hss, gfToFp_sub, gfToFp_one]
  have hu2 : (u2O : Fp25519) = gfToFp u2S := by
    simp only [u2O, u2S, natCast_fpAdd, Nat.cast_one, hss, gfToFp_add, gfToFp_one]
  have hu2Sq : (u2SqO : Fp25519) = gfToFp u2SqS := by
    simp only [u2SqO, u2SqS, natCast_fpSq, hu2, gfToFp_pow]
  have hv : (vO : Fp25519) = gfToFp vS := by
    simp only [vO, vS, natCast_fpSub, Nat.cast_zero, zero_sub, natCast_fpMul, natCast_fpSq,
      hu1, hu2Sq, gfToFp_sub, gfToFp_neg, gfToFp_mul, gfToFp_pow, const_D_eq]; rfl
  have hvu2 : ((fpMul vO u2SqO : ℕ) : Fp25519) = gfToFp (vS * u2SqS) := by
    rw [natCast_fpMul, hv, hu2Sq, gfToFp_mul]
  have hvu2_val : fpMul vO u2SqO = (vS * u2SqS).val :=
    nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hvu2
  have h1val : (1 : Standards.Rfc7748.F25519).val = 1 := by decide
  have hsr := sqrtRatioM1_gf_eq 1 (vS * u2SqS)
  have hwas : srO.1 = srS.1 := by simpa [srO, srS, hvu2_val, h1val] using hsr.1.symm
  have hinv_val : invO = invS.val := by simpa [invO, invS, srO, srS, hvu2_val, h1val] using hsr.2.symm
  have hinv : (invO : Fp25519) = gfToFp invS := by rw [hinv_val]; rfl
  have hdenX : (denXO : Fp25519) = gfToFp denXS := by
    simp only [denXO, denXS, natCast_fpMul, hinv, hu2, gfToFp_mul]
  have hdenY : (denYO : Fp25519) = gfToFp denYS := by
    simp only [denYO, denYS, natCast_fpMul, hinv, hdenX, hv, gfToFp_mul]
  have h2sden : ((fpMul (fpMul 2 s.val) denXO : ℕ) : Fp25519) = gfToFp (2 * s * denXS) := by
    simp only [natCast_fpMul, hdenX, gfToFp_mul]; rfl
  have hx_val : xO = xS.val := by
    dsimp only [xO, xS]
    rw [ctAbs_gf_eq, nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) h2sden]
  have hx : (xO : Fp25519) = gfToFp xS := by rw [hx_val]; rfl
  have hy : (yO : Fp25519) = gfToFp yS := by
    simp only [yO, yS, natCast_fpMul, hu1, hdenY, gfToFp_mul]
  have hy_val : yO = yS.val := nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) hy
  have ht : (tO : Fp25519) = gfToFp tS := by
    simp only [tO, tS, natCast_fpMul, hx, hy, gfToFp_mul]
  have ht_val : tO = tS.val := nat_eq_gf_val_of_cast_eq (fpMul_lt _ _) ht
  have hs_lt : ¬ (p25519 ≤ s.val) := not_le.mpr (gf_val_lt s)
  have hs_mod : (s.val % 2 == 1) = false := by
    simpa [Standards.Rfc9496.IS_NEGATIVE, beq_eq_decide] using hs_even
  have ht_neg : (tO % 2 == 1) = Standards.Rfc9496.IS_NEGATIVE tS := by
    simp [ht_val, Standards.Rfc9496.IS_NEGATIVE, beq_eq_decide]
  have hy_zero : (yO == 0) = decide (yS = 0) := by
    have h0 : (0 : Standards.Rfc7748.F25519).val = 0 := by decide
    simp only [hy_val, beq_eq_decide, decide_eq_decide]
    exact ⟨fun h => Fin.ext (h.trans h0.symm), fun h => by rw [h, h0]⟩
  refine ⟨?_, hx_val, hy_val, ht_val⟩
  change (!(decide (p25519 ≤ s.val) || (s.val % 2 == 1) || !srO.1 || (tO % 2 == 1) || (yO == 0))) =
    !(!srS.1 || Standards.Rfc9496.IS_NEGATIVE tS || decide (yS = 0))
  rw [decide_eq_false hs_lt, hs_mod, hwas, ht_neg, hy_zero]
  simp

/-- Exact coordinate equivalence whenever `Standards.Rfc9496.ristretto255.Decode` succeeds:
`decodeCore` accepts and computes the exact same extended coordinates `(x, y, 1, t)`. -/
theorem decode_exact_coords {bs : List Cslib.Crypto.Byte}
    {E : Standards.Rfc9496.ristretto255.Element}
    (h : Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) = some E) :
    bs.length = 32 ∧
      let r := Ristretto255.decodeCore (bytesToNatLE bs)
      r.ok = true ∧ E.x.val = r.x ∧ E.y.val = r.y ∧ E.z.val = 1 ∧ E.t.val = r.t := by
  unfold Standards.Rfc9496.ristretto255.Decode at h
  rw [length_bytesToStd, natOfBytesLE_bytesToStd] at h
  by_cases hlen : bs.length = 32
  · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, Bind.bind, Option.bind] at h
    unfold Standards.GF.ofNat? at h
    by_cases hlt : bytesToNatLE bs < Standards.Rfc7748.p25519
    · simp only [hlt, ↓reduceDIte] at h
      set s : Standards.Rfc7748.F25519 := ⟨bytesToNatLE bs, hlt⟩
      change (if Standards.Rfc9496.IS_NEGATIVE s then none else _) = some E at h
      cases hneg : Standards.Rfc9496.IS_NEGATIVE s
      · rw [hneg] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hbr := decode_core_bridge s hneg
        dsimp only at h hbr
        set cond :=
          !(Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
              ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                (1 + s ^ 2) ^ 2)).1 ||
            Standards.Rfc9496.IS_NEGATIVE
              (Standards.Rfc9496.CT_ABS
                  (2 * s *
                    ((Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
                          ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                            (1 + s ^ 2) ^ 2)).2 *
                      (1 + s ^ 2))) *
                ((1 - s ^ 2) *
                  ((Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
                          ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                            (1 + s ^ 2) ^ 2)).2 *
                      ((Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
                            ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                              (1 + s ^ 2) ^ 2)).2 *
                        (1 + s ^ 2)) *
                    (-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2)))) ||
          decide
            ((1 - s ^ 2) *
                ((Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
                        ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                          (1 + s ^ 2) ^ 2)).2 *
                    ((Standards.Rfc9496.ristretto255.SQRT_RATIO_M1 1
                          ((-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2) *
                            (1 + s ^ 2) ^ 2)).2 *
                      (1 + s ^ 2)) *
                  (-(Standards.Rfc9496.ristretto255.D * (1 - s ^ 2) ^ 2) - (1 + s ^ 2) ^ 2)) =
              0)
        cases hcond : cond
        · simp only [cond, hcond, Bool.false_eq_true, ↓reduceIte, Pure.pure, Option.some.injEq] at h
          subst h
          have hok : (Ristretto255.decodeCore s.val).ok = true := by
            rw [hbr.1]
            change !cond = true
            rw [hcond]
            rfl
          exact ⟨hlen, hok, hbr.2.1.symm, hbr.2.2.1.symm,
            (by decide : (1 : Standards.Rfc7748.F25519).val = 1), hbr.2.2.2.symm⟩
        · simp only [cond, hcond, ↓reduceIte] at h
          cases h
      · rw [hneg] at h
        simp at h
    · simp [hlt] at h
  · simp [hlen] at h

/-- Unconditional rejection equivalence for RFC 9496 Section 4.3.1 `Decode`: for EVERY byte list
`bs : List Byte`, `Cslib.Crypto.Ristretto255.decode bs = none` iff
`Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) = none`. -/
theorem decode_none_iff (bs : List Cslib.Crypto.Byte) :
    Ristretto255.decode bs = none ↔
      Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) = none := by
  by_cases hlen : bs.length = 32
  · rw [decode_eq_none_iff_isElemField_false hlen, isElemField]
    unfold Standards.Rfc9496.ristretto255.Decode
    rw [length_bytesToStd, natOfBytesLE_bytesToStd]
    simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, Bind.bind, Option.bind]
    unfold Standards.GF.ofNat?
    by_cases hlt : bytesToNatLE bs < Standards.Rfc7748.p25519
    · simp only [hlt, ↓reduceDIte]
      set s : Standards.Rfc7748.F25519 := ⟨bytesToNatLE bs, hlt⟩
      change (Ristretto255.decodeCore s.val).ok = false ↔
        (if Standards.Rfc9496.IS_NEGATIVE s then none else _) = none
      cases hneg : Standards.Rfc9496.IS_NEGATIVE s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hbr := decode_core_bridge s hneg
        dsimp only at hbr ⊢
        rw [hbr.1]
        split_ifs with hfail
        · simp [hfail]
        · simp [hfail]
      · simp only [↓reduceIte, iff_true]
        have hodd : s.val % 2 = 1 := by
          simpa [Standards.Rfc9496.IS_NEGATIVE] using hneg
        simp [Ristretto255.decodeCore, hodd]
    · simp only [hlt, ↓reduceDIte, iff_true]
      have hge : p25519 ≤ bytesToNatLE bs := Nat.le_of_not_lt hlt
      simp [Ristretto255.decodeCore, hge]
  · simp [Ristretto255.decode, Standards.Rfc9496.ristretto255.Decode, hlen]

/-- Unconditional acceptance and value equivalence for RFC 9496 Section 4.3.1 `Decode`: for EVERY
byte list `bs : List Byte` and `x : RistrettoPoint`, `Cslib.Crypto.Ristretto255.decode bs = some x`
iff `Standards.Rfc9496.ristretto255.Decode (bytesToStd bs)` returns some extended point `E`
representing `x`. -/
theorem decode_some_iff (bs : List Cslib.Crypto.Byte) (x : RistrettoPoint) :
    Ristretto255.decode bs = some x ↔
      ∃ E : Standards.Rfc9496.ristretto255.Element,
        Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) = some E ∧ StdRepresents E x := by
  have hrep_of_std : ∀ {E : Standards.Rfc9496.ristretto255.Element},
      Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) = some E →
      ∃ y : RistrettoPoint, StdRepresents E y ∧ Ristretto255.encode y = bs := by
    intro E hstd
    obtain ⟨hlen, hok, hxE, hyE, hzE, htE⟩ := decode_exact_coords hstd
    obtain ⟨hs_lt, hs_even, h1ps2, heq, hsq, hy_eq, hsx, hy_ne, hPx_nn, hPxy_nn, ht_eq⟩ :=
      decodeCore_spec hok
    set s := bytesToNatLE bs
    set r := Ristretto255.decodeCore s
    let P : Ed25519Point := ⟨(r.x : Fp25519), (r.y : Fp25519), heq⟩
    let Peven : evenSubgroup := ⟨P, (mem_evenSubgroup_iff_isSquare P).mpr hsq⟩
    have hErep : StdRepresentsAffine E P := by
      simp only [StdRepresentsAffine, ExtPoint.Represents, extFromStd, hxE, hyE, hzE, htE,
        Nat.cast_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true, true_and, P]
      exact ht_eq
    have hErep' : (extFromStd E).Represents Peven.val := hErep
    refine ⟨quotientMk Peven, ⟨Peven, hErep, rfl⟩, ?_⟩
    rw [encode_quotientMk_of_represents hErep']
    have henc_val : encodeExtNat (extFromStd E) = s := by
      by_cases hs0 : s = 0
      · rw [hs0]
        exact encodeExtNat_eq_zero_of_mem_fourTorsion hErep
          ((mem_fourTorsion_iff P).mpr (Or.inl (hsx.mp (by rw [hs0]; rfl))))
      · have hs_ne : (s : Fp25519) ≠ 0 := fun h0 => hs0 (by
          have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s p25519).mp h0)
          rwa [Nat.mod_eq_of_lt hs_lt] at this)
        have hPnot4 : P ∉ fourTorsion := fun h4 =>
          ((mem_fourTorsion_iff P).mp h4).elim (fun hx0 => hs_ne (hsx.mpr hx0)) hy_ne
        have ⟨_, henc_sq⟩ := encodeExtNat_spec Peven.property hErep hPnot4
          (Or.inl (mul_comm _ _)) hPx_nn hPxy_nn
        have h1py_eq : (1 - P.y) / (1 + P.y) = (s : Fp25519) ^ 2 := by
          change (1 - (r.y : Fp25519)) / (1 + (r.y : Fp25519)) = _
          rw [hy_eq]
          field_simp [h1ps2]
          rw [show 1 + (s : Fp25519) ^ 2 + (1 - (s : Fp25519) ^ 2) = 2 by ring,
            div_eq_iff two_ne_zero_fp25519]
          ring
        have hs_nn : isNeg (s : Fp25519) = false := by
          simp only [isNeg_natCast_of_lt hs_lt, hs_even]
          decide
        have hcast_eq : (encodeExtNat (extFromStd E) : Fp25519) = (s : Fp25519) :=
          eq_of_sq_eq_of_isNeg_false (henc_sq.trans h1py_eq) (isNeg_natCast_fpAbsNat _) hs_nn
        have hmod := (natCast_fp25519_eq_iff _ _).mp hcast_eq
        rwa [Nat.mod_eq_of_lt (encodeExtNat_lt _), Nat.mod_eq_of_lt hs_lt] at hmod
    rw [henc_val, ← hlen, natToBytesLE_bytesToNatLE]
  constructor
  · intro h
    cases hstd : Standards.Rfc9496.ristretto255.Decode (bytesToStd bs) with
    | none =>
      have hnone := (decode_none_iff bs).mpr hstd
      rw [h] at hnone
      cases hnone
    | some E =>
      obtain ⟨y, hrep, henc⟩ := hrep_of_std hstd
      have hxy : y = x := by
        have hdec_y : Ristretto255.decode bs = some y := by rw [← henc, decode_encode]
        rw [h] at hdec_y
        exact (Option.some.inj hdec_y).symm
      exact ⟨E, rfl, hxy ▸ hrep⟩
  · rintro ⟨E, hstd, hrep⟩
    obtain ⟨y, hrep_y, henc⟩ := hrep_of_std hstd
    have hxy : y = x := stdRepresents_unique hrep_y hrep
    rw [← hxy, ← henc, decode_encode]

/-! ## RFC 9496 Section 4.3.3 `Equals` Equivalence -/

/-- Affine-level equivalence of RFC 9496 Section 4.3.3 `Equals` and
`Cslib.Crypto.Ristretto255.RistrettoRel` for any extended representations of affine points on
`edwards25519`. -/
theorem equals_iff_ristrettoRel {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {P Q : Ed25519Point}
    (h₁ : StdRepresentsAffine E₁ P) (h₂ : StdRepresentsAffine E₂ Q) :
    Standards.Rfc9496.ristretto255.Equals E₁ E₂ = true ↔ RistrettoRel P Q := by
  rcases E₁ with ⟨x1, y1, z1, t1⟩
  rcases E₂ with ⟨x2, y2, z2, t2⟩
  rcases h₁ with ⟨hZ1, hX1, hY1, _⟩
  rcases h₂ with ⟨hZ2, hX2, hY2, _⟩
  change gfToFp z1 ≠ 0 at hZ1
  change gfToFp x1 = P.x * gfToFp z1 at hX1
  change gfToFp y1 = P.y * gfToFp z1 at hY1
  change gfToFp z2 ≠ 0 at hZ2
  change gfToFp x2 = Q.x * gfToFp z2 at hX2
  change gfToFp y2 = Q.y * gfToFp z2 at hY2
  have hZ12 : gfToFp z1 * gfToFp z2 ≠ 0 := mul_ne_zero hZ1 hZ2
  simp only [Standards.Rfc9496.ristretto255.Equals, Bool.or_eq_true, ctEq_eq, decide_eq_true_eq,
    gfToFp_mul, hX1, hY1, hX2, hY2, RistrettoRel]
  constructor
  · rintro (h | h)
    · left
      exact mul_right_cancel₀ hZ12 (by linear_combination h)
    · right
      exact mul_right_cancel₀ hZ12 (by linear_combination h)
  · rintro (h | h)
    · left
      linear_combination gfToFp z1 * gfToFp z2 * h
    · right
      linear_combination gfToFp z1 * gfToFp z2 * h

/-- Group-level equivalence of RFC 9496 Section 4.3.3 `Equals` and equality in `RistrettoPoint`. -/
theorem equals_eq {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    Standards.Rfc9496.ristretto255.Equals E₁ E₂ = true ↔ x₁ = x₂ := by
  rcases h₁ with ⟨P, hP, rfl⟩
  rcases h₂ with ⟨Q, hQ, rfl⟩
  rw [equals_iff_ristrettoRel hP hQ, ← quotientMk_eq_iff_ristrettoRel]

/-! ## RFC 9496 Section 4 Group Operations Equivalence -/

/-- `Standards.Rfc9496.ristretto255.identity` represents `0 : RistrettoPoint`. -/
theorem represents_identity :
    StdRepresents Standards.Rfc9496.ristretto255.identity 0 := by
  refine ⟨0, ?_, map_zero _⟩
  simp only [StdRepresentsAffine, ExtPoint.Represents, extFromStd,
    Standards.Rfc9496.ristretto255.identity, Standards.Extended.ofAffine]
  have h0 : (0 : Standards.Rfc7748.F25519).val = 0 := by decide
  have h1 : (1 : Standards.Rfc7748.F25519).val = 1 := by decide
  have h01 : ((0 : Standards.Rfc7748.F25519) * 1).val = 0 := by decide
  simp [h0, h1, h01]

/-- `Standards.Rfc9496.ristretto255.generator` represents `Cslib.Crypto.Ristretto255.generator`. -/
theorem represents_generator :
    StdRepresents Standards.Rfc9496.ristretto255.generator Ristretto255.generator := by
  refine ⟨⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩, ?_, rfl⟩
  obtain ⟨hx, hy⟩ := const_basePoint_eq
  have h1 : (1 : Standards.Rfc7748.F25519).val = 1 := by decide
  simp only [StdRepresentsAffine, ExtPoint.Represents, extFromStd,
    Standards.Rfc9496.ristretto255.generator, Standards.Extended.ofAffine, h1,
    Nat.cast_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true, true_and]
  refine ⟨hx, hy, ?_⟩
  change gfToFp (Standards.Rfc7748.edwards25519.P.1 * Standards.Rfc7748.edwards25519.P.2) =
    Ed25519.basePoint.x * Ed25519.basePoint.y
  rw [gfToFp_mul, hx, hy]

private theorem representsAffine_add {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {P Q : Ed25519Point}
    (h₁ : StdRepresentsAffine E₁ P) (h₂ : StdRepresentsAffine E₂ Q) :
    StdRepresentsAffine (Standards.Rfc9496.ristretto255.add E₁ E₂) (P + Q) := by
  rcases h₁ with ⟨hZ1, hX1, hY1, hT1⟩
  rcases h₂ with ⟨hZ2, hX2, hY2, hT2⟩
  change gfToFp E₁.z ≠ 0 at hZ1
  change gfToFp E₁.x = P.x * gfToFp E₁.z at hX1
  change gfToFp E₁.y = P.y * gfToFp E₁.z at hY1
  change gfToFp E₁.t = P.x * P.y * gfToFp E₁.z at hT1
  change gfToFp E₂.z ≠ 0 at hZ2
  change gfToFp E₂.x = Q.x * gfToFp E₂.z at hX2
  change gfToFp E₂.y = Q.y * gfToFp E₂.z at hY2
  change gfToFp E₂.t = Q.x * Q.y * gfToFp E₂.z at hT2
  have hden := Ed25519.denom_ne_zero P Q
  set a : Fp25519 := P.x * Q.y + Q.x * P.y
  set b : Fp25519 := P.y * Q.y + P.x * Q.x
  set c : Fp25519 := d25519 * P.x * Q.x * P.y * Q.y
  set z : Fp25519 := gfToFp E₁.z * gfToFp E₂.z
  have hz : z ≠ 0 := mul_ne_zero hZ1 hZ2
  have ha_eq : gfToFp Standards.Rfc7748.edwards25519.a = (-1 : Fp25519) := by
    change gfToFp (-1 : Standards.Rfc7748.F25519) = -1
    simp
  have hd_eq : gfToFp Standards.Rfc7748.edwards25519.d = d25519 := const_D_eq
  set eS := E₁.x * E₂.y + E₂.x * E₁.y
  set fS := E₁.z * E₂.z - Standards.Rfc7748.edwards25519.d * E₁.t * E₂.t
  set gS := E₁.z * E₂.z + Standards.Rfc7748.edwards25519.d * E₁.t * E₂.t
  set hS := E₁.y * E₂.y - Standards.Rfc7748.edwards25519.a * E₁.x * E₂.x
  have he : gfToFp eS = a * z := by
    simp only [eS, gfToFp_add, gfToFp_mul, hX1, hY1, hX2, hY2, a, z]; ring
  have hf : gfToFp fS = (1 - c) * z := by
    simp only [fS, gfToFp_sub, gfToFp_mul, hd_eq, hT1, hT2, c, z]; ring
  have hg : gfToFp gS = (1 + c) * z := by
    simp only [gS, gfToFp_add, gfToFp_mul, hd_eq, hT1, hT2, c, z]; ring
  have hh : gfToFp hS = b * z := by
    simp only [hS, gfToFp_sub, gfToFp_mul, ha_eq, hX1, hY1, hX2, hY2, b, z]; ring
  have hf_ne : (1 - c) * z ≠ 0 := mul_ne_zero hden.2 hz
  have hg_ne : (1 + c) * z ≠ 0 := mul_ne_zero hden.1 hz
  change gfToFp (fS * gS) ≠ 0 ∧
    gfToFp (eS * fS) = (P + Q).x * gfToFp (fS * gS) ∧
    gfToFp (gS * hS) = (P + Q).y * gfToFp (fS * gS) ∧
    gfToFp (eS * hS) = (P + Q).x * (P + Q).y * gfToFp (fS * gS)
  simp only [gfToFp_mul, he, hf, hg, hh, Ed25519.add_x, Ed25519.add_y]
  refine ⟨mul_ne_zero hf_ne hg_ne, ?_, ?_, ?_⟩
  · change a * z * ((1 - c) * z) = a / (1 + c) * ((1 - c) * z * ((1 + c) * z))
    rw [div_mul_eq_mul_div, eq_div_iff hden.1]
    ring
  · change (1 + c) * z * (b * z) = b / (1 - c) * ((1 - c) * z * ((1 + c) * z))
    rw [div_mul_eq_mul_div, eq_div_iff hden.2]
    ring
  · change a * z * (b * z) = a / (1 + c) * (b / (1 - c)) * ((1 - c) * z * ((1 + c) * z))
    rw [div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden.1 hden.2)]
    ring

/-- `Standards.Rfc9496.ristretto255.add` agrees with `RistrettoPoint` addition. -/
theorem represents_add {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    StdRepresents (Standards.Rfc9496.ristretto255.add E₁ E₂) (x₁ + x₂) := by
  rcases h₁ with ⟨P, hP, rfl⟩
  rcases h₂ with ⟨Q, hQ, rfl⟩
  exact ⟨P + Q, representsAffine_add hP hQ, map_add _ _ _⟩

/-- `Standards.Rfc9496.ristretto255.neg` agrees with `RistrettoPoint` negation. -/
theorem represents_neg {E : Standards.Rfc9496.ristretto255.Element}
    {x : RistrettoPoint} (h : StdRepresents E x) :
    StdRepresents (Standards.Rfc9496.ristretto255.neg E) (-x) := by
  rcases h with ⟨P, hP, rfl⟩
  refine ⟨-P, ?_, map_neg _ _⟩
  rcases hP with ⟨hZ, hX, hY, hT⟩
  change gfToFp E.z ≠ 0 ∧ gfToFp (-E.x) = (-P.val).x * gfToFp E.z ∧
    gfToFp E.y = (-P.val).y * gfToFp E.z ∧ gfToFp (-E.t) = (-P.val).x * (-P.val).y * gfToFp E.z
  simp only [gfToFp_neg, Ed25519.neg_x, Ed25519.neg_y, neg_mul]
  exact ⟨hZ, congrArg Neg.neg hX, hY, congrArg Neg.neg hT⟩

/-- `Standards.Rfc9496.ristretto255.sub` agrees with `RistrettoPoint` subtraction. -/
theorem represents_sub {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    StdRepresents (Standards.Rfc9496.ristretto255.sub E₁ E₂) (x₁ - x₂) := by
  rw [sub_eq_add_neg]
  exact represents_add h₁ (represents_neg h₂)

private theorem represents_iterate_add {E : Standards.Rfc9496.ristretto255.Element}
    {x : RistrettoPoint} (h : StdRepresents E x) :
    ∀ k : ℕ,
      StdRepresents
        (Standards.iterate Standards.Rfc7748.edwards25519.addExtended
          (Standards.Extended.ofAffine (0, 1)) E k)
        (k • x) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold Standards.iterate
    split_ifs with hk0 heven
    · subst hk0
      simp only [zero_nsmul]
      exact represents_identity
    · have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      have hy := ih (k / 2) hlt
      have hadd := represents_add hy hy
      have hk : (k / 2) • x + (k / 2) • x = k • x := by
        rw [← add_nsmul, show k / 2 + k / 2 = k by omega]
      rwa [hk] at hadd
    · have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      have hy := ih (k / 2) hlt
      have hadd := represents_add (represents_add hy hy) h
      have hk : (k / 2) • x + (k / 2) • x + x = k • x := by
        rw [← add_nsmul, ← succ_nsmul, show k / 2 + k / 2 + 1 = k by omega]
      rwa [hk] at hadd

/-- `Standards.Rfc9496.ristretto255.mul` agrees with `ZMod ell25519` scalar multiplication on
`RistrettoPoint`. -/
theorem represents_mul (s : GF Standards.Rfc9496.ristretto255.l)
    {E : Standards.Rfc9496.ristretto255.Element}
    {x : RistrettoPoint} (h : StdRepresents E x) :
    StdRepresents (Standards.Rfc9496.ristretto255.mul s E)
      ((s.val : ZMod ell25519) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact represents_iterate_add h s.val

/-- `Standards.Rfc9496.ristretto255.multiMul` agrees with the corresponding linear combination
in `RistrettoPoint`. -/
theorem represents_multiMul :
    ∀ (terms : List (GF Standards.Rfc9496.ristretto255.l ×
        Standards.Rfc9496.ristretto255.Element))
      (xs : List RistrettoPoint),
      List.Forall₂ (fun term x => StdRepresents term.2 x) terms xs →
      StdRepresents (Standards.Rfc9496.ristretto255.multiMul terms)
        ((terms.zip xs).foldr
          (fun ((s, _), x) acc => (s.val : ZMod ell25519) • x + acc) 0)
  | [], [], _ => represents_identity
  | (s, _) :: terms, _ :: xs, .cons hE hrest =>
    represents_add (represents_mul s hE) (represents_multiMul terms xs hrest)

/-! ## End-to-End Wire Serialization Corollaries -/

theorem encode_identity_eq :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      Standards.Rfc9496.ristretto255.identity).toList =
      Ristretto255.encode 0 :=
  encode_eq represents_identity

theorem encode_generator_eq :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      Standards.Rfc9496.ristretto255.generator).toList =
      Ristretto255.encode Ristretto255.generator :=
  encode_eq represents_generator

theorem encode_add_eq {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      (Standards.Rfc9496.ristretto255.add E₁ E₂)).toList =
      Ristretto255.encode (x₁ + x₂) :=
  encode_eq (represents_add h₁ h₂)

theorem encode_neg_eq {E : Standards.Rfc9496.ristretto255.Element}
    {x : RistrettoPoint} (h : StdRepresents E x) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      (Standards.Rfc9496.ristretto255.neg E)).toList =
      Ristretto255.encode (-x) :=
  encode_eq (represents_neg h)

theorem encode_sub_eq {E₁ E₂ : Standards.Rfc9496.ristretto255.Element}
    {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      (Standards.Rfc9496.ristretto255.sub E₁ E₂)).toList =
      Ristretto255.encode (x₁ - x₂) :=
  encode_eq (represents_sub h₁ h₂)

theorem encode_mul_eq (s : GF Standards.Rfc9496.ristretto255.l)
    {E : Standards.Rfc9496.ristretto255.Element}
    {x : RistrettoPoint} (h : StdRepresents E x) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode
      (Standards.Rfc9496.ristretto255.mul s E)).toList =
      Ristretto255.encode ((s.val : ZMod ell25519) • x) :=
  encode_eq (represents_mul s h)

/-! ## Bit-Level Codec and Word-Level Group Operations Bridge -/

private theorem bitsOfBytesLsb_natToBytesLE : ∀ (k n : ℕ),
    Standards.bitsOfBytesLsb (bytesToStd (natToBytesLE k n)) =
      Cslib.BitString.lowBits (8 * k) n
  | 0, _ => rfl
  | k + 1, n => by
    have hhead : (Standards.bitsLsb (byteToStd ⟨n % 256, Nat.mod_lt _ (by decide)⟩)).toList =
        Cslib.BitString.lowBits 8 n := by
      apply List.ext_getElem
      · simp [Cslib.BitString.length_lowBits]
      · intro i h1 h2
        have hi : i < 8 := by simpa using h1
        simp only [Vector.getElem_toList, Standards.bitsLsb, Vector.getElem_ofFn,
          Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
        change (byteToStd ⟨n % 256, Nat.mod_lt _ (by decide)⟩)[i] = n.testBit i
        rw [BitVec.getElem_eq_testBit_toNat, byteToStd, BitVec.toNat_ofFin]
        exact (Nat.testBit_mod_two_pow n 8 i).trans (by simp [hi])
    have hsplit : Cslib.BitString.lowBits (8 * (k + 1)) n =
        Cslib.BitString.lowBits 8 n ++ Cslib.BitString.lowBits (8 * k) (n / 256) := by
      apply List.ext_getElem
      · simp [Cslib.BitString.length_lowBits]; omega
      · intro i h1 _
        have hi : i < 8 * (k + 1) := by simpa [Cslib.BitString.length_lowBits] using h1
        simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
        by_cases h8 : i < 8
        · rw [List.getElem_append_left (by simp [h8])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range, List.getElem_map,
            List.getElem_range, show (256 : ℕ) = 2 ^ 8 by rfl, Nat.testBit_div_two_pow]
          congr 1
          omega
    simp only [natToBytesLE, bytesToStd, List.map_cons, Standards.bitsOfBytesLsb, List.flatMap_cons]
    change (Standards.bitsLsb (byteToStd ⟨n % 256, Nat.mod_lt _ (by decide)⟩)).toList ++
        Standards.bitsOfBytesLsb (bytesToStd (natToBytesLE k (n / 256))) =
      Cslib.BitString.lowBits (8 * (k + 1)) n
    rw [hhead, bitsOfBytesLsb_natToBytesLE k (n / 256), hsplit]

/-- Bit-level encoding equivalence: `Standards.bitsOfBytesLsb` of
`Standards.Rfc9496.ristretto255.Encode E` equals `Cslib.Crypto.Ristretto255.encodeBits x`. -/
theorem encodeBits_eq {E : Standards.Rfc9496.ristretto255.Element} {x : RistrettoPoint}
    (h : StdRepresents E x) :
    Standards.bitsOfBytesLsb (Standards.Rfc9496.ristretto255.Encode E).toList =
      Ristretto255.encodeBits x := by
  rw [encode_eq_toStd h, Ristretto255.encode, bitsOfBytesLsb_natToBytesLE 32 (encodeField x)]
  rfl

/-- Word-level addition `addBits` matches `Standards.Rfc9496.ristretto255.add` under
little-endian bit serialization. -/
theorem addBits_eq {E₁ E₂ : Standards.Rfc9496.ristretto255.Element} {x₁ x₂ : RistrettoPoint}
    (h₁ : StdRepresents E₁ x₁) (h₂ : StdRepresents E₂ x₂) :
    Ristretto255.addBits
        ((), Standards.bitsOfBytesLsb (Standards.Rfc9496.ristretto255.Encode E₁).toList,
             Standards.bitsOfBytesLsb (Standards.Rfc9496.ristretto255.Encode E₂).toList) =
      Standards.bitsOfBytesLsb
        (Standards.Rfc9496.ristretto255.Encode (Standards.Rfc9496.ristretto255.add E₁ E₂)).toList := by
  rw [encodeBits_eq h₁, encodeBits_eq h₂, addBits_encodeBits,
    encodeBits_eq (represents_add h₁ h₂)]

/-- Word-level scalar multiplication `smulBits` matches `Standards.Rfc9496.ristretto255.mul`
under little-endian bit serialization. -/
theorem smulBits_eq (s : GF Standards.Rfc9496.ristretto255.l)
    {E : Standards.Rfc9496.ristretto255.Element} {x : RistrettoPoint} (h : StdRepresents E x) :
    Ristretto255.smulBits
        ((), s.val, Standards.bitsOfBytesLsb (Standards.Rfc9496.ristretto255.Encode E).toList) =
      Standards.bitsOfBytesLsb
        (Standards.Rfc9496.ristretto255.Encode (Standards.Rfc9496.ristretto255.mul s E)).toList := by
  rw [encodeBits_eq h, smulBits_encodeBits, encodeBits_eq (represents_mul s h)]

/-- `encodeExtNat` agrees with `Standards.Rfc9496.ristretto255.Encode` on `extToStd E` even for
unreduced `ExtPoint` inputs. -/
theorem encode_extToStd_eq (E : ExtPoint) :
    bytesFromStd (Standards.Rfc9496.ristretto255.Encode (extToStd E)).toList =
      natToBytesLE 32 (encodeExtNat E) := by
  rw [encode_ext_eq]
  congr 1
  have hmod : ∀ (a : ℕ), (GF.ofNat Standards.Rfc7748.p25519 a).val = a % p25519 :=
    fun a => Fin.val_ofNat Standards.Rfc7748.p25519 a
  have hadd : ∀ a b : ℕ, fpAdd (a % p25519) (b % p25519) = fpAdd a b := fun a b => by
    simp [fpAdd, Nat.add_mod]
  have hsub : ∀ a b : ℕ, fpSub (a % p25519) (b % p25519) = fpSub a b := fun a b => by
    simp [fpSub]
  have hmul : ∀ a b : ℕ, fpMul (a % p25519) (b % p25519) = fpMul a b := fun a b => by
    simp [fpMul, Nat.mul_mod]
  have hmul_l : ∀ a b : ℕ, fpMul (a % p25519) b = fpMul a b := fun a b => by
    simp [fpMul, Nat.mul_mod]
  have hmul_r : ∀ a b : ℕ, fpMul a (b % p25519) = fpMul a b := fun a b => by
    simp [fpMul, Nat.mul_mod]
  have hsub_l : ∀ a b : ℕ, fpSub (a % p25519) b = fpSub a b := fun a b => by
    simp [fpSub]
  have hsub_r : ∀ a b : ℕ, fpSub a (b % p25519) = fpSub a b := fun a b => by
    simp [fpSub]
  dsimp only [encodeExtNat, extFromStd, extToStd]
  simp only [hmod, hadd, hsub, hmul, hmul_l, hmul_r, hsub_l]
  split_ifs <;> simp only [hsub_r]
  all_goals simp only [hmul_l] at *
  all_goals contradiction

/-! ## Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `StdRepresents` is inhabited by distinct elements (`0` and `generator`). -/
example :
    ∃ E₁ E₂ : Standards.Rfc9496.ristretto255.Element,
      ∃ x₁ x₂ : RistrettoPoint,
        StdRepresents E₁ x₁ ∧ StdRepresents E₂ x₂ ∧ x₁ ≠ x₂ :=
  ⟨Standards.Rfc9496.ristretto255.identity, Standards.Rfc9496.ristretto255.generator,
    0, Ristretto255.generator,
    represents_identity, represents_generator, Ne.symm Ristretto255.generator_ne_zero⟩

/-- Non-vacuity witness for `StdRepresentsAffine`. -/
example :
    ∃ E : Standards.Rfc9496.ristretto255.Element, ∃ P : Ed25519Point,
      StdRepresentsAffine E P :=
  let ⟨P, hP, _⟩ := represents_generator
  ⟨Standards.Rfc9496.ristretto255.generator, P.val, hP⟩

/-- Non-vacuity witness for `decode_some_iff`: all-zero 32-byte string decodes to `0`. -/
example :
    let zero32 : List Cslib.Crypto.Byte := List.replicate 32 0
    Ristretto255.decode zero32 = some 0 ∧
      ∃ E, Standards.Rfc9496.ristretto255.Decode (bytesToStd zero32) = some E ∧
        StdRepresents E 0 := by
  have hdec : Ristretto255.decode (List.replicate 32 0) = some 0 := by
    have hnat : bytesToNatLE (List.replicate 32 0) = 0 := by decide
    unfold Ristretto255.decode
    rw [List.length_replicate, hnat]
    simp
  exact ⟨hdec, (decode_some_iff _ _).mp hdec⟩

/-- Non-vacuity witness for `decode_none_iff`: odd encoding `[1, 0, ..., 0]` is rejected by both. -/
example :
    let odd32 : List Cslib.Crypto.Byte := 1 :: List.replicate 31 0
    Ristretto255.decode odd32 = none ∧
      Standards.Rfc9496.ristretto255.Decode (bytesToStd odd32) = none := by
  have hodd : bytesToNatLE (1 :: List.replicate 31 0) % 2 = 1 := by decide
  have hnone := Ristretto255.decode_none_of_odd hodd
  exact ⟨hnone, (decode_none_iff _).mp hnone⟩

/-- Non-vacuity witness for `decode_none_iff`: non-canonical `s = p25519` is rejected by both. -/
example :
    let nonCanon32 : List Cslib.Crypto.Byte := natToBytesLE 32 p25519
    Ristretto255.decode nonCanon32 = none ∧
      Standards.Rfc9496.ristretto255.Decode (bytesToStd nonCanon32) = none := by
  have hge : p25519 ≤ bytesToNatLE (natToBytesLE 32 p25519) := by
    rw [bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt (by decide : p25519 < 256 ^ 32)]
  have hnone := Ristretto255.decode_none_of_ge hge
  exact ⟨hnone, (decode_none_iff _).mp hnone⟩

end SpecEquiv.Rfc9496Ristretto255
