/-
Equivalence proofs for RFC 9380 (Hashing to Elliptic Curves, August 2023)
comparing `Cslib.Crypto.HashToCurve` against `Standards.Rfc9380`.

Upstream reference specification attribution:
`Standards.Rfc9380` and its transitive dependencies in `Standards.*` are derived from
commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (Copyright (c) 2026 Anthropic PBC,
licensed under MIT OR CC0-1.0).
-/

import CslibFrontier.Crypto.Primitives.Curves.HashToCurve
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import Mathlib.NumberTheory.LegendreSymbol.Basic
import SpecEquiv.Basic
import Standards.Rfc9380

namespace SpecEquiv.Rfc9380HashToCurve

open Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.HashToCurve
open Standards Standards.Rfc9380

/-! ## 1. Representation bridges -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

@[simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) :
    ofStdByte (toStdByte b) = b := by
  simp [toStdByte, ofStdByte]

@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) :
    toStdByte (ofStdByte b) = b := by
  simp [toStdByte, ofStdByte]

@[simp] theorem toStdByte_toNat (b : Cslib.Crypto.Byte) :
    (toStdByte b).toNat = b.val := rfl

@[simp] theorem toStdByte_zero : toStdByte (0 : Cslib.Crypto.Byte) = (0 : Standards.Byte) := rfl

theorem toStdByte_eq_cslibByteToStd (b : Cslib.Crypto.Byte) :
    toStdByte b = SpecEquiv.cslibByteToStd b :=
  BitVec.eq_of_toNat_eq rfl

@[simp] theorem toStdByte_xorByte (a b : Cslib.Crypto.Byte) :
    toStdByte (xorByte a b) = toStdByte a ^^^ toStdByte b := by
  apply BitVec.eq_of_toNat_eq
  simp [toStdByte, xorByte]

/-- Convert a `List Cslib.Crypto.Byte` to `Standards.Bytes` (`List (BitVec 8)`). -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to `List Cslib.Crypto.Byte`. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

@[simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  simp [toStdBytes, ofStdBytes, Function.comp_def]

theorem toStdBytes_eq_cslibBytesToStd (bs : List Cslib.Crypto.Byte) :
    toStdBytes bs = SpecEquiv.cslibBytesToStd bs := by
  simp [toStdBytes, SpecEquiv.cslibBytesToStd, toStdByte_eq_cslibByteToStd]

@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  simp [toStdBytes, ofStdBytes, Function.comp_def]

@[simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl

@[simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_replicate (n : ℕ) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate n b) = List.replicate n (toStdByte b) := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_take (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.take n) = (toStdBytes bs).take n := by
  simp [toStdBytes, List.map_take]

@[simp] theorem toStdBytes_drop (n : ℕ) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (bs.drop n) = (toStdBytes bs).drop n := by
  simp [toStdBytes, List.map_drop]

theorem toStdBytes_xorBytes {n : ℕ} {a b : List Cslib.Crypto.Byte}
    {va vb : Vector Standards.Byte n}
    (ha : toStdBytes a = va.toList) (hb : toStdBytes b = vb.toList) :
    toStdBytes (xorBytes a b) = (strxor va vb).toList := by
  have hla : a.length = n := by simpa using congrArg List.length ha
  have hlb : b.length = n := by simpa using congrArg List.length hb
  apply List.ext_getElem
  · simp [strxor, hla, hlb]
  · intro i hi _
    have hi' : i < n := by simpa [hla, hlb] using hi
    have hia : toStdByte (a[i]'(by omega)) = va[i]'hi' := by
      have := congrArg (·[i]?) ha
      simpa [toStdBytes, hi', hla] using this
    have hib : toStdByte (b[i]'(by omega)) = vb[i]'hi' := by
      have := congrArg (·[i]?) hb
      simpa [toStdBytes, hi', hlb] using this
    simp only [toStdBytes, xorBytes, strxor, List.getElem_map, List.getElem_zipWith,
      toStdByte_xorByte, hia, hib, Vector.getElem_toList]
    exact (Vector.getElem_zipWith (f := (· ^^^ ·)) (as := va) (bs := vb) (i := i) hi').symm

/-- The NIST P-256 base-field prime is identical in `Cslib.Crypto.P256` and `Standards.Sp800186`. -/
theorem p256P_eq_std : Cslib.Crypto.P256.p256P = Standards.Sp800186.P256.p := by
  decide +kernel

/-- Convert an element of `Fp256` (`ZMod p256P`) to `Standards.Rfc9380.P256.F` (`GF Sp800186.P256.p`). -/
def toStdFp256 (x : Fp256) : Standards.Rfc9380.P256.F :=
  ⟨x.val, p256P_eq_std ▸ x.val_lt⟩

/-- Convert `Standards.Rfc9380.P256.F` to `Fp256`. -/
def ofStdFp256 (x : Standards.Rfc9380.P256.F) : Fp256 :=
  (x.val : Fp256)

@[simp] theorem toStdFp256_val (x : Fp256) : (toStdFp256 x).val = x.val := rfl

@[simp] theorem ofStdFp256_toStdFp256 (x : Fp256) : ofStdFp256 (toStdFp256 x) = x := by
  change (x.val : Fp256) = x
  exact ZMod.natCast_zmod_val x

@[simp] theorem toStdFp256_ofStdFp256 (x : Standards.Rfc9380.P256.F) :
    toStdFp256 (ofStdFp256 x) = x := by
  apply Fin.ext
  change (ofStdFp256 x).val = x.val
  have hx : x.val < p256P := p256P_eq_std.symm ▸ x.isLt
  simp [ofStdFp256, ZMod.val_natCast_of_lt hx]

theorem toStdFp256_injective : Function.Injective toStdFp256 :=
  Function.LeftInverse.injective ofStdFp256_toStdFp256

theorem toStdFp256_eq_iff {x y : Fp256} : toStdFp256 x = toStdFp256 y ↔ x = y :=
  toStdFp256_injective.eq_iff

@[simp] theorem toStdFp256_natCast (n : ℕ) :
    toStdFp256 (n : Fp256) = Standards.GF.ofNat Standards.Sp800186.P256.p n := by
  apply Fin.ext
  change ((n : Fp256).val) = n % Standards.Sp800186.P256.p
  rw [ZMod.val_natCast, p256P_eq_std]

@[simp] theorem toStdFp256_ofNat (n : ℕ) [n.AtLeastTwo] :
    toStdFp256 (OfNat.ofNat n : Fp256) = (OfNat.ofNat n : Standards.Rfc9380.P256.F) := by
  exact toStdFp256_natCast n

@[simp] theorem toStdFp256_zero : toStdFp256 (0 : Fp256) = (0 : Standards.Rfc9380.P256.F) := by
  change toStdFp256 ((0 : ℕ) : Fp256) = Standards.GF.ofNat Standards.Sp800186.P256.p 0
  exact toStdFp256_natCast 0

@[simp] theorem toStdFp256_one : toStdFp256 (1 : Fp256) = (1 : Standards.Rfc9380.P256.F) := by
  change toStdFp256 ((1 : ℕ) : Fp256) = Standards.GF.ofNat Standards.Sp800186.P256.p 1
  exact toStdFp256_natCast 1

@[simp] theorem toStdFp256_add (x y : Fp256) :
    toStdFp256 (x + y) = toStdFp256 x + toStdFp256 y := by
  apply Fin.ext
  change (x + y).val = (x.val + y.val) % Standards.Sp800186.P256.p
  rw [ZMod.val_add]
  exact congrArg ((x.val + y.val) % ·) p256P_eq_std

@[simp] theorem toStdFp256_mul (x y : Fp256) :
    toStdFp256 (x * y) = toStdFp256 x * toStdFp256 y := by
  apply Fin.ext
  change (x * y).val = (x.val * y.val) % Standards.Sp800186.P256.p
  rw [ZMod.val_mul]
  exact congrArg ((x.val * y.val) % ·) p256P_eq_std

@[simp] theorem toStdFp256_sub (x y : Fp256) :
    toStdFp256 (x - y) = toStdFp256 x - toStdFp256 y := by
  apply Fin.ext
  change (x - y).val = (Standards.Sp800186.P256.p - y.val + x.val) % Standards.Sp800186.P256.p
  have hy : y.val < p256P := y.val_lt
  have hcast : ((p256P - y.val + x.val : ℕ) : Fp256) = x - y := by
    rw [Nat.cast_add, Nat.cast_sub hy.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, neg_add_eq_sub]
  rw [← hcast, ZMod.val_natCast]
  exact congrArg (fun m => (m - y.val + x.val) % m) p256P_eq_std

@[simp] theorem toStdFp256_neg (x : Fp256) :
    toStdFp256 (-x) = -toStdFp256 x := by
  have h : -x = 0 - x := (zero_sub x).symm
  rw [h, toStdFp256_sub, toStdFp256_zero]
  rfl

@[simp] theorem toStdFp256_pow (x : Fp256) (k : ℕ) :
    toStdFp256 (x ^ k) = toStdFp256 x ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    change toStdFp256 (x ^ k) = Standards.iterate (· * ·) 1 (toStdFp256 x) k
    rw [Standards.iterate]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp only [hk, ↓reduceIte]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      have hih := ih (k / 2) hlt
      change toStdFp256 (x ^ (k / 2)) = Standards.iterate (· * ·) 1 (toStdFp256 x) (k / 2) at hih
      rw [← hih]
      split_ifs with heven
      · have hk2 : k = k / 2 + k / 2 := by omega
        rw [← toStdFp256_mul, ← pow_add, ← hk2]
      · have hk2 : k = k / 2 + k / 2 + 1 := by omega
        rw [← toStdFp256_mul, ← toStdFp256_mul, ← pow_add, ← pow_succ, ← hk2]

@[simp] theorem toStdFp256_inv (x : Fp256) :
    toStdFp256 (x⁻¹) = (toStdFp256 x)⁻¹ := by
  change toStdFp256 (x⁻¹) = toStdFp256 x ^ (Standards.Sp800186.P256.p - 2)
  rw [← toStdFp256_pow, ← p256P_eq_std]
  by_cases hx : x = 0
  · subst hx
    have hpos : p256P - 2 ≠ 0 := by decide
    simp [zero_pow hpos]
  · rw [← Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv hx]

@[simp] theorem toStdFp256_div (x y : Fp256) :
    toStdFp256 (x / y) = toStdFp256 x / toStdFp256 y := by
  rw [div_eq_mul_inv, toStdFp256_mul, toStdFp256_inv]
  rfl

theorem toStdFp256_inv0 (x : Fp256) :
    toStdFp256 (x⁻¹) = Standards.Rfc9380.inv0 (toStdFp256 x) := by
  unfold Standards.Rfc9380.inv0
  have hq : Standards.Rfc9380.q Standards.Rfc9380.P256.F = Standards.Sp800186.P256.p := by
    simp [Standards.Rfc9380.q]
  rw [hq]
  exact toStdFp256_inv x

@[simp] theorem toStdFp256_p256A : toStdFp256 p256A = Standards.Rfc9380.P256.A := by
  change toStdFp256 (-((3 : ℕ) : Fp256)) = -(Standards.GF.ofNat Standards.Sp800186.P256.p 3)
  rw [toStdFp256_neg, toStdFp256_natCast]

@[simp] theorem toStdFp256_p256B : toStdFp256 p256B = Standards.Rfc9380.P256.B := by
  change toStdFp256 (p256BNat : Fp256) = Standards.GF.ofNat Standards.Sp800186.P256.p p256BNat
  exact toStdFp256_natCast p256BNat

@[simp] theorem toStdFp256_p256Z : toStdFp256 p256Z = Standards.Rfc9380.P256.Z := by
  change toStdFp256 (-((10 : ℕ) : Fp256)) = -(Standards.GF.ofNat Standards.Sp800186.P256.p 10)
  rw [toStdFp256_neg, toStdFp256_natCast]

/-- Convert a `P256Point` to `Standards.Rfc9380`'s `Option (P256.F × P256.F)`. -/
def toStdPoint : P256Point → Option (Standards.Rfc9380.P256.F × Standards.Rfc9380.P256.F)
  | .zero => none
  | .some x y _ => some (toStdFp256 x, toStdFp256 y)

/-- Convert an `Option P256.AffineNat` to `Option (P256.F × P256.F)`. -/
def toStdRawPoint : Option P256.AffineNat → Option (Standards.Rfc9380.P256.F × Standards.Rfc9380.P256.F)
  | none => none
  | some ⟨x, y⟩ =>
    some (Standards.GF.ofNat Standards.Sp800186.P256.p x,
          Standards.GF.ofNat Standards.Sp800186.P256.p y)

@[simp] theorem toStdRawPoint_toRaw (P : P256Point) :
    toStdRawPoint (P256.toRaw P) = toStdPoint P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp [toStdRawPoint, toStdPoint, P256.toRaw, ShortWeierstrassRaw.toRaw_some,
      ← toStdFp256_natCast]

/-! ## 2. Big-endian integer/octet codecs (`OS2IP` and `I2OSP`) -/

private theorem natOfBytesLE_append (xs ys : Standards.Bytes) :
    Standards.natOfBytesLE (xs ++ ys) =
      Standards.natOfBytesLE xs + 256 ^ xs.length * Standards.natOfBytesLE ys := by
  induction xs with
  | nil => simp [Standards.natOfBytesLE]
  | cons b xs ih =>
    simp only [List.cons_append, Standards.natOfBytesLE, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_add, Nat.mul_comm _ 256, Nat.mul_assoc]
    omega

/-- `Cslib.Crypto.os2ip` agrees identically with `Standards.Rfc8017.OS2IP`. -/
theorem os2ip_equiv (bs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.os2ip bs = Standards.Rfc8017.OS2IP (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [os2ip_cons, ih, Standards.Rfc8017.OS2IP, Standards.natOfBytesBE,
      toStdBytes_cons, List.reverse_cons, natOfBytesLE_append, List.length_reverse,
      length_toStdBytes]
    simp [Standards.natOfBytesLE, Nat.mul_comm, Nat.add_comm]

private theorem natOfBytesBE_bytesBE {n : ℕ} (x : BitVec (8 * n)) :
    Standards.natOfBytesBE (Standards.bytesBE x).toList = x.toNat := by
  rw [← Standards.natOfBitsMsb_bitsOfBytesMsb, Standards.bitsOfBytesMsb_bytesBE,
    Standards.natOfBitsMsb, Standards.bitsMsb, Vector.toList_reverse, List.reverse_reverse,
    Standards.natOfBitsLsb_bitsLsb]

/-- `Cslib.Crypto.i2osp` agrees identically with `Standards.Rfc8017.I2OSP` for all `n, len`. -/
theorem i2osp_equiv (n len : ℕ) :
    (Cslib.Crypto.i2osp len n).map toStdBytes =
      (Standards.Rfc8017.I2OSP n len).map Vector.toList := by
  by_cases hlt : n < 256 ^ len
  · have hsome : (Cslib.Crypto.i2osp len n).isSome := i2osp_isSome_iff.mpr hlt
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsome
    have hge : ¬ (n ≥ 256 ^ len) := Nat.not_le.mpr hlt
    have hlen : bs.length = len := i2osp_length hbs
    have hos_ours : Cslib.Crypto.os2ip bs = n := os2ip_i2osp hbs
    set v : Vector Standards.Byte len :=
      Standards.bytesBE (.ofNatLT n (by rw [Nat.pow_mul]; exact hlt))
    have hstd : Standards.Rfc8017.I2OSP n len = some v := by
      simp [Standards.Rfc8017.I2OSP, hge, v]
    have hos_std : Cslib.Crypto.os2ip (ofStdBytes v.toList) = n := by
      rw [os2ip_equiv, toStdBytes_ofStdBytes]
      change Standards.natOfBytesBE v.toList = n
      have hnb := natOfBytesBE_bytesBE (BitVec.ofNatLT n (by rw [Nat.pow_mul]; exact hlt))
      simpa [v] using hnb
    have hlen_std : (ofStdBytes v.toList).length = len := by
      simp [ofStdBytes]
    have heq : bs = ofStdBytes v.toList :=
      os2ip_injective_of_length_eq (hlen.trans hlen_std.symm) (hos_ours.trans hos_std.symm)
    rw [hbs, hstd]
    simp [heq]
  · have hge : 256 ^ len ≤ n := Nat.le_of_not_lt hlt
    have h1 : Cslib.Crypto.i2osp len n = none := i2osp_eq_none_iff.mpr hge
    have h2 : Standards.Rfc8017.I2OSP n len = none := by
      simp [Standards.Rfc8017.I2OSP, hge]
    rw [h1, h2]
    rfl

/-! ## 3. Oversize DST normalization (RFC 9380 Section 5.3.3) -/

/-- The 17-byte prefix `"H2C-OVERSIZE-DST-"` matches identically. -/
theorem oversizeDstPrefix_equiv :
    toStdBytes oversizeDstPrefix = Standards.Rfc9380.oversize.toList := by
  decide +kernel

/-- Hash-function agreement predicate relating a total `List Byte → List Byte` hash to a
`Standards.Hash` on all inputs strictly below `H_std.max`. -/
def HashEquiv (H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (H_std : Standards.Hash) : Prop :=
  ∀ (xs : List Cslib.Crypto.Byte) (h : xs.length < H_std.max),
    toStdBytes (H_ours xs) = (H_std (toStdBytes xs) (by simpa using h)).toList

/-- SHA-256 agreement hypothesis (decoupling RFC 9380 from FIPS 180-4 proof). -/
abbrev SHA256Equiv : Prop :=
  HashEquiv Cslib.Crypto.SHA2.sha256Bytes Standards.Fips180.SHA256.bytes

/-- SHA-512 agreement hypothesis (decoupling RFC 9380 from FIPS 180-4 proof). -/
abbrev SHA512Equiv : Prop :=
  HashEquiv Cslib.Crypto.SHA2.sha512Bytes Standards.Fips180.SHA512.bytes

/-- For oversize tags (`255 < dst.length`) within `H_std.max`, `normalizeDstXmd` matches
`Standards.Rfc9380.shortDST_xmd`. -/
theorem normalizeDstXmd_of_gt_equiv
    {H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte} {H_std : Standards.Hash}
    (hH : HashEquiv H_ours H_std)
    {dst : List Cslib.Crypto.Byte}
    (hgt : 255 < dst.length) (hmax : 17 + dst.length < H_std.max) :
    toStdBytes (normalizeDstXmd H_ours dst) =
      (Standards.Rfc9380.shortDST_xmd H_std (toStdBytes dst)
        ⟨by simpa using hgt, by simpa using hmax⟩).toList := by
  have hnotle : ¬ dst.length ≤ 255 := by omega
  simp only [normalizeDstXmd, hnotle, ↓reduceIte, Standards.Rfc9380.shortDST_xmd]
  have hlen : (oversizeDstPrefix ++ dst).length < H_std.max := by
    simp only [List.length_append, length_oversizeDstPrefix]
    exact hmax
  rw [hH (oversizeDstPrefix ++ dst) hlen]
  have harg : toStdBytes (oversizeDstPrefix ++ dst) =
      Standards.Rfc9380.oversize.toList ++ toStdBytes dst := by
    rw [toStdBytes_append, oversizeDstPrefix_equiv]
  simp only [harg]

/-- For every non-empty tag (`IsTag`) within `H_std.max`, `normalizeDstXmd` matches
`Standards.Rfc9380.DST_xmd`. -/
theorem normalizeDstXmd_equiv
    {H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte} {H_std : Standards.Hash}
    (hH : HashEquiv H_ours H_std)
    {dst : List Cslib.Crypto.Byte}
    (hpos : 0 < dst.length) (hmax : 255 < dst.length → 17 + dst.length < H_std.max) :
    toStdBytes (normalizeDstXmd H_ours dst) =
      Standards.Rfc9380.DST_xmd H_std (toStdBytes dst)
        ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hmax⟩ := by
  unfold Standards.Rfc9380.DST_xmd
  by_cases hgt : 255 < dst.length
  · have hgt' : 255 < (toStdBytes dst).length := by simpa using hgt
    rw [dite_eq_left hgt']
    exact normalizeDstXmd_of_gt_equiv hH hgt (hmax hgt)
  · have hgt' : ¬ 255 < (toStdBytes dst).length := by simpa using hgt
    rw [dite_eq_right hgt', normalizeDstXmd_of_le _ (by omega)]

/-! ## 4. `expand_message_xmd` (RFC 9380 Sections 5.3.1 & 5.3.3) -/

private theorem forIn_option_yield {α β : Type} (l : List α) (init : β)
    (f : α → β → Option (ForInStep β)) (step : β → α → β)
    (hf : ∀ a ∈ l, ∀ b, f a b = some (.yield (step b a))) :
    forIn l init f = some (l.foldl step init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, hf a List.mem_cons_self init, List.foldl_cons]
    exact ih (step init a) fun x hx => hf x (List.mem_cons_of_mem a hx)

private theorem i2osp_one_std (i : ℕ) (hi : i < 256) :
    Standards.Rfc8017.I2OSP i 1 = some #v[BitVec.ofNatLT i hi] := by
  have h1 := i2osp_equiv i 1
  have hours : Cslib.Crypto.i2osp 1 i = some [⟨i % 256, Nat.mod_lt _ (by decide)⟩] := by
    simp [Cslib.Crypto.i2osp, hi, Nat.mod_one]
  rw [hours] at h1
  cases hstd : Standards.Rfc8017.I2OSP i 1 with
  | none => simp [hstd] at h1
  | some v =>
    simp only [hstd, Option.map_some, Option.some.injEq] at h1
    congr 1
    apply Vector.toList_inj.mp
    rw [← h1]
    change [toStdByte ⟨i % 256, Nat.mod_lt _ (by decide)⟩] = [BitVec.ofNatLT i hi]
    simp only [List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    simp [toStdByte, Nat.mod_eq_of_lt hi]

private theorem os2ip_replicate_zero (n : ℕ) :
    Cslib.Crypto.os2ip (List.replicate n (0 : Cslib.Crypto.Byte)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Cslib.Crypto.os2ip_cons, ih]
    simp

private theorem i2osp_zero_std (n : ℕ) :
    Standards.Rfc8017.I2OSP 0 n = some (Vector.replicate n (0 : Standards.Byte)) := by
  have h1 := i2osp_equiv 0 n
  have hours : Cslib.Crypto.i2osp n 0 = some (List.replicate n (0 : Cslib.Crypto.Byte)) := by
    have hlen : (List.replicate n (0 : Cslib.Crypto.Byte)).length = n := List.length_replicate
    have h0 := i2osp_os2ip (List.replicate n (0 : Cslib.Crypto.Byte))
    rw [hlen, os2ip_replicate_zero n] at h0
    exact h0
  rw [hours] at h1
  cases hstd : Standards.Rfc8017.I2OSP 0 n with
  | none => simp [hstd] at h1
  | some v =>
    simp only [hstd, Option.map_some, Option.some.injEq] at h1
    congr 1
    apply Vector.toList_inj.mp
    rw [← h1]
    simp

private theorem expandXmdLoop_eq_foldl
    {H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte} {H_std : Standards.Hash}
    (hH : HashEquiv H_ours H_std)
    {ell : ℕ} (hell : ell ≤ 255)
    {b0 dstPrime : List Cslib.Crypto.Byte}
    {dstPrimeStd : Standards.Bytes} (hdstP : toStdBytes dstPrime = dstPrimeStd)
    (hbound : ∀ (i : ℕ), 2 ≤ i → i ≤ ell →
      H_std.L + 1 + dstPrimeStd.length < H_std.max)
    (step : Vector (Vector Standards.Byte H_std.L) (ell + 2) →
      {i : ℕ // 2 ≤ i ∧ i ≤ ell} → Vector (Vector Standards.Byte H_std.L) (ell + 2))
    (hstep : ∀ b (i : ℕ) (hi : 2 ≤ i ∧ i ≤ ell),
      step b ⟨i, hi⟩ =
        b.set i (H_std ((strxor b[0] b[i - 1]).toList ++ [BitVec.ofNatLT i (by omega)] ++ dstPrimeStd)
          (by have := hbound i hi.1 hi.2; simp only [List.length_append, Vector.length_toList,
                List.length_singleton]; omega)))
    (rem idx : ℕ) (hidx : 2 ≤ idx) (hend : idx + rem = ell + 1)
    (bPrev acc : List Cslib.Crypto.Byte)
    (b : Vector (Vector Standards.Byte H_std.L) (ell + 2))
    (hb0 : toStdBytes b0 = b[0].toList)
    (hbPrev : toStdBytes bPrev = (b[idx - 1]'(by omega)).toList) :
    let l : List {i : ℕ // 2 ≤ i ∧ i ≤ ell} :=
      (List.finRange rem).map fun t => ⟨idx + t.val, by omega⟩
    let b' := l.foldl step b
    (∀ j (hj : j < idx), b'[j]'(by omega) = b[j]'(by omega)) ∧
    toStdBytes (expandXmdLoop H_ours b0 dstPrime rem idx bPrev acc) =
      toStdBytes acc ++ ((List.finRange rem).map fun t => (b'[idx + t.val]'(by omega)).toList).flatten := by
  induction rem generalizing idx bPrev acc b with
  | zero =>
    simp [expandXmdLoop]
  | succ rem ih =>
    have hidx_le : idx ≤ ell := by omega
    have hidx_lt256 : idx < 256 := by omega
    set bi_ours := H_ours (xorBytes b0 bPrev ++ [⟨idx % 256, Nat.mod_lt _ (by decide)⟩] ++ dstPrime)
    set inp_ours := xorBytes b0 bPrev ++ [⟨idx % 256, Nat.mod_lt _ (by decide)⟩] ++ dstPrime
    have hxor : toStdBytes (xorBytes b0 bPrev) = (strxor b[0] (b[idx - 1]'(by omega))).toList :=
      toStdBytes_xorBytes hb0 hbPrev
    have hinp_std : toStdBytes inp_ours =
        (strxor b[0] (b[idx - 1]'(by omega))).toList ++ [BitVec.ofNatLT idx hidx_lt256] ++ dstPrimeStd := by
      simp only [inp_ours, toStdBytes_append, hxor, hdstP, toStdBytes_cons, toStdBytes_nil]
      congr 2
      simp only [List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      simp [toStdByte, Nat.mod_eq_of_lt hidx_lt256]
    have hinp_len : inp_ours.length < H_std.max := by
      have h1 := congrArg List.length hinp_std
      simp only [length_toStdBytes, List.length_append, Vector.length_toList, List.length_singleton] at h1
      rw [h1]
      exact hbound idx hidx hidx_le
    have hbi_len : ((strxor b[0] (b[idx - 1]'(by omega))).toList ++
        [BitVec.ofNatLT idx hidx_lt256] ++ dstPrimeStd).length < H_std.max := by
      have := hbound idx hidx hidx_le
      simp only [List.length_append, Vector.length_toList, List.length_singleton]
      omega
    set bi_std := H_std ((strxor b[0] (b[idx - 1]'(by omega))).toList ++
      [BitVec.ofNatLT idx hidx_lt256] ++ dstPrimeStd) hbi_len
    have hbi_eq : toStdBytes bi_ours = bi_std.toList := by
      change toStdBytes (H_ours inp_ours) = bi_std.toList
      rw [hH inp_ours hinp_len]
      congr 1
      have : H_std.hash (toStdBytes inp_ours) (by simpa using hinp_len) =
          H_std.hash ((strxor b[0] (b[idx - 1]'(by omega))).toList ++
            [BitVec.ofNatLT idx hidx_lt256] ++ dstPrimeStd) hbi_len := by
        congr 1
      exact this
    set b1 := step b ⟨idx, hidx, hidx_le⟩
    have hb1_def : b1 = b.set idx bi_std := hstep b idx ⟨hidx, hidx_le⟩
    have hb1_0 : toStdBytes b0 = b1[0].toList := by
      rw [hb1_def, Vector.getElem_set]
      simp [show idx ≠ 0 by omega, hb0]
    have hb1_idx : toStdBytes bi_ours = (b1[idx]'(by omega)).toList := by
      rw [hb1_def, Vector.getElem_set_self]
      exact hbi_eq
    have htail_list :
        ((List.finRange (rem + 1)).map fun t => (⟨idx + t.val, by omega⟩ : {i : ℕ // 2 ≤ i ∧ i ≤ ell})) =
          ⟨idx, hidx, hidx_le⟩ ::
            (List.finRange rem).map fun t => ⟨(idx + 1) + t.val, by omega⟩ := by
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      apply Subtype.ext
      dsimp
      omega
    have hih := ih (idx + 1) (by omega) (by omega) bi_ours (acc ++ bi_ours) b1 hb1_0
      (by simpa [Nat.add_sub_cancel] using hb1_idx)
    dsimp only at hih ⊢
    rw [htail_list, List.foldl_cons]
    refine ⟨?_, ?_⟩
    · intro j hj
      have h1 := hih.1 j (by omega)
      rw [h1, hb1_def, Vector.getElem_set]
      simp [show idx ≠ j by omega]
    · rw [expandXmdLoop]
      dsimp only
      rw [hih.2, toStdBytes_append, List.finRange_succ, List.map_cons, List.flatten_cons,
        List.append_assoc]
      congr 1
      have hb'_idx : (((List.finRange rem).map fun t =>
          (⟨idx + 1 + t.val, by omega⟩ : {i : ℕ // 2 ≤ i ∧ i ≤ ell})).foldl step b1)[idx]'(by omega) =
          b1[idx]'(by omega) := hih.1 idx (by omega)
      congr 1
      · change toStdBytes bi_ours =
          ((((List.finRange rem).map fun t =>
            (⟨idx + 1 + t.val, by omega⟩ : {i : ℕ // 2 ≤ i ∧ i ≤ ell})).foldl step b1)[idx + 0]'(by omega)).toList
        simp only [Nat.add_zero, hb'_idx, ← hb1_idx]
      · rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro t _
        dsimp only [Function.comp_def, Fin.val_succ]
        congr 2
        omega

private theorem flatten_vector_ofFn {α : Type} {n k : ℕ} (f : Fin n → Vector α k) :
    ((Vector.ofFn f).flatten).toList = ((List.finRange n).map fun i => (f i).toList).flatten := by
  change ((Vector.ofFn f).toArray.map Vector.toArray).flatten.toList = _
  rw [Array.toList_flatten, Array.toList_map, List.map_map]
  change ((Vector.ofFn f).toList.map (fun v => v.toList)).flatten = _
  rw [Vector.toList_ofFn, List.ofFn_eq_map, List.map_map]
  rfl

private theorem option_some_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

private theorem hash_congr (H : Standards.Hash) {a b : Standards.Bytes}
    (ha : a.length < H.max) (hb : b.length < H.max) (h : a = b) :
    H a ha = H b hb := by
  subst h; rfl

private theorem expand_xmd_forIn_eval (H_std : Standards.Hash)
    (ell : ℕ) (hell_le : ell ≤ 255)
    (b0_std : Vector Standards.Byte H_std.L) (dstPrime_std : Standards.Bytes)
    (hstep_bound : ∀ (i : ℕ), 2 ≤ i → i ≤ ell →
      H_std.L + 1 + dstPrime_std.length < H_std.max)
    (h1 : ((((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std)[0]).toList ++
      #v[(1 : Standards.Byte)].toList ++ dstPrime_std).length < H_std.max)
    (h1' : (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std).length < H_std.max)
    (h2 : ∀ (x : {i : ℕ // 2 ≤ i ∧ i ≤ ell}) (b : Vector (Vector Standards.Byte H_std.L) (ell + 2))
      (c : Vector Standards.Byte 1),
      ((strxor b[0] b[x.val - 1]).toList ++ c.toList ++ dstPrime_std).length < H_std.max)
    (step : Vector (Vector Standards.Byte H_std.L) (ell + 2) →
      {i : ℕ // 2 ≤ i ∧ i ≤ ell} → Vector (Vector Standards.Byte H_std.L) (ell + 2))
    (hstep : ∀ b i (hi : 2 ≤ i ∧ i ≤ ell),
      step b ⟨i, hi⟩ = b.set i (H_std ((strxor b[0] b[i - 1]).toList ++
        [BitVec.ofNatLT i (by omega)] ++ dstPrime_std)
        (by have := hstep_bound i hi.1 hi.2
            simp only [List.length_append, Vector.length_toList, List.length_singleton]
            omega))) :
    (forIn (m := Option) (Standards.between 2 ell)
      (((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std).set 1
        (H_std ((((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std)[0]).toList ++
          #v[(1 : Standards.Byte)].toList ++ dstPrime_std) h1))
      fun (x : {i : ℕ // 2 ≤ i ∧ i ≤ ell}) (b : Vector (Vector Standards.Byte H_std.L) (ell + 2)) =>
        (Standards.Rfc8017.I2OSP x.val 1).bind fun c =>
          some (ForInStep.yield
            (b.set x.val (H_std ((strxor b[0] b[x.val - 1]).toList ++ c.toList ++ dstPrime_std) (h2 x b c))))) =
    some ((Standards.between 2 ell).foldl step
      (((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std).set 1
        (H_std (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std) h1'))) := by
  have hb0_in : ((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std)[0] =
      b0_std := by simp
  have h1_eq :
      H_std ((((Vector.replicate (ell + 2) (Vector.replicate H_std.L (0 : Standards.Byte))).set 0 b0_std)[0]).toList ++
          #v[(1 : Standards.Byte)].toList ++ dstPrime_std) h1 =
      H_std (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std) h1' :=
    hash_congr H_std h1 h1' (by rw [hb0_in])
  rw [h1_eq]
  apply forIn_option_yield
  intro ⟨i, hi⟩ _ b
  dsimp only
  have hilt : i < 256 := by omega
  rw [i2osp_one_std i hilt, option_some_bind, hstep b i hi]
  apply congrArg (fun v => some (ForInStep.yield (b.set i v)))
  exact hash_congr H_std _ _ rfl

/-- Core equivalence for `expand_message_xmd` on short DSTs (`dst.length ≤ 255`) within `H_std.max`.
Covers both success outputs and all RFC 9380 Section 5.3.1 abort cases (`ell > 255`,
`lenInBytes > 65535`, `lenInBytes = 0`, `dst = []`). -/
theorem expandMessageXmd_equiv_short_dst
    {H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte} {H_std : Standards.Hash}
    (hH : HashEquiv H_ours H_std)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hdst : dst.length ≤ 255)
    (hmax : H_std.B + msg.length + 2 + 1 + dst.length + 1 < H_std.max) :
    (expandMessageXmd H_ours H_std.L H_std.B msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd H_std (toStdBytes msg) (toStdBytes dst) lenInBytes).map
        Vector.toList := by
  have hsizes := H_std.sizes
  have hLpos : 0 < H_std.L := hsizes.1
  have hLne : H_std.L ≠ 0 := Nat.ne_of_gt hLpos
  have : NeZero H_std.L := ⟨hLne⟩
  have hell_eq : (lenInBytes + H_std.L - 1) / H_std.L = Standards.ceilDiv lenInBytes H_std.L := by
    unfold Standards.ceilDiv
    congr 1
    omega
  unfold expandMessageXmd Standards.Rfc9380.expand_message_xmd
  dsimp only
  simp only [normalizeDstXmd_of_le _ hdst, beq_false_of_ne hLne, Bool.false_eq_true, ↓reduceIte,
    hell_eq, length_toStdBytes]
  set ell := Standards.ceilDiv lenInBytes H_std.L
  by_cases habort : ell > 255 ∨ lenInBytes > 65535 ∨ dst.length > 255
  · rw [ite_eq_left habort, ite_eq_left habort]
    rfl
  · rw [ite_eq_right habort, ite_eq_right habort]
    have hell_le : ell ≤ 255 := by omega
    have hlen_le : lenInBytes ≤ 65535 := by omega
    have hdst_lt : dst.length < 256 := by omega
    have hI2_dst : Standards.Rfc8017.I2OSP dst.length 1 =
        some #v[BitVec.ofNatLT dst.length hdst_lt] :=
      i2osp_one_std dst.length hdst_lt
    have hI2_zpad : Standards.Rfc8017.I2OSP 0 H_std.B =
        some (Vector.replicate H_std.B (0 : Standards.Byte)) := i2osp_zero_std H_std.B
    have hI2_0 : Standards.Rfc8017.I2OSP 0 1 = some #v[(0 : Standards.Byte)] :=
      i2osp_one_std 0 (by decide)
    have hI2_1 : Standards.Rfc8017.I2OSP 1 1 = some #v[(1 : Standards.Byte)] :=
      i2osp_one_std 1 (by decide)
    have hlib_some : (Cslib.Crypto.i2osp 2 lenInBytes).isSome :=
      i2osp_isSome_iff.mpr (by omega)
    obtain ⟨lib_ours, hlib_ours⟩ := Option.isSome_iff_exists.mp hlib_some
    have hlib_len : lib_ours.length = 2 := i2osp_length hlib_ours
    have hlib_bridge := i2osp_equiv lenInBytes 2
    rw [hlib_ours] at hlib_bridge
    cases hlib_std_eq : Standards.Rfc8017.I2OSP lenInBytes 2 with
    | none => simp [hlib_std_eq] at hlib_bridge
    | some lib_std =>
      simp only [hlib_std_eq, Option.map_some, Option.some.injEq] at hlib_bridge
      simp -zetaDelta only [hI2_dst, hI2_zpad, hI2_0, hI2_1, Option.pure_def,
        Option.bind_eq_bind, option_some_bind]
      set dstPrime_ours := dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩]
      set dstPrime_std := toStdBytes dst ++ #v[BitVec.ofNatLT dst.length hdst_lt].toList
      have hdstPrime_eq : toStdBytes dstPrime_ours = dstPrime_std := by
        simp only [dstPrime_ours, dstPrime_std, toStdBytes_append]
        congr 1
        change [toStdByte ⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩] =
          [BitVec.ofNatLT dst.length hdst_lt]
        simp only [List.cons.injEq, and_true]
        apply BitVec.eq_of_toNat_eq
        simp [toStdByte, Nat.mod_eq_of_lt hdst_lt]
      set msgPrime_ours := List.replicate H_std.B (0 : Cslib.Crypto.Byte) ++ msg ++
        lib_ours ++ [0x00] ++ dstPrime_ours
      set msgPrime_std := (Vector.replicate H_std.B (0 : Standards.Byte)).toList ++ toStdBytes msg ++
        lib_std.toList ++ #v[(0 : Standards.Byte)].toList ++ dstPrime_std
      have hmsgPrime_eq : toStdBytes msgPrime_ours = msgPrime_std := by
        simp only [msgPrime_ours, msgPrime_std, toStdBytes_append, toStdBytes_replicate,
          toStdByte_zero, hlib_bridge, hdstPrime_eq, toStdBytes_cons, toStdBytes_nil]
        rfl
      have hmsgPrime_len : msgPrime_std.length < H_std.max := by
        simp only [msgPrime_std, dstPrime_std, List.length_append, Vector.length_toList,
          length_toStdBytes]
        omega
      have hmsgPrime_len_ours : msgPrime_ours.length < H_std.max := by
        simpa [← hmsgPrime_eq] using hmsgPrime_len
      rw [dite_eq_right (not_not.mpr hmsgPrime_len)]
      by_cases hell0 : ell = 0
      · have hlen0 : lenInBytes = 0 := by
          by_contra hne
          have hge : H_std.L ≤ lenInBytes + (H_std.L - 1) := by omega
          have hpos : 0 < Standards.ceilDiv lenInBytes H_std.L := Nat.div_pos hge hLpos
          omega
        have hell0' : Standards.ceilDiv lenInBytes H_std.L = 0 := hell0
        rw [beq_iff_eq.mpr hell0']
        simp -zetaDelta only [↓reduceIte, Option.map_some, toStdBytes_nil]
        have hbet' : Standards.between 2 (Standards.ceilDiv lenInBytes H_std.L) = [] := by
          unfold Standards.between
          rw [hell0']
          rfl
        rw [hbet', List.forIn_nil, Option.pure_def, option_some_bind, Option.map_some]
        simp only [Option.some.injEq]
        simp [Standards.Rfc9380.substr, hlen0]
      · rw [beq_false_of_ne hell0]
        simp only [Bool.false_eq_true, ↓reduceIte, hlib_ours, Option.getD_some, Option.map_some]
        set b0_ours := H_ours msgPrime_ours
        set b0_std := H_std msgPrime_std hmsgPrime_len
        have hb0_eq : toStdBytes b0_ours = b0_std.toList := by
          have := hH msgPrime_ours hmsgPrime_len_ours
          rw [this]
          congr 1
          have : H_std.hash (toStdBytes msgPrime_ours) (by simpa using hmsgPrime_len_ours) =
              H_std.hash msgPrime_std hmsgPrime_len := by
            congr 1
          exact this
        set b1_inp_ours := b0_ours ++ [0x01] ++ dstPrime_ours
        have hb1_inp_eq : toStdBytes b1_inp_ours =
            b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std := by
          simp only [b1_inp_ours, toStdBytes_append, hb0_eq, hdstPrime_eq, toStdBytes_cons,
            toStdBytes_nil]
          rfl
        have hb1_inp_len : b1_inp_ours.length < H_std.max := by
          have h1 := congrArg List.length hb1_inp_eq
          simp only [length_toStdBytes, List.length_append, Vector.length_toList,
            dstPrime_std] at h1
          omega
        set b1_ours := H_ours b1_inp_ours
        have hb1_std_len : (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std).length <
            H_std.max := by
          have h1 := congrArg List.length hb1_inp_eq
          rw [length_toStdBytes] at h1
          omega
        set b1_std := H_std (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std)
          hb1_std_len
        have hb1_eq : toStdBytes b1_ours = b1_std.toList := by
          rw [hH b1_inp_ours hb1_inp_len]
          congr 1
          have : H_std.hash (toStdBytes b1_inp_ours) (by simpa using hb1_inp_len) =
              H_std.hash (b0_std.toList ++ #v[(1 : Standards.Byte)].toList ++ dstPrime_std)
                hb1_std_len := by
            congr 1
          exact this
        set b_init : Vector (Vector Standards.Byte H_std.L) (ell + 2) :=
          ((Vector.replicate (ell + 2) (Vector.replicate H_std.L 0)).set 0 b0_std).set 1 b1_std
        have hstep_bound : ∀ (i : ℕ), 2 ≤ i → i ≤ ell →
            H_std.L + 1 + dstPrime_std.length < H_std.max := by
          intro i _ _
          simp only [dstPrime_std, List.length_append, length_toStdBytes, Vector.length_toList]
          omega
        let step : Vector (Vector Standards.Byte H_std.L) (ell + 2) →
            {i : ℕ // 2 ≤ i ∧ i ≤ ell} → Vector (Vector Standards.Byte H_std.L) (ell + 2) :=
          fun b ⟨i, hi⟩ =>
            b.set i (H_std ((strxor b[0] b[i - 1]).toList ++ [BitVec.ofNatLT i (by omega)] ++ dstPrime_std)
              (by have := hstep_bound i hi.1 hi.2
                  simp only [List.length_append, Vector.length_toList, List.length_singleton]
                  omega))
        rw [expand_xmd_forIn_eval H_std (Standards.ceilDiv lenInBytes H_std.L) hell_le b0_std
          dstPrime_std hstep_bound _ hb1_std_len _ step (fun _ _ _ => rfl),
          option_some_bind, Option.map_some]
        simp only [Option.some.injEq]
        have hbet_eq : Standards.between 2 ell =
            (List.finRange (ell - 1)).map fun t => ⟨2 + t.val, by omega⟩ := by
          apply List.ext_getElem
          · simp [Standards.between]
          · intro i hi _
            simp [Standards.between]
        have hb_init_0 : toStdBytes b0_ours = b_init[0].toList := by
          simp [b_init, hb0_eq]
        have hb_init_1 : toStdBytes b1_ours = (b_init[1]'(by omega)).toList := by
          simp [b_init, hb1_eq]
        have hloop := expandXmdLoop_eq_foldl hH hell_le hdstPrime_eq hstep_bound step
          (fun _ _ _ => rfl) (ell - 1) 2 (by omega) (by omega) b1_ours b1_ours b_init
          hb_init_0 hb_init_1
        dsimp only at hloop
        set b_final := (Standards.between 2 ell).foldl step b_init
        have hbf_eq : b_final = ((List.finRange (ell - 1)).map fun t =>
            (⟨2 + t.val, by omega⟩ : {i : ℕ // 2 ≤ i ∧ i ≤ ell})).foldl step b_init := by
          simp [b_final, hbet_eq]
        have huniform :
            toStdBytes (expandXmdLoop H_ours b0_ours dstPrime_ours (ell - 1) 2 b1_ours b1_ours) =
              ((Vector.ofFn fun i : Fin ell => b_final[i.val + 1]).flatten).toList := by
          rw [hloop.2, flatten_vector_ofFn]
          have h1 : b_final[1]'(by omega) = b_init[1]'(by omega) := by
            rw [hbf_eq]
            exact hloop.1 1 (by omega)
          have hfin : List.finRange ell =
              ⟨0, by omega⟩ :: (List.finRange (ell - 1)).map fun t => ⟨t.val + 1, by omega⟩ := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi _
              cases i with
              | zero => simp
              | succ j => simp
          rw [hfin, List.map_cons, List.flatten_cons, List.map_map]
          simp only [Nat.zero_add, h1, ← hb_init_1]
          congr 1
          rw [hbf_eq]
          congr 1
          apply List.map_congr_left
          intro t _
          dsimp only [Function.comp_def]
          congr 2
          omega
        rw [toStdBytes_take, huniform]
        simp [Standards.Rfc9380.substr]
        rfl

/-- Full equivalence for `expand_message_xmd` on ANY non-empty DST (both `dst.length ≤ 255` and
oversize `dst.length > 255`), matching `Standards.Rfc9380.expand_message_xmd` composed with
Section 5.3.3 `Standards.Rfc9380.DST_xmd`. -/
theorem expandMessageXmd_equiv_any_dst
    {H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte} {H_std : Standards.Hash}
    (hH : HashEquiv H_ours H_std)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < H_std.max)
    (hmax : H_std.B + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else H_std.L) + 1 <
      H_std.max) :
    (expandMessageXmd H_ours H_std.L H_std.B msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd H_std (toStdBytes msg)
        (Standards.Rfc9380.DST_xmd H_std (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        lenInBytes).map Vector.toList := by
  by_cases hle : dst.length ≤ 255
  · have hdst_eq : Standards.Rfc9380.DST_xmd H_std (toStdBytes dst)
        ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩ = toStdBytes dst := by
      rw [← normalizeDstXmd_equiv hH hpos hlong, normalizeDstXmd_of_le _ hle]
    rw [hdst_eq]
    exact expandMessageXmd_equiv_short_dst hH msg dst lenInBytes hle (by simpa [hle] using hmax)
  · have hgt : 255 < dst.length := by omega
    set dstNorm := normalizeDstXmd H_ours dst
    have hdstNorm_std : toStdBytes dstNorm =
        Standards.Rfc9380.DST_xmd H_std (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩ :=
      normalizeDstXmd_equiv hH hpos hlong
    have hdstNorm_len : dstNorm.length = H_std.L := by
      have h1 := normalizeDstXmd_of_gt_equiv hH hgt (hlong hgt)
      have h2 := congrArg List.length h1
      simpa [dstNorm] using h2
    by_cases hLle : H_std.L ≤ 255
    · have hnorm_le : dstNorm.length ≤ 255 := by omega
      have hstep : expandMessageXmd H_ours H_std.L H_std.B msg dst lenInBytes =
          expandMessageXmd H_ours H_std.L H_std.B msg dstNorm lenInBytes := by
        unfold expandMessageXmd
        simp only [normalizeDstXmd_of_le _ hnorm_le, dstNorm]
      rw [hstep, ← hdstNorm_std]
      exact expandMessageXmd_equiv_short_dst hH msg dstNorm lenInBytes hnorm_le
        (by simpa [hle, hdstNorm_len] using hmax)
    · -- Both sides abort when the shortened digest length `H_std.L > 255`.
      have hLgt : 255 < dstNorm.length := by omega
      have hLne : H_std.L ≠ 0 := Nat.ne_of_gt H_std.sizes.1
      have hours_none : expandMessageXmd H_ours H_std.L H_std.B msg dst lenInBytes = none := by
        unfold expandMessageXmd
        simp only [beq_false_of_ne hLne, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left (Or.inr (Or.inr hLgt))]
      have hstd_none : Standards.Rfc9380.expand_message_xmd H_std (toStdBytes msg)
          (Standards.Rfc9380.DST_xmd H_std (toStdBytes dst)
            ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
          lenInBytes = none := by
        have : NeZero H_std.L := ⟨hLne⟩
        unfold Standards.Rfc9380.expand_message_xmd
        dsimp only
        rw [← hdstNorm_std]
        have hcond : Standards.ceilDiv lenInBytes H_std.L > 255 ∨ lenInBytes > 65535 ∨
            (toStdBytes dstNorm).length > 255 := Or.inr (Or.inr (by simpa using hLgt))
        rw [ite_eq_left hcond]
      rw [hours_none, hstd_none]
      rfl

/-- Concrete design-difference witness for RFC 9380 Section 5.3.1 vs Section 5.3.3:
on a 256-byte DST, `expandMessageXmdSHA256` applies Section 5.3.3 normalization internally and
succeeds (`isSome = true`), whereas raw `Standards.Rfc9380.expand_message_xmd` (Section 5.3.1 step 2)
returns `none` unless composed with `Standards.Rfc9380.DST_xmd`. -/
theorem expandMessageXmd_oversize_dst_design_diff :
    let dst256 : List Cslib.Crypto.Byte := List.replicate 256 0x41
    (expandMessageXmdSHA256 [] dst256 32).isSome = true ∧
      Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes
        [] (toStdBytes dst256) 32 = none := by
  dsimp only
  constructor
  · rw [expandMessageXmdSHA256, expandMessageXmd_isSome_iff]
    refine ⟨by decide, by decide, by decide, ?_⟩
    have hgt : ¬ (List.replicate 256 (0x41 : Cslib.Crypto.Byte)).length ≤ 255 := by
      rw [List.length_replicate]; decide
    rw [normalizeDstXmd, ite_eq_right hgt, Cslib.Crypto.SHA2.length_sha256Bytes]
    decide
  · unfold Standards.Rfc9380.expand_message_xmd
    dsimp only
    have hlen : (toStdBytes (List.replicate 256 (0x41 : Cslib.Crypto.Byte))).length > 255 := by
      rw [length_toStdBytes, List.length_replicate]; decide
    rw [ite_eq_left (Or.inr (Or.inr hlen))]

/-- Concrete SHA-256 specialization of `expand_message_xmd` equivalence for short DSTs. -/
theorem expandMessageXmdSHA256_equiv_short_dst (h_sha256 : SHA256Equiv)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hdst : dst.length ≤ 255)
    (hmax : 64 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 61) :
    (expandMessageXmdSHA256 msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes
        (toStdBytes msg) (toStdBytes dst) lenInBytes).map Vector.toList :=
  expandMessageXmd_equiv_short_dst h_sha256 msg dst lenInBytes hdst hmax

/-- Concrete SHA-256 specialization of `expand_message_xmd` equivalence for any non-empty DST
(short or oversize). -/
theorem expandMessageXmdSHA256_equiv_any_dst (h_sha256 : SHA256Equiv)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 61)
    (hmax : 64 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 32) + 1 < 2 ^ 61) :
    (expandMessageXmdSHA256 msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes
        (toStdBytes msg)
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA256.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        lenInBytes).map Vector.toList :=
  expandMessageXmd_equiv_any_dst h_sha256 msg dst lenInBytes hpos hlong hmax

/-- Concrete SHA-512 specialization of `expand_message_xmd` equivalence for short DSTs. -/
theorem expandMessageXmdSHA512_equiv_short_dst (h_sha512 : SHA512Equiv)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hdst : dst.length ≤ 255)
    (hmax : 128 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 125) :
    (expandMessageXmdSHA512 msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA512.bytes
        (toStdBytes msg) (toStdBytes dst) lenInBytes).map Vector.toList :=
  expandMessageXmd_equiv_short_dst h_sha512 msg dst lenInBytes hdst hmax

/-- Concrete SHA-512 specialization of `expand_message_xmd` equivalence for any non-empty DST
(short or oversize). -/
theorem expandMessageXmdSHA512_equiv_any_dst (h_sha512 : SHA512Equiv)
    (msg dst : List Cslib.Crypto.Byte) (lenInBytes : ℕ)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 125)
    (hmax : 128 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 64) + 1 < 2 ^ 125) :
    (expandMessageXmdSHA512 msg dst lenInBytes).map toStdBytes =
      (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA512.bytes
        (toStdBytes msg)
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA512.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        lenInBytes).map Vector.toList :=
  expandMessageXmd_equiv_any_dst h_sha512 msg dst lenInBytes hpos hlong hmax

/-! ## 5. `hash_to_field` (RFC 9380 Section 5.2) -/

/-- Generic equivalence for prime-field `hash_to_field` (`m = 1`). -/
theorem hashToFieldPrime_equiv
    {expand_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte → ℕ → Option (List Cslib.Crypto.Byte)}
    {expand_std : Standards.Rfc9380.ExpandMessage}
    {p L count : ℕ} [NeZero p]
    {dst msg : List Cslib.Crypto.Byte} {dst_std : Standards.Bytes}
    (hexp : (expand_ours msg dst (count * L)).map toStdBytes =
      (expand_std (toStdBytes msg) dst_std (count * L)).map Vector.toList) :
    (hashToFieldPrime expand_ours p L dst msg count).map (·.map (Standards.GF.ofNat p)) =
      (Standards.Rfc9380.hash_to_field (Standards.GF p) dst_std L expand_std
        (toStdBytes msg) count).map Vector.toList := by
  unfold hashToFieldPrime Standards.Rfc9380.hash_to_field
  have hexp_gen : ∀ (n : ℕ) (_ : n = count * L),
      (expand_ours msg dst (count * L)).map toStdBytes =
        (expand_std (toStdBytes msg) dst_std n).map Vector.toList := by
    intro n hn; subst hn; exact hexp
  have hexp' := hexp_gen (count * 1 * L) (by rw [Nat.mul_one])
  cases h1 : expand_ours msg dst (count * L) with
  | none =>
    rw [h1] at hexp'
    cases h2 : expand_std (toStdBytes msg) dst_std (count * 1 * L) with
    | none => simp [h2]
    | some v => simp [h2] at hexp'
  | some u_ours =>
    rw [h1] at hexp'
    cases h2 : expand_std (toStdBytes msg) dst_std (count * 1 * L) with
    | none => simp [h2] at hexp'
    | some u_std =>
      simp only [h2, Option.map_some, Option.some.injEq] at hexp'
      simp only [h2, Bind.bind, Option.bind, Option.map_some, Option.pure_def, Option.some.injEq]
      rw [Vector.toList_ofFn, List.ofFn_eq_map, List.map_map]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < count := by simpa using hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast,
          Function.comp_def]
        have hbasis (hsub : ∀ j : Fin 1, L * (j.val + i * 1) + L ≤ u_std.toList.length) :
            Standards.Rfc9380.ofVector (F := Standards.GF p) (p := p) (m := 1)
              (Vector.ofFn fun j : Fin 1 =>
                Standards.GF.ofNat p (Standards.Rfc8017.OS2IP
                  (Standards.Rfc9380.substr u_std.toList (L * (j.val + i * 1)) L (hsub j)).toList)) =
            Standards.GF.ofNat p (Standards.Rfc8017.OS2IP
              ((u_std.toList.drop (i * L)).take L)) := by
          simp [Standards.Rfc9380.ofVector, Standards.Rfc9380.substr, Nat.mul_comm L i]
        rw [hbasis]
        have hslice : toStdBytes ((u_ours.drop (i * L)).take L) = (u_std.toList.drop (i * L)).take L := by
          rw [toStdBytes_take, toStdBytes_drop, hexp']
        rw [← hslice, ← os2ip_equiv]
        apply Fin.ext
        change (Cslib.Crypto.os2ip ((u_ours.drop (i * L)).take L) % p) % p =
          Cslib.Crypto.os2ip ((u_ours.drop (i * L)).take L) % p
        exact Nat.mod_mod _ _

/-- `p256HashToCurveSuite.hashToField` matches `Standards.Rfc9380.hash_to_field` for P-256
(`L = 48`) on short DSTs. -/
theorem p256HashToCurveSuite_hashToField_equiv_short_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte) (count : ℕ)
    (hdst : dst.length ≤ 255)
    (hmax : 64 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).hashToField msg count).map (·.map toStdFp256) =
      (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F (toStdBytes dst) 48
        (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes)
        (toStdBytes msg) count).map Vector.toList := by
  have hexp := expandMessageXmdSHA256_equiv_short_dst h_sha256 msg dst (count * 48) hdst hmax
  have h := hashToFieldPrime_equiv (p := Standards.Sp800186.P256.p) (L := 48) (count := count) hexp
  have hp : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg count =
      hashToFieldPrime expandMessageXmdSHA256 Standards.Sp800186.P256.p 48 dst msg count := by
    rw [p256P_eq_std]
  rw [← h, ← hp]
  dsimp only [p256HashToCurveSuite]
  cases hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg count with
  | none => rfl
  | some xs =>
    simp [List.map_map, Function.comp_def]

/-- `p256HashToCurveSuite.hashToField` matches `Standards.Rfc9380.hash_to_field` for P-256
(`L = 48`) on any non-empty DST (short or oversize, composed with `DST_xmd`). -/
theorem p256HashToCurveSuite_hashToField_equiv_any_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte) (count : ℕ)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 61)
    (hmax : 64 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 32) + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).hashToField msg count).map (·.map toStdFp256) =
      (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA256.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        48 (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes)
        (toStdBytes msg) count).map Vector.toList := by
  have hexp := expandMessageXmdSHA256_equiv_any_dst h_sha256 msg dst (count * 48) hpos hlong hmax
  have h := hashToFieldPrime_equiv (p := Standards.Sp800186.P256.p) (L := 48) (count := count) hexp
  have hp : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg count =
      hashToFieldPrime expandMessageXmdSHA256 Standards.Sp800186.P256.p 48 dst msg count := by
    rw [p256P_eq_std]
  rw [← h, ← hp]
  dsimp only [p256HashToCurveSuite]
  cases hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg count with
  | none => rfl
  | some xs =>
    simp [List.map_map, Function.comp_def]

/-! ## 6. `sgn0`, `is_square`, `sqrt_ts_ct`, and Simplified SWU (RFC 9380 Sections 4, 4.1, 6.6.2, 8.2, F.2, I) -/

/-- `sgn0Prime` agrees identically with `Standards.Rfc9380.sgn0` and `sgn0_m_eq_1` on `Fp256`. -/
theorem sgn0Prime_equiv (u : Fp256) :
    sgn0Prime u.val p256P = Standards.Rfc9380.sgn0 (toStdFp256 u) ∧
      sgn0Prime u.val p256P = Standards.Rfc9380.sgn0_m_eq_1 (toStdFp256 u) := by
  have hval : u.val % p256P = u.val := Nat.mod_eq_of_lt u.val_lt
  have hs1 : Standards.Rfc9380.sgn0_m_eq_1 (toStdFp256 u) = decide (u.val % 2 = 1) := rfl
  have hs0 : Standards.Rfc9380.sgn0 (toStdFp256 u) = decide (u.val % 2 = 1) := by
    unfold Standards.Rfc9380.sgn0
    change (false || (true && decide (u.val % 2 = 1))) = decide (u.val % 2 = 1)
    simp
  constructor
  · rw [hs0, sgn0Prime, hval]
    cases h : decide (u.val % 2 = 1) <;> simp_all
  · rw [hs1, sgn0Prime, hval]
    cases h : decide (u.val % 2 = 1) <;> simp_all

theorem sgn0_neg_of_ne_zero {y : Fp256} (hy : y ≠ 0) :
    Standards.Rfc9380.sgn0 (toStdFp256 (-y)) = !Standards.Rfc9380.sgn0 (toStdFp256 y) := by
  have h1 := (sgn0Prime_equiv (-y)).1
  have h2 := (sgn0Prime_equiv y).1
  rw [← h1, ← h2]
  have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h0 => hy (by
    rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero])
  have hylt : y.val < p256P := y.val_lt
  have hneg_val : (-y).val = p256P - y.val := by
    have hcast : ((p256P - y.val : ℕ) : Fp256) = -y := by
      rw [Nat.cast_sub hylt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  have hpmod : p256P % 2 = 1 := by decide
  have hneg_lt : p256P - y.val < p256P := by omega
  simp only [sgn0Prime, hneg_val, Nat.mod_eq_of_lt hneg_lt, Nat.mod_eq_of_lt hylt]
  rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
  · have : (p256P - y.val) % 2 = 1 := by omega
    simp [hy0, this]
  · have : (p256P - y.val) % 2 = 0 := by omega
    simp [hy1, this]

/-- Euler's criterion bridge: `Standards.Rfc9380.is_square` on `P256.F` decides `IsSquare` on `Fp256`. -/
theorem is_square_iff_isSquare (x : Fp256) :
    Standards.Rfc9380.is_square (toStdFp256 x) = true ↔ IsSquare x := by
  unfold Standards.Rfc9380.is_square
  have hq : (Standards.Rfc9380.q Standards.Rfc9380.P256.F - 1) / 2 = p256P / 2 := by
    change (Standards.Sp800186.P256.p ^ 1 - 1) / 2 = p256P / 2
    rw [pow_one, ← p256P_eq_std]
    decide
  rw [hq, ← toStdFp256_pow, ← toStdFp256_zero, ← toStdFp256_one, decide_eq_true_eq,
    toStdFp256_eq_iff, toStdFp256_eq_iff]
  by_cases hx : x = 0
  · subst hx
    have hpos : p256P / 2 ≠ 0 := by decide
    simp [zero_pow hpos]
  · rw [ZMod.euler_criterion p256P hx]
    constructor
    · rintro (h0 | h1)
      · exact absurd h0 (pow_ne_zero _ hx)
      · exact h1
    · intro h1
      exact Or.inr h1

/-- `P256.Z = -10` is not a square in `Standards.Rfc9380.P256.F` (proved instantaneously from
`Cslib.Crypto.HashToCurve.p256Z_not_square`). -/
theorem p256Z_not_is_square : ¬ Standards.Rfc9380.is_square Standards.Rfc9380.P256.Z := by
  rw [← toStdFp256_p256Z, is_square_iff_isSquare]
  exact p256Z_not_square

/-- On P-256 (`p ≡ 3 (mod 4)`), Tonelli-Shanks `sqrt_ts_ct P256.Z` collapses to zero loop
iterations and equals `P256.sqrtFp256` (`x ^ ((p + 1) / 4)`) identically for every `x : Fp256`. -/
theorem sqrt_ts_ct_p256_eq_sqrtFp256 (x : Fp256)
    (h : ¬ Standards.Rfc9380.is_square Standards.Rfc9380.P256.Z := p256Z_not_is_square) :
    Standards.Rfc9380.sqrt_ts_ct Standards.Rfc9380.P256.Z (toStdFp256 x) h =
      toStdFp256 (P256.sqrtFp256 x) := by
  unfold Standards.Rfc9380.sqrt_ts_ct
  have hq : Standards.Rfc9380.q Standards.Rfc9380.P256.F = p256P := by
    change Standards.Sp800186.P256.p ^ 1 = p256P
    rw [pow_one, ← p256P_eq_std]
  have hc1 : (Standards.Sp800186.factorTwos (Standards.Rfc9380.q Standards.Rfc9380.P256.F - 1)).2 = 1 := by
    rw [hq, Standards.Sp800186.factorTwos]
    have hcond1 : p256P - 1 ≠ 0 ∧ (p256P - 1) % 2 = 0 := by decide
    rw [ite_eq_left hcond1, Standards.Sp800186.factorTwos]
    have hcond2 : ¬ ((p256P - 1) / 2 ≠ 0 ∧ ((p256P - 1) / 2) % 2 = 0) := by decide
    rw [ite_eq_right hcond2]
  have hc3_add : ((Standards.Rfc9380.q Standards.Rfc9380.P256.F - 1) / 2 ^ 1 - 1) / 2 + 1 =
      P256.sqrtExp := by
    rw [hq, P256.sqrtExp]
    have hmod := P256.p256P_mod_four
    omega
  generalize (Standards.Sp800186.factorTwos (Standards.Rfc9380.q Standards.Rfc9380.P256.F - 1)).2 = c1 at hc1 ⊢
  subst hc1
  have hbet : (Standards.between 2 1).reverse = [] := by decide
  dsimp only
  rw [hbet, List.forIn_nil]
  change toStdFp256 x ^ (((Standards.Rfc9380.q Standards.Rfc9380.P256.F - 1) / 2 ^ 1 - 1) / 2) *
      toStdFp256 x = toStdFp256 (P256.sqrtFp256 x)
  rw [← toStdFp256_pow, ← toStdFp256_mul, ← pow_succ, hc3_add, P256.sqrtFp256_eq_pow]

/-- `sqrt_ts_ct P256.Z` satisfies `Standards.Rfc9380.IsSqrt` on `P256.F` for any proof `h`. -/
theorem isSqrt_sqrt_ts_ct_p256
    (h : ¬ Standards.Rfc9380.is_square Standards.Rfc9380.P256.Z := p256Z_not_is_square) :
    Standards.Rfc9380.IsSqrt (fun x => Standards.Rfc9380.sqrt_ts_ct Standards.Rfc9380.P256.Z x h) := by
  intro y hy
  have hsq : IsSquare (ofStdFp256 y) := by
    rw [← is_square_iff_isSquare, toStdFp256_ofStdFp256]
    exact hy
  dsimp only
  rw [← toStdFp256_ofStdFp256 y, sqrt_ts_ct_p256_eq_sqrtFp256 _ h, ← toStdFp256_pow,
    P256.sqrtFp256_sq_of_isSquare hsq]

private theorem swuSignAdjust_equiv (u : Fp256) (y1 y2 : Fp256) (hsq : y1 ^ 2 = y2 ^ 2) :
    toStdFp256 (swuSignAdjust u.val y1.val : Fp256) =
      if Standards.Rfc9380.sgn0 (toStdFp256 u) ≠ Standards.Rfc9380.sgn0 (toStdFp256 y2) then
        -toStdFp256 y2
      else
        toStdFp256 y2 := by
  have hy_cases : y1 = y2 ∨ y1 = -y2 := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h1 : toStdFp256 (swuSignAdjust u.val y1.val : Fp256) =
      if Standards.Rfc9380.sgn0 (toStdFp256 u) ≠ Standards.Rfc9380.sgn0 (toStdFp256 y1) then
        -toStdFp256 y1
      else
        toStdFp256 y1 := by
    unfold swuSignAdjust
    have hs_u := (sgn0Prime_equiv u).1
    have hs_y := (sgn0Prime_equiv y1).1
    by_cases heq : Standards.Rfc9380.sgn0 (toStdFp256 u) = Standards.Rfc9380.sgn0 (toStdFp256 y1)
    · have hbeq : (sgn0Prime u.val p256P == sgn0Prime y1.val p256P) = true := by
        rw [hs_u, hs_y, heq, beq_self_eq_true]
      simp [hbeq, heq, ZMod.natCast_mod]
    · have hbeq : (sgn0Prime u.val p256P == sgn0Prime y1.val p256P) = false := by
        rw [hs_u, hs_y]
        exact beq_false_of_ne heq
      simp [hbeq, heq, ShortWeierstrassRaw.natCast_modSub]
  rw [h1]
  rcases hy_cases with rfl | rfl
  · rfl
  · by_cases hy2 : y2 = 0
    · subst hy2
      simp
    · rw [sgn0_neg_of_ne_zero hy2]
      cases Standards.Rfc9380.sgn0 (toStdFp256 u) <;>
        cases Standards.Rfc9380.sgn0 (toStdFp256 y2) <;>
        simp [← toStdFp256_neg]

private theorem map_to_curve_simple_swu_eq_of
    (sqrt : Standards.Rfc9380.P256.F → Standards.Rfc9380.P256.F)
    (A B Z u x1 x2 gx1 gx2 : Standards.Rfc9380.P256.F)
    (hx1 : x1 =
      if Standards.Rfc9380.inv0 (Z ^ 2 * u ^ 4 + Z * u ^ 2) = 0 then
        B / (Z * A)
      else
        (-B / A) * (1 + Standards.Rfc9380.inv0 (Z ^ 2 * u ^ 4 + Z * u ^ 2)))
    (hgx1 : gx1 = x1 ^ 3 + A * x1 + B)
    (hx2 : x2 = Z * u ^ 2 * x1)
    (hgx2 : gx2 = x2 ^ 3 + A * x2 + B) :
    Standards.Rfc9380.map_to_curve_simple_swu sqrt A B Z u =
      if Standards.Rfc9380.is_square gx1 then
        let y := sqrt gx1
        (x1, if Standards.Rfc9380.sgn0 u ≠ Standards.Rfc9380.sgn0 y then -y else y)
      else
        let y := sqrt gx2
        (x2, if Standards.Rfc9380.sgn0 u ≠ Standards.Rfc9380.sgn0 y then -y else y) := by
  subst hgx1 hgx2 hx2 hx1
  unfold Standards.Rfc9380.map_to_curve_simple_swu
  dsimp only
  split_ifs <;> rfl

/-- Unconditional equivalence of `mapToCurveSimpleSWUP256` against
`Standards.Rfc9380.map_to_curve_simple_swu` for **every** `u : Fp256` and **every** `sqrt`
satisfying `Standards.Rfc9380.IsSqrt` (covering both branches of `is_square gx1` and all
exceptional `tv1 = 0` inputs). -/
theorem mapToCurveSimpleSWUP256_equiv_any_sqrt
    (sqrt : Standards.Rfc9380.P256.F → Standards.Rfc9380.P256.F)
    (hsqrt : Standards.Rfc9380.IsSqrt sqrt) (u : Fp256) :
    toStdPoint (mapToCurveSimpleSWUP256 u) =
      some (Standards.Rfc9380.map_to_curve_simple_swu sqrt
        Standards.Rfc9380.P256.A Standards.Rfc9380.P256.B Standards.Rfc9380.P256.Z
        (toStdFp256 u)) := by
  have hu_mod : u.val % p256P = u.val := Nat.mod_eq_of_lt u.val_lt
  set u2 := (u.val * u.val) % p256P
  set zu2 := (p256ZNat * u2) % p256P
  set den := ((zu2 * zu2) % p256P + zu2) % p256P
  set tv1_nat := inv0P256Raw den
  set x1_nat := swuX1Raw tv1_nat
  set x2_nat := (zu2 * x1_nat) % p256P
  have hraw_eq : mapToCurveSimpleSWUP256Raw u.val = swuSelectRaw u.val x1_nat x2_nat := by
    unfold mapToCurveSimpleSWUP256Raw
    simp only [hu_mod]
    rfl
  have hzu2_F : (zu2 : Fp256) = p256Z * u ^ 2 := by
    simp only [zu2, u2, ZMod.natCast_mod, Nat.cast_mul, natCast_p256ZNat, ZMod.natCast_zmod_val]
    ring
  have hden_F : (den : Fp256) = p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 := by
    simp only [den, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hzu2_F]
    ring
  have htv1_F : (tv1_nat : Fp256) = (p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2)⁻¹ := by
    rw [← hden_F]
    exact natCast_inv0P256Raw den
  have htv1_std : Standards.Rfc9380.inv0
      (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
        Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2) = toStdFp256 (tv1_nat : Fp256) := by
    rw [htv1_F, toStdFp256_inv0]
    simp only [toStdFp256_add, toStdFp256_mul, toStdFp256_pow, toStdFp256_p256Z]
  have hx1_eq : toStdFp256 (x1_nat : Fp256) =
      if Standards.Rfc9380.inv0
          (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
            Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2) = 0 then
        Standards.Rfc9380.P256.B / (Standards.Rfc9380.P256.Z * Standards.Rfc9380.P256.A)
      else
        (-Standards.Rfc9380.P256.B / Standards.Rfc9380.P256.A) *
          (1 + Standards.Rfc9380.inv0
            (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
              Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2)) := by
    simp only [htv1_std, ← toStdFp256_zero, toStdFp256_eq_iff]
    by_cases htv0 : tv1_nat = 0
    · have htv0F : (tv1_nat : Fp256) = 0 := by simp [htv0]
      rw [ite_eq_left htv0F]
      have hZA_ne : (((p256ZNat * p256ANat) % p256P : ℕ) : Fp256) ≠ 0 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, natCast_p256ZNat, natCast_p256ANat]
        exact mul_ne_zero p256Z_ne_zero p256A_ne_zero
      have hx1_F : (x1_nat : Fp256) = p256B / (p256Z * p256A) := by
        simp only [x1_nat, swuX1Raw, htv0, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod,
          Nat.cast_mul, ShortWeierstrassRaw.natCast_modInv hZA_ne, natCast_p256ZNat,
          natCast_p256ANat, p256B, div_eq_mul_inv]
      rw [hx1_F]
      simp only [toStdFp256_div, toStdFp256_mul, toStdFp256_p256B, toStdFp256_p256Z,
        toStdFp256_p256A]
    · have htv_ne_F : (tv1_nat : Fp256) ≠ 0 := by
        intro h0
        have hden0 : (den : Fp256) = 0 := by
          rw [natCast_inv0P256Raw] at h0
          exact inv_eq_zero.mp h0
        have hden_mod : den % p256P = 0 :=
          Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hden0)
        exact htv0 (by simp [tv1_nat, inv0P256Raw, hden_mod])
      rw [ite_eq_right htv_ne_F]
      have ha_ne : (p256ANat : Fp256) ≠ 0 := natCast_p256ANat.symm ▸ p256A_ne_zero
      have hx1_F : (x1_nat : Fp256) = (-p256B / p256A) * (1 + (tv1_nat : Fp256)) := by
        simp only [x1_nat, swuX1Raw, beq_false_of_ne htv0, Bool.false_eq_true, ↓reduceIte,
          ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          ShortWeierstrassRaw.natCast_modSub, Nat.cast_zero, zero_sub,
          ShortWeierstrassRaw.natCast_modInv ha_ne, natCast_p256ANat, p256B, div_eq_mul_inv]
      rw [hx1_F]
      simp only [toStdFp256_mul, toStdFp256_div, toStdFp256_neg, toStdFp256_add, toStdFp256_one,
        toStdFp256_p256B, toStdFp256_p256A]
  have hx2_eq : toStdFp256 (x2_nat : Fp256) =
      Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2 * toStdFp256 (x1_nat : Fp256) := by
    have : (x2_nat : Fp256) = (p256Z * u ^ 2) * (x1_nat : Fp256) := by
      simp [x2_nat, ZMod.natCast_mod, hzu2_F]
    rw [this]
    simp
  have hgx1_F : (p256CubicRaw x1_nat : Fp256) = p256Cubic (x1_nat : Fp256) := by
    simp only [p256CubicRaw, p256Cubic, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      natCast_p256ANat, p256B]
    ring
  have hgx2_F : (p256CubicRaw x2_nat : Fp256) = p256Cubic (x2_nat : Fp256) := by
    simp only [p256CubicRaw, p256Cubic, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      natCast_p256ANat, p256B]
    ring
  have hgx1_std : toStdFp256 (p256Cubic (x1_nat : Fp256)) =
      toStdFp256 (x1_nat : Fp256) ^ 3 + Standards.Rfc9380.P256.A * toStdFp256 (x1_nat : Fp256) +
        Standards.Rfc9380.P256.B := by
    simp [p256Cubic]
  have hgx2_std : toStdFp256 (p256Cubic (x2_nat : Fp256)) =
      toStdFp256 (x2_nat : Fp256) ^ 3 + Standards.Rfc9380.P256.A * toStdFp256 (x2_nat : Fp256) +
        Standards.Rfc9380.P256.B := by
    simp [p256Cubic]
  have hgx1_lt : p256CubicRaw x1_nat < p256P := Nat.mod_lt _ p256P_prime.pos
  have hsqrt1_F : (sqrtP256Raw (p256CubicRaw x1_nat) : Fp256) =
      P256.sqrtFp256 (p256Cubic (x1_nat : Fp256)) := by
    rw [← hgx1_F]
    simp only [sqrtP256Raw, P256.sqrtFp256, ZMod.val_natCast]
  have hsqrt2_F : (sqrtP256Raw (p256CubicRaw x2_nat) : Fp256) =
      P256.sqrtFp256 (p256Cubic (x2_nat : Fp256)) := by
    rw [← hgx2_F]
    simp only [sqrtP256Raw, P256.sqrtFp256, ZMod.val_natCast]
  have hbranch_iff :
      ((sqrtP256Raw (p256CubicRaw x1_nat) * sqrtP256Raw (p256CubicRaw x1_nat)) % p256P ==
        p256CubicRaw x1_nat) = true ↔ IsSquare (p256Cubic (x1_nat : Fp256)) := by
    rw [beq_iff_eq, P256.isSquare_iff_sqrtFp256_sq]
    constructor
    · intro hmod
      have hcast := congrArg (Nat.cast (R := Fp256)) hmod
      rwa [ZMod.natCast_mod, Nat.cast_mul, hsqrt1_F, ← pow_two, hgx1_F] at hcast
    · intro hsq
      rw [← hsqrt1_F, pow_two, ← Nat.cast_mul, ← ZMod.natCast_mod, ← hgx1_F] at hsq
      have hval := congrArg ZMod.val hsq
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ p256P_prime.pos),
        ZMod.val_natCast_of_lt hgx1_lt] at hval
  -- At least one of `g(x1)` or `g(x2)` is a square in `Fp256`.
  have hsq_either : IsSquare (p256Cubic (x1_nat : Fp256)) ∨ IsSquare (p256Cubic (x2_nat : Fp256)) := by
    by_cases htv0 : tv1_nat = 0
    · left
      have hx1_F : (x1_nat : Fp256) = p256B / (p256Z * p256A) := by
        have h1 := hx1_eq
        rw [htv1_std, htv0, Nat.cast_zero, toStdFp256_zero, ite_eq_left rfl] at h1
        apply toStdFp256_injective
        rw [h1]
        simp only [toStdFp256_div, toStdFp256_mul, toStdFp256_p256B, toStdFp256_p256Z,
          toStdFp256_p256A]
      exact hx1_F ▸ p256_exceptional_isSquare
    · by_cases hsq1 : IsSquare (p256Cubic (x1_nat : Fp256))
      · exact Or.inl hsq1
      · right
        have hden_ne : p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 ≠ 0 := fun h0 => by
          have h0' := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (hden_F.trans h0))
          exact htv0 (by simp [tv1_nat, inv0P256Raw, h0'])
        have hx1_F : (x1_nat : Fp256) =
            (-p256B / p256A) * (1 + (p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2)⁻¹) := by
          have h1 := hx1_eq
          have htv_ne_F : (tv1_nat : Fp256) ≠ 0 := by
            rw [htv1_F]; exact inv_ne_zero hden_ne
          rw [htv1_std, ← toStdFp256_zero,
            ite_eq_right (fun h => htv_ne_F (toStdFp256_injective h))] at h1
          apply toStdFp256_injective
          rw [h1, htv1_F]
          simp only [toStdFp256_mul, toStdFp256_div, toStdFp256_neg, toStdFp256_add,
            toStdFp256_one, toStdFp256_p256B, toStdFp256_p256A]
        have hx2_F : (x2_nat : Fp256) = p256Z * u ^ 2 * (x1_nat : Fp256) := by
          simp [x2_nat, ZMod.natCast_mod, hzu2_F]
        have hcube : p256Cubic (x2_nat : Fp256) =
            p256Z * (p256Z * u ^ 3) ^ 2 * p256Cubic (x1_nat : Fp256) := by
          rw [hx2_F, hx1_F]
          exact swu_cubic_x2_eq u hden_ne
        rw [hcube, mul_right_comm]
        have hgx1_ne : p256Cubic (x1_nat : Fp256) ≠ 0 := fun h0 => hsq1 (h0 ▸ IsSquare.zero)
        have hu_sq := Cslib.ForMathlib.ZMod.isSquare_mul_of_not_isSquare_units
          (u := Units.mk0 p256Z p256Z_ne_zero) (v := Units.mk0 (p256Cubic (x1_nat : Fp256)) hgx1_ne)
          (mt Units.isSquare_coe_iff.mpr p256Z_not_square) (mt Units.isSquare_coe_iff.mpr hsq1)
        have hmul_sq : IsSquare (p256Z * p256Cubic (x1_nat : Fp256)) := by
          simpa [Units.val_mul] using Units.isSquare_coe_iff.mpr hu_sq
        exact hmul_sq.mul ⟨p256Z * u ^ 3, sq _⟩
  simp only [toStdPoint, mapToCurveSimpleSWUP256, Option.some.injEq]
  rw [hraw_eq, map_to_curve_simple_swu_eq_of sqrt
    Standards.Rfc9380.P256.A Standards.Rfc9380.P256.B Standards.Rfc9380.P256.Z (toStdFp256 u)
    (toStdFp256 (x1_nat : Fp256)) (toStdFp256 (x2_nat : Fp256))
    (toStdFp256 (p256Cubic (x1_nat : Fp256))) (toStdFp256 (p256Cubic (x2_nat : Fp256)))
    hx1_eq hgx1_std hx2_eq hgx2_std]
  dsimp only [swuSelectRaw]
  by_cases hsq1 : IsSquare (p256Cubic (x1_nat : Fp256))
  · have hb_ours : ((sqrtP256Raw (p256CubicRaw x1_nat) * sqrtP256Raw (p256CubicRaw x1_nat)) % p256P ==
        p256CubicRaw x1_nat) = true := hbranch_iff.mpr hsq1
    have hb_std : Standards.Rfc9380.is_square (toStdFp256 (p256Cubic (x1_nat : Fp256))) = true :=
      (is_square_iff_isSquare _).mpr hsq1
    simp only [hb_ours, ↓reduceIte, hb_std]
    apply Prod.ext
    · rfl
    · set y_ours : Fp256 := P256.sqrtFp256 (p256Cubic (x1_nat : Fp256))
      set y_std : Fp256 := ofStdFp256 (sqrt (toStdFp256 (p256Cubic (x1_nat : Fp256))))
      have hy_ours_val : sqrtP256Raw (p256CubicRaw x1_nat) = y_ours.val := by
        have hlt : sqrtP256Raw (p256CubicRaw x1_nat) < p256P := by
          unfold sqrtP256Raw
          rw [Nat.powMod_def]
          exact Nat.mod_lt _ p256P_prime.pos
        rw [← hsqrt1_F, ZMod.val_natCast_of_lt hlt]
      have hy_sq : y_ours ^ 2 = y_std ^ 2 := by
        have h1 : y_ours ^ 2 = p256Cubic (x1_nat : Fp256) := P256.sqrtFp256_sq_of_isSquare hsq1
        have h2 : toStdFp256 (y_std ^ 2) = toStdFp256 (p256Cubic (x1_nat : Fp256)) := by
          rw [toStdFp256_pow, toStdFp256_ofStdFp256]
          exact hsqrt _ ((is_square_iff_isSquare _).mpr hsq1)
        exact h1.trans (toStdFp256_injective h2).symm
      have h_adj := swuSignAdjust_equiv u y_ours y_std hy_sq
      rw [← hy_ours_val, toStdFp256_ofStdFp256] at h_adj
      exact h_adj
  · have hsq2 : IsSquare (p256Cubic (x2_nat : Fp256)) := hsq_either.resolve_left hsq1
    have hb_ours : ((sqrtP256Raw (p256CubicRaw x1_nat) * sqrtP256Raw (p256CubicRaw x1_nat)) % p256P ==
        p256CubicRaw x1_nat) = false := Bool.eq_false_iff.mpr (mt hbranch_iff.mp hsq1)
    have hb_std : Standards.Rfc9380.is_square (toStdFp256 (p256Cubic (x1_nat : Fp256))) = false :=
      Bool.eq_false_iff.mpr (mt (is_square_iff_isSquare _).mp hsq1)
    simp only [hb_ours, Bool.false_eq_true, ↓reduceIte, hb_std]
    apply Prod.ext
    · rfl
    · set y_ours : Fp256 := P256.sqrtFp256 (p256Cubic (x2_nat : Fp256))
      set y_std : Fp256 := ofStdFp256 (sqrt (toStdFp256 (p256Cubic (x2_nat : Fp256))))
      have hy_ours_val : sqrtP256Raw (p256CubicRaw x2_nat) = y_ours.val := by
        have hlt : sqrtP256Raw (p256CubicRaw x2_nat) < p256P := by
          unfold sqrtP256Raw
          rw [Nat.powMod_def]
          exact Nat.mod_lt _ p256P_prime.pos
        rw [← hsqrt2_F, ZMod.val_natCast_of_lt hlt]
      have hy_sq : y_ours ^ 2 = y_std ^ 2 := by
        have h1 : y_ours ^ 2 = p256Cubic (x2_nat : Fp256) := P256.sqrtFp256_sq_of_isSquare hsq2
        have h2 : toStdFp256 (y_std ^ 2) = toStdFp256 (p256Cubic (x2_nat : Fp256)) := by
          rw [toStdFp256_pow, toStdFp256_ofStdFp256]
          exact hsqrt _ ((is_square_iff_isSquare _).mpr hsq2)
        exact h1.trans (toStdFp256_injective h2).symm
      have h_adj := swuSignAdjust_equiv u y_ours y_std hy_sq
      rw [← hy_ours_val, toStdFp256_ofStdFp256] at h_adj
      exact h_adj

/-- Exact equivalence of `mapToCurveSimpleSWUP256` with `Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f`
(which uses `sqrt_ts_ct P256.Z`) for all `u : Fp256`. -/
theorem mapToCurveSimpleSWUP256_equiv (u : Fp256) :
    toStdPoint (mapToCurveSimpleSWUP256 u) =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f (toStdFp256 u) :=
  mapToCurveSimpleSWUP256_equiv_any_sqrt _ isSqrt_sqrt_ts_ct_p256 u

/-- Exact equivalence of `mapToCurveSimpleSWUP256Raw` with `Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f`
for all `uNat : ℕ`. -/
theorem mapToCurveSimpleSWUP256Raw_equiv (uNat : ℕ) :
    toStdRawPoint (some (mapToCurveSimpleSWUP256Raw uNat)) =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f
        (Standards.GF.ofNat Standards.Sp800186.P256.p uNat) := by
  have hraw : mapToCurveSimpleSWUP256Raw uNat =
      mapToCurveSimpleSWUP256Raw (uNat : Fp256).val := by
    simp only [mapToCurveSimpleSWUP256Raw, ZMod.val_natCast, Nat.mod_mod]
  rw [hraw, ← toRaw_mapToCurveSimpleSWUP256 (uNat : Fp256), toStdRawPoint_toRaw,
    mapToCurveSimpleSWUP256_equiv, toStdFp256_natCast]

private theorem two_ne_zero_p256 : (2 : Fp256) ≠ 0 := by
  have hmod : (2 : ℕ) % p256P ≠ 0 := by decide
  intro h0
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 p256P).mp h0))

private theorem not_isSquare_neg_one_p256 : ¬ IsSquare (-1 : Fp256) := by
  have hm1_ne : (-1 : Fp256) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [ZMod.euler_criterion p256P hm1_ne]
  have hodd : Odd (p256P / 2) := by
    have hmod := P256.p256P_mod_four
    exact ⟨p256P / 4, by omega⟩
  rw [hodd.neg_one_pow]
  intro h
  have h2 : (2 : Fp256) = 0 := by linear_combination -h
  exact two_ne_zero_p256 h2

private theorem isSquare_neg_p256Z : IsSquare (-p256Z) := by
  have hm1_ne : (-1 : Fp256) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hu_sq := Cslib.ForMathlib.ZMod.isSquare_mul_of_not_isSquare_units
    (u := Units.mk0 (-1 : Fp256) hm1_ne) (v := Units.mk0 p256Z p256Z_ne_zero)
    (mt Units.isSquare_coe_iff.mpr not_isSquare_neg_one_p256)
    (mt Units.isSquare_coe_iff.mpr p256Z_not_square)
  simpa [Units.val_mul] using Units.isSquare_coe_iff.mpr hu_sq

/-- On P-256 (`q % 4 = 3`), Appendix F.2.1.2 `sqrt_ratio_3mod4` satisfies `IsSqrtRatio` for every
`v ≠ 0` and every `sqrt` satisfying `IsSqrt`. -/
theorem isSqrtRatio_sqrt_ratio_3mod4_p256
    (sqrt : Standards.Rfc9380.P256.F → Standards.Rfc9380.P256.F)
    (hsqrt : Standards.Rfc9380.IsSqrt sqrt)
    (u v : Fp256) (hv : v ≠ 0) :
    Standards.Rfc9380.IsSqrtRatio Standards.Rfc9380.P256.Z (toStdFp256 u) (toStdFp256 v)
      (Standards.Rfc9380.sqrt_ratio_3mod4 sqrt Standards.Rfc9380.P256.Z
        (toStdFp256 u) (toStdFp256 v)) := by
  unfold Standards.Rfc9380.sqrt_ratio_3mod4 Standards.Rfc9380.IsSqrtRatio
  have hnegZ_sq : IsSquare (-p256Z) := isSquare_neg_p256Z
  have hc2_sq : sqrt (-Standards.Rfc9380.P256.Z) ^ 2 = -Standards.Rfc9380.P256.Z := by
    rw [← toStdFp256_p256Z, ← toStdFp256_neg]
    exact hsqrt _ ((is_square_iff_isSquare _).mpr hnegZ_sq)
  have hc1_eq : 4 * ((Standards.Rfc9380.q Standards.Rfc9380.P256.F - 3) / 4) + 3 = p256P := by
    have hq : Standards.Rfc9380.q Standards.Rfc9380.P256.F = p256P := by
      change Standards.Sp800186.P256.p ^ 1 = p256P
      rw [pow_one, ← p256P_eq_std]
    rw [hq]
    have hmod := P256.p256P_mod_four
    omega
  generalize (Standards.Rfc9380.q Standards.Rfc9380.P256.F - 3) / 4 = c1 at hc1_eq ⊢
  have h2c1 : 2 * c1 + 1 = p256P / 2 := by omega
  have h4c1 : 2 * (2 * c1 + 2) = p256P + 1 := by omega
  have hp_sub1 : p256P - 1 = 2 * (p256P / 2) := by omega
  set y1_F : Fp256 := (v ^ 2 * (u * v)) ^ c1 * (u * v)
  have hy1_std :
      (toStdFp256 v ^ 2 * (toStdFp256 u * toStdFp256 v)) ^ c1 *
        (toStdFp256 u * toStdFp256 v) = toStdFp256 y1_F := by
    simp [y1_F]
  have hy1_sq_v : y1_F ^ 2 * v = (u / v) ^ (p256P / 2) * u := by
    have hv_pow : v ^ (p256P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hv
    have hv_pow2 : (v ^ (p256P / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hp_sub1, hv_pow]
    have hcalc : y1_F ^ 2 * v = u ^ (2 * c1 + 2) * v ^ (6 * c1 + 3) := by
      dsimp only [y1_F]
      calc ((v ^ 2 * (u * v)) ^ c1 * (u * v)) ^ 2 * v
          = ((v ^ 2) ^ c1 * u ^ c1 * v ^ c1) ^ 2 * (u * v) ^ 2 * v := by
            simp only [mul_pow]; ring
        _ = v ^ (2 * c1 * 2) * u ^ (c1 * 2) * v ^ (c1 * 2) * u ^ 2 * v ^ 2 * v := by
            simp only [mul_pow, ← pow_mul]; ring
        _ = (u ^ (c1 * 2) * u ^ 2) * (v ^ (2 * c1 * 2) * v ^ (c1 * 2) * v ^ 2 * v) := by ring
        _ = u ^ (c1 * 2 + 2) * v ^ (2 * c1 * 2 + c1 * 2 + 2 + 1) := by
            simp only [pow_add, pow_one]
        _ = u ^ (2 * c1 + 2) * v ^ (6 * c1 + 3) := by
            congr 2 <;> omega
    have hexp_v : 6 * c1 + 3 = (p256P - 1) + (p256P / 2) := by omega
    have hexp_u : 2 * c1 + 2 = (p256P / 2) + 1 := by omega
    rw [hcalc, hexp_v, hexp_u, pow_add, pow_add, pow_one, hv_pow, one_mul, div_pow, div_eq_mul_inv]
    have hv_inv : v ^ (p256P / 2) = (v ^ (p256P / 2))⁻¹ := by
      have h1 : v ^ (p256P / 2) * v ^ (p256P / 2) = 1 := by simpa [sq] using hv_pow2
      exact eq_inv_of_mul_eq_one_left h1
    rw [← hv_inv]
    ring
  dsimp only
  rw [hy1_std, ← toStdFp256_div]
  by_cases hsq : IsSquare (u / v)
  · have hsq_std : Standards.Rfc9380.is_square (toStdFp256 (u / v)) = true :=
      (is_square_iff_isSquare _).mpr hsq
    have heq_u : y1_F ^ 2 * v = u := by
      by_cases hu0 : u = 0
      · subst hu0
        have hpos : p256P / 2 ≠ 0 := by decide
        simp [hy1_sq_v, zero_pow hpos]
      · have huv_ne : u / v ≠ 0 := div_ne_zero hu0 hv
        have heuler : (u / v) ^ (p256P / 2) = 1 := (ZMod.euler_criterion p256P huv_ne).mp hsq
        rw [hy1_sq_v, heuler, one_mul]
    have htest : toStdFp256 y1_F ^ 2 * toStdFp256 v = toStdFp256 u := by
      rw [← toStdFp256_pow, ← toStdFp256_mul, heq_u]
    simp only [hsq_std, ↓reduceIte, htest, decide_true, Standards.Rfc9380.CMOV,
      Bool.true_eq_false, true_and]
    rw [← toStdFp256_pow]
    congr 1
    exact (eq_div_iff hv).mpr heq_u
  · have hsq_std : Standards.Rfc9380.is_square (toStdFp256 (u / v)) = false :=
      Bool.eq_false_iff.mpr (mt (is_square_iff_isSquare _).mp hsq)
    have hu0 : u ≠ 0 := fun h0 => hsq (by simp [h0])
    have huv_ne : u / v ≠ 0 := div_ne_zero hu0 hv
    have heuler : (u / v) ^ (p256P / 2) = -1 := by
      have hsq1 : ((u / v) ^ (p256P / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← hp_sub1, ZMod.pow_card_sub_one_eq_one huv_ne]
      rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
      · exact absurd ((ZMod.euler_criterion p256P huv_ne).mpr h1) hsq
      · exact hm1
    have hneg_u : y1_F ^ 2 * v = -u := by
      rw [hy1_sq_v, heuler]; ring
    have hne_u : y1_F ^ 2 * v ≠ u := by
      rw [hneg_u]
      intro h
      have h2u : (2 : Fp256) * u = 0 := by linear_combination -h
      exact hu0 ((mul_eq_zero.mp h2u).resolve_left two_ne_zero_p256)
    have htest : ¬ (toStdFp256 y1_F ^ 2 * toStdFp256 v = toStdFp256 u) := by
      rw [← toStdFp256_pow, ← toStdFp256_mul, toStdFp256_eq_iff]
      exact hne_u
    simp only [hsq_std, Bool.false_eq_true, ↓reduceIte, decide_eq_false htest,
      Standards.Rfc9380.CMOV, true_and]
    have hy1_div : y1_F ^ 2 = -(u / v) := by
      rw [← neg_div]
      exact (eq_div_iff hv).mpr hneg_u
    have hc2_F : (ofStdFp256 (sqrt (-Standards.Rfc9380.P256.Z))) ^ 2 = -p256Z := by
      apply toStdFp256_injective
      rw [toStdFp256_pow, toStdFp256_ofStdFp256, hc2_sq, toStdFp256_neg, toStdFp256_p256Z]
    rw [← toStdFp256_ofStdFp256 (sqrt (-Standards.Rfc9380.P256.Z)), ← toStdFp256_mul,
      ← toStdFp256_pow, mul_pow, hy1_div, hc2_F, ← toStdFp256_p256Z, ← toStdFp256_mul]
    congr 1
    ring

private theorem F2_map_to_curve_simple_swu_eq_of
    (sqrt_ratio : Standards.Rfc9380.P256.F → Standards.Rfc9380.P256.F →
      Bool × Standards.Rfc9380.P256.F)
    (A B Z u tv1 tv2_0 tv3 tv4 tv6 tv2 : Standards.Rfc9380.P256.F)
    (htv1 : tv1 = Z * u ^ 2)
    (htv2_0 : tv2_0 = tv1 ^ 2 + tv1)
    (htv3 : tv3 = B * (tv2_0 + 1))
    (htv4 : tv4 = A * Standards.Rfc9380.CMOV Z (-tv2_0) (decide (tv2_0 ≠ 0)))
    (htv6 : tv6 = tv4 ^ 2 * tv4)
    (htv2 : tv2 = (tv3 ^ 2 + A * tv4 ^ 2) * tv3 + B * tv6) :
    Standards.Rfc9380.F2.map_to_curve_simple_swu sqrt_ratio A B Z u =
      let (isQR, y1) := sqrt_ratio tv2 tv6
      let x := Standards.Rfc9380.CMOV (tv1 * tv3) tv3 isQR
      let y := Standards.Rfc9380.CMOV (tv1 * u * y1) y1 isQR
      let y := Standards.Rfc9380.CMOV (-y) y (decide (Standards.Rfc9380.sgn0 u = Standards.Rfc9380.sgn0 y))
      (x / tv4, y) := by
  subst htv2 htv6 htv4 htv3 htv2_0 htv1
  rfl

private theorem sgn0_adjust_eq_of_sq_eq (u ya yb : Fp256) (hsq : ya ^ 2 = yb ^ 2) :
    (if Standards.Rfc9380.sgn0 (toStdFp256 u) ≠ Standards.Rfc9380.sgn0 (toStdFp256 ya)
      then -toStdFp256 ya else toStdFp256 ya) =
    if decide (Standards.Rfc9380.sgn0 (toStdFp256 u) = Standards.Rfc9380.sgn0 (toStdFp256 yb)) = false
      then -toStdFp256 yb else toStdFp256 yb := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · by_cases hs : Standards.Rfc9380.sgn0 (toStdFp256 u) = Standards.Rfc9380.sgn0 (toStdFp256 ya) <;>
      simp [hs]
  · by_cases hyb0 : yb = 0
    · subst hyb0; simp
    · rw [sgn0_neg_of_ne_zero hyb0]
      cases Standards.Rfc9380.sgn0 (toStdFp256 u) <;>
        cases Standards.Rfc9380.sgn0 (toStdFp256 yb) <;>
        simp [← toStdFp256_neg]

/-- Equivalence of `mapToCurveSimpleSWUP256` with RFC 9380 Appendix F.2 straight-line
`F2.map_to_curve_simple_swu` for any `sqrt_ratio` satisfying `IsSqrtRatio` (in particular
`sqrt_ratio_3mod4`), for every `u : Fp256`. -/
theorem mapToCurveSimpleSWUP256_equiv_F2
    (sqrt_ratio : Standards.Rfc9380.P256.F → Standards.Rfc9380.P256.F →
      Bool × Standards.Rfc9380.P256.F)
    (hsr : ∀ u v : Fp256, v ≠ 0 →
      Standards.Rfc9380.IsSqrtRatio Standards.Rfc9380.P256.Z (toStdFp256 u) (toStdFp256 v)
        (sqrt_ratio (toStdFp256 u) (toStdFp256 v)))
    (u : Fp256) :
    toStdPoint (mapToCurveSimpleSWUP256 u) =
      some (Standards.Rfc9380.F2.map_to_curve_simple_swu sqrt_ratio
        Standards.Rfc9380.P256.A Standards.Rfc9380.P256.B Standards.Rfc9380.P256.Z
        (toStdFp256 u)) := by
  have hsqrt_ours : Standards.Rfc9380.IsSqrt (fun x => toStdFp256 (P256.sqrtFp256 (ofStdFp256 x))) := by
    intro y hy
    have hsq : IsSquare (ofStdFp256 y) := by
      rw [← is_square_iff_isSquare, toStdFp256_ofStdFp256]
      exact hy
    dsimp only
    rw [← toStdFp256_pow, P256.sqrtFp256_sq_of_isSquare hsq, toStdFp256_ofStdFp256]
  rw [mapToCurveSimpleSWUP256_equiv_any_sqrt
    (fun x => toStdFp256 (P256.sqrtFp256 (ofStdFp256 x))) hsqrt_ours u]
  congr 1
  set tv1_F : Fp256 := p256Z * u ^ 2
  set tv2_0 : Fp256 := tv1_F ^ 2 + tv1_F
  set tv3_F : Fp256 := p256B * (tv2_0 + 1)
  set tv4_F : Fp256 := p256A * (if tv2_0 = 0 then p256Z else -tv2_0)
  have htv4_ne : tv4_F ≠ 0 := by
    dsimp only [tv4_F]
    split_ifs with h0
    · exact mul_ne_zero p256A_ne_zero p256Z_ne_zero
    · exact mul_ne_zero p256A_ne_zero (neg_ne_zero.mpr h0)
  set tv6_F : Fp256 := tv4_F ^ 3
  have htv6_ne : tv6_F ≠ 0 := pow_ne_zero 3 htv4_ne
  set tv2_F : Fp256 := (tv3_F ^ 2 + p256A * tv4_F ^ 2) * tv3_F + p256B * tv6_F
  have hx1_F : tv3_F / tv4_F =
      if tv2_0 = 0 then p256B / (p256Z * p256A) else (-p256B / p256A) * (1 + tv2_0⁻¹) := by
    dsimp only [tv3_F, tv4_F]
    split_ifs with h0
    · simp only [h0, zero_add, mul_one, mul_comm p256A p256Z]
    · field_simp [p256A_ne_zero, h0]
  have hdiv_gx1 : tv2_F / tv6_F = p256Cubic (tv3_F / tv4_F) := by
    dsimp only [tv2_F, tv6_F, p256Cubic]
    field_simp [htv4_ne]
  have htv1_std : toStdFp256 tv1_F = Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2 := by
    simp [tv1_F]
  have htv2_0_std : toStdFp256 tv2_0 = toStdFp256 tv1_F ^ 2 + toStdFp256 tv1_F := by
    simp [tv2_0]
  have htv3_std : toStdFp256 tv3_F = Standards.Rfc9380.P256.B * (toStdFp256 tv2_0 + 1) := by
    simp [tv3_F]
  have htv4_std : toStdFp256 tv4_F = Standards.Rfc9380.P256.A *
      Standards.Rfc9380.CMOV Standards.Rfc9380.P256.Z (-toStdFp256 tv2_0)
        (decide (toStdFp256 tv2_0 ≠ 0)) := by
    dsimp only [tv4_F, Standards.Rfc9380.CMOV]
    by_cases h0 : tv2_0 = 0
    · simp [h0]
    · have h0' : toStdFp256 tv2_0 ≠ 0 := by
        rw [← toStdFp256_zero]; exact fun h => h0 (toStdFp256_injective h)
      simp only [ite_eq_right h0, h0', ne_eq, not_false_eq_true, decide_true, Bool.true_eq_false,
        ↓reduceIte, toStdFp256_mul, toStdFp256_neg, toStdFp256_p256A]
  have htv6_std : toStdFp256 tv6_F = toStdFp256 tv4_F ^ 2 * toStdFp256 tv4_F := by
    rw [← toStdFp256_pow, ← toStdFp256_mul]
    rfl
  have htv2_std : toStdFp256 tv2_F =
      (toStdFp256 tv3_F ^ 2 + Standards.Rfc9380.P256.A * toStdFp256 tv4_F ^ 2) *
        toStdFp256 tv3_F + Standards.Rfc9380.P256.B * toStdFp256 tv6_F := by
    simp [tv2_F]
  have hinv_zero : Standards.Rfc9380.inv0
      (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
        Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2) = toStdFp256 tv2_0⁻¹ := by
    have : Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
        Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2 = toStdFp256 tv2_0 := by
      have : p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 = tv2_0 := by dsimp [tv2_0, tv1_F]; ring
      rw [← this]; simp
    rw [this, ← toStdFp256_inv0]
  have hx1_lhs : toStdFp256 (tv3_F / tv4_F) =
      if Standards.Rfc9380.inv0
          (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
            Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2) = 0 then
        Standards.Rfc9380.P256.B / (Standards.Rfc9380.P256.Z * Standards.Rfc9380.P256.A)
      else
        (-Standards.Rfc9380.P256.B / Standards.Rfc9380.P256.A) *
          (1 + Standards.Rfc9380.inv0
            (Standards.Rfc9380.P256.Z ^ 2 * toStdFp256 u ^ 4 +
              Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2)) := by
    simp only [hinv_zero, ← toStdFp256_zero, toStdFp256_eq_iff, inv_eq_zero, hx1_F]
    split_ifs <;>
      simp only [toStdFp256_div, toStdFp256_mul, toStdFp256_neg, toStdFp256_add, toStdFp256_one,
        toStdFp256_p256A, toStdFp256_p256B, toStdFp256_p256Z]
  have hx2_eq : toStdFp256 (tv1_F * tv3_F / tv4_F) =
      Standards.Rfc9380.P256.Z * toStdFp256 u ^ 2 * toStdFp256 (tv3_F / tv4_F) := by
    have : tv1_F * tv3_F / tv4_F = p256Z * u ^ 2 * (tv3_F / tv4_F) := by
      dsimp [tv1_F]; ring
    rw [this]; simp
  have hgx1_eq : toStdFp256 (p256Cubic (tv3_F / tv4_F)) =
      toStdFp256 (tv3_F / tv4_F) ^ 3 +
        Standards.Rfc9380.P256.A * toStdFp256 (tv3_F / tv4_F) + Standards.Rfc9380.P256.B := by
    simp [p256Cubic]
  have hgx2_eq : toStdFp256 (p256Cubic (tv1_F * tv3_F / tv4_F)) =
      toStdFp256 (tv1_F * tv3_F / tv4_F) ^ 3 +
        Standards.Rfc9380.P256.A * toStdFp256 (tv1_F * tv3_F / tv4_F) +
        Standards.Rfc9380.P256.B := by
    simp [p256Cubic]
  rw [map_to_curve_simple_swu_eq_of _
    Standards.Rfc9380.P256.A Standards.Rfc9380.P256.B Standards.Rfc9380.P256.Z (toStdFp256 u)
    (toStdFp256 (tv3_F / tv4_F)) (toStdFp256 (tv1_F * tv3_F / tv4_F))
    (toStdFp256 (p256Cubic (tv3_F / tv4_F))) (toStdFp256 (p256Cubic (tv1_F * tv3_F / tv4_F)))
    hx1_lhs hgx1_eq hx2_eq hgx2_eq,
    F2_map_to_curve_simple_swu_eq_of sqrt_ratio
      Standards.Rfc9380.P256.A Standards.Rfc9380.P256.B Standards.Rfc9380.P256.Z (toStdFp256 u)
      (toStdFp256 tv1_F) (toStdFp256 tv2_0) (toStdFp256 tv3_F) (toStdFp256 tv4_F)
      (toStdFp256 tv6_F) (toStdFp256 tv2_F)
      htv1_std htv2_0_std htv3_std htv4_std htv6_std htv2_std]
  have hspec := hsr tv2_F tv6_F htv6_ne
  cases hsr_val : sqrt_ratio (toStdFp256 tv2_F) (toStdFp256 tv6_F) with
  | mk isQR y1_std =>
    rw [hsr_val] at hspec
    dsimp only [Standards.Rfc9380.IsSqrtRatio] at hspec
    rw [← toStdFp256_div, hdiv_gx1] at hspec
    dsimp only
    by_cases hsq : IsSquare (p256Cubic (tv3_F / tv4_F))
    · have hsq_std : Standards.Rfc9380.is_square (toStdFp256 (p256Cubic (tv3_F / tv4_F))) = true :=
        (is_square_iff_isSquare _).mpr hsq
      rw [ite_eq_left hsq_std] at hspec
      rcases hspec with ⟨rfl, hy1_sq⟩
      simp only [hsq_std, ↓reduceIte, Standards.Rfc9380.CMOV, Bool.true_eq_false]
      apply Prod.ext
      · rw [toStdFp256_div]
      · dsimp only
        have hya_sq : (P256.sqrtFp256 (p256Cubic (tv3_F / tv4_F))) ^ 2 = p256Cubic (tv3_F / tv4_F) :=
          P256.sqrtFp256_sq_of_isSquare hsq
        have hyb_sq : (ofStdFp256 y1_std) ^ 2 = p256Cubic (tv3_F / tv4_F) := by
          apply toStdFp256_injective
          rw [toStdFp256_pow, toStdFp256_ofStdFp256]
          exact hy1_sq
        rw [ofStdFp256_toStdFp256, ← toStdFp256_ofStdFp256 y1_std]
        exact sgn0_adjust_eq_of_sq_eq u (P256.sqrtFp256 (p256Cubic (tv3_F / tv4_F)))
          (ofStdFp256 y1_std) (hya_sq.trans hyb_sq.symm)
    · have hsq_std : Standards.Rfc9380.is_square (toStdFp256 (p256Cubic (tv3_F / tv4_F))) = false :=
        Bool.eq_false_iff.mpr (mt (is_square_iff_isSquare _).mp hsq)
      rw [ite_eq_right (by simp [hsq_std])] at hspec
      rcases hspec with ⟨rfl, hy1_sq⟩
      simp only [hsq_std, Bool.false_eq_true, ↓reduceIte, Standards.Rfc9380.CMOV]
      have htv2_ne : tv2_0 ≠ 0 := fun h0 => by
        rw [hx1_F, ite_eq_left h0] at hsq
        exact hsq p256_exceptional_isSquare
      have hx1_nonex : tv3_F / tv4_F = (-p256B / p256A) * (1 + tv2_0⁻¹) := by
        rw [hx1_F, ite_eq_right htv2_ne]
      have hcube : p256Cubic (tv1_F * tv3_F / tv4_F) =
          p256Z * (p256Z * u ^ 3) ^ 2 * p256Cubic (tv3_F / tv4_F) := by
        have hden_eq : p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 = tv2_0 := by
          dsimp only [tv2_0, tv1_F]; ring
        have hden_ne : p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2 ≠ 0 := hden_eq.symm ▸ htv2_ne
        have h1 := swu_cubic_x2_eq u hden_ne
        have heq_x1 : (-p256B / p256A) * (1 + (p256Z ^ 2 * u ^ 4 + p256Z * u ^ 2)⁻¹) =
            tv3_F / tv4_F := by
          rw [hden_eq, ← hx1_nonex]
        have heq_x2 : p256Z * u ^ 2 * (tv3_F / tv4_F) = tv1_F * tv3_F / tv4_F := by
          dsimp only [tv1_F]; ring
        dsimp only at h1
        rw [heq_x1, heq_x2] at h1
        exact h1
      have hgx2_sq : IsSquare (p256Cubic (tv1_F * tv3_F / tv4_F)) := by
        refine ⟨p256Z * u ^ 3 * ofStdFp256 y1_std, ?_⟩
        have hy1_F_sq : (ofStdFp256 y1_std) ^ 2 = p256Z * p256Cubic (tv3_F / tv4_F) := by
          apply toStdFp256_injective
          rw [toStdFp256_pow, toStdFp256_ofStdFp256, hy1_sq, toStdFp256_mul, toStdFp256_p256Z]
        rw [hcube]
        calc p256Z * (p256Z * u ^ 3) ^ 2 * p256Cubic (tv3_F / tv4_F)
            = (p256Z * u ^ 3) ^ 2 * (p256Z * p256Cubic (tv3_F / tv4_F)) := by ring
          _ = (p256Z * u ^ 3) ^ 2 * (ofStdFp256 y1_std) ^ 2 := by rw [hy1_F_sq]
          _ = (p256Z * u ^ 3 * ofStdFp256 y1_std) * (p256Z * u ^ 3 * ofStdFp256 y1_std) := by ring
      apply Prod.ext
      · rw [toStdFp256_div, toStdFp256_mul]
      · dsimp only
        have hyb_std : toStdFp256 tv1_F * toStdFp256 u * y1_std =
            toStdFp256 (tv1_F * u * ofStdFp256 y1_std) := by
          rw [← toStdFp256_ofStdFp256 y1_std]
          simp
        rw [hyb_std, ofStdFp256_toStdFp256]
        have hya_sq : (P256.sqrtFp256 (p256Cubic (tv1_F * tv3_F / tv4_F))) ^ 2 =
            p256Cubic (tv1_F * tv3_F / tv4_F) := P256.sqrtFp256_sq_of_isSquare hgx2_sq
        have hyb_sq : (tv1_F * u * ofStdFp256 y1_std) ^ 2 = p256Cubic (tv1_F * tv3_F / tv4_F) := by
          have hy1_F_sq : (ofStdFp256 y1_std) ^ 2 = p256Z * p256Cubic (tv3_F / tv4_F) := by
            apply toStdFp256_injective
            rw [toStdFp256_pow, toStdFp256_ofStdFp256, hy1_sq, toStdFp256_mul, toStdFp256_p256Z]
          rw [hcube]
          dsimp only [tv1_F]
          calc (p256Z * u ^ 2 * u * ofStdFp256 y1_std) ^ 2
              = (p256Z * u ^ 3) ^ 2 * (ofStdFp256 y1_std) ^ 2 := by ring
            _ = (p256Z * u ^ 3) ^ 2 * (p256Z * p256Cubic (tv3_F / tv4_F)) := by rw [hy1_F_sq]
            _ = p256Z * (p256Z * u ^ 3) ^ 2 * p256Cubic (tv3_F / tv4_F) := by ring
        exact sgn0_adjust_eq_of_sq_eq u (P256.sqrtFp256 (p256Cubic (tv1_F * tv3_F / tv4_F)))
          (tv1_F * u * ofStdFp256 y1_std) (hya_sq.trans hyb_sq.symm)

/-! ## 7. P-256 curve addition and `clear_cofactor` (RFC 9380 Section 7) -/

/-- Exact unconditional equivalence between Mathlib's `P256Point` group addition and
`Standards.Rfc9380.P256.E.add`. -/
theorem p256_add_equiv (P Q : P256Point) :
    toStdPoint (P + Q) = Standards.Rfc9380.P256.E.add (toStdPoint P) (toStdPoint Q) := by
  cases P with
  | zero =>
    change toStdPoint (0 + Q) = Standards.Rfc9380.P256.E.add none (toStdPoint Q)
    rw [zero_add]
    cases Q <;> rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change toStdPoint (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
        Standards.Rfc9380.P256.E.add (some (toStdFp256 x₁, toStdFp256 y₁)) none
      rw [add_zero]
      rfl
    | some x₂ y₂ h₂ =>
      have hnegY : P256Affine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, P256Affine, p256Curve]
      have hnegY1 : P256Affine.negY x₁ y₁ = -y₁ := by
        simp [WeierstrassCurve.Affine.negY, P256Affine, p256Curve]
      simp only [toStdPoint, Standards.Weierstrass.add]
      by_cases hinv : x₁ = x₂ ∧ y₁ = -y₂
      · rcases hinv with ⟨rfl, hy⟩
        have hcond : toStdFp256 x₁ = toStdFp256 x₁ ∧ toStdFp256 y₁ = -toStdFp256 y₂ := by
          exact ⟨rfl, by rw [hy, toStdFp256_neg]⟩
        rw [ite_eq_left hcond]
        have hQneg : WeierstrassCurve.Affine.Point.some (W' := P256Affine) x₁ y₂ h₂ =
            -(WeierstrassCurve.Affine.Point.some (W' := P256Affine) x₁ y₁ h₁) := by
          rw [WeierstrassCurve.Affine.Point.neg_some]
          congr 1
          rw [hnegY1, hy, neg_neg]
        rw [hQneg, add_neg_cancel]
      · have hcond : ¬ (toStdFp256 x₁ = toStdFp256 x₂ ∧ toStdFp256 y₁ = -toStdFp256 y₂) := by
          rintro ⟨hx, hy⟩
          rw [← toStdFp256_neg] at hy
          exact hinv ⟨toStdFp256_injective hx, toStdFp256_injective hy⟩
        rw [ite_eq_right hcond]
        have hnot_opp : ¬ (x₁ = x₂ ∧ y₁ = P256Affine.negY x₂ y₂) := by
          rwa [hnegY]
        have hadd_def :
            WeierstrassCurve.Affine.Point.some (W' := P256Affine) x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some (W' := P256Affine) x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some
              (P256Affine.addX x₁ x₂ (P256Affine.slope x₁ x₂ y₁ y₂))
              (P256Affine.addY x₁ x₂ y₁ (P256Affine.slope x₁ x₂ y₁ y₂))
              (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hnot_opp) := by
          rw [WeierstrassCurve.Affine.Point.add_some]
          by_cases hx : x₁ = x₂
          · have hne : y₁ ≠ -y₂ := fun hy => hnot_opp ⟨hx, by rw [hnegY, hy]⟩
            simp [hx, P256Affine, p256Curve, hne]
          · simp [hx]
        rw [hadd_def]
        simp only [Option.some.injEq]
        have hslope_eq : toStdFp256 (P256Affine.slope x₁ x₂ y₁ y₂) =
            if toStdFp256 x₁ = toStdFp256 x₂ then
              (3 * toStdFp256 x₁ ^ 2 + Standards.Rfc9380.P256.E.a) / (2 * toStdFp256 y₁)
            else
              (toStdFp256 y₂ - toStdFp256 y₁) / (toStdFp256 x₂ - toStdFp256 x₁) := by
          by_cases hx : x₁ = x₂
          · subst hx
            have hne : y₁ ≠ P256Affine.negY x₁ y₂ := fun hy => hnot_opp ⟨rfl, hy⟩
            have hy_eq : y₁ = y₂ := by
              have heq1 := (P256Affine_equation_iff x₁ y₁).mp h₁.1
              have heq2 := (P256Affine_equation_iff x₁ y₂).mp h₂.1
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with h | h
              · exact h
              · exact absurd (by rwa [hnegY]) hne
            subst hy_eq
            rw [ite_eq_left rfl, WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
            have h2y : 2 * y₁ = y₁ + y₁ := two_mul y₁
            have h2 : toStdFp256 (2 : Fp256) = (2 : Standards.Rfc9380.P256.F) := by
              apply Fin.ext
              change (2 : Fp256).val = 2 % Standards.Sp800186.P256.p
              rw [← p256P_eq_std]
              rfl
            have h3 : toStdFp256 (3 : Fp256) = (3 : Standards.Rfc9380.P256.F) := by
              apply Fin.ext
              change (3 : Fp256).val = 3 % Standards.Sp800186.P256.p
              rw [← p256P_eq_std]
              rfl
            simp [P256Affine, p256Curve, Standards.Rfc9380.P256.E, ← h2y, h2, h3]
          · have hx_std : toStdFp256 x₁ ≠ toStdFp256 x₂ := fun h => hx (toStdFp256_injective h)
            rw [ite_eq_right hx_std, WeierstrassCurve.Affine.slope_of_X_ne hx]
            have hneg_div : (y₁ - y₂) / (x₁ - x₂) = (y₂ - y₁) / (x₂ - x₁) := by
              have hne1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              have hne2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
              field_simp [hne1, hne2]
              ring
            rw [hneg_div]
            simp
        have haddX_eq : P256Affine.addX x₁ x₂ (P256Affine.slope x₁ x₂ y₁ y₂) =
            (P256Affine.slope x₁ x₂ y₁ y₂) ^ 2 - x₁ - x₂ := by
          simp [WeierstrassCurve.Affine.addX, P256Affine, p256Curve]
        have haddY_eq : P256Affine.addY x₁ x₂ y₁ (P256Affine.slope x₁ x₂ y₁ y₂) =
            P256Affine.slope x₁ x₂ y₁ y₂ *
              (x₁ - P256Affine.addX x₁ x₂ (P256Affine.slope x₁ x₂ y₁ y₂)) - y₁ := by
          simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, P256Affine, p256Curve]
          ring
        rw [haddY_eq, haddX_eq]
        simp only [toStdFp256_sub, toStdFp256_mul, toStdFp256_pow, hslope_eq]

private theorem clear_cofactor_one_p256
    (Q : Option (Standards.Rfc9380.P256.F × Standards.Rfc9380.P256.F)) :
    Standards.Rfc9380.clear_cofactor Standards.Rfc9380.P256.E 1 Q = Q := by
  cases Q <;>
    simp [Standards.Rfc9380.clear_cofactor, Standards.Weierstrass.mul, Standards.iterate,
      Standards.Weierstrass.add]

/-- Cofactor clearing (`h_eff = 1`) for NIST P-256 is the identity on both sides. -/
theorem clear_cofactor_p256_equiv (dst : List Cslib.Crypto.Byte) (P : P256Point) :
    toStdPoint ((p256HashToCurveSuite dst).clearCofactor P) =
      Standards.Rfc9380.clear_cofactor Standards.Rfc9380.P256.E 1 (toStdPoint P) := by
  rw [p256HashToCurveSuite_clearCofactor, clear_cofactor_one_p256]

/-! ## 8. Full suites `P256_XMD:SHA-256_SSWU_RO_` and `P256_XMD:SHA-256_SSWU_NU_` (RFC 9380 Sections 3 & 8.2) -/

/-- The suite identifier string `"P256_XMD:SHA-256_SSWU_RO_"` matches identically. -/
theorem p256HashToCurveSuite_suiteId_equiv (dst : List Cslib.Crypto.Byte) :
    Standards.Rfc8032.ascii (p256HashToCurveSuite dst).suiteId =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.ID :=
  rfl

private theorem suite_encode_hash_to_curve {F' Pt : Type} {p m : ℕ} [NeZero p]
    [Standards.Rfc9380.Basis F' p m] (S' : Standards.Rfc9380.Suite F' Pt)
    (h : S'.encoding = .hash_to_curve) (DST msg : Standards.Bytes) :
    S'.encode DST msg =
      Standards.Rfc9380.hash_to_curve S'.E
        (Standards.Rfc9380.hash_to_field F' DST S'.L S'.expand_message)
        S'.f (Standards.Rfc9380.clear_cofactor S'.E S'.h_eff) msg := by
  unfold Standards.Rfc9380.Suite.encode
  rw [h]

private theorem suite_encode_encode_to_curve {F' Pt : Type} {p m : ℕ} [NeZero p]
    [Standards.Rfc9380.Basis F' p m] (S' : Standards.Rfc9380.Suite F' Pt)
    (h : S'.encoding = .encode_to_curve) (DST msg : Standards.Bytes) :
    S'.encode DST msg =
      Standards.Rfc9380.encode_to_curve
        (Standards.Rfc9380.hash_to_field F' DST S'.L S'.expand_message)
        S'.f (Standards.Rfc9380.clear_cofactor S'.E S'.h_eff) msg := by
  unfold Standards.Rfc9380.Suite.encode
  rw [h]

private theorem hashToCurve_suite_equiv
    {F G F' Pt : Type} [AddCommGroup G]
    (toF' : F → F') (toPt : G → Pt)
    (S : HashToCurveSuite F G) (E' : Standards.Rfc9380.PointOperations Pt)
    (htf' : Standards.Bytes → (count : ℕ) → Option (Vector F' count))
    (f' : F' → Pt) (clr' : Pt → Pt)
    (msg : List Cslib.Crypto.Byte) (msg' : Standards.Bytes)
    (hhtf : (S.hashToField msg 2).map (·.map toF') = (htf' msg' 2).map Vector.toList)
    (hmap : ∀ u, toPt (S.mapToCurve u) = f' (toF' u))
    (hadd : ∀ P Q, toPt (P + Q) = E'.add (toPt P) (toPt Q))
    (hclr : ∀ P, toPt (S.clearCofactor P) = clr' (toPt P)) :
    (S.hashToCurve msg).map toPt =
      Standards.Rfc9380.hash_to_curve E' htf' f' clr' msg' := by
  unfold HashToCurveSuite.hashToCurve Standards.Rfc9380.hash_to_curve
  generalize S.hashToField msg 2 = xs at hhtf ⊢
  generalize htf' msg' 2 = vs at hhtf ⊢
  cases xs with
  | none =>
    cases vs with
    | none => rfl
    | some v => simp at hhtf
  | some us =>
    cases vs with
    | none => simp at hhtf
    | some v =>
      simp only [Option.map_some, Option.some.injEq] at hhtf
      have hlen : us.length = 2 := by simpa using congrArg List.length hhtf
      rcases us with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hlen
      have hv0 : toF' u0 = v[0] := by
        have h := congrArg (·[0]?) hhtf
        simp only [List.map_cons, List.getElem?_cons_zero] at h
        rw [List.getElem?_eq_getElem (by simp)] at h
        simpa using h
      have hv1 : toF' u1 = v[1] := by
        have h := congrArg (·[1]?) hhtf
        simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
        rw [List.getElem?_eq_getElem (by simp)] at h
        simpa using h
      simp only [Option.map_some, Option.bind_eq_bind, option_some_bind, Option.pure_def,
        Option.some.injEq]
      rw [hclr, hadd, hmap, hmap, hv0, hv1]

private theorem encodeToCurve_suite_equiv
    {F G F' Pt : Type} [AddCommGroup G]
    (toF' : F → F') (toPt : G → Pt)
    (S : HashToCurveSuite F G)
    (htf' : Standards.Bytes → (count : ℕ) → Option (Vector F' count))
    (f' : F' → Pt) (clr' : Pt → Pt)
    (msg : List Cslib.Crypto.Byte) (msg' : Standards.Bytes)
    (hhtf : (S.hashToField msg 1).map (·.map toF') = (htf' msg' 1).map Vector.toList)
    (hmap : ∀ u, toPt (S.mapToCurve u) = f' (toF' u))
    (hclr : ∀ P, toPt (S.clearCofactor P) = clr' (toPt P)) :
    (S.encodeToCurve msg).map toPt =
      Standards.Rfc9380.encode_to_curve htf' f' clr' msg' := by
  unfold HashToCurveSuite.encodeToCurve Standards.Rfc9380.encode_to_curve
  generalize S.hashToField msg 1 = xs at hhtf ⊢
  generalize htf' msg' 1 = vs at hhtf ⊢
  cases xs with
  | none =>
    cases vs with
    | none => rfl
    | some v => simp at hhtf
  | some us =>
    cases vs with
    | none => simp at hhtf
    | some v =>
      simp only [Option.map_some, Option.some.injEq] at hhtf
      have hlen : us.length = 1 := by simpa using congrArg List.length hhtf
      rcases us with _ | ⟨u0, _ | _⟩ <;> simp at hlen
      have hv0 : toF' u0 = v[0] := by
        have h := congrArg (·[0]?) hhtf
        simp only [List.map_cons, List.getElem?_cons_zero] at h
        rw [List.getElem?_eq_getElem (by simp)] at h
        simpa using h
      simp only [Option.map_some, Option.bind_eq_bind, option_some_bind, Option.pure_def,
        Option.some.injEq]
      rw [hclr, hmap, hv0]

private theorem p256HashToCurve_of_htf (dst msg : List Cslib.Crypto.Byte) (dstStd : Standards.Bytes)
    (hhtf : ((p256HashToCurveSuite dst).hashToField msg 2).map (·.map toStdFp256) =
      (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F dstStd 48
        (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes)
        (toStdBytes msg) 2).map Vector.toList) :
    ((p256HashToCurveSuite dst).hashToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.encode dstStd (toStdBytes msg) := by
  rw [suite_encode_hash_to_curve Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO rfl]
  exact hashToCurve_suite_equiv toStdFp256 toStdPoint (p256HashToCurveSuite dst)
    Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.E
    (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F dstStd
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.L
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.expand_message)
    Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f
    (Standards.Rfc9380.clear_cofactor Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.E
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.h_eff)
    msg (toStdBytes msg) hhtf mapToCurveSimpleSWUP256_equiv p256_add_equiv
    (clear_cofactor_p256_equiv dst)

private theorem p256EncodeToCurve_of_htf (dst msg : List Cslib.Crypto.Byte) (dstStd : Standards.Bytes)
    (hhtf : ((p256HashToCurveSuite dst).hashToField msg 1).map (·.map toStdFp256) =
      (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F dstStd 48
        (Standards.Rfc9380.expand_message_xmd Standards.Fips180.SHA256.bytes)
        (toStdBytes msg) 1).map Vector.toList) :
    ((p256HashToCurveSuite dst).encodeToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.encode dstStd (toStdBytes msg) := by
  rw [suite_encode_encode_to_curve Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU rfl]
  exact encodeToCurve_suite_equiv toStdFp256 toStdPoint (p256HashToCurveSuite dst)
    (Standards.Rfc9380.hash_to_field Standards.Rfc9380.P256.F dstStd
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.L
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.expand_message)
    Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.f
    (Standards.Rfc9380.clear_cofactor Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.E
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.h_eff)
    msg (toStdBytes msg) hhtf mapToCurveSimpleSWUP256_equiv
    (clear_cofactor_p256_equiv dst)

/-- Full end-to-end equivalence for `P256_XMD:SHA-256_SSWU_RO_` (`hash_to_curve`) on short DSTs
(`dst.length ≤ 255`), parameterized by `SHA256Equiv`. -/
theorem p256HashToCurveSuite_hashToCurve_equiv_short_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hdst : dst.length ≤ 255)
    (hmax : 64 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).hashToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.encode (toStdBytes dst) (toStdBytes msg) :=
  p256HashToCurve_of_htf dst msg (toStdBytes dst)
    (p256HashToCurveSuite_hashToField_equiv_short_dst h_sha256 dst msg 2 hdst hmax)

/-- Full end-to-end equivalence for `P256_XMD:SHA-256_SSWU_RO_` (`hash_to_curve`) on any non-empty
DST (short or oversize, composed with `DST_xmd`), parameterized by `SHA256Equiv`. -/
theorem p256HashToCurveSuite_hashToCurve_equiv_any_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 61)
    (hmax : 64 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 32) + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).hashToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.encode
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA256.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        (toStdBytes msg) :=
  p256HashToCurve_of_htf dst msg _
    (p256HashToCurveSuite_hashToField_equiv_any_dst h_sha256 dst msg 2 hpos hlong hmax)

/-- Executable `p256HashToCurveRaw` matches `P256_XMD_SHA256_SSWU_RO.encode` on short DSTs. -/
theorem p256HashToCurveRaw_equiv_short_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hdst : dst.length ≤ 255)
    (hmax : 64 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 61) :
    (p256HashToCurveRaw dst msg).map toStdRawPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.encode (toStdBytes dst) (toStdBytes msg) := by
  rw [p256HashToCurveRaw_eq, Option.map_map]
  have hcomp : toStdRawPoint ∘ P256.toRaw = toStdPoint := funext toStdRawPoint_toRaw
  rw [hcomp]
  exact p256HashToCurveSuite_hashToCurve_equiv_short_dst h_sha256 dst msg hdst hmax

/-- Executable `p256HashToCurveRaw` matches `P256_XMD_SHA256_SSWU_RO.encode` on any non-empty DST. -/
theorem p256HashToCurveRaw_equiv_any_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 61)
    (hmax : 64 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 32) + 1 < 2 ^ 61) :
    (p256HashToCurveRaw dst msg).map toStdRawPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.encode
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA256.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        (toStdBytes msg) := by
  rw [p256HashToCurveRaw_eq, Option.map_map]
  have hcomp : toStdRawPoint ∘ P256.toRaw = toStdPoint := funext toStdRawPoint_toRaw
  rw [hcomp]
  exact p256HashToCurveSuite_hashToCurve_equiv_any_dst h_sha256 dst msg hpos hlong hmax

/-- Full end-to-end equivalence for `P256_XMD:SHA-256_SSWU_NU_` (`encode_to_curve`) on short DSTs,
parameterized by `SHA256Equiv`. -/
theorem p256HashToCurveSuite_encodeToCurve_equiv_short_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hdst : dst.length ≤ 255)
    (hmax : 64 + msg.length + 2 + 1 + dst.length + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).encodeToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.encode (toStdBytes dst) (toStdBytes msg) :=
  p256EncodeToCurve_of_htf dst msg (toStdBytes dst)
    (p256HashToCurveSuite_hashToField_equiv_short_dst h_sha256 dst msg 1 hdst hmax)

/-- Full end-to-end equivalence for `P256_XMD:SHA-256_SSWU_NU_` (`encode_to_curve`) on any
non-empty DST (short or oversize, composed with `DST_xmd`), parameterized by `SHA256Equiv`. -/
theorem p256HashToCurveSuite_encodeToCurve_equiv_any_dst (h_sha256 : SHA256Equiv)
    (dst msg : List Cslib.Crypto.Byte)
    (hpos : 0 < dst.length)
    (hlong : 255 < dst.length → 17 + dst.length < 2 ^ 61)
    (hmax : 64 + msg.length + 2 + 1 + (if dst.length ≤ 255 then dst.length else 32) + 1 < 2 ^ 61) :
    ((p256HashToCurveSuite dst).encodeToCurve msg).map toStdPoint =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_NU.encode
        (Standards.Rfc9380.DST_xmd Standards.Fips180.SHA256.bytes (toStdBytes dst)
          ⟨by simpa [Standards.Rfc9380.IsTag] using hpos, by simpa using hlong⟩)
        (toStdBytes msg) :=
  p256EncodeToCurve_of_htf dst msg _
    (p256HashToCurveSuite_hashToField_equiv_any_dst h_sha256 dst msg 1 hpos hlong hmax)

/-! ## 9. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `HashEquiv`, `expandMessageXmd_equiv_short_dst`, and
`expandMessageXmd_equiv_any_dst` (both short and oversize 256-byte DST) using a concrete
`Standards.Hash`. -/
example :
    ∃ (H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte) (H_std : Standards.Hash)
      (msg dstShort dstLong : List Cslib.Crypto.Byte),
      HashEquiv H_ours H_std ∧
      dstShort.length ≤ 255 ∧
      H_std.B + msg.length + 2 + 1 + dstShort.length + 1 < H_std.max ∧
      0 < dstLong.length ∧
      255 < dstLong.length ∧
      17 + dstLong.length < H_std.max ∧
      H_std.B + msg.length + 2 + 1 + H_std.L + 1 < H_std.max := by
  let H_ours : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte := fun _ => List.replicate 32 0
  let H_std : Standards.Hash :=
    ⟨64, 32, 2 ^ 61, fun _ _ => Vector.replicate 32 0, by decide⟩
  refine ⟨H_ours, H_std, [0x61, 0x62, 0x63], [0x44, 0x53, 0x54], List.replicate 256 0x41,
    ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro xs _
    simp [H_ours, H_std]
  · rw [List.length_replicate]; decide
  · rw [List.length_replicate]; decide
  · rw [List.length_replicate]; decide
  · dsimp only [H_std]; decide

/-- Non-vacuity witness for the SHA-256 and SHA-512 length/tag preconditions (both short DST and
256-byte oversize DST). -/
example :
    let dstShort : List Cslib.Crypto.Byte := [0x54, 0x45, 0x53, 0x54]
    let dstLong : List Cslib.Crypto.Byte := List.replicate 256 0x41
    let msg : List Cslib.Crypto.Byte := [0x61, 0x62, 0x63]
    dstShort.length ≤ 255 ∧
    64 + msg.length + 2 + 1 + dstShort.length + 1 < 2 ^ 61 ∧
    0 < dstLong.length ∧
    (255 < dstLong.length → 17 + dstLong.length < 2 ^ 61) ∧
    64 + msg.length + 2 + 1 + (if dstLong.length ≤ 255 then dstLong.length else 32) + 1 < 2 ^ 61 ∧
    128 + msg.length + 2 + 1 + dstShort.length + 1 < 2 ^ 125 ∧
    128 + msg.length + 2 + 1 + (if dstLong.length ≤ 255 then dstLong.length else 64) + 1 < 2 ^ 125 := by
  refine ⟨by decide, by decide, ?_, fun _ => ?_, ?_, by decide, ?_⟩
  · rw [List.length_replicate]; decide
  · rw [List.length_replicate]; decide
  · rw [List.length_replicate]; decide
  · rw [List.length_replicate]; decide

/-- Non-vacuity witness for the exceptional `tv1 = 0` inputs of `map_to_curve_simple_swu` on P-256:
both `u = 0` and a concrete nonzero `u` satisfying `Z * u² = -1` trigger `tv1 = 0` and agree with
`Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f`. -/
example :
    let u0 : Fp256 := 0
    let uEx : Fp256 := P256.sqrtFp256 ((-p256Z)⁻¹)
    p256Z ^ 2 * u0 ^ 4 + p256Z * u0 ^ 2 = 0 ∧
    uEx ≠ 0 ∧
    p256Z ^ 2 * uEx ^ 4 + p256Z * uEx ^ 2 = 0 ∧
    toStdPoint (mapToCurveSimpleSWUP256 u0) =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f (toStdFp256 u0) ∧
    toStdPoint (mapToCurveSimpleSWUP256 uEx) =
      Standards.Rfc9380.P256_XMD_SHA256_SSWU_RO.f (toStdFp256 uEx) := by
  have hnegZ_sq : IsSquare (-p256Z) := isSquare_neg_p256Z
  have hinv_sq : IsSquare ((-p256Z)⁻¹) := hnegZ_sq.inv
  have huEx_sq : (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 2 = (-p256Z)⁻¹ :=
    P256.sqrtFp256_sq_of_isSquare hinv_sq
  have hnegZ_ne : -p256Z ≠ 0 := neg_ne_zero.mpr p256Z_ne_zero
  have huEx_ne : P256.sqrtFp256 ((-p256Z)⁻¹) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at huEx_sq
    exact inv_ne_zero hnegZ_ne huEx_sq.symm
  have hzu2 : p256Z * (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 2 = -1 := by
    rw [huEx_sq, inv_neg, mul_neg, mul_inv_cancel₀ p256Z_ne_zero]
  refine ⟨by ring, huEx_ne, ?_, mapToCurveSimpleSWUP256_equiv 0,
    mapToCurveSimpleSWUP256_equiv _⟩
  calc p256Z ^ 2 * (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 4 + p256Z * (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 2
      = (p256Z * (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 2) ^ 2 +
          p256Z * (P256.sqrtFp256 ((-p256Z)⁻¹)) ^ 2 := by ring
    _ = (-1) ^ 2 + (-1) := by rw [hzu2]
    _ = 0 := by ring

end SpecEquiv.Rfc9380HashToCurve
