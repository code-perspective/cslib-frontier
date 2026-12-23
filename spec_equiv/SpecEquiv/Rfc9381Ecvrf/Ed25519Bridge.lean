/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import Standards.Rfc9381
import SpecEquiv.Rfc9381Ecvrf.Sha512Bridge

/-!
# Ed25519 and Little-Endian Codec Bridge (`Cslib.Crypto.Ed25519` vs `Standards.Rfc9381.EDWARDS25519_SHA512`)

Proves unconditional equivalence between the `Cslib.Crypto.Ed25519` curve arithmetic, canonical
point compression/decompression, scalar clamping, and public-key derivation and the corresponding
operations in `Standards.Rfc9381.EDWARDS25519_SHA512` / `Standards.Rfc8032.Ed25519`.
-/

namespace SpecEquiv.Rfc9381Ecvrf

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.EdDSABUFF
open Standards Standards.Rfc7748 Standards.Rfc8032 Standards.Rfc9381

/-! ### 1. Little-endian integer codec bridge -/

theorem natOfBytesLE_bytesToStd (bs : List Cslib.Crypto.Byte) :
    natOfBytesLE (bytesToStd bs) = bytesToNatLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.val + 256 * natOfBytesLE (bytesToStd bs) = b.val + 256 * bytesToNatLE bs
    rw [ih]

theorem bytesToNatLE_stdToBytes (bs : Standards.Bytes) :
    bytesToNatLE (stdToBytes bs) = natOfBytesLE bs := by
  rw [← natOfBytesLE_bytesToStd, bytesToStd_stdToBytes]

theorem bytesLE_toList_eq_natToBytesLE (len n : ℕ) (h : n < 2 ^ (8 * len)) :
    (Standards.bytesLE (n := len) (.ofNatLT n h)).toList = bytesToStd (natToBytesLE len n) := by
  induction len generalizing n with
  | zero =>
    simp [Standards.bytesLE, natToBytesLE]
  | succ len ih =>
    have hdiv : n / 256 < 2 ^ (8 * len) := by
      rw [Nat.mul_succ, Nat.pow_add] at h
      omega
    have hrec := ih (n / 256) hdiv
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [Vector.length_toList] at hi
    cases i with
    | zero =>
      simp only [Vector.getElem_toList, Standards.bytesLE, Vector.getElem_ofFn,
        Nat.mul_zero, natToBytesLE, bytesToStd_cons, List.getElem_cons_zero]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    | succ i =>
      have hi' : i < len := by omega
      have hget : (Standards.bytesLE (n := len) (.ofNatLT (n / 256) hdiv)).toList[i]'(by simp [hi']) =
          (bytesToStd (natToBytesLE len (n / 256)))[i]'(by simp [hi']) := by
        have hopt := congrArg (fun l : Standards.Bytes => l[i]?) hrec
        rw [List.getElem?_eq_getElem (by simp [hi']), List.getElem?_eq_getElem (by simp [hi'])] at hopt
        exact Option.some.inj hopt
      simp only [Vector.getElem_toList, natToBytesLE, bytesToStd_cons, List.getElem_cons_succ,
        ← hget]
      simp only [Standards.bytesLE, Vector.getElem_ofFn]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul, show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_add,
        show 8 + 8 * i = 8 * (i + 1) by omega]

theorem int_to_string_edwards_eq (a len : ℕ) (h : a < 256 ^ len) :
    ∃ v, EDWARDS25519_SHA512.int_to_string a len = some v ∧
      v.toList = bytesToStd (natToBytesLE len a) := by
  have hlt : a < 2 ^ (8 * len) := by rwa [Nat.pow_mul]
  refine ⟨Standards.bytesLE (.ofNatLT a hlt), ?_, bytesLE_toList_eq_natToBytesLE len a hlt⟩
  simp only [EDWARDS25519_SHA512, Rfc8017.I2OSP, not_le.mpr h, ↓reduceDIte, Option.map_some,
    bytesBE, Vector.reverse_reverse]

theorem int_to_string_edwards_one (ctr : ℕ) (h : ctr < 256) :
    EDWARDS25519_SHA512.int_to_string ctr 1 =
      some #v[byteToStd ⟨ctr % 256, Nat.mod_lt _ (by decide)⟩] := by
  obtain ⟨v, hv, hlist⟩ := int_to_string_edwards_eq ctr 1 (by omega)
  rw [hv]
  congr 1
  apply Vector.toList_inj.1
  rw [hlist]
  simp [natToBytesLE]

/-! ### 2. Field bridge `Fp25519` ↔ `Standards.Rfc7748.F25519` -/

theorem p25519_eq : Curve25519.p25519 = Rfc7748.p25519 := rfl

theorem ell25519_eq : Ed25519.ell25519 = Rfc8032.Ed25519.L := rfl

theorem qLen_edwards25519 : EDWARDS25519_SHA512.qLen = 32 := by
  change Rfc6979.rolen Rfc8032.Ed25519.L = 32
  have hne : Rfc8032.Ed25519.L ≠ 0 := by rw [← ell25519_eq]; exact ell25519_prime.ne_zero
  have hlog : Rfc8032.Ed25519.L.log2 = 252 := by
    rw [Nat.log2_eq_iff hne, ← ell25519_eq]
    exact ⟨Nat.le_add_right _ _, ell25519_lt_two_pow_253⟩
  simp only [Rfc6979.rolen, Rfc6979.qlen, hne, ↓reduceIte, hlog]
  decide

/-- Map `Fp25519` (`ZMod p25519`) to `Standards.Rfc7748.F25519` (`GF p25519 = Fin p25519`). -/
def fpToGF (x : Fp25519) : Rfc7748.F25519 :=
  ⟨x.val, x.val_lt⟩

@[simp] theorem fpToGF_val (x : Fp25519) : (fpToGF x).val = x.val := rfl

theorem fpToGF_inj : Function.Injective fpToGF := by
  intro x y h
  have hv : x.val = y.val := congrArg GF.val h
  exact (ZMod.val_injective Curve25519.p25519) hv

private lemma gf_ext {a b : Rfc7748.F25519} (h : a.val = b.val) : a = b := Fin.ext h

@[simp] theorem fpToGF_zero : fpToGF 0 = (0 : Rfc7748.F25519) :=
  gf_ext (by change (0 : Fp25519).val = (0 : Fin Rfc7748.p25519).val; rfl)

@[simp] theorem fpToGF_one : fpToGF 1 = (1 : Rfc7748.F25519) :=
  gf_ext (by
    change (1 : Fp25519).val = 1 % Curve25519.p25519
    rw [ZMod.val_one, Nat.mod_eq_of_lt Curve25519.p25519_prime.one_lt])

@[simp] theorem fpToGF_natCast (n : ℕ) : fpToGF (n : Fp25519) = GF.ofNat Rfc7748.p25519 n :=
  gf_ext (by
    change ((n : Fp25519)).val = n % Rfc7748.p25519
    rw [ZMod.val_natCast]; rfl)

@[simp] theorem fpToGF_add (x y : Fp25519) : fpToGF (x + y) = fpToGF x + fpToGF y :=
  gf_ext (by
    change (x + y).val = (x.val + y.val) % Rfc7748.p25519
    rw [ZMod.val_add]; rfl)

@[simp] theorem fpToGF_mul (x y : Fp25519) : fpToGF (x * y) = fpToGF x * fpToGF y :=
  gf_ext (by
    change (x * y).val = (x.val * y.val) % Rfc7748.p25519
    rw [ZMod.val_mul]; rfl)

@[simp] theorem fpToGF_sub (x y : Fp25519) : fpToGF (x - y) = fpToGF x - fpToGF y := by
  apply gf_ext
  change (x - y).val = (Rfc7748.p25519 - y.val + x.val) % Rfc7748.p25519
  have h1 : x - y = ((Rfc7748.p25519 - y.val + x.val : ℕ) : Fp25519) := by
    have hy : y.val ≤ Rfc7748.p25519 := Nat.le_of_lt y.val_lt
    rw [Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    change x - y = (Curve25519.p25519 : Fp25519) - y + x
    rw [ZMod.natCast_self]; ring
  rw [h1, ZMod.val_natCast]; rfl

@[simp] theorem fpToGF_neg (x : Fp25519) : fpToGF (-x) = -fpToGF x := by
  rw [show -x = 0 - x by ring, fpToGF_sub, fpToGF_zero]; rfl

theorem fpToGF_pow (x : Fp25519) (k : ℕ) : fpToGF (x ^ k) = fpToGF x ^ k := by
  change fpToGF (x ^ k) = Standards.iterate (· * ·) 1 (fpToGF x) k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [Standards.iterate]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hdiv : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      rw [← ih (k / 2) hdiv, ← fpToGF_mul]
      split_ifs with heven
      · congr 1
        rw [← pow_add, show k / 2 + k / 2 = k by omega]
      · rw [← fpToGF_mul]
        congr 1
        rw [← pow_add, ← pow_succ, show k / 2 + k / 2 + 1 = k by omega]

@[simp] theorem fpToGF_inv (x : Fp25519) : fpToGF x⁻¹ = (fpToGF x)⁻¹ := by
  have hpow : x⁻¹ = x ^ (Curve25519.p25519 - 2) := by
    have h1 := Curve25519.natCast_fpInv x.val
    rw [ZMod.natCast_zmod_val] at h1
    have h2 := Curve25519.natCast_fpPow x.val (Curve25519.p25519 - 2)
    rw [ZMod.natCast_zmod_val] at h2
    exact h1.symm.trans h2
  rw [hpow, fpToGF_pow]; rfl

@[simp] theorem fpToGF_div (x y : Fp25519) : fpToGF (x / y) = fpToGF x / fpToGF y := by
  rw [div_eq_mul_inv, fpToGF_mul, fpToGF_inv]; rfl

@[simp] theorem fpToGF_d25519 : fpToGF Ed25519.d25519 = Rfc8032.Ed25519.d :=
  fpToGF_natCast Ed25519.d25519Nat

@[simp] theorem fpToGF_two : fpToGF (2 : Fp25519) = (2 : Rfc7748.F25519) :=
  fpToGF_natCast 2

/-! ### 3. Curve point and group-law bridge -/

/-- Map an `Ed25519Point` into `Standards.Rfc9381.EDWARDS25519_SHA512.Point` (`F25519 × F25519`). -/
def pointToStd (P : Ed25519Point) : EDWARDS25519_SHA512.Point :=
  (fpToGF P.x, fpToGF P.y)

theorem pointToStd_inj : Function.Injective pointToStd := by
  intro P Q h
  have hx := fpToGF_inj (congrArg Prod.fst h)
  have hy := fpToGF_inj (congrArg Prod.snd h)
  exact Ed25519Point.ext hx hy

@[simp] theorem pointToStd_zero : pointToStd 0 = EDWARDS25519_SHA512.identity := by
  simp [pointToStd, EDWARDS25519_SHA512]

@[simp] theorem pointToStd_basePoint : pointToStd Ed25519.basePoint = EDWARDS25519_SHA512.B := by
  simp only [pointToStd, Ed25519.basePoint, EDWARDS25519_SHA512, Rfc8032.Ed25519.B,
    Rfc7748.edwards25519.P]
  exact Prod.ext (fpToGF_natCast _) (fpToGF_natCast _)

@[simp] theorem pointToStd_neg (P : Ed25519Point) :
    pointToStd (-P) = EDWARDS25519_SHA512.neg (pointToStd P) := by
  simp [pointToStd, EDWARDS25519_SHA512, Edwards.neg]

@[simp] theorem pointToStd_add (P Q : Ed25519Point) :
    pointToStd (P + Q) = EDWARDS25519_SHA512.add (pointToStd P) (pointToStd Q) := by
  simp only [pointToStd, EDWARDS25519_SHA512, Rfc7748.edwards25519, Edwards.add, add_x, add_y]
  refine Prod.ext ?_ ?_
  · simp [fpToGF_div, fpToGF_add, fpToGF_mul, fpToGF_one, fpToGF_d25519]
    rfl
  · have hnum : P.y * Q.y + P.x * Q.x = P.y * Q.y - (-1 : Fp25519) * P.x * Q.x := by ring
    rw [hnum]
    simp only [fpToGF_div, fpToGF_sub, fpToGF_mul, fpToGF_neg, fpToGF_one, fpToGF_d25519]
    rfl

theorem pointToStd_sub (P Q : Ed25519Point) :
    pointToStd (P - Q) =
      EDWARDS25519_SHA512.add (pointToStd P) (EDWARDS25519_SHA512.neg (pointToStd Q)) := by
  rw [sub_eq_add_neg, pointToStd_add, pointToStd_neg]

/-- Extended-coordinate soundness predicate for `Standards.Extended Rfc7748.F25519`. -/
private def StdExtRep (E : Standards.Extended Rfc7748.F25519) (P : Ed25519Point) : Prop :=
  ∃ z : Fp25519, z ≠ 0 ∧
    E.x = fpToGF (P.x * z) ∧
    E.y = fpToGF (P.y * z) ∧
    E.z = fpToGF z ∧
    E.t = fpToGF (P.x * P.y * z)

private lemma stdExtRep_ofAffine (P : Ed25519Point) :
    StdExtRep (Standards.Extended.ofAffine (pointToStd P)) P := by
  refine ⟨1, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
    simp [Standards.Extended.ofAffine, pointToStd]

private lemma stdExtRep_toAffine {E : Standards.Extended Rfc7748.F25519} {P : Ed25519Point}
    (h : StdExtRep E P) : E.toAffine = pointToStd P := by
  rcases h with ⟨z, hz, hx, hy, hzE, _⟩
  simp only [Standards.Extended.toAffine, pointToStd, hx, hy, hzE, ← fpToGF_div]
  exact Prod.ext (congrArg fpToGF (mul_div_cancel_right₀ P.x hz))
    (congrArg fpToGF (mul_div_cancel_right₀ P.y hz))

private lemma stdExtRep_add {E₁ E₂ : Standards.Extended Rfc7748.F25519} {P Q : Ed25519Point}
    (h₁ : StdExtRep E₁ P) (h₂ : StdExtRep E₂ Q) :
    StdExtRep (Rfc8032.Ed25519.add E₁ E₂) (P + Q) := by
  rcases h₁ with ⟨z₁, hz₁, hx₁, hy₁, hzE₁, ht₁⟩
  rcases h₂ with ⟨z₂, hz₂, hx₂, hy₂, hzE₂, ht₂⟩
  have h2 : (2 : Fp25519) ≠ 0 := two_ne_zero_fp25519
  have hden := Ed25519.denom_ne_zero P Q
  set a : Fp25519 := P.x * Q.y + Q.x * P.y
  set b : Fp25519 := P.y * Q.y + P.x * Q.x
  set c : Fp25519 := d25519 * P.x * Q.x * P.y * Q.y
  set z : Fp25519 := z₁ * z₂
  have hz : z ≠ 0 := mul_ne_zero hz₁ hz₂
  have hF_ne : 2 * (1 - c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.2) hz
  have hG_ne : 2 * (1 + c) * z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hden.1) hz
  refine ⟨(2 * (1 - c) * z) * (2 * (1 + c) * z), mul_ne_zero hF_ne hG_ne, ?_, ?_, ?_, ?_⟩
  · simp only [Rfc8032.Ed25519.add, hx₁, hy₁, hzE₁, ht₁, hx₂, hy₂, hzE₂, ht₂,
      ← fpToGF_d25519, ← fpToGF_two, ← fpToGF_sub, ← fpToGF_add, ← fpToGF_mul]
    apply congrArg fpToGF
    rw [add_x, div_mul_eq_mul_div, eq_div_iff hden.1]
    simp only [c, z]; ring
  · simp only [Rfc8032.Ed25519.add, hx₁, hy₁, hzE₁, ht₁, hx₂, hy₂, hzE₂, ht₂,
      ← fpToGF_d25519, ← fpToGF_two, ← fpToGF_sub, ← fpToGF_add, ← fpToGF_mul]
    apply congrArg fpToGF
    rw [add_y, div_mul_eq_mul_div, eq_div_iff hden.2]
    simp only [c, z]; ring
  · simp only [Rfc8032.Ed25519.add, hx₁, hy₁, hzE₁, ht₁, hx₂, hy₂, hzE₂, ht₂,
      ← fpToGF_d25519, ← fpToGF_two, ← fpToGF_sub, ← fpToGF_add, ← fpToGF_mul]
    apply congrArg fpToGF
    simp only [c, z]; ring
  · simp only [Rfc8032.Ed25519.add, hx₁, hy₁, hzE₁, ht₁, hx₂, hy₂, hzE₂, ht₂,
      ← fpToGF_d25519, ← fpToGF_two, ← fpToGF_sub, ← fpToGF_add, ← fpToGF_mul]
    apply congrArg fpToGF
    rw [add_x, add_y, div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hden.1 hden.2)]
    simp only [c, z]; ring

private lemma stdExtRep_iterate (P : Ed25519Point) (n : ℕ) :
    StdExtRep (Standards.iterate Rfc8032.Ed25519.add (.ofAffine (0, 1)) (.ofAffine (pointToStd P)) n)
      (n • P) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Standards.iterate]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, zero_smul]
      have h0 : ((0 : Rfc7748.F25519), (1 : Rfc7748.F25519)) = pointToStd 0 :=
        pointToStd_zero.symm
      rw [h0]
      exact stdExtRep_ofAffine 0
    · simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hhalf := ih (n / 2) hdiv
      have h2 := stdExtRep_add hhalf hhalf
      split_ifs with heven
      · have hsmul : (n / 2) • P + (n / 2) • P = n • P := by
          rw [← add_nsmul, show n / 2 + n / 2 = n by omega]
        rwa [hsmul] at h2
      · have h3 := stdExtRep_add h2 (stdExtRep_ofAffine P)
        have hsmul : (n / 2) • P + (n / 2) • P + P = n • P := by
          rw [← add_nsmul]
          conv_lhs => arg 2; rw [← one_nsmul P]
          rw [← add_nsmul, show n / 2 + n / 2 + 1 = n by omega]
        rwa [hsmul] at h3

@[simp] theorem pointToStd_nsmul (n : ℕ) (P : Ed25519Point) :
    pointToStd (n • P) = EDWARDS25519_SHA512.mul n (pointToStd P) :=
  (stdExtRep_toAffine (stdExtRep_iterate P n)).symm

/-! ### 4. Point encoding and decoding bridge -/

private lemma edwards_point_to_string_eq (P : EDWARDS25519_SHA512.Point) :
    EDWARDS25519_SHA512.point_to_string P = (Rfc8032.Ed25519.encode P).toList := by
  dsimp only [EDWARDS25519_SHA512]

private lemma encode_toList_eq (x y : Rfc7748.F25519) :
    (Rfc8032.Ed25519.encode (x, y)).toList =
      ((y.bytesLE 32).set 31 ((y.bytesLE 32)[31] ||| BitVec.ofNat 8 (x.val % 2) <<< 7)).toList := by
  dsimp only [Rfc8032.Ed25519.encode]

private lemma bytesLE_getElem_toNat (n y : ℕ) (hy : y < 2 ^ (8 * n)) (i : ℕ) (hi : i < n) :
    ((Standards.bytesLE (n := n) (.ofNatLT y hy))[i]).toNat = (y / 2 ^ (8 * i)) % 2 ^ 8 := by
  simp only [Standards.bytesLE, Vector.getElem_ofFn, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNatLT, Nat.shiftRight_eq_div_pow]

private lemma encode_byte_lt_31 (y x i : ℕ) (hi30 : i ≤ 30) :
    (y / 2 ^ (8 * i)) % 2 ^ 8 = ((y + x % 2 * 2 ^ 255) / 2 ^ (8 * i)) % 2 ^ 8 := by
  have hexp : 255 - 8 * i - 8 + 8 + 8 * i = 255 := by omega
  have hmul : 2 ^ 255 = 2 ^ (255 - 8 * i - 8) * 2 ^ 8 * 2 ^ (8 * i) := by
    rw [← Nat.pow_add, ← Nat.pow_add, hexp]
  have hdiv : (y + x % 2 * 2 ^ 255) / 2 ^ (8 * i) =
      y / 2 ^ (8 * i) + x % 2 * 2 ^ (255 - 8 * i - 8) * 2 ^ 8 := by
    rw [hmul, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (8 * i))]
  rw [hdiv, Nat.add_mul_mod_self_right]

private lemma encode_byte_31 (y x : ℕ) (hy : y < 2 ^ 255) :
    (y / 2 ^ (8 * 31)) % 2 ^ 8 ||| ((x % 2 % 256) <<< 7) % 256 =
      ((y + x % 2 * 2 ^ 255) / 2 ^ (8 * 31)) % 2 ^ 8 := by
  have h255_split : (2 : ℕ) ^ 255 = 128 * 2 ^ 248 := by
    rw [show (128 : ℕ) = 2 ^ 7 by decide, ← Nat.pow_add, show 7 + 248 = 255 by decide]
  have hlow : y / 2 ^ 248 < 128 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 248), ← h255_split]
    exact hy
  have hdiv : (y + x % 2 * 2 ^ 255) / 2 ^ 248 = y / 2 ^ 248 + x % 2 * 128 := by
    rw [h255_split, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 248)]
  have h8_31 : 8 * 31 = 248 := by decide
  have h2_8 : (2 : ℕ) ^ 8 = 256 := by decide
  rw [h8_31, hdiv, h2_8]
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.add_zero]
    have h0sh : ((0 % 256) <<< 7) % 256 = 0 := by decide
    rw [h0sh, Nat.or_zero]
  · rw [h1, Nat.one_mul]
    have hsh : ((1 % 256) <<< 7) % 256 = 128 := by decide
    have hlt256 : y / 2 ^ 248 < 256 := Nat.lt_trans hlow (by decide)
    have hadd256 : y / 2 ^ 248 + 128 < 256 := Nat.add_lt_add_right hlow 128
    rw [hsh, Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hadd256,
      Nat.or_comm, show (128 : ℕ) = 1 <<< 7 by decide,
      ← Nat.shiftLeft_add_eq_or_of_lt (by simpa [show (2 : ℕ) ^ 7 = 128 by decide] using hlow)]
    exact Nat.add_comm _ _

theorem point_to_string_eq (P : Ed25519Point) :
    EDWARDS25519_SHA512.point_to_string (pointToStd P) = bytesToStd (encodePoint P) := by
  rw [edwards_point_to_string_eq, pointToStd, encode_toList_eq, encodePoint]
  have hy_255 : P.y.val < 2 ^ 255 := lt_trans P.y.val_lt p25519_lt_two_pow_255
  have h256 : (2 : ℕ) ^ (8 * 32) = 2 ^ 255 + 2 ^ 255 := by
    rw [show 8 * 32 = 255 + 1 by decide, Nat.pow_succ, Nat.mul_two]
  have hfull_lt : P.y.val + P.x.val % 2 * 2 ^ 255 < 2 ^ (8 * 32) := by
    rw [h256]
    rcases Nat.mod_two_eq_zero_or_one P.x.val with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero]; exact Nat.lt_add_right _ hy_255
    · rw [h1, Nat.one_mul]; exact Nat.add_lt_add_right hy_255 _
  rw [← bytesLE_toList_eq_natToBytesLE 32 (P.y.val + P.x.val % 2 * 2 ^ 255) hfull_lt]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [Vector.length_toList] at hi
  simp only [Vector.getElem_toList, Vector.getElem_set, GF.bytesLE, fpToGF_val]
  split_ifs with h31
  · subst h31
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [bytesLE_getElem_toNat, bytesLE_getElem_toNat]
    exact encode_byte_31 P.y.val P.x.val hy_255
  · apply BitVec.eq_of_toNat_eq
    rw [bytesLE_getElem_toNat, bytesLE_getElem_toNat]
    exact encode_byte_lt_31 P.y.val P.x.val i
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (Ne.symm h31)))

private lemma two_powMod_cast (e : ℕ) :
    ((Nat.powMod 2 e Curve25519.p25519 : ℕ) : Fp25519) = (2 : Fp25519) ^ e := by
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

private lemma edwards_string_to_point_eq (s : Standards.Bytes) :
    EDWARDS25519_SHA512.string_to_point s =
      if h : s.length = 32 then Rfc8032.Ed25519.decode (Rfc8017.octets 32 s h) else none := by
  dsimp only [EDWARDS25519_SHA512]

private lemma two_pow_quarter_eq :
    (2 : Rfc7748.F25519) ^ ((Rfc8032.Ed25519.p - 1) / 4) = fpToGF (sqrtMinusOneNat : Fp25519) := by
  have hexp : (Rfc8032.Ed25519.p - 1) / 4 = (Curve25519.p25519 - 1) / 4 := rfl
  rw [hexp, ← fpToGF_two, ← fpToGF_pow]
  apply congrArg fpToGF
  rw [sqrtMinusOneNat_eq_powMod, two_powMod_cast]

private lemma decode_step_eq (yNat xSign exp1 : ℕ) (hylt : yNat < Curve25519.p25519)
    (hexp1 : exp1 = decodeExp)
    (y uS vS xS iS : Rfc7748.F25519)
    (hyS : y = ⟨yNat, hylt⟩)
    (huS : uS = y ^ 2 - 1)
    (hvS : vS = Rfc8032.Ed25519.d * y ^ 2 + 1)
    (hxS : xS = uS * vS ^ 3 * (uS * vS ^ 7) ^ exp1)
    (hiS : iS = fpToGF (sqrtMinusOneNat : Fp25519))
    (ySq u v v3 v7 xCand vx2 : ℕ)
    (hySq : ySq = fpSq yNat)
    (huC : u = fpSub ySq 1)
    (hvC : v = fpAdd (fpMul d25519Nat ySq) 1)
    (hv3C : v3 = fpPow v 3)
    (hv7C : v7 = fpMul (fpMul v3 v3) v)
    (hxCandC : xCand = fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp))
    (hvx2C : vx2 = fpMul v (fpSq xCand)) :
    let jp : Rfc7748.F25519 → Option (Rfc7748.F25519 × Rfc7748.F25519) :=
      fun x => if x = 0 ∧ xSign = 1 then none else some (if xSign ≠ x.val % 2 then -x else x, y)
    let finish (xR : ℕ) (heq : Ed25519.Equation (xR : Fp25519) (yNat : Fp25519)) :
        Option Ed25519Point :=
      if xR = 0 && xSign = 1 then none
      else
        let xFinal := if xR % 2 != xSign then fpSub 0 xR else xR
        some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
          dsimp only [xFinal]
          split_ifs
          · simpa only [Ed25519.Equation, natCast_fpSub, Nat.cast_zero, zero_sub, neg_sq] using heq
          · exact heq⟩
    (if vS * xS ^ 2 = uS then (some xS >>= jp)
     else if vS * xS ^ 2 = -uS then (some (xS * iS) >>= jp)
     else (none >>= jp)) =
    Option.map pointToStd
      (if h1 : vx2 = u then
         finish xCand (by
           have h := congrArg (fun k : ℕ => (k : Fp25519)) h1
           rw [hvx2C, huC, hvC, hySq] at h
           simp only [natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
             Nat.cast_one] at h
           change -(xCand : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
             1 + d25519 * (xCand : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
           rw [d25519]
           linear_combination -h)
       else if h2 : vx2 = fpSub 0 u then
         finish (fpMul xCand sqrtMinusOneNat) (by
           have h := congrArg (fun k : ℕ => (k : Fp25519)) h2
           rw [hvx2C, huC, hvC, hySq] at h
           simp only [natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
             Nat.cast_zero, Nat.cast_one, zero_sub] at h
           change -((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
             1 + d25519 * ((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
           simp only [natCast_fpMul, mul_pow, show (sqrtMinusOneNat : Fp25519) = sqrtMinusOne from rfl,
             sqrtMinusOne_sq]
           rw [d25519]
           linear_combination h)
       else none) := by
  intro jp finish
  have hyGF : y = fpToGF (yNat : Fp25519) := by
    apply gf_ext
    rw [hyS]
    simp only [fpToGF_val, ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
    rfl
  have hu_eq : uS = fpToGF (u : Fp25519) := by
    rw [huS, hyGF, ← fpToGF_pow, ← fpToGF_one, ← fpToGF_sub]
    apply congrArg fpToGF
    rw [huC, hySq]
    simp only [natCast_fpSub, natCast_fpSq, Nat.cast_one]
  have hv_eq : vS = fpToGF (v : Fp25519) := by
    rw [hvS, hyGF, ← fpToGF_pow, ← fpToGF_d25519, ← fpToGF_mul, ← fpToGF_one, ← fpToGF_add]
    apply congrArg fpToGF
    rw [hvC, hySq]
    simp only [natCast_fpAdd, natCast_fpMul, natCast_fpSq, Nat.cast_one, d25519]
  have hv3_eq : (v3 : Fp25519) = (v : Fp25519) ^ 3 := by rw [hv3C]; simp
  have hv7_eq : (v7 : Fp25519) = (v : Fp25519) ^ 7 := by rw [hv7C]; simp [hv3_eq]; ring
  have hxCand_eq : xS = fpToGF (xCand : Fp25519) := by
    rw [hxS, hu_eq, hv_eq, hexp1, ← fpToGF_pow, ← fpToGF_pow, ← fpToGF_mul, ← fpToGF_mul,
      ← fpToGF_pow, ← fpToGF_mul]
    apply congrArg fpToGF
    rw [hxCandC]
    simp only [natCast_fpMul, natCast_fpPow, hv3_eq, hv7_eq]
  have hvx2_eq : vS * xS ^ 2 = fpToGF (vx2 : Fp25519) := by
    rw [hv_eq, hxCand_eq, ← fpToGF_pow, ← fpToGF_mul]
    apply congrArg fpToGF
    rw [hvx2C]
    simp only [natCast_fpMul, natCast_fpSq]
  have hfin : ∀ (xR : ℕ) (hxR_lt : xR < Curve25519.p25519)
      (heq : Ed25519.Equation (xR : Fp25519) (yNat : Fp25519)),
      jp (fpToGF (xR : Fp25519)) = Option.map pointToStd (finish xR heq) := by
    intro xR hxR_lt heq
    dsimp only [jp, finish]
    have hxR_val : (fpToGF (xR : Fp25519)).val = xR := by
      rw [fpToGF_val, ZMod.val_natCast, Nat.mod_eq_of_lt hxR_lt]
    have hxR_zero : fpToGF (xR : Fp25519) = 0 ↔ xR = 0 := by
      constructor
      · intro h0
        have hv0 : (fpToGF (xR : Fp25519)).val = (0 : Rfc7748.F25519).val := congrArg GF.val h0
        rw [hxR_val] at hv0
        exact hv0
      · rintro rfl; simp
    by_cases hbad : xR = 0 ∧ xSign = 1
    · rcases hbad with ⟨rfl, rfl⟩
      simp
      rfl
    · have hbadB : (xR = 0 && xSign = 1) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      have hbadL : ¬(fpToGF (xR : Fp25519) = 0 ∧ xSign = 1) :=
        fun h => hbad ⟨hxR_zero.mp h.1, h.2⟩
      simp only [hbadL, hbadB, Bool.false_eq_true, ↓reduceIte, Option.map_some, pointToStd, hyGF]
      congr 1
      refine Prod.ext ?_ rfl
      rw [hxR_val]
      by_cases hpar : xSign = xR % 2
      · simp [hpar]
      · have hne : (xR % 2 != xSign) = true := bne_iff_ne.mpr (Ne.symm hpar)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hpar hn),
          ite_eq_left_iff.mpr (fun hn => absurd hne hn), ← fpToGF_neg]
        apply congrArg fpToGF
        simp [natCast_fpSub]
  have hcond1 : vS * xS ^ 2 = uS ↔ vx2 = u := by
    rw [hvx2_eq, hu_eq]
    constructor
    · intro h
      have h1 := (natCast_fp25519_eq_iff vx2 u).mp (fpToGF_inj h)
      rw [hvx2C, huC, Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at h1
      rw [hvx2C, huC]; exact h1
    · rintro rfl; rfl
  have hcond2 : vS * xS ^ 2 = -uS ↔ vx2 = fpSub 0 u := by
    rw [hvx2_eq, hu_eq, ← fpToGF_neg]
    have hneg : -(u : Fp25519) = ((fpSub 0 u : ℕ) : Fp25519) := by
      simp [natCast_fpSub]
    rw [hneg]
    constructor
    · intro h
      have h1 := (natCast_fp25519_eq_iff vx2 (fpSub 0 u)).mp (fpToGF_inj h)
      rw [hvx2C, Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt (fpSub_lt _ _)] at h1
      rw [hvx2C]; exact h1
    · rintro rfl; rfl
  have hxCand_lt : xCand < Curve25519.p25519 := by rw [hxCandC]; exact fpMul_lt _ _
  by_cases h1 : vx2 = u
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hcond1.mpr h1) hn),
      dite_eq_left h1]
    change jp xS = _
    rw [hxCand_eq]
    apply hfin xCand hxCand_lt
    have h := congrArg (fun k : ℕ => (k : Fp25519)) h1
    rw [hvx2C, huC, hvC, hySq] at h
    simp only [natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, Nat.cast_one] at h
    change -(xCand : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
      1 + d25519 * (xCand : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
    rw [d25519]
    linear_combination -h
  · rw [ite_eq_right_iff.mpr (fun hc => absurd (hcond1.mp hc) h1),
      dite_eq_right h1]
    by_cases h2 : vx2 = fpSub 0 u
    · rw [ite_eq_left_iff.mpr (fun hn => absurd (hcond2.mpr h2) hn),
        dite_eq_left h2]
      change jp (xS * iS) = _
      rw [hxCand_eq, hiS, ← fpToGF_mul]
      have hmul : (xCand : Fp25519) * (sqrtMinusOneNat : Fp25519) =
          ((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) := by
        simp [natCast_fpMul]
      refine (congrArg (fun z => jp (fpToGF z)) hmul).trans ?_
      apply hfin (fpMul xCand sqrtMinusOneNat) (fpMul_lt _ _)
      have h := congrArg (fun k : ℕ => (k : Fp25519)) h2
      rw [hvx2C, huC, hvC, hySq] at h
      simp only [natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
        Nat.cast_zero, Nat.cast_one, zero_sub] at h
      change -((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
        1 + d25519 * ((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
      simp only [natCast_fpMul, mul_pow, show (sqrtMinusOneNat : Fp25519) = sqrtMinusOne from rfl,
        sqrtMinusOne_sq]
      rw [d25519]
      linear_combination h
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hcond2.mp hc) h2),
        dite_eq_right h2]
      rfl

private def decodeStdOfNat (n : ℕ) : Option (Rfc7748.F25519 × Rfc7748.F25519) := do
  let x_0 := (n.testBit 255).toNat
  let y ← GF.ofNat? Rfc8032.Ed25519.p (n % 2 ^ 255)
  let u : GF Rfc8032.Ed25519.p := y ^ 2 - 1
  let v : Rfc8032.Ed25519.F := Rfc8032.Ed25519.d * y ^ 2 + 1
  let x : Rfc8032.Ed25519.F := u * v ^ 3 * (u * v ^ 7) ^ ((Rfc8032.Ed25519.p - 5) / 8)
  let x ←
    if v * x ^ 2 = u then some x
    else if v * x ^ 2 = -u then some (x * 2 ^ ((Rfc8032.Ed25519.p - 1) / 4))
    else none
  if x = 0 ∧ x_0 = 1 then none
  else some (if x_0 ≠ x.val % 2 then -x else x, y)

private lemma decode_eq_decodeStdOfNat (s : Vector Standards.Byte 32) :
    Rfc8032.Ed25519.decode s = decodeStdOfNat (natOfBytesLE s.toList) := by
  unfold Rfc8032.Ed25519.decode decodeStdOfNat
  rfl

private def decodeCslibOfNat (n : ℕ) : Option Ed25519Point :=
  let xSign := n / 2 ^ 255
  let yNat := n % 2 ^ 255
  if _hy : Curve25519.p25519 ≤ yNat then none
  else
    let ySq := fpSq yNat
    let u := fpSub ySq 1
    let v := fpAdd (fpMul d25519Nat ySq) 1
    let v3 := fpPow v 3
    let v7 := fpMul (fpMul v3 v3) v
    let xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
    let vx2 := fpMul v (fpSq xCand)
    let finish (xR : ℕ) (heq : Ed25519.Equation (xR : Fp25519) (yNat : Fp25519)) :
        Option Ed25519Point :=
      if xR = 0 && xSign = 1 then none
      else
        let xFinal := if xR % 2 != xSign then fpSub 0 xR else xR
        some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
          dsimp only [xFinal]
          split_ifs
          · simpa only [Ed25519.Equation, natCast_fpSub, Nat.cast_zero, zero_sub, neg_sq] using heq
          · exact heq⟩
    if h1 : vx2 = u then
      finish xCand (by
        have h := congrArg (fun k : ℕ => (k : Fp25519)) h1
        simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
          Nat.cast_one] at h
        change -(xCand : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
          1 + d25519 * (xCand : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
        rw [d25519]
        linear_combination -h)
    else if h2 : vx2 = fpSub 0 u then
      finish (fpMul xCand sqrtMinusOneNat) (by
        have h := congrArg (fun k : ℕ => (k : Fp25519)) h2
        simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
          Nat.cast_zero, Nat.cast_one, zero_sub] at h
        change -((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
          1 + d25519 * ((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
        simp only [natCast_fpMul, mul_pow, show (sqrtMinusOneNat : Fp25519) = sqrtMinusOne from rfl,
          sqrtMinusOne_sq]
        rw [d25519]
        linear_combination h)
    else none

private lemma decodePoint_eq_decodeCslibOfNat {bs : List Cslib.Crypto.Byte} (hlen : bs.length = 32) :
    decodePoint bs = decodeCslibOfNat (bytesToNatLE bs) := by
  unfold decodePoint decodeCslibOfNat
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

private lemma decodeStdOfNat_eq (n : ℕ) (hn_lt : n < 2 * 2 ^ 255) :
    decodeStdOfNat n = (decodeCslibOfNat n).map pointToStd := by
  have hx0 : (n.testBit 255).toNat = n / 2 ^ 255 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hq : n / 2 ^ 255 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 255), Nat.mul_comm]; exact hn_lt
    rcases (show n / 2 ^ 255 = 0 ∨ n / 2 ^ 255 = 1 by omega) with h | h
    · rw [h]; decide
    · rw [h]; decide
  unfold decodeStdOfNat decodeCslibOfNat
  have hrep : ∀ x_0 : ℕ, x_0 = n / 2 ^ 255 →
      ((GF.ofNat? Rfc8032.Ed25519.p (n % 2 ^ 255)).bind fun y =>
        let u : GF Rfc8032.Ed25519.p := y ^ 2 - 1
        let v : Rfc8032.Ed25519.F := Rfc8032.Ed25519.d * y ^ 2 + 1
        let x : Rfc8032.Ed25519.F := u * v ^ 3 * (u * v ^ 7) ^ ((Rfc8032.Ed25519.p - 5) / 8)
        have jp : Rfc8032.Ed25519.F → Option (Rfc8032.Ed25519.F × Rfc8032.Ed25519.F) :=
          fun x => if x = 0 ∧ x_0 = 1 then none else some (if x_0 ≠ GF.val x % 2 then -x else x, y)
        if v * x ^ 2 = u then some x >>= jp
        else if v * x ^ 2 = -u then some (x * 2 ^ ((Rfc8032.Ed25519.p - 1) / 4)) >>= jp
        else none >>= jp) =
      Option.map pointToStd
        (let xSign := n / 2 ^ 255
         let yNat := n % 2 ^ 255
         if _hy : Curve25519.p25519 ≤ yNat then none
         else
           let ySq := fpSq yNat
           let u := fpSub ySq 1
           let v := fpAdd (fpMul d25519Nat ySq) 1
           let v3 := fpPow v 3
           let v7 := fpMul (fpMul v3 v3) v
           let xCand := fpMul (fpMul u v3) (fpPow (fpMul u v7) decodeExp)
           let vx2 := fpMul v (fpSq xCand)
           let finish (xR : ℕ) (heq : Ed25519.Equation (xR : Fp25519) (yNat : Fp25519)) :
               Option Ed25519Point :=
             if xR = 0 && xSign = 1 then none
             else
               let xFinal := if xR % 2 != xSign then fpSub 0 xR else xR
               some ⟨(xFinal : Fp25519), (yNat : Fp25519), by
                 dsimp only [xFinal]
                 split_ifs
                 · simpa only [Ed25519.Equation, natCast_fpSub, Nat.cast_zero, zero_sub, neg_sq] using heq
                 · exact heq⟩
           if h1 : vx2 = u then
             finish xCand (by
               have h := congrArg (fun k : ℕ => (k : Fp25519)) h1
               simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
                 Nat.cast_one] at h
               change -(xCand : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
                 1 + d25519 * (xCand : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
               rw [d25519]
               linear_combination -h)
           else if h2 : vx2 = fpSub 0 u then
             finish (fpMul xCand sqrtMinusOneNat) (by
               have h := congrArg (fun k : ℕ => (k : Fp25519)) h2
               simp only [vx2, u, v, ySq, natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub,
                 Nat.cast_zero, Nat.cast_one, zero_sub] at h
               change -((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 + (yNat : Fp25519) ^ 2 =
                 1 + d25519 * ((fpMul xCand sqrtMinusOneNat : ℕ) : Fp25519) ^ 2 * (yNat : Fp25519) ^ 2
               simp only [natCast_fpMul, mul_pow, show (sqrtMinusOneNat : Fp25519) = sqrtMinusOne from rfl,
                 sqrtMinusOne_sq]
               rw [d25519]
               linear_combination h)
           else none) := by
    rintro _ rfl
    by_cases hy : Curve25519.p25519 ≤ n % 2 ^ 255
    · have hnotlt : ¬ (n % 2 ^ 255 < Rfc8032.Ed25519.p) := Nat.not_lt.mpr hy
      simp only [hy, ↓reduceDIte, GF.ofNat?, hnotlt, Option.bind_none, Option.map_none]
      rfl
    · have hylt : n % 2 ^ 255 < Rfc8032.Ed25519.p := Nat.lt_of_not_ge hy
      simp only [hy, ↓reduceDIte, GF.ofNat?, hylt]
      exact decode_step_eq (n % 2 ^ 255) (n / 2 ^ 255) ((Rfc8032.Ed25519.p - 5) / 8) hylt rfl
        _ _ _ _ _ rfl rfl rfl rfl two_pow_quarter_eq
        _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  exact hrep (n.testBit 255).toNat hx0

theorem string_to_point_eq (bs : List Cslib.Crypto.Byte) :
    EDWARDS25519_SHA512.string_to_point (bytesToStd bs) =
      (decodePoint bs).map pointToStd := by
  rw [edwards_string_to_point_eq]
  simp only [length_bytesToStd]
  by_cases hlen : bs.length = 32
  · simp only [hlen, ↓reduceDIte]
    rw [decode_eq_decodeStdOfNat, decodePoint_eq_decodeCslibOfNat hlen]
    have hn : natOfBytesLE (Rfc8017.octets 32 (bytesToStd bs) (by simp [hlen])).toList =
        bytesToNatLE bs := by
      simpa [Rfc8017.octets] using natOfBytesLE_bytesToStd bs
    have hn_lt : bytesToNatLE bs < 2 * 2 ^ 255 := by
      have h := bytesToNatLE_lt_pow bs
      rw [hlen] at h
      have hpow : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.pow_mul,
          show 8 * 32 = 255 + 1 by decide, Nat.pow_succ, Nat.mul_comm]
      rwa [hpow] at h
    rw [hn]
    exact decodeStdOfNat_eq (bytesToNatLE bs) hn_lt
  · have hne : (bs.length != 32) = true := bne_iff_ne.mpr hlen
    simp only [hlen, ↓reduceDIte, decodePoint, hne, ↓reduceIte, Option.map_none]
    rfl

/-! ### 5. Secret scalar and public key derivation bridge -/

private def clampHashBuf (h : Vector Standards.Byte 64) : ℕ :=
  let b0 := first 32 h.toList
  let b1 := b0.set 0 (b0[0] &&& 0xF8)
  let b2 := b1.set 31 (b1[31] &&& 0x7F)
  let b3 := b2.set 31 (b2[31] ||| 0x40)
  natOfBytesLE b3.toList

private lemma secretScalar_eq_clampHashBuf (SK : Vector Standards.Byte 32)
    (hsk32 : SK.toList.length < Standards.Fips180.SHA512.bytes.max) :
    Rfc8032.Ed25519.secretScalar SK = clampHashBuf (Standards.Fips180.SHA512.bytes SK.toList hsk32) := by
  unfold Rfc8032.Ed25519.secretScalar clampHashBuf
  dsimp (config := { zeta := false, zetaHave := false }) only [Id.run, pure]

private lemma clampHashBuf_eq (shaOut : Vector Standards.Byte 64)
    (h32 : List Cslib.Crypto.Byte) (hh32_len : h32.length = 32)
    (hbuf : (first 32 shaOut.toList).toList = bytesToStd h32) :
    clampHashBuf shaOut = clampScalar (bytesToNatLE h32) := by
  unfold clampHashBuf
  dsimp only
  set buf0 := first 32 shaOut.toList
  set buf1 := buf0.set 0 (buf0[0] &&& 0xF8)
  set buf2 := buf1.set 31 (buf1[31] &&& 0x7F)
  set buf3 := buf2.set 31 (buf2[31] ||| 0x40)
  rw [← bytesToNatLE_clampScalarBytes hh32_len, ← natOfBytesLE_bytesToStd]
  congr 1
  refine List.ext_getElem (by simp [hh32_len]) fun i hi _ => ?_
  simp only [Vector.length_toList] at hi
  simp only [buf3, buf2, buf1, Vector.getElem_toList, Vector.getElem_set]
  have hget : ∀ j (hj : j < 32), buf0[j] = byteToStd (h32[j]'(by omega)) := by
    intro j hj
    have hg := congrArg (fun l : Standards.Bytes => l[j]?) hbuf
    rw [List.getElem?_eq_getElem (by simp [hj]),
      List.getElem?_eq_getElem (by simp [hh32_len, hj])] at hg
    simpa [buf0, bytesToStd] using Option.some.inj hg
  have hmap : (bytesToStd (clampScalarBytes h32))[i]'(by simp [hh32_len, hi]) =
      byteToStd (if i = 0 then clampByte0 (h32[i]'(by omega))
        else if i = 31 then clampByte31 (h32[i]'(by omega))
        else h32[i]'(by omega)) := by
    simp [bytesToStd, clampScalarBytes]
  rw [hmap]
  by_cases h31 : i = 31
  · subst h31
    simp only [↓reduceIte, show (31 : ℕ) ≠ 0 by decide, hget 31 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_and, byteToStd_toNat, clampByte31_val_eq_land_lor]
    rfl
  · by_cases h0 : i = 0
    · subst h0
      simp only [show (0 : ℕ) ≠ 31 by decide, ↓reduceIte, hget 0 (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [byteToStd_toNat, clampByte0_val_eq_land]
      rfl
    · simp only [show 31 ≠ i by omega, show 0 ≠ i by omega, h0, h31, ↓reduceIte, hget i hi]

theorem secretScalar_eq (SK : Vector Standards.Byte 32) :
    Rfc8032.Ed25519.secretScalar SK =
      clampScalar (bytesToNatLE ((SHA2.sha512Bytes (stdToBytes SK.toList)).take 32)) := by
  have hsk32 : SK.toList.length < Standards.Fips180.SHA512.bytes.max := by
    rw [Vector.length_toList]
    exact lt_trans (by decide : 32 < 2 ^ 6) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsk_len : (bytesToStd (stdToBytes SK.toList)).length < Standards.Fips180.SHA512.bytes.max := by
    rwa [bytesToStd_stdToBytes]
  have hsha : (Standards.Fips180.SHA512.bytes SK.toList hsk32).toList =
      bytesToStd (SHA2.sha512Bytes (stdToBytes SK.toList)) := by
    simpa [bytesToStd_stdToBytes] using sha512_equiv (stdToBytes SK.toList) hsk_len
  set h32 : List Cslib.Crypto.Byte := (SHA2.sha512Bytes (stdToBytes SK.toList)).take 32
  have hh32_len : h32.length = 32 := by simp [h32, SHA2.length_sha512Bytes]
  have hbuf : (first 32 (Standards.Fips180.SHA512.bytes SK.toList hsk32).toList).toList =
      bytesToStd h32 := by
    rw [toList_first, hsha, ← bytesToStd_take]
  rw [secretScalar_eq_clampHashBuf SK hsk32]
  exact clampHashBuf_eq (Standards.Fips180.SHA512.bytes SK.toList hsk32) h32 hh32_len hbuf

theorem pk_string_eq (SK : Vector Standards.Byte 32) :
    ECVRF_EDWARDS25519_SHA512_TAI.PK_string SK =
      bytesToStd (Ed25519.keygen (stdToBytes SK.toList)) := by
  have hsk_eq := secretScalar_eq SK
  have hkeygen : Ed25519.keygen (stdToBytes SK.toList) =
      encodePoint (clampScalar (bytesToNatLE ((SHA2.sha512Bytes (stdToBytes SK.toList)).take 32)) •
        Ed25519.basePoint) := by
    have hrep := extScalarMulBits_represents
      (clampScalar_lt_two_pow_255 (bytesToNatLE ((SHA2.sha512Bytes (stdToBytes SK.toList)).take 32)))
      extBasePoint_represents
    unfold Ed25519.keygen
    exact encodeExtPoint_eq_encodePoint hrep
  rw [hkeygen, ← point_to_string_eq, pointToStd_nsmul, pointToStd_basePoint, ← hsk_eq]
  dsimp only [ECVRF.PK_string, ECVRF.Y, ECVRF_EDWARDS25519_SHA512_TAI]
  rfl

end SpecEquiv.Rfc9381Ecvrf
