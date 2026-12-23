/-
Specification equivalence between `CslibFrontier`'s Keccak / SHA-3 / SHAKE modules
(`Cslib.Crypto.Keccak`) and the normative `Standards.Fips202` formalization of
NIST FIPS 202 (August 2015).

Reference specification attribution:
`Standards.Basic` and `Standards.Fips202` are derived from the external `standards`
repository (Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0,
commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`).
-/

import CslibFrontier.Crypto.Primitives.Hash.Keccak
import CslibFrontier.Crypto.Primitives.Hash.Keccak.Circuit
import CslibFrontier.Crypto.Primitives.Hash.Keccak.Efficient
import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128
import Standards.Basic
import Standards.Basic.Lemmas
import Standards.Fips202
import Standards.Fips202.Lemmas
import Standards.Fips202.Requirements

namespace SpecEquiv.Fips202Keccak

open Cslib Cslib.Crypto Cslib.Crypto.Keccak
open scoped Standards Standards.Fips202

/-! ## Section 1: Byte and bit representation bridges (FIPS 202 Appendix B.1) -/

/-- Convert a `Cslib.Crypto` byte (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Fin 256) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto` byte (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Fin 256 :=
  b.toFin

/-- Convert a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def toStdBytes (bs : List (Fin 256)) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List (Fin 256) :=
  bs.map ofStdByte

@[simp] theorem ofStdByte_toStdByte (b : Fin 256) : ofStdByte (toStdByte b) = b := rfl

@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) : toStdByte (ofStdByte b) = b :=
  BitVec.ofFin_toFin b

@[simp] theorem ofStdBytes_toStdBytes (bs : List (Fin 256)) : ofStdBytes (toStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) : toStdBytes (ofStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

@[simp] theorem length_toStdBytes (bs : List (Fin 256)) : (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem length_ofStdBytes (bs : Standards.Bytes) : (ofStdBytes bs).length = bs.length := by
  simp [ofStdBytes]

theorem toStdBytes_injective : Function.Injective toStdBytes :=
  Function.LeftInverse.injective ofStdBytes_toStdBytes

/-- `Keccak.byteBitsLE` agrees bit-for-bit with `Standards.bitsLsb` (LSB-first). -/
theorem byteBitsLE_eq_bitsLsb (b : Fin 256) :
    Keccak.byteBitsLE b = (Standards.bitsLsb (toStdByte b)).toList := by
  refine List.ext_getElem (by simp [Keccak.byteBitsLE]) fun i hi _ => ?_
  simp [Keccak.byteBitsLE, Cslib.BitString.lowBits, Standards.bitsLsb, toStdByte,
    ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofFin]

/-- `Keccak.bytesToBitsLE` agrees with `Standards.bitsOfBytesLsb` on whole byte strings. -/
theorem bytesToBitsLE_eq_bitsOfBytesLsb (bs : List (Fin 256)) :
    Keccak.bytesToBitsLE bs = Standards.bitsOfBytesLsb (toStdBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Keccak.byteBitsLE b ++ Keccak.bytesToBitsLE bs =
      (Standards.bitsLsb (toStdByte b)).toList ++ Standards.bitsOfBytesLsb (toStdBytes bs)
    rw [byteBitsLE_eq_bitsLsb, ih]

/-- `Cslib.BitString.lsbValue` computes the exact same natural number as `Standards.natOfBitsLsb`. -/
theorem lsbValue_eq_natOfBitsLsb (bits : List Bool) :
    Cslib.BitString.lsbValue bits = Standards.natOfBitsLsb bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp [Cslib.BitString.lsbValue, Standards.natOfBitsLsb, ih]

/-- `Keccak.bitsToByteLE` agrees with `BitVec.ofNat 8 ∘ Standards.natOfBitsLsb` on 8-bit words. -/
theorem toStdByte_bitsToByteLE (bits : List Bool) (h : bits.length = 8) :
    toStdByte (Keccak.bitsToByteLE bits) = BitVec.ofNat 8 (Standards.natOfBitsLsb bits) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : Standards.natOfBitsLsb bits < 256 := by
    rw [← lsbValue_eq_natOfBitsLsb]
    simpa [h] using Cslib.BitString.lsbValue_lt bits
  simp [toStdByte, Keccak.bitsToByteLE, List.take_of_length_le h.le, lsbValue_eq_natOfBitsLsb,
    Nat.mod_eq_of_lt hlt]

/-- `Keccak.bitsToBytesLE` agrees with `Standards.bytesOfBitsLsb` on byte-aligned bit vectors. -/
theorem toStdBytes_bitsToBytesLE {n : ℕ} (X : Vector Bool (8 * n)) :
    toStdBytes (Keccak.bitsToBytesLE n X.toList) = (Standards.bytesOfBitsLsb X).toList := by
  refine List.ext_getElem (by simp [Keccak.bitsToBytesLE, toStdBytes]) fun i hi _ => ?_
  have hin : i < n := by simpa [toStdBytes] using hi
  have hslice : ((X.toList.drop (8 * i)).take 8) =
      (Vector.ofFn fun j : Fin 8 => X[8 * i + j.val]'(by omega)).toList := by
    refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
    simp
  simp only [toStdBytes, Keccak.bitsToBytesLE, List.getElem_map, List.getElem_range,
    Standards.bytesOfBitsLsb, Vector.getElem_toList, Vector.getElem_ofFn]
  rw [hslice]
  exact toStdByte_bitsToByteLE _ (by simp)

/-- Injectivity of `Standards.bitsOfBytesLsb` via `Keccak.bytesToBitsLE_injective`. -/
theorem bitsOfBytesLsb_injective : Function.Injective Standards.bitsOfBytesLsb := by
  intro X Y h
  have h' : Keccak.bytesToBitsLE (ofStdBytes X) = Keccak.bytesToBitsLE (ofStdBytes Y) := by
    simpa [bytesToBitsLE_eq_bitsOfBytesLsb] using h
  have := Keccak.bytesToBitsLE_injective h'
  simpa using congrArg toStdBytes this

/-- Recovering byte equality from LSB-first bit-list equality. -/
theorem toStdBytes_eq_bytesOfBitsLsb_of_bits_eq {n : ℕ} {bs : List (Fin 256)}
    {X : Vector Bool (8 * n)} (h : Keccak.bytesToBitsLE bs = X.toList) :
    toStdBytes bs = (Standards.bytesOfBitsLsb X).toList := by
  apply bitsOfBytesLsb_injective
  rw [← bytesToBitsLE_eq_bitsOfBytesLsb, h, Standards.bitsOfBytesLsb_bytesOfBitsLsb]

/-! ## Section 2: Keccak-f[1600] state bridge and step mappings (FIPS 202 Section 3) -/

/-- Map `Cslib.Crypto.Keccak.State` (`Vector (BitVec 64) 25`) into `Standards.Fips202.StateArray 1600`. -/
def toStdStateArray (A : Keccak.State) : Standards.Fips202.StateArray 1600 :=
  Standards.Fips202.array fun x y z => (Keccak.getLane A x y).getLsbD z.val

/-- Map `Standards.Fips202.StateArray 1600` back into `Cslib.Crypto.Keccak.State`. -/
def ofStdStateArray (A : Standards.Fips202.StateArray 1600) : Keccak.State :=
  Vector.ofFn fun lane =>
    Keccak.laneOfBits fun z =>
      A[Keccak.coordinate lane.val, ⟨lane.val / 5, by omega⟩, ⟨z.val, z.isLt⟩]

/-- Flatten `Keccak.State` to a 1600-bit `Vector Bool 1600` in FIPS 202 order `64 * (5 * y + x) + z`. -/
def toStdBitString (A : Keccak.State) : Vector Bool 1600 :=
  Standards.Fips202.toBitString (toStdStateArray A)

/-- Reconstruct `Keccak.State` from a 1600-bit `Vector Bool 1600`. -/
def ofStdBitString (S : Vector Bool 1600) : Keccak.State :=
  ofStdStateArray (Standards.Fips202.toStateArray S)

@[local simp] theorem get_toStdStateArray (A : Keccak.State) (x y : Fin 5)
    (z : Fin (Standards.Fips202.w 1600)) :
    (toStdStateArray A)[x, y, z] = (Keccak.getLane A x y).getLsbD z.val :=
  Standards.Fips202.get_array ..

theorem toStdStateArray_ofStdStateArray (A : Standards.Fips202.StateArray 1600) :
    toStdStateArray (ofStdStateArray A) = A := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  rw [get_toStdStateArray, Keccak.getLane, ofStdStateArray, Vector.get_ofFn,
    Keccak.getLsbD_laneOfBits _ _ z.isLt]
  have hx : Keccak.coordinate (Keccak.laneIndex x y).val = x := Fin.ext (by
    simp only [Keccak.coordinate, Keccak.laneIndex]; omega)
  have hy : (⟨(Keccak.laneIndex x y).val / 5, by omega⟩ : Fin 5) = y := Fin.ext (by
    simp only [Keccak.laneIndex]; omega)
  simp only [hx]
  exact congrArg (fun y' => A[x, y', z]) hy

theorem ofStdStateArray_toStdStateArray (A : Keccak.State) :
    ofStdStateArray (toStdStateArray A) = A := by
  refine Vector.ext fun lane hlane => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  change ((ofStdStateArray (toStdStateArray A)).get ⟨lane, hlane⟩).getLsbD z =
    (A.get ⟨lane, hlane⟩).getLsbD z
  rw [ofStdStateArray, Vector.get_ofFn, Keccak.getLsbD_laneOfBits _ _ hz, get_toStdStateArray,
    Keccak.getLane]
  congr 2
  exact Fin.ext (by simp [Keccak.laneIndex, Keccak.coordinate]; omega)

theorem toStdBitString_ofStdBitString (S : Vector Bool 1600) :
    toStdBitString (ofStdBitString S) = S := by
  rw [toStdBitString, ofStdBitString, toStdStateArray_ofStdStateArray,
    Standards.Fips202.toBitString_toStateArray]

theorem ofStdBitString_toStdBitString (A : Keccak.State) :
    ofStdBitString (toStdBitString A) = A := by
  rw [ofStdBitString, toStdBitString, Standards.Fips202.toStateArray_toBitString,
    ofStdStateArray_toStdStateArray]

theorem getElem_toStdBitString (A : Keccak.State) (i : ℕ) (hi : i < 1600) :
    (toStdBitString A)[i] = (A.get ⟨i / 64, by omega⟩).getLsbD (i % 64) := by
  rw [toStdBitString,
    Standards.Fips202.getElem_toBitString _ ⟨i / 64 % 5, by omega⟩ ⟨i / 64 / 5, by omega⟩
      ⟨i % 64, by simp [Standards.Fips202.w]; omega⟩ i (by simp [Standards.Fips202.w]; omega),
    get_toStdStateArray, Keccak.getLane]
  congr 2
  exact Fin.ext (by simp [Keccak.laneIndex]; omega)

theorem toStdBitString_eq_ofFn_stateBits (A : Keccak.State) :
    toStdBitString A = Vector.ofFn (Keccak.stateBits A) := by
  ext i hi
  rw [getElem_toStdBitString A i hi, Vector.getElem_ofFn, Keccak.stateBits]
  let lane : Fin 25 := ⟨i / 64, by omega⟩
  let z : Fin 64 := ⟨i % 64, Nat.mod_lt i (by decide)⟩
  have hidx : (⟨i, hi⟩ : Fin 1600) = finProdFinEquiv (lane, z) :=
    Fin.ext (by rw [finProdFinEquiv_apply_val]; dsimp [lane, z]; omega)
  conv_rhs => rw [hidx]
  change (A.get lane).getLsbD z.val =
    Cslib.BitString.block (m := 25) (k := 64)
      ((Cslib.BitString.blocksEquiv (α := Bool) (m := 25) (k := 64)).symm
        (fun l b => (A.get l).getLsbD b.val))
      lane z
  rw [Cslib.BitString.block_blocksEquiv_symm]

private theorem rotateLeft_getLsbD_mod (v : Keccak.Lane) (r : ℕ)
    (z : Fin (Standards.Fips202.w 1600)) :
    (v.rotateLeft r).getLsbD z.val =
      v.getLsbD (((z.val : Int) - (r : Int)) mod Standards.Fips202.w 1600).val := by
  have hz : z.val < 64 := z.isLt
  have hw : (Standards.Fips202.w 1600 : Int) = 64 := rfl
  rw [BitVec.getLsbD_rotateLeft]
  simp only [hz, decide_true, Bool.true_and, Standards.val_mod, hw]
  have hdiv : r = 64 * (r / 64) + r % 64 := (Nat.div_add_mod r 64).symm
  have hmod : r % 64 < 64 := Nat.mod_lt r (by decide)
  split_ifs with hlt
  · have hrepr : (z.val : Int) - (r : Int) = 64 * (-(r / 64 : Int) - 1) + ((64 - r % 64 + z.val : ℕ) : Int) := by
      omega
    rw [hrepr, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · have hrepr : (z.val : Int) - (r : Int) = 64 * (-(r / 64 : Int)) + ((z.val - r % 64 : ℕ) : Int) := by
      omega
    rw [hrepr, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Equivalence of FIPS 202 Algorithm 1 (`θ`). -/
theorem toStdStateArray_theta (A : Keccak.State) :
    toStdStateArray (Keccak.theta A) = Standards.Fips202.θ (toStdStateArray A) := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  have hx : Keccak.coordinate (Keccak.laneIndex x y).val = x := Fin.ext (by
    simp only [Keccak.coordinate, Keccak.laneIndex]; omega)
  have hxm1 : Keccak.coordinate (x.val + 4) = ((x.val : Int) - 1) mod 5 := Fin.ext (by
    simp only [Keccak.coordinate, Standards.val_mod]; omega)
  have hxp1 : Keccak.coordinate (x.val + 1) = ((x.val : Int) + 1) mod 5 := Fin.ext (by
    simp only [Keccak.coordinate, Standards.val_mod]; omega)
  rw [Standards.Fips202.θ, Standards.Fips202.get_array, get_toStdStateArray,
    Keccak.getLane, Keccak.theta]
  simp only [Vector.get_ofFn, hx, BitVec.getLsbD_xor, rotateLeft_getLsbD_mod, hxm1, hxp1,
    get_toStdStateArray, Keccak.getLane]
  rfl

/-- `Keccak.rotationOffset` matches FIPS 202 Table 2 modulo 64 on all 25 lanes. -/
theorem rotationOffset_eq_offset_mod (x y : Fin 5) :
    Keccak.rotationOffset x y = Standards.Fips202.offset x y % 64 := by
  revert x y; decide

/-- Equivalence of FIPS 202 Algorithm 2 (`ρ`) against the normative loop specification. -/
theorem toStdStateArray_rho (A : Keccak.State) :
    toStdStateArray (Keccak.rho A) = Standards.Fips202.ρ (toStdStateArray A) := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  have hx : Keccak.coordinate (Keccak.laneIndex x y).val = x := Fin.ext (by
    simp only [Keccak.coordinate, Keccak.laneIndex]; omega)
  have hy : (⟨(Keccak.laneIndex x y).val / 5, by omega⟩ : Fin 5) = y := Fin.ext (by
    simp only [Keccak.laneIndex]; omega)
  have hw : Standards.Fips202.w 1600 = 64 := rfl
  rw [Standards.Fips202.get_ρ, get_toStdStateArray, get_toStdStateArray,
    Keccak.getLane, Keccak.rho, Vector.get_ofFn, hx, hy, rotateLeft_getLsbD_mod,
    rotationOffset_eq_offset_mod]
  congr 1
  simp only [Standards.val_mod, hw]
  omega

/-- Equivalence of FIPS 202 Algorithm 3 (`π`). -/
theorem toStdStateArray_pi (A : Keccak.State) :
    toStdStateArray (Keccak.pi A) = Standards.Fips202.π (toStdStateArray A) := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  have hx : Keccak.coordinate (Keccak.laneIndex x y).val = x := Fin.ext (by
    simp only [Keccak.coordinate, Keccak.laneIndex]; omega)
  have hy : (⟨(Keccak.laneIndex x y).val / 5, by omega⟩ : Fin 5) = y := Fin.ext (by
    simp only [Keccak.laneIndex]; omega)
  have hpi : Keccak.coordinate (x.val + 3 * y.val) = ((x.val : Int) + 3 * (y.val : Int)) mod 5 :=
    Fin.ext (by simp only [Keccak.coordinate, Standards.val_mod]; omega)
  rw [Standards.Fips202.π, Standards.Fips202.get_array, get_toStdStateArray, get_toStdStateArray,
    Keccak.getLane, Keccak.pi, Vector.get_ofFn, hx, hy]
  dsimp only
  rw [hpi]

/-- Equivalence of FIPS 202 Algorithm 4 (`χ`). -/
theorem toStdStateArray_chi (A : Keccak.State) :
    toStdStateArray (Keccak.chi A) = Standards.Fips202.χ (toStdStateArray A) := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  have hz : z.val < 64 := z.isLt
  have hx : Keccak.coordinate (Keccak.laneIndex x y).val = x := Fin.ext (by
    simp only [Keccak.coordinate, Keccak.laneIndex]; omega)
  have hy : (⟨(Keccak.laneIndex x y).val / 5, by omega⟩ : Fin 5) = y := Fin.ext (by
    simp only [Keccak.laneIndex]; omega)
  have hxp1 : Keccak.coordinate (x.val + 1) = ((x.val : Int) + 1) mod 5 := Fin.ext (by
    simp only [Keccak.coordinate, Standards.val_mod]; omega)
  have hxp2 : Keccak.coordinate (x.val + 2) = ((x.val : Int) + 2) mod 5 := Fin.ext (by
    simp only [Keccak.coordinate, Standards.val_mod]; omega)
  rw [Standards.Fips202.χ, Standards.Fips202.get_array, get_toStdStateArray,
    get_toStdStateArray, get_toStdStateArray, get_toStdStateArray,
    Keccak.getLane, Keccak.chi, Vector.get_ofFn, hx, hy]
  dsimp only
  rw [hxp1, hxp2]
  simp [hz, Keccak.getLane, Standards.bit_one]

private theorem length_roundConstants : Keccak.roundConstants.length = 24 := rfl

private theorem lt_length_roundConstants (i : Fin 24) : i.val < Keccak.roundConstants.length := by
  rw [length_roundConstants]
  exact i.isLt

/-- All 24 precomputed round constants in `Keccak.roundConstants` match FIPS 202 Algorithm 5 (`rc`)
and Algorithm 6 (`RC 1600`) at every bit position `0 ≤ z < 64`. -/
theorem roundConstants_getLsbD_eq_RC (i : Fin 24) (z : Fin 64) :
    (Keccak.roundConstants[i.val]'(lt_length_roundConstants i)).getLsbD z.val =
      Standards.Fips202.RC 1600 (i.val : Int) z.val := by
  revert i z; decide +kernel

/-- Equivalence of FIPS 202 Algorithm 6 (`ι`) on each of the 24 Keccak-f[1600] rounds. -/
theorem toStdStateArray_iota (i : Fin 24) (A : Keccak.State) :
    toStdStateArray (Keccak.iota (Keccak.roundConstants[i.val]'(lt_length_roundConstants i)) A) =
      Standards.Fips202.ι (toStdStateArray A) (i.val : Int) := by
  refine Standards.Fips202.StateArray.ext fun x y z => ?_
  rw [Standards.Fips202.get_ι, get_toStdStateArray, get_toStdStateArray,
    Keccak.getLane, Keccak.iota, Vector.get_ofFn]
  have hzero : (Keccak.laneIndex x y).val = 0 ↔ x = 0 ∧ y = 0 := by
    simp only [Keccak.laneIndex, Fin.ext_iff, Fin.val_zero]
    omega
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    simp only [Keccak.laneIndex, Fin.val_zero, mul_zero, add_zero, ↓reduceIte,
      and_self, BitVec.getLsbD_xor, Keccak.getLane]
    rw [roundConstants_getLsbD_eq_RC i ⟨z.val, z.isLt⟩]
  · have hl : (Keccak.laneIndex x y).val ≠ 0 := mt hzero.mp hxy
    simp only [hl, hxy, ↓reduceIte, Keccak.getLane]

/-- Equivalence of one full FIPS 202 round (`Rnd = ι ∘ χ ∘ π ∘ ρ ∘ θ`). -/
theorem toStdStateArray_round (i : Fin 24) (A : Keccak.State) :
    toStdStateArray (Keccak.round (Keccak.roundConstants[i.val]'(lt_length_roundConstants i)) A) =
      Standards.Fips202.Rnd (toStdStateArray A) (i.val : Int) := by
  rw [Keccak.round, Standards.Fips202.Rnd,
    toStdStateArray_iota, toStdStateArray_chi, toStdStateArray_pi,
    toStdStateArray_rho, toStdStateArray_theta]

/-- Equivalence of `Keccak.keccakP1600Rounds24` with `Standards.Fips202.KECCAK_p 1600 24`. -/
theorem toStdBitString_keccakP1600Rounds24 (A : Keccak.State) :
    toStdBitString (Keccak.keccakP1600Rounds24 A) =
      Standards.Fips202.KECCAK_p 1600 24 (toStdBitString A) := by
  rw [toStdBitString, Standards.Fips202.KECCAK_p_eq, toStdBitString,
    Standards.Fips202.toStateArray_toBitString]
  apply congrArg Standards.Fips202.toBitString
  have hrc : Keccak.roundConstants =
      (List.finRange 24).map fun i =>
        Keccak.roundConstants[i.val]'(lt_length_roundConstants i) := by
    refine List.ext_getElem (by simp [length_roundConstants]) fun k hk _ => ?_
    simp
  have hl : Standards.Fips202.l 1600 = 6 := by decide
  have hfromTo : Standards.fromTo (12 + 2 * (Standards.Fips202.l 1600 : Int) - (24 : Nat))
      (12 + 2 * (Standards.Fips202.l 1600 : Int) - 1) =
      (List.finRange 24).map fun i => (i.val : Int) := by
    rw [hl]
    refine List.ext_getElem (by simp [Standards.fromTo]) fun k hk _ => ?_
    simp [Standards.fromTo]
  rw [Keccak.keccakP1600Rounds24, hrc, hfromTo, List.foldl_map, List.foldl_map]
  have hstep : ∀ (is : List (Fin 24)) (S : Keccak.State),
      toStdStateArray (List.foldl (fun b a => Keccak.round (Keccak.roundConstants[a.val]'(lt_length_roundConstants a)) b) S is) =
      List.foldl (fun b a => Standards.Fips202.Rnd b (a.val : Int)) (toStdStateArray S) is := by
    intro is
    induction is with
    | nil => intro S; rfl
    | cons i is ih =>
      intro S
      simp only [List.foldl_cons]
      rw [ih, toStdStateArray_round]
  exact hstep (List.finRange 24) A

/-- Equivalence of `Keccak.keccakP1600Rounds24` with `Standards.Fips202.KECCAK_f 1600`. -/
theorem toStdBitString_keccakP1600Rounds24_eq_KECCAK_f (A : Keccak.State) :
    toStdBitString (Keccak.keccakP1600Rounds24 A) =
      Standards.Fips202.KECCAK_f 1600 (toStdBitString A) :=
  toStdBitString_keccakP1600Rounds24 A

/-- Reverse direction: `Standards.Fips202.KECCAK_f 1600` equals `Keccak.keccakP1600Rounds24`. -/
theorem ofStdBitString_KECCAK_f (S : Vector Bool 1600) :
    ofStdBitString (Standards.Fips202.KECCAK_f 1600 S) =
      Keccak.keccakP1600Rounds24 (ofStdBitString S) := by
  have h := toStdBitString_keccakP1600Rounds24_eq_KECCAK_f (ofStdBitString S)
  rw [toStdBitString_ofStdBitString] at h
  rw [← h, ofStdBitString_toStdBitString]

/-- The retained De Morgan Boolean circuit `Keccak.keccakP1600Circuit` evaluates
`Standards.Fips202.KECCAK_f 1600`. -/
theorem eval_keccakP1600Circuit_eq_KECCAK_f (bits : Cslib.BitString 1600) :
    Vector.ofFn (Keccak.keccakP1600Circuit.eval Cslib.Circuits.Boolean.interpretation bits) =
      Standards.Fips202.KECCAK_f 1600 (Vector.ofFn bits) := by
  rw [Keccak.eval_keccakP1600Circuit, ← toStdBitString_eq_ofFn_stateBits,
    toStdBitString_keccakP1600Rounds24_eq_KECCAK_f, toStdBitString_eq_ofFn_stateBits,
    Keccak.stateBits_stateOfBits]

/-! ## Section 3: Padding rule `pad10*1` (FIPS 202 Section 5.1, Algorithm 9) -/

/-- `Keccak.pad10star1` agrees with `Standards.Fips202.pad10s1` for every positive modulus `x`
and every non-negative message bit-length `m`. -/
theorem pad10star1_eq_pad10s1 (x : ℕ) [NeZero x] (m : ℕ) :
    Keccak.pad10star1 x m = Standards.Fips202.pad10s1 x m := by
  have hx : 0 < x := Nat.pos_of_neZero x
  simp only [Keccak.pad10star1, Standards.Fips202.pad10s1, Standards.zeros,
    Vector.toList_replicate, Standards.bit_zero, Standards.bit_one, List.singleton_append]
  congr 2
  rw [Standards.val_mod]
  set q : ℕ := (m + 2) / x
  set r : ℕ := (m + 2) % x
  have hr_lt : r < x := Nat.mod_lt (m + 2) hx
  have hdiv : x * q + r = m + 2 := Nat.div_add_mod (m + 2) x
  by_cases hr0 : r = 0
  · have hneg : (-(m : Int) - 2) = (x : Int) * (-(q : Int)) := by
      have : (x : Int) * (-(q : Int)) = -((x * q : ℕ) : Int) := by push_cast; ring
      omega
    rw [hr0, Nat.sub_zero, Nat.mod_self, hneg, Int.mul_emod_right]
    rfl
  · have hneg : (-(m : Int) - 2) = (x : Int) * (-(q : Int) - 1) + ((x - r : ℕ) : Int) := by
      have : (x : Int) * (-(q : Int) - 1) = -((x * q : ℕ) : Int) - (x : Int) := by
        push_cast; ring
      omega
    have hrem : (-(m : Int) - 2) % (x : Int) = ((x - r : ℕ) : Int) := by
      rw [hneg, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

/-! ## Section 4: Sponge construction (FIPS 202 Section 4 Algorithm 8 & Section 5.2) -/

private theorem getElem_toStdBitString_ofSpongeView (layout : SpongeLayout)
    (s : SpongeView layout) (i : ℕ) (hi : i < 1600) :
    (toStdBitString (Keccak.ofSpongeView layout s))[i] =
      if h : i < 64 * layout.rateLanes then s.1 ⟨i, h⟩
      else s.2 ⟨i - 64 * layout.rateLanes, by have := layout.lane_count; omega⟩ := by
  have hlc := layout.lane_count
  rw [getElem_toStdBitString _ i hi]
  by_cases h : i < 64 * layout.rateLanes
  · have hlane : i / 64 < layout.rateLanes := by omega
    rw [dite_eq_left h, Keccak.get_ofSpongeView_rate layout s ⟨i / 64, by omega⟩ hlane,
      Keccak.getLsbD_laneOfBits _ _ (Nat.mod_lt i (by decide))]
    exact congrArg s.1 (Fin.ext (by dsimp; omega))
  · have hlane : ¬ i / 64 < layout.rateLanes := by omega
    rw [dite_eq_right h, Keccak.get_ofSpongeView_capacity layout s ⟨i / 64, by omega⟩ hlane,
      Keccak.getLsbD_laneOfBits _ _ (Nat.mod_lt i (by decide))]
    exact congrArg s.2 (Fin.ext (by dsimp; omega))

private theorem toStdBitString_ofSpongeView_zero (layout : SpongeLayout) :
    toStdBitString (Keccak.ofSpongeView layout 0) = Standards.zeros 1600 := by
  ext i hi
  rw [getElem_toStdBitString_ofSpongeView layout 0 i hi]
  split_ifs <;> simp [Standards.zeros, Standards.bit_zero]

/-- Equivalence of `Keccak.keccakP1600Rounds24View` with `Standards.Fips202.KECCAK_p 1600 24`
(= `KECCAK_f 1600`) for every lane-aligned `SpongeLayout`. -/
theorem toStdBitString_keccakP1600Rounds24View (layout : SpongeLayout)
    (s : SpongeView layout) :
    toStdBitString (Keccak.ofSpongeView layout (Keccak.keccakP1600Rounds24View layout s)) =
      Standards.Fips202.KECCAK_p 1600 24 (toStdBitString (Keccak.ofSpongeView layout s)) := by
  rw [Keccak.keccakP1600Rounds24View, Keccak.ofSpongeView_toSpongeView,
    toStdBitString_keccakP1600Rounds24]

/-- Equivalence of `Keccak.keccakP1600Rounds24Sponge` (SHAKE256/SHA3-256 layout) with
`Standards.Fips202.KECCAK_f 1600`. -/
theorem toStdBitString_keccakP1600Rounds24Sponge (s : SpongeState) :
    toStdBitString (Keccak.ofSpongeState (Keccak.keccakP1600Rounds24Sponge s)) =
      Standards.Fips202.KECCAK_f 1600 (toStdBitString (Keccak.ofSpongeState s)) :=
  toStdBitString_keccakP1600Rounds24View Keccak.shake256Layout s

/-- Equivalence of `Keccak.keccakP1600Rounds24Shake128` (SHAKE128 layout) with
`Standards.Fips202.KECCAK_f 1600`. -/
theorem toStdBitString_keccakP1600Rounds24Shake128 (s : Shake128SpongeState) :
    toStdBitString (Keccak.ofShake128SpongeState (Keccak.keccakP1600Rounds24Shake128 s)) =
      Standards.Fips202.KECCAK_f 1600 (toStdBitString (Keccak.ofShake128SpongeState s)) :=
  toStdBitString_keccakP1600Rounds24View Keccak.shake128Layout s

private theorem toStdBitString_ofSpongeView_iterate (layout : SpongeLayout) (k : ℕ)
    (s : SpongeView layout) :
    toStdBitString (Keccak.ofSpongeView layout ((Keccak.keccakP1600Rounds24View layout)^[k] s)) =
      Nat.iterate (Standards.Fips202.KECCAK_p 1600 24) k
        (toStdBitString (Keccak.ofSpongeView layout s)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', toStdBitString_keccakP1600Rounds24View, ih]
    rfl

private theorem toStdBitString_ofSpongeView_xor (layout : SpongeLayout)
    (s : SpongeView layout) (blk : Cslib.BitString (64 * layout.rateLanes)) :
    toStdBitString (Keccak.ofSpongeView layout (s.1 + blk, s.2)) =
      toStdBitString (Keccak.ofSpongeView layout s) ^^^
        (Vector.ofFn blk ++ Standards.zeros (1600 - 64 * layout.rateLanes)).cast
          (by have := layout.lane_count; omega) := by
  have hlc := layout.lane_count
  ext i hi
  rw [Standards.getElem_xor, getElem_toStdBitString_ofSpongeView,
    getElem_toStdBitString_ofSpongeView, Vector.getElem_cast, Vector.getElem_append]
  by_cases h : i < 64 * layout.rateLanes
  · simp [h]; rfl
  · simp [h, Standards.zeros, Standards.bit_zero]

private theorem toStdBitString_absorb (layout : SpongeLayout) (hcap : 0 < layout.capacityLanes)
    (P : List Bool) :
    toStdBitString (Keccak.ofSpongeView layout
      (Sponge.absorb (Keccak.keccakP1600Rounds24View layout)
        (Cslib.BitString.toBlocks (64 * layout.rateLanes) P))) =
      Standards.Fips202.absorb (Standards.Fips202.KECCAK_p 1600 24) (64 * layout.rateLanes)
        (by have := layout.lane_count; omega) P := by
  have hlc := layout.lane_count
  have hr_pos : 0 < 64 * layout.rateLanes := Nat.mul_pos (by decide) layout.rate_pos
  have hblocks : Cslib.BitString.toBlocks (64 * layout.rateLanes) P =
      (List.finRange (P.length / (64 * layout.rateLanes))).map
        (fun i => fun j : Fin (64 * layout.rateLanes) =>
          (Standards.block (64 * layout.rateLanes) P i)[j.val]'j.isLt) := by
    rw [Cslib.BitString.toBlocks_eq_map_range]
    refine List.ext_getElem (by simp) fun i hi _ => funext fun j => ?_
    have hi' : i < P.length / (64 * layout.rateLanes) := by simpa using hi
    have hmul : i * (64 * layout.rateLanes) + j.val < P.length := by
      have h1 : (i + 1) * (64 * layout.rateLanes) ≤
          (P.length / (64 * layout.rateLanes)) * (64 * layout.rateLanes) :=
        Nat.mul_le_mul_right _ hi'
      have h2 : (P.length / (64 * layout.rateLanes)) * (64 * layout.rateLanes) ≤ P.length :=
        Nat.div_mul_le_self P.length _
      have h3 : (i + 1) * (64 * layout.rateLanes) =
          i * (64 * layout.rateLanes) + 64 * layout.rateLanes := Nat.succ_mul i _
      omega
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_finRange]
    simp only [Standards.block, Standards.getElem_first, List.getElem_drop,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmul, Option.getD_some]
    congr 1
    simp [Nat.mul_comm]
  rw [Sponge.absorb, hblocks, List.foldl_map, Standards.Fips202.absorb,
    ← toStdBitString_ofSpongeView_zero layout]
  refine (List.foldl_hom (fun s => toStdBitString (Keccak.ofSpongeView layout s)) ?_).symm
  intro s i
  rw [Sponge.absorbStep, toStdBitString_keccakP1600Rounds24View, toStdBitString_ofSpongeView_xor]
  congr 2
  ext k hk
  simp [Vector.getElem_cast, Vector.getElem_append]

private theorem getElem_bytesToBitsLE : ∀ (bs : List (Fin 256)) (idx : ℕ)
    (hidx : idx < (Keccak.bytesToBitsLE bs).length),
    (Keccak.bytesToBitsLE bs)[idx]'hidx =
      (Keccak.byteBitsLE (bs[idx / 8]'(by rw [Keccak.length_bytesToBitsLE] at hidx; omega)))[idx % 8]'(by
        simp [Keccak.byteBitsLE]; exact Nat.mod_lt _ (by decide))
  | [], idx, hidx => by simp [Keccak.bytesToBitsLE] at hidx
  | b :: bs, idx, hidx => by
    have hcons : Keccak.bytesToBitsLE (b :: bs) = Keccak.byteBitsLE b ++ Keccak.bytesToBitsLE bs := rfl
    have hidx' : idx < (Keccak.byteBitsLE b ++ Keccak.bytesToBitsLE bs).length := hcons ▸ hidx
    have hlen8 : (Keccak.byteBitsLE b).length = 8 := by simp [Keccak.byteBitsLE]
    calc
      (Keccak.bytesToBitsLE (b :: bs))[idx]'hidx
        = (Keccak.byteBitsLE b ++ Keccak.bytesToBitsLE bs)[idx]'hidx' := by simp only [hcons]
      _ = _ := by
          rw [List.getElem_append]
          split_ifs with h8
          · have hlt8 : idx < 8 := hlen8 ▸ h8
            simp [Nat.div_eq_of_lt hlt8, Nat.mod_eq_of_lt hlt8]
          · have hsub : idx - (Keccak.byteBitsLE b).length = idx - 8 := by omega
            have hidx_bs : idx - 8 < (Keccak.bytesToBitsLE bs).length := by
              rw [Keccak.length_bytesToBitsLE] at hidx ⊢
              simp only [List.length_cons] at hidx
              omega
            have hd : idx / 8 = (idx - 8) / 8 + 1 := by omega
            have hm : (idx - 8) % 8 = idx % 8 := by omega
            simp only [hsub, getElem_bytesToBitsLE bs (idx - 8) hidx_bs, hd, hm,
              List.getElem_cons_succ]

private theorem bytesToBitsLE_rateBytesFor (layout : SpongeLayout)
    (rate : Cslib.BitString (64 * layout.rateLanes)) :
    Keccak.bytesToBitsLE (Keccak.rateBytesFor layout rate) = List.ofFn rate := by
  refine List.ext_getElem (by simp [Keccak.length_bytesToBitsLE]; omega) fun k hk _ => ?_
  have hk_lt : k < 64 * layout.rateLanes := by
    rw [Keccak.length_bytesToBitsLE, Keccak.length_rateBytesFor] at hk
    omega
  rw [getElem_bytesToBitsLE _ k hk]
  have hbyte : (Keccak.rateBytesFor layout rate)[k / 8]'(by
      rw [Keccak.length_rateBytesFor]; omega) =
      Keccak.bitsToByteLE (List.ofFn fun bit : Fin 8 => rate ⟨8 * (k / 8) + bit.val, by omega⟩) := by
    simp [Keccak.rateBytesFor]
  have hbits : Keccak.byteBitsLE
      ((Keccak.rateBytesFor layout rate)[k / 8]'(by rw [Keccak.length_bytesToBitsLE] at hk; omega)) =
      List.ofFn fun bit : Fin 8 => rate ⟨8 * (k / 8) + bit.val, by omega⟩ := by
    rw [hbyte, Keccak.byteBitsLE_bitsToByteLE _ (by simp)]
  simp only [hbits, List.getElem_ofFn]
  exact congrArg rate (Fin.ext (by dsimp only; omega))

private theorem squeeze_eq_map_iterate {R C O : Type*} (P : R × C → R × C) (out : R × C → O)
    (count : ℕ) (s : R × C) :
    Sponge.squeeze P out count s = (List.range count).map fun i => out (P^[i] s) := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [Sponge.squeeze, ih]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    cases i <;> simp [← Function.iterate_succ_apply, Function.iterate_succ_apply']

private theorem flatMap_flatMap_eq {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun x => (f x).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem length_flatten_of_forall_eq {α : Type*} (r : ℕ) :
    ∀ (ls : List (List α)), (∀ l ∈ ls, l.length = r) → ls.flatten.length = ls.length * r
  | [], _ => by simp
  | a :: as, hlen => by
    have ha : a.length = r := hlen a (by simp)
    have has := length_flatten_of_forall_eq r as (fun x hx => hlen x (by simp [hx]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, ha, has, Nat.succ_mul]
    omega

private theorem getElem_flatten_of_forall_eq {α : Type*} {r : ℕ} (hr : 0 < r) :
    ∀ (ls : List (List α)) (idx : ℕ) (hlen : ∀ l ∈ ls, l.length = r)
      (hidx : idx < ls.flatten.length),
      ls.flatten[idx]'hidx =
        (ls[idx / r]'(by
          rw [length_flatten_of_forall_eq r ls hlen] at hidx
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)))[idx % r]'(by
          rw [hlen _ (List.getElem_mem _)]; exact Nat.mod_lt idx hr)
  | [], idx, _, hidx => by simp at hidx
  | a :: as, idx, hlen, hidx => by
    have ha : a.length = r := hlen a (by simp)
    have hidx' : idx < (a ++ as.flatten).length := hidx
    calc
      (a :: as).flatten[idx]'hidx = (a ++ as.flatten)[idx]'hidx' := rfl
      _ = _ := by
          rw [List.getElem_append]
          split_ifs with hlt
          · have hlt' : idx < r := ha ▸ hlt
            simp [Nat.div_eq_of_lt hlt', Nat.mod_eq_of_lt hlt']
          · have hge : r ≤ idx := by omega
            have hsub : idx - a.length = idx - r := by omega
            have hidx_as : idx - r < as.flatten.length := by
              rw [List.length_append, ha] at hidx'
              omega
            have hd : idx / r = (idx - r) / r + 1 := Nat.div_eq_sub_div hr hge
            have hm : idx % r = (idx - r) % r := Nat.mod_eq_sub_mod hge
            simp only [hsub,
              getElem_flatten_of_forall_eq hr as (idx - r)
                (fun x hx => hlen x (by simp [hx])) hidx_as,
              hd, hm, List.getElem_cons_succ]

private theorem getElem_bytesToBitsLE_squeezeBytesFor (layout : SpongeLayout)
    (blocks : List (Cslib.BitString (64 * layout.rateLanes))) (count k : ℕ)
    (hk : k < (Keccak.bytesToBitsLE (Keccak.squeezeBytesFor layout blocks count)).length) :
    (Keccak.bytesToBitsLE (Keccak.squeezeBytesFor layout blocks count))[k]'hk =
      (((Keccak.keccakP1600Rounds24View layout)^[k / (64 * layout.rateLanes)]
          (Sponge.absorb (Keccak.keccakP1600Rounds24View layout) blocks)).1)
        ⟨k % (64 * layout.rateLanes), Nat.mod_lt k (Nat.mul_pos (by decide) layout.rate_pos)⟩ := by
  have hr : 0 < 64 * layout.rateLanes := Nat.mul_pos (by decide) layout.rate_pos
  have hflat : Keccak.bytesToBitsLE (Keccak.squeezeBytesFor layout blocks count) =
      ((List.range count).map fun i =>
        List.ofFn (((Keccak.keccakP1600Rounds24View layout)^[i]
          (Sponge.absorb (Keccak.keccakP1600Rounds24View layout) blocks)).1)).flatten := by
    rw [Keccak.squeezeBytesFor, Sponge.hashBlocks, squeeze_eq_map_iterate,
      Keccak.bytesToBitsLE, flatMap_flatMap_eq, List.flatMap_map, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    exact bytesToBitsLE_rateBytesFor layout _
  have hk_flat : k < ((List.range count).map fun i =>
      List.ofFn (((Keccak.keccakP1600Rounds24View layout)^[i]
        (Sponge.absorb (Keccak.keccakP1600Rounds24View layout) blocks)).1)).flatten.length := by
    rwa [← hflat]
  have hstep : (Keccak.bytesToBitsLE (Keccak.squeezeBytesFor layout blocks count))[k]'hk =
      (((List.range count).map fun i =>
        List.ofFn (((Keccak.keccakP1600Rounds24View layout)^[i]
          (Sponge.absorb (Keccak.keccakP1600Rounds24View layout) blocks)).1)).flatten)[k]'hk_flat := by
    simp only [hflat]
  rw [hstep, getElem_flatten_of_forall_eq hr _ k (by
    intro l hl
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
    simp)]
  simp

/-- Core sponge equivalence in bit-list form: for every lane-aligned `SpongeLayout` with nonzero
capacity (`0 < layout.capacityLanes`), arbitrary bit-string input, arbitrary domain-separation
suffix, and arbitrary output byte count, `Keccak.bitSponge` produces the exact LSB-first bit
string of `Standards.Fips202.KECCAK`. -/
theorem bytesToBitsLE_bitSponge_eq_KECCAK (layout : SpongeLayout)
    (hcap : 0 < layout.capacityLanes) (suffix input : List Bool) (outputBytes : ℕ) :
    Keccak.bytesToBitsLE (Keccak.bitSponge layout suffix input outputBytes) =
      (Standards.Fips202.KECCAK (64 * layout.capacityLanes) (input ++ suffix) (8 * outputBytes)
        (by have := layout.lane_count; have := layout.rate_pos; omega)).toList := by
  have hlc := layout.lane_count
  have hr_pos : 0 < 64 * layout.rateLanes := Nat.mul_pos (by decide) layout.rate_pos
  have hrate_eq : 1600 - 64 * layout.capacityLanes = 64 * layout.rateLanes := by omega
  have hrateBytes : 0 < 8 * layout.rateLanes := Nat.mul_pos (by decide) layout.rate_pos
  have hceil : outputBytes ≤ (8 * layout.rateLanes) * (outputBytes ⌈/⌉ (8 * layout.rateLanes)) :=
    le_smul_ceilDiv hrateBytes
  refine List.ext_getElem (by simp [Keccak.length_bytesToBitsLE]) fun k hk _ => ?_
  have hk_lt : k < 8 * outputBytes := by
    simpa [Keccak.length_bytesToBitsLE] using hk
  simp only [Keccak.bitSponge, Keccak.bytesToBitsLE_take, List.getElem_take]
  rw [getElem_bytesToBitsLE_squeezeBytesFor]
  have hk_mod : k % (64 * layout.rateLanes) < 64 * layout.rateLanes := Nat.mod_lt k hr_pos
  have hk_mod1600 : k % (64 * layout.rateLanes) < 1600 := by omega
  have hstep := getElem_toStdBitString_ofSpongeView layout
    ((Keccak.keccakP1600Rounds24View layout)^[k / (64 * layout.rateLanes)]
      (Sponge.absorb (Keccak.keccakP1600Rounds24View layout)
        (Cslib.BitString.toBlocks (64 * layout.rateLanes)
          ((input ++ suffix) ++ Keccak.pad10star1 (64 * layout.rateLanes) (input ++ suffix).length))))
    (k % (64 * layout.rateLanes)) hk_mod1600
  rw [dite_eq_left hk_mod] at hstep
  rw [← hstep, toStdBitString_ofSpongeView_iterate, toStdBitString_absorb layout hcap]
  have : NeZero (64 * layout.rateLanes) := ⟨by omega⟩
  rw [pad10star1_eq_pad10s1]
  simp only [Vector.getElem_toList, Standards.Fips202.KECCAK]
  rw [Standards.Fips202.getElem_SPONGE]
  simp only [hrate_eq]

/-- Core sponge equivalence in byte-list form (`Keccak.bitSponge` vs `Standards.Fips202.KECCAK`). -/
theorem bitSponge_eq_KECCAK (layout : SpongeLayout) (hcap : 0 < layout.capacityLanes)
    (suffix input : List Bool) (outputBytes : ℕ) :
    toStdBytes (Keccak.bitSponge layout suffix input outputBytes) =
      (Standards.bytesOfBitsLsb
        (Standards.Fips202.KECCAK (64 * layout.capacityLanes) (input ++ suffix) (8 * outputBytes)
          (by have := layout.lane_count; have := layout.rate_pos; omega))).toList :=
  toStdBytes_eq_bytesOfBitsLsb_of_bits_eq
    (bytesToBitsLE_bitSponge_eq_KECCAK layout hcap suffix input outputBytes)

/-- Equivalence of `Keccak.byteSponge` with `Standards.Fips202.KECCAK` on whole-byte inputs
and whole-byte output lengths, for every lane-aligned layout with nonzero capacity. -/
theorem byteSponge_eq_KECCAK (layout : SpongeLayout) (hcap : 0 < layout.capacityLanes)
    (suffix : List Bool) (input : List (Fin 256)) (outputBytes : ℕ) :
    toStdBytes (Keccak.byteSponge layout suffix input outputBytes) =
      (Standards.bytesOfBitsLsb
        (Standards.Fips202.KECCAK (64 * layout.capacityLanes)
          (Standards.bitsOfBytesLsb (toStdBytes input) ++ suffix) (8 * outputBytes)
          (by have := layout.lane_count; have := layout.rate_pos; omega))).toList := by
  rw [Keccak.byteSponge, bytesToBitsLE_eq_bitsOfBytesLsb]
  exact bitSponge_eq_KECCAK layout hcap suffix _ outputBytes

/-- Equivalence of `Keccak.byteXof` with `Standards.Fips202.KECCAK` with the SHAKE domain
separation suffix `1111`. -/
theorem byteXof_eq_KECCAK (layout : SpongeLayout) (hcap : 0 < layout.capacityLanes)
    (input : List (Fin 256)) (outputBytes : ℕ) :
    toStdBytes (Keccak.byteXof layout input outputBytes) =
      (Standards.bytesOfBitsLsb
        (Standards.Fips202.KECCAK (64 * layout.capacityLanes)
          (Standards.bitsOfBytesLsb (toStdBytes input) ++ [1, 1, 1, 1]) (8 * outputBytes)
          (by have := layout.lane_count; have := layout.rate_pos; omega))).toList := by
  simpa [Keccak.byteXof, Standards.bit_one] using
    byteSponge_eq_KECCAK layout hcap [true, true, true, true] input outputBytes

/-- Non-vacuity witness for the precondition `0 < layout.capacityLanes` of `bitSponge_eq_KECCAK`,
`byteSponge_eq_KECCAK`, and `byteXof_eq_KECCAK`. -/
example : 0 < Keccak.shake256Layout.capacityLanes := by
  decide

/-! ## Section 5: Main equivalence theorems for SHA3-256, SHA3-512, SHAKE128, SHAKE256 -/

/-- Equivalence of `Keccak.sha3256` with `Standards.Fips202.SHA3_256` (byte-level, unconditional). -/
theorem sha3256_eq_SHA3_256 (input : List (Fin 256)) :
    toStdBytes (Keccak.sha3256 input) =
      (Standards.bytesOfBitsLsb (n := 32)
        (Standards.Fips202.SHA3_256 (Standards.bitsOfBytesLsb (toStdBytes input)))).toList := by
  simpa [Keccak.sha3256, Keccak.shake256Layout, Standards.Fips202.SHA3_256,
    Standards.bit_zero, Standards.bit_one] using
    byteSponge_eq_KECCAK Keccak.shake256Layout (by decide) [false, true] input 32

/-- Equivalence of `Keccak.sha3256` with `Standards.Fips202.SHA3_256` (bit-level, unconditional). -/
theorem bytesToBitsLE_sha3256_eq_SHA3_256 (input : List (Fin 256)) :
    Keccak.bytesToBitsLE (Keccak.sha3256 input) =
      (Standards.Fips202.SHA3_256 (Keccak.bytesToBitsLE input)).toList := by
  simpa [Keccak.sha3256, Keccak.byteSponge, Keccak.shake256Layout, Standards.Fips202.SHA3_256,
    Standards.bit_zero, Standards.bit_one] using
    bytesToBitsLE_bitSponge_eq_KECCAK Keccak.shake256Layout (by decide) [false, true]
      (Keccak.bytesToBitsLE input) 32

/-- Direct equivalence of `Keccak.sha3256` with `Standards.Fips202.SHA3_256.bytes` (the
`Standards.Hash` wrapper from FIPS 202 Table 3). -/
theorem sha3256_eq_SHA3_256_bytes (max : ℕ) (hmax : Standards.Fips202.SHA3_256.B + 32 < max)
    (input : List (Fin 256)) (hin : input.length < max) :
    toStdBytes (Keccak.sha3256 input) =
      ((Standards.Fips202.SHA3_256.bytes max hmax).hash (toStdBytes input) (by simpa using hin)).toList :=
  sha3256_eq_SHA3_256 input

/-- Non-vacuity witness for `sha3256_eq_SHA3_256_bytes`. -/
example : ∃ (max : ℕ) (_ : Standards.Fips202.SHA3_256.B + 32 < max) (input : List (Fin 256)),
    input.length < max :=
  ⟨256, by decide, [0x61, 0x62, 0x63], by decide⟩

/-- Equivalence of `Keccak.sha3512` with `Standards.Fips202.SHA3_512` (byte-level, unconditional). -/
theorem sha3512_eq_SHA3_512 (input : List (Fin 256)) :
    toStdBytes (Keccak.sha3512 input) =
      (Standards.bytesOfBitsLsb (n := 64)
        (Standards.Fips202.SHA3_512 (Standards.bitsOfBytesLsb (toStdBytes input)))).toList := by
  simpa [Keccak.sha3512, Keccak.sha3512Layout, Standards.Fips202.SHA3_512,
    Standards.bit_zero, Standards.bit_one] using
    byteSponge_eq_KECCAK Keccak.sha3512Layout (by decide) [false, true] input 64

/-- Equivalence of `Keccak.sha3512` with `Standards.Fips202.SHA3_512` (bit-level, unconditional). -/
theorem bytesToBitsLE_sha3512_eq_SHA3_512 (input : List (Fin 256)) :
    Keccak.bytesToBitsLE (Keccak.sha3512 input) =
      (Standards.Fips202.SHA3_512 (Keccak.bytesToBitsLE input)).toList := by
  simpa [Keccak.sha3512, Keccak.byteSponge, Keccak.sha3512Layout, Standards.Fips202.SHA3_512,
    Standards.bit_zero, Standards.bit_one] using
    bytesToBitsLE_bitSponge_eq_KECCAK Keccak.sha3512Layout (by decide) [false, true]
      (Keccak.bytesToBitsLE input) 64

/-- Direct equivalence of `Keccak.sha3512` with `Standards.Fips202.SHA3_512.bytes` (the
`Standards.Hash` wrapper from FIPS 202 Table 3). -/
theorem sha3512_eq_SHA3_512_bytes (max : ℕ) (hmax : Standards.Fips202.SHA3_512.B + 64 < max)
    (input : List (Fin 256)) (hin : input.length < max) :
    toStdBytes (Keccak.sha3512 input) =
      ((Standards.Fips202.SHA3_512.bytes max hmax).hash (toStdBytes input) (by simpa using hin)).toList :=
  sha3512_eq_SHA3_512 input

/-- Non-vacuity witness for `sha3512_eq_SHA3_512_bytes`. -/
example : ∃ (max : ℕ) (_ : Standards.Fips202.SHA3_512.B + 64 < max) (input : List (Fin 256)),
    input.length < max :=
  ⟨256, by decide, [0x61, 0x62, 0x63], by decide⟩

/-- Equivalence of `Keccak.shake128` with `Standards.Fips202.SHAKE128` on whole bytes and
byte-aligned output lengths (`d = 8 * outputBytes`), unconditional. -/
theorem shake128_eq_SHAKE128 (input : List (Fin 256)) (outputBytes : ℕ) :
    toStdBytes (Keccak.shake128 input outputBytes) =
      (Standards.bytesOfBitsLsb
        (Standards.Fips202.SHAKE128 (Standards.bitsOfBytesLsb (toStdBytes input))
          (8 * outputBytes))).toList := by
  simpa [Keccak.shake128, Keccak.byteXof, Keccak.shake128Layout, Standards.Fips202.SHAKE128,
    Standards.bit_one] using
    byteSponge_eq_KECCAK Keccak.shake128Layout (by decide) [true, true, true, true] input outputBytes

/-- Equivalence of `Keccak.shake128` with `Standards.Fips202.SHAKE128` (bit-level, unconditional). -/
theorem bytesToBitsLE_shake128_eq_SHAKE128 (input : List (Fin 256)) (outputBytes : ℕ) :
    Keccak.bytesToBitsLE (Keccak.shake128 input outputBytes) =
      (Standards.Fips202.SHAKE128 (Keccak.bytesToBitsLE input) (8 * outputBytes)).toList := by
  simpa [Keccak.shake128, Keccak.byteXof, Keccak.byteSponge, Keccak.shake128Layout,
    Standards.Fips202.SHAKE128, Standards.bit_one] using
    bytesToBitsLE_bitSponge_eq_KECCAK Keccak.shake128Layout (by decide) [true, true, true, true]
      (Keccak.bytesToBitsLE input) outputBytes

/-- Equivalence of `Keccak.shake256` with `Standards.Fips202.SHAKE256` on whole bytes and
byte-aligned output lengths (`d = 8 * outputBytes`), unconditional. -/
theorem shake256_eq_SHAKE256 (input : List (Fin 256)) (outputBytes : ℕ) :
    toStdBytes (Keccak.shake256 input outputBytes) =
      (Standards.bytesOfBitsLsb
        (Standards.Fips202.SHAKE256 (Standards.bitsOfBytesLsb (toStdBytes input))
          (8 * outputBytes))).toList := by
  simpa [Keccak.shake256, Keccak.byteXof, Keccak.shake256Layout, Standards.Fips202.SHAKE256,
    Standards.bit_one] using
    byteSponge_eq_KECCAK Keccak.shake256Layout (by decide) [true, true, true, true] input outputBytes

/-- Equivalence of `Keccak.shake256` with `Standards.Fips202.SHAKE256` (bit-level, unconditional). -/
theorem bytesToBitsLE_shake256_eq_SHAKE256 (input : List (Fin 256)) (outputBytes : ℕ) :
    Keccak.bytesToBitsLE (Keccak.shake256 input outputBytes) =
      (Standards.Fips202.SHAKE256 (Keccak.bytesToBitsLE input) (8 * outputBytes)).toList := by
  simpa [Keccak.shake256, Keccak.byteXof, Keccak.byteSponge, Keccak.shake256Layout,
    Standards.Fips202.SHAKE256, Standards.bit_one] using
    bytesToBitsLE_bitSponge_eq_KECCAK Keccak.shake256Layout (by decide) [true, true, true, true]
      (Keccak.bytesToBitsLE input) outputBytes

end SpecEquiv.Fips202Keccak
