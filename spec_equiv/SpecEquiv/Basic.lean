import CslibFrontier.Crypto.Primitives.ByteString
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.Bits
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.ByteString.Xor
import Standards.Basic
import Standards.Basic.Lemmas

/-!
# Shared Representation Bridges Between `CslibFrontier` and `Standards`

Reusable conversion functions and simplification lemmas bridging `CslibFrontier.Crypto` byte/bit
representations (`Cslib.Crypto.Byte`, `List Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes n`,
`ByteArray`, `List UInt8`, `Vector UInt8 n`, `Fin n → UInt8`, `BitVec n`, `List Bool`) and
`Standards.Basic` representations (`Standards.Byte`, `Standards.Bytes`, `Vector Standards.Byte n`,
`Standards.Bits`, `bitsOfBytes*`, `bytesOfBits*`, `natOfBytes*`, `bytesLE`, `bytesBE`).

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

namespace SpecEquiv

/-! ## Single-byte conversions -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def cslibByteToStd (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofNatLT b.val b.isLt

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def stdByteToCslib (b : Standards.Byte) : Cslib.Crypto.Byte :=
  ⟨b.toNat, b.isLt⟩

/-- Convert a `UInt8` to a `Standards.Byte` (`BitVec 8`). -/
def uint8ToStd (b : UInt8) : Standards.Byte :=
  b.toBitVec

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `UInt8`. -/
def stdToUInt8 (b : Standards.Byte) : UInt8 :=
  UInt8.ofBitVec b

/-- Convert a `Cslib.Crypto.Byte` to a `UInt8`. -/
def cslibByteToUInt8 (b : Cslib.Crypto.Byte) : UInt8 :=
  UInt8.ofBitVec (cslibByteToStd b)

/-- Convert a `UInt8` to a `Cslib.Crypto.Byte`. -/
def uint8ToCslibByte (b : UInt8) : Cslib.Crypto.Byte :=
  stdByteToCslib (uint8ToStd b)

@[simp] theorem toNat_cslibByteToStd (b : Cslib.Crypto.Byte) :
    (cslibByteToStd b).toNat = b.val := rfl

@[simp] theorem val_stdByteToCslib (b : Standards.Byte) :
    (stdByteToCslib b).val = b.toNat := rfl

@[simp] theorem stdByteToCslib_cslibByteToStd (b : Cslib.Crypto.Byte) :
    stdByteToCslib (cslibByteToStd b) = b :=
  Fin.ext rfl

@[simp] theorem cslibByteToStd_stdByteToCslib (b : Standards.Byte) :
    cslibByteToStd (stdByteToCslib b) = b :=
  BitVec.eq_of_toNat_eq rfl

theorem cslibByteToStd_injective : Function.Injective cslibByteToStd :=
  Function.LeftInverse.injective stdByteToCslib_cslibByteToStd

theorem stdByteToCslib_injective : Function.Injective stdByteToCslib :=
  Function.LeftInverse.injective cslibByteToStd_stdByteToCslib

@[simp] theorem cslibByteToStd_zero : cslibByteToStd 0 = (0 : Standards.Byte) :=
  BitVec.eq_of_toNat_eq rfl

@[simp] theorem stdByteToCslib_zero : stdByteToCslib (0 : Standards.Byte) = 0 :=
  Fin.ext rfl

@[simp] theorem cslibByteToStd_xorByte (a b : Cslib.Crypto.Byte) :
    cslibByteToStd (Cslib.Crypto.xorByte a b) = cslibByteToStd a ^^^ cslibByteToStd b :=
  BitVec.eq_of_toNat_eq (by simp [cslibByteToStd, Cslib.Crypto.xorByte])

@[simp] theorem stdByteToCslib_xor (a b : Standards.Byte) :
    stdByteToCslib (a ^^^ b) = Cslib.Crypto.xorByte (stdByteToCslib a) (stdByteToCslib b) :=
  Fin.ext (by simp [stdByteToCslib, Cslib.Crypto.xorByte])

@[simp] theorem toNat_uint8ToStd (b : UInt8) : (uint8ToStd b).toNat = b.toNat := rfl

@[simp] theorem toNat_stdToUInt8 (b : Standards.Byte) : (stdToUInt8 b).toNat = b.toNat := rfl

@[simp] theorem stdToUInt8_uint8ToStd (b : UInt8) : stdToUInt8 (uint8ToStd b) = b :=
  UInt8.ofBitVec_toBitVec b

@[simp] theorem uint8ToStd_stdToUInt8 (b : Standards.Byte) : uint8ToStd (stdToUInt8 b) = b :=
  UInt8.toBitVec_ofBitVec b

theorem uint8ToStd_injective : Function.Injective uint8ToStd :=
  Function.LeftInverse.injective stdToUInt8_uint8ToStd

theorem stdToUInt8_injective : Function.Injective stdToUInt8 :=
  Function.LeftInverse.injective uint8ToStd_stdToUInt8

@[simp] theorem uint8ToCslibByte_cslibByteToUInt8 (b : Cslib.Crypto.Byte) :
    uint8ToCslibByte (cslibByteToUInt8 b) = b := by
  simp [uint8ToCslibByte, cslibByteToUInt8, uint8ToStd]

@[simp] theorem cslibByteToUInt8_uint8ToCslibByte (b : UInt8) :
    cslibByteToUInt8 (uint8ToCslibByte b) = b := by
  simp [uint8ToCslibByte, cslibByteToUInt8, uint8ToStd]

@[simp] theorem uint8ToStd_xor (a b : UInt8) :
    uint8ToStd (a ^^^ b) = uint8ToStd a ^^^ uint8ToStd b := by
  simp [uint8ToStd]

@[simp] theorem stdToUInt8_xor (a b : Standards.Byte) :
    stdToUInt8 (a ^^^ b) = stdToUInt8 a ^^^ stdToUInt8 b :=
  UInt8.eq_of_toBitVec_eq (by simp [stdToUInt8])

/-! ## Variable-length byte-list and `ByteArray` conversions -/

/-- Convert a `List Cslib.Crypto.Byte` to `Standards.Bytes`. -/
def cslibBytesToStd (xs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  xs.map cslibByteToStd

/-- Convert `Standards.Bytes` to `List Cslib.Crypto.Byte`. -/
def stdBytesToCslib (xs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  xs.map stdByteToCslib

/-- Convert a `List UInt8` to `Standards.Bytes`. -/
def uint8ListToStd (xs : List UInt8) : Standards.Bytes :=
  xs.map uint8ToStd

/-- Convert `Standards.Bytes` to `List UInt8`. -/
def stdBytesToUInt8List (xs : Standards.Bytes) : List UInt8 :=
  xs.map stdToUInt8

/-- Convert a `ByteArray` to `Standards.Bytes`. -/
def byteArrayToStd (ba : ByteArray) : Standards.Bytes :=
  uint8ListToStd ba.data.toList

/-- Convert `Standards.Bytes` to a `ByteArray`. -/
def stdBytesToByteArray (xs : Standards.Bytes) : ByteArray :=
  ByteArray.mk (stdBytesToUInt8List xs).toArray

@[simp] theorem cslibBytesToStd_nil : cslibBytesToStd [] = [] := rfl
@[simp] theorem stdBytesToCslib_nil : stdBytesToCslib [] = [] := rfl
@[simp] theorem uint8ListToStd_nil : uint8ListToStd [] = [] := rfl
@[simp] theorem stdBytesToUInt8List_nil : stdBytesToUInt8List [] = [] := rfl

@[simp] theorem cslibBytesToStd_cons (b : Cslib.Crypto.Byte) (xs : List Cslib.Crypto.Byte) :
    cslibBytesToStd (b :: xs) = cslibByteToStd b :: cslibBytesToStd xs := rfl

@[simp] theorem stdBytesToCslib_cons (b : Standards.Byte) (xs : Standards.Bytes) :
    stdBytesToCslib (b :: xs) = stdByteToCslib b :: stdBytesToCslib xs := rfl

@[simp] theorem cslibBytesToStd_append (xs ys : List Cslib.Crypto.Byte) :
    cslibBytesToStd (xs ++ ys) = cslibBytesToStd xs ++ cslibBytesToStd ys :=
  List.map_append

@[simp] theorem stdBytesToCslib_append (xs ys : Standards.Bytes) :
    stdBytesToCslib (xs ++ ys) = stdBytesToCslib xs ++ stdBytesToCslib ys :=
  List.map_append

@[simp] theorem length_cslibBytesToStd (xs : List Cslib.Crypto.Byte) :
    (cslibBytesToStd xs).length = xs.length := by
  simp [cslibBytesToStd]

@[simp] theorem length_stdBytesToCslib (xs : Standards.Bytes) :
    (stdBytesToCslib xs).length = xs.length := by
  simp [stdBytesToCslib]

@[simp] theorem length_uint8ListToStd (xs : List UInt8) :
    (uint8ListToStd xs).length = xs.length := by
  simp [uint8ListToStd]

@[simp] theorem length_stdBytesToUInt8List (xs : Standards.Bytes) :
    (stdBytesToUInt8List xs).length = xs.length := by
  simp [stdBytesToUInt8List]

@[simp] theorem length_byteArrayToStd (ba : ByteArray) :
    (byteArrayToStd ba).length = ba.size := by
  simp only [byteArrayToStd, uint8ListToStd, List.length_map, Array.length_toList]
  rfl

@[simp] theorem size_stdBytesToByteArray (xs : Standards.Bytes) :
    (stdBytesToByteArray xs).size = xs.length := by
  simp only [stdBytesToByteArray, ByteArray.size, List.size_toArray, length_stdBytesToUInt8List]

@[simp] theorem stdBytesToCslib_cslibBytesToStd (xs : List Cslib.Crypto.Byte) :
    stdBytesToCslib (cslibBytesToStd xs) = xs := by
  simp [stdBytesToCslib, cslibBytesToStd, Function.comp_def]

@[simp] theorem cslibBytesToStd_stdBytesToCslib (xs : Standards.Bytes) :
    cslibBytesToStd (stdBytesToCslib xs) = xs := by
  simp [stdBytesToCslib, cslibBytesToStd, Function.comp_def]

theorem cslibBytesToStd_injective : Function.Injective cslibBytesToStd :=
  Function.LeftInverse.injective stdBytesToCslib_cslibBytesToStd

theorem stdBytesToCslib_injective : Function.Injective stdBytesToCslib :=
  Function.LeftInverse.injective cslibBytesToStd_stdBytesToCslib

@[simp] theorem stdBytesToUInt8List_uint8ListToStd (xs : List UInt8) :
    stdBytesToUInt8List (uint8ListToStd xs) = xs := by
  simp [stdBytesToUInt8List, uint8ListToStd, Function.comp_def]

@[simp] theorem uint8ListToStd_stdBytesToUInt8List (xs : Standards.Bytes) :
    uint8ListToStd (stdBytesToUInt8List xs) = xs := by
  simp [stdBytesToUInt8List, uint8ListToStd, Function.comp_def]

@[simp] theorem stdBytesToByteArray_byteArrayToStd (ba : ByteArray) :
    stdBytesToByteArray (byteArrayToStd ba) = ba := by
  cases ba with
  | mk arr =>
    simp [stdBytesToByteArray, byteArrayToStd]

@[simp] theorem byteArrayToStd_stdBytesToByteArray (xs : Standards.Bytes) :
    byteArrayToStd (stdBytesToByteArray xs) = xs := by
  simp [stdBytesToByteArray, byteArrayToStd]

@[simp] theorem cslibBytesToStd_reverse (xs : List Cslib.Crypto.Byte) :
    cslibBytesToStd xs.reverse = (cslibBytesToStd xs).reverse :=
  List.map_reverse

@[simp] theorem cslibBytesToStd_take (n : Nat) (xs : List Cslib.Crypto.Byte) :
    cslibBytesToStd (xs.take n) = (cslibBytesToStd xs).take n :=
  List.map_take

@[simp] theorem cslibBytesToStd_drop (n : Nat) (xs : List Cslib.Crypto.Byte) :
    cslibBytesToStd (xs.drop n) = (cslibBytesToStd xs).drop n :=
  List.map_drop

@[simp] theorem cslibBytesToStd_replicate (n : Nat) (b : Cslib.Crypto.Byte) :
    cslibBytesToStd (List.replicate n b) = List.replicate n (cslibByteToStd b) :=
  List.map_replicate

@[simp] theorem getElem_cslibBytesToStd (xs : List Cslib.Crypto.Byte) (i : Nat)
    (hi : i < (cslibBytesToStd xs).length) :
    (cslibBytesToStd xs)[i] = cslibByteToStd (xs[i]'(by simpa using hi)) :=
  List.getElem_map ..

@[simp] theorem getElem_stdBytesToCslib (xs : Standards.Bytes) (i : Nat)
    (hi : i < (stdBytesToCslib xs).length) :
    (stdBytesToCslib xs)[i] = stdByteToCslib (xs[i]'(by simpa using hi)) :=
  List.getElem_map ..

@[simp] theorem cslibBytesToStd_xorBytes (xs ys : List Cslib.Crypto.Byte) :
    cslibBytesToStd (Cslib.Crypto.xorBytes xs ys) =
      List.zipWith (· ^^^ ·) (cslibBytesToStd xs) (cslibBytesToStd ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [ih]

/-! ## Fixed-length byte conversions -/

/-- Convert a `Cslib.Crypto.FixedBytes n` (`Fin n → Cslib.Crypto.Byte`) to `Vector Standards.Byte n`. -/
def fixedBytesToStdVec {n : Nat} (x : Cslib.Crypto.FixedBytes n) : Vector Standards.Byte n :=
  Vector.ofFn (fun i => cslibByteToStd (x i))

/-- Convert a `Vector Standards.Byte n` to `Cslib.Crypto.FixedBytes n`. -/
def stdVecToFixedBytes {n : Nat} (v : Vector Standards.Byte n) : Cslib.Crypto.FixedBytes n :=
  fun i => stdByteToCslib v[i]

/-- Convert a `Vector UInt8 n` to `Vector Standards.Byte n`. -/
def uint8VecToStdVec {n : Nat} (v : Vector UInt8 n) : Vector Standards.Byte n :=
  v.map uint8ToStd

/-- Convert a `Vector Standards.Byte n` to `Vector UInt8 n`. -/
def stdVecToUInt8Vec {n : Nat} (v : Vector Standards.Byte n) : Vector UInt8 n :=
  v.map stdToUInt8

/-- Convert a function `Fin n → UInt8` to `Vector Standards.Byte n`. -/
def uint8FnToStdVec {n : Nat} (f : Fin n → UInt8) : Vector Standards.Byte n :=
  Vector.ofFn (fun i => uint8ToStd (f i))

/-- Convert a `Vector Standards.Byte n` to `Fin n → UInt8`. -/
def stdVecToUInt8Fn {n : Nat} (v : Vector Standards.Byte n) : Fin n → UInt8 :=
  fun i => stdToUInt8 v[i]

@[simp] theorem getElem_fixedBytesToStdVec {n : Nat} (x : Cslib.Crypto.FixedBytes n)
    (i : Nat) (hi : i < n) :
    (fixedBytesToStdVec x)[i] = cslibByteToStd (x ⟨i, hi⟩) := by
  simp [fixedBytesToStdVec]

@[simp] theorem stdVecToFixedBytes_apply {n : Nat} (v : Vector Standards.Byte n) (i : Fin n) :
    stdVecToFixedBytes v i = stdByteToCslib v[i] := rfl

@[simp] theorem stdVecToFixedBytes_fixedBytesToStdVec {n : Nat} (x : Cslib.Crypto.FixedBytes n) :
    stdVecToFixedBytes (fixedBytesToStdVec x) = x := by
  funext i
  simp [stdVecToFixedBytes, fixedBytesToStdVec]

@[simp] theorem fixedBytesToStdVec_stdVecToFixedBytes {n : Nat} (v : Vector Standards.Byte n) :
    fixedBytesToStdVec (stdVecToFixedBytes v) = v := by
  ext i hi
  simp [fixedBytesToStdVec, stdVecToFixedBytes]

theorem fixedBytesToStdVec_injective {n : Nat} :
    Function.Injective (fixedBytesToStdVec (n := n)) :=
  Function.LeftInverse.injective stdVecToFixedBytes_fixedBytesToStdVec

theorem stdVecToFixedBytes_injective {n : Nat} :
    Function.Injective (stdVecToFixedBytes (n := n)) :=
  Function.LeftInverse.injective fixedBytesToStdVec_stdVecToFixedBytes

@[simp] theorem toList_fixedBytesToStdVec {n : Nat} (x : Cslib.Crypto.FixedBytes n) :
    (fixedBytesToStdVec x).toList = cslibBytesToStd x.toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Cslib.Crypto.FixedBytes.toList]

@[simp] theorem toList_stdVecToFixedBytes {n : Nat} (v : Vector Standards.Byte n) :
    (stdVecToFixedBytes v).toList = stdBytesToCslib v.toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Cslib.Crypto.FixedBytes.toList]

@[simp] theorem fixedBytesToStdVec_xorFixedBytes {n : Nat}
    (x y : Cslib.Crypto.FixedBytes n) :
    fixedBytesToStdVec (Cslib.Crypto.xorFixedBytes x y) =
      Vector.zipWith (· ^^^ ·) (fixedBytesToStdVec x) (fixedBytesToStdVec y) := by
  ext i hi
  simp [Cslib.Crypto.xorFixedBytes]

@[simp] theorem stdVecToUInt8Vec_uint8VecToStdVec {n : Nat} (v : Vector UInt8 n) :
    stdVecToUInt8Vec (uint8VecToStdVec v) = v := by
  ext i hi
  simp [stdVecToUInt8Vec, uint8VecToStdVec]

@[simp] theorem uint8VecToStdVec_stdVecToUInt8Vec {n : Nat} (v : Vector Standards.Byte n) :
    uint8VecToStdVec (stdVecToUInt8Vec v) = v := by
  ext i hi
  simp [stdVecToUInt8Vec, uint8VecToStdVec]

@[simp] theorem stdVecToUInt8Fn_uint8FnToStdVec {n : Nat} (f : Fin n → UInt8) :
    stdVecToUInt8Fn (uint8FnToStdVec f) = f := by
  funext i
  simp [stdVecToUInt8Fn, uint8FnToStdVec]

@[simp] theorem uint8FnToStdVec_stdVecToUInt8Fn {n : Nat} (v : Vector Standards.Byte n) :
    uint8FnToStdVec (stdVecToUInt8Fn v) = v := by
  ext i hi
  simp [stdVecToUInt8Fn, uint8FnToStdVec]

/-! ## Bit-string and `BitVec` bridges -/

/-- `Cslib.BitString.binaryValue` agrees with `Standards.natOfBitsMsb`. -/
theorem binaryValue_eq_natOfBitsMsb (bits : List Bool) :
    Cslib.BitString.binaryValue bits = Standards.natOfBitsMsb bits := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [Cslib.BitString.binaryValue_snoc, ih]
    simp [Standards.natOfBitsMsb, Standards.natOfBitsLsb, Nat.add_comm]

/-- `Cslib.BitString.lowBits n x.toNat` agrees with `(Standards.bitsLsb x).toList`. -/
theorem lowBits_eq_toList_bitsLsb {n : Nat} (x : BitVec n) :
    Cslib.BitString.lowBits n x.toNat = (Standards.bitsLsb x).toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range,
    Vector.getElem_toList, Standards.getElem_bitsLsb, BitVec.testBit_toNat]
  simp [show i < n by simpa using hi]

/-- `Cslib.BitString.binaryWord n x.toNat` agrees with `(Standards.bitsMsb x).toList`. -/
theorem binaryWord_eq_toList_bitsMsb {n : Nat} (x : BitVec n) :
    Cslib.BitString.binaryWord n x.toNat = (Standards.bitsMsb x).toList := by
  have hrev := Cslib.BitString.binaryWord_reverse_eq_lowBits x.isLt
  have h1 : Cslib.BitString.binaryWord n x.toNat = (Cslib.BitString.lowBits n x.toNat).reverse := by
    rw [← hrev, List.reverse_reverse]
  rw [h1, lowBits_eq_toList_bitsLsb]
  simp [Standards.bitsMsb]

/-- Single-byte big-endian bit expansion agrees between `Cslib.Crypto.byteBitsBE` and
`Standards.bitsMsb`. -/
@[simp] theorem byteBitsBE_eq_toList_bitsMsb (b : Cslib.Crypto.Byte) :
    Cslib.Crypto.byteBitsBE b = (Standards.bitsMsb (cslibByteToStd b)).toList := by
  simpa [Cslib.Crypto.byteBitsBE, cslibByteToStd] using
    binaryWord_eq_toList_bitsMsb (cslibByteToStd b)

/-- Byte-list big-endian bit serialization agrees between `Cslib.Crypto.bytesToBitsBE` and
`Standards.bitsOfBytesMsb`. -/
@[simp] theorem bytesToBitsBE_eq_bitsOfBytesMsb (xs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.bytesToBitsBE xs = Standards.bitsOfBytesMsb (cslibBytesToStd xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [Cslib.Crypto.bytesToBitsBE, Standards.bitsOfBytesMsb_cons, ih]

/-- Converting a byte vector to MSB-first bits and back via `Standards.bytesOfBitsMsb` recovers
the byte vector. -/
theorem bytesOfBitsMsb_bitsOfBytesMsb {n : Nat} (v : Vector Standards.Byte n) :
    Standards.bytesOfBitsMsb
        (⟨(Standards.bitsOfBytesMsb v.toList).toArray, by simp⟩ : Vector Bool (8 * n)) = v := by
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  simpa using Standards.bitsOfBytesMsb_bytesOfBitsMsb
    (⟨(Standards.bitsOfBytesMsb v.toList).toArray, by simp⟩ : Vector Bool (8 * n))

/-- Converting a byte vector to LSB-first bits and back via `Standards.bytesOfBitsLsb` recovers
the byte vector. -/
theorem bytesOfBitsLsb_bitsOfBytesLsb {n : Nat} (v : Vector Standards.Byte n) :
    Standards.bytesOfBitsLsb
        (⟨(Standards.bitsOfBytesLsb v.toList).toArray, by simp⟩ : Vector Bool (8 * n)) = v := by
  ext i hi j hj
  have h1 := congrArg (fun l : List Bool => l[8 * i + j]?)
    (Standards.bitsOfBytesLsb_bytesOfBitsLsb
      (⟨(Standards.bitsOfBytesLsb v.toList).toArray, by simp⟩ : Vector Bool (8 * n)))
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h1
  have h1k := Option.some.inj h1
  change (Standards.bitsOfBytesLsb _)[8 * i + j]'_ =
      (Standards.bitsOfBytesLsb v.toList)[8 * i + j]'_ at h1k
  have getLsb (Y : Standards.Bytes) (k : Nat) (hk : k < (Standards.bitsOfBytesLsb Y).length) :
      (Standards.bitsOfBytesLsb Y)[k]'hk = (Y[k / 8]'(by simp at hk; omega))[k % 8]'(by omega) := by
    induction Y generalizing k with
    | nil => simp at hk
    | cons b Y ih =>
      simp only [show Standards.bitsOfBytesLsb (b :: Y) =
          (Standards.bitsLsb b).toList ++ Standards.bitsOfBytesLsb Y from rfl,
        List.getElem_append, Vector.length_toList]
      split
      · simp [show k / 8 = 0 by omega, show k % 8 = k by omega]
      · rw [ih]; simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]
  rw [getLsb, getLsb] at h1k
  simpa [Vector.getElem_toList, show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega] using h1k

/-- `Cslib.Crypto.bitsToFixedBytesBE` agrees with `Standards.bytesOfBitsMsb` on exact-length bit
vectors. -/
theorem fixedBytesToStdVec_bitsToFixedBytesBE {n : Nat} (bits : Vector Bool (8 * n)) :
    fixedBytesToStdVec (Cslib.Crypto.bitsToFixedBytesBE n bits.toList) =
      Standards.bytesOfBitsMsb bits := by
  apply Vector.toList_inj.1
  apply Standards.bitsOfBytesMsb_inj
  rw [toList_fixedBytesToStdVec, ← bytesToBitsBE_eq_bitsOfBytesMsb,
    Cslib.Crypto.bytesToBitsBE_bitsToFixedBytesBE n bits.toList (by simp),
    Standards.bitsOfBytesMsb_bytesOfBitsMsb]

/-! ## Endian integer codec bridges -/

/-- `Cslib.Crypto.bytesToNatLE` agrees with `Standards.natOfBytesLE`. -/
@[simp] theorem bytesToNatLE_eq_natOfBytesLE (xs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.bytesToNatLE xs = Standards.natOfBytesLE (cslibBytesToStd xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [Standards.natOfBytesLE, ih]

/-- `Cslib.Crypto.os2ip` agrees with `Standards.natOfBytesBE`. -/
@[simp] theorem os2ip_eq_natOfBytesBE (xs : List Cslib.Crypto.Byte) :
    Cslib.Crypto.os2ip xs = Standards.natOfBytesBE (cslibBytesToStd xs) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [Cslib.Crypto.os2ip_append, ih]
    simp [Standards.natOfBytesBE, Standards.natOfBytesLE, Nat.add_comm, Nat.mul_comm]

/-- `Cslib.Crypto.natToFixedBytesLE` agrees with `Standards.bytesLE`. -/
theorem fixedBytesToStdVec_natToFixedBytesLE (n v : Nat) :
    fixedBytesToStdVec (Cslib.Crypto.natToFixedBytesLE n v) =
      Standards.bytesLE (n := n) (BitVec.ofNat (8 * n) v) := by
  ext i hi : 1
  apply BitVec.eq_of_toNat_eq
  simp only [getElem_fixedBytesToStdVec, toNat_cslibByteToStd, Cslib.Crypto.natToFixedBytesLE,
    Standards.bytesLE, Vector.getElem_ofFn, BitVec.extractLsb', BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * n) = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (8 * (n - 1 - i))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- `Cslib.Crypto.natToFixedBytesBE` agrees with `Standards.bytesBE`. -/
theorem fixedBytesToStdVec_natToFixedBytesBE (n v : Nat) :
    fixedBytesToStdVec (Cslib.Crypto.natToFixedBytesBE n v) =
      Standards.bytesBE (n := n) (BitVec.ofNat (8 * n) v) := by
  ext i hi : 1
  apply BitVec.eq_of_toNat_eq
  simp only [getElem_fixedBytesToStdVec, toNat_cslibByteToStd, Cslib.Crypto.natToFixedBytesBE,
    Standards.bytesBE, Standards.bytesLE, Vector.getElem_reverse, Vector.getElem_ofFn,
    BitVec.extractLsb', BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * n) = 2 ^ (8 * (n - 1 - i)) * (2 ^ 8 * 2 ^ (8 * i)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rfl

/-- On the valid range `v < 256 ^ n`, `Cslib.Crypto.i2osp` agrees with `Standards.bytesBE`. -/
theorem i2osp_eq_some_bytesBE {n v : Nat} (hv : v < 256 ^ n) :
    Cslib.Crypto.i2osp n v =
      some (stdBytesToCslib (Standards.bytesBE (n := n) (BitVec.ofNat (8 * n) v)).toList) := by
  rw [Cslib.Crypto.i2osp_eq_natToFixedBytesBE hv, ← fixedBytesToStdVec_natToFixedBytesBE,
    toList_fixedBytesToStdVec, stdBytesToCslib_cslibBytesToStd]

/-- Non-vacuity witness for `i2osp_eq_some_bytesBE`. -/
example :
    ∃ n v : Nat, v < 256 ^ n ∧
      Cslib.Crypto.i2osp n v =
        some (stdBytesToCslib (Standards.bytesBE (n := n) (BitVec.ofNat (8 * n) v)).toList) :=
  ⟨2, 0x1234, by decide, i2osp_eq_some_bytesBE (by decide)⟩

end SpecEquiv
