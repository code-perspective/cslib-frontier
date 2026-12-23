import Standards.Basic

/-!
# RFC 7693, The BLAKE2 Cryptographic Hash and Message Authentication Code (November 2015)

In the notation of 2.3, `2**n`, `^`, `>>` and `<<` are `2 ^ n`, `^^^`, `>>>` and `<<<`, and `+` on words is addition
modulo `2 ^ w`.
-/
namespace Standards.Rfc7693

/-! ## 2 Conventions, variables, and constants -/

/-- 2.1: a column of the table, with the `IV` of 2.6. -/
class Flavor where
  (w r bb hashBytes keyBytes inputBytes R1 R2 R3 R4 : Nat)
  IV : Vector (BitVec w) 8
  range : w ∈ [64, 32] ∧ bb = 2 * w ∧ hashBytes ≤ w ∧ keyBytes ≤ w ∧ R1 < w ∧ R2 < w ∧ R3 < w ∧ R4 < w := by decide

export Flavor (w r bb hashBytes keyBytes inputBytes R1 R2 R3 R4 IV)

/-- 2.1 and 2.6. -/
@[reducible] def BLAKE2b : Flavor where
  w := 64
  r := 12
  bb := 128
  hashBytes := 64
  keyBytes := 64
  inputBytes := 2 ^ 128
  R1 := 32
  R2 := 24
  R3 := 16
  R4 := 63
  IV := #v[
    0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
    0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]

/-- 2.1 and 2.6. -/
@[reducible] def BLAKE2s : Flavor where
  w := 32
  r := 10
  bb := 64
  hashBytes := 32
  keyBytes := 32
  inputBytes := 2 ^ 64
  R1 := 16
  R2 := 12
  R3 := 8
  R4 := 7
  IV := #v[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- 2.3: `x >>> n`, for words of any size. -/
def rotr {w : Nat} (x : BitVec w) (n : Nat) (_h : n < w := by bound) : BitVec w := (x >>> n) ^^^ (x <<< (w - n))

variable [V : Flavor]

instance : NeZero bb := ⟨by have := V.range; bound⟩

/-- 2.1: the ranges of the three lengths. -/
abbrev Ranges (ll kk nn : Nat) : Prop := 1 ≤ nn ∧ nn ≤ hashBytes ∧ kk ≤ keyBytes ∧ ll < inputBytes

/-- 2.4. -/
abbrev Word := BitVec w

/-- 2.4: a word from its bytes, the words of a block, and the bytes of words. -/
def word (x : Vector Byte (w / 8)) : Word := .ofNat w (natOfBytesLE x)

def words (x : Vector Byte bb) : Vector Word 16 :=
  .ofFn fun i => word (block (w / 8) x ⟨i, by have := V.range; grind⟩)

def bytes {n : Nat} (v : Vector Word n) : Vector Byte (n * (w / 8)) :=
  (v.map fun x => bytesLE (x.cast (by have := V.range; bound))).flatten

/-- 2.5. -/
def p (kk nn : Byte) : Vector Word 8 := #v[.ofNat w (natOfBytesLE [nn, kk, 0x01, 0x01]), 0, 0, 0, 0, 0, 0, 0]

omit V in
/-- 2.7. -/
def SIGMA : Vector (Vector (Fin 16) 16) 10 := #v[
  #v[ 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15],
  #v[14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3],
  #v[11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4],
  #v[ 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8],
  #v[ 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13],
  #v[ 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9],
  #v[12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11],
  #v[13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10],
  #v[ 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5],
  #v[10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0]]

/-! ## 3 BLAKE2 processing -/

/-- 3.1. -/
def G (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) : Vector Word 16 := Id.run do
  have := V.range
  let mut v := v
  v := v.set a (v[a] + v[b] + x)
  v := v.set d (rotr (v[d] ^^^ v[a]) R1)
  v := v.set c (v[c] + v[d])
  v := v.set b (rotr (v[b] ^^^ v[c]) R2)
  v := v.set a (v[a] + v[b] + y)
  v := v.set d (rotr (v[d] ^^^ v[a]) R3)
  v := v.set c (v[c] + v[d])
  v := v.set b (rotr (v[b] ^^^ v[c]) R4)
  return v

/-- 3.2: round `i` of the cryptographic mixing. -/
def round (v m : Vector Word 16) (i : Nat) : Vector Word 16 := Id.run do
  let mut v := v
  let s := SIGMA[i mod 10]
  v := G v 0 4  8 12 m[s[ 0]] m[s[ 1]]
  v := G v 1 5  9 13 m[s[ 2]] m[s[ 3]]
  v := G v 2 6 10 14 m[s[ 4]] m[s[ 5]]
  v := G v 3 7 11 15 m[s[ 6]] m[s[ 7]]
  v := G v 0 5 10 15 m[s[ 8]] m[s[ 9]]
  v := G v 1 6 11 12 m[s[10]] m[s[11]]
  v := G v 2 7  8 13 m[s[12]] m[s[13]]
  v := G v 3 4  9 14 m[s[14]] m[s[15]]
  return v

/-- 3.2. -/
def F (h : Vector Word 8) (m : Vector Word 16) (t : BitVec (2 * w)) (f : Bool) : Vector Word 8 := Id.run do
  let mut v : Vector Word 16 := h ++ IV
  v := v.set 12 (v[12] ^^^ t.setWidth w)
  v := v.set 13 (v[13] ^^^ (t >>> w).setWidth w)
  if f = true then
    v := v.set 14 (v[14] ^^^ .allOnes w)
  for i in List.finRange r do
    v := round v m i
  let mut h := h
  for i in List.finRange 8 do
    h := h.set i (h[i] ^^^ v[i] ^^^ v[i.val + 8])
  return h

/-- 3.3: a string padded with zero bytes to whole blocks. -/
def pad (X : Bytes) : Bytes := X ++ .replicate (-X.length mod bb) 0

/-- 3.3: the number of blocks. -/
def dd (kk ll : Nat) : Nat := if kk = 0 ∧ ll = 0 then 1 else ceilDiv kk bb + ceilDiv ll bb

theorem dd_pos (kk ll : Nat) : 0 < dd kk ll := by have := V.range; simp only [dd, ceilDiv]; split <;> grind

/-- 3.3: the blocks `d[0..dd-1]`. -/
def blocks (key data : Bytes) : Vector (Vector Byte bb) (dd key.length data.length) :=
  let D := if key.length = 0 ∧ data.length = 0 then .replicate bb 0 else pad key ++ pad data
  .ofFn fun i => block bb D ⟨i, by
    have := i.isLt; have := V.range
    simp only [D, dd, pad, ceilDiv, Standards.mod] at *; split at * <;> grind⟩

/-- 3.3. -/
def BLAKE2 {dd : Nat} (d : Vector (Vector Byte bb) dd) (ll kk nn : Nat)
    (_h : 0 < dd ∧ Ranges ll kk nn := by bound) : Vector Byte nn := Id.run do
  let mut h := IV
  h := h.set 0 (h[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat w kk <<< 8) ^^^ .ofNat w nn)
  if _ : dd > 1 then
    for i in between 0 (dd - 2) do
      h := F h (words (d[i.val]'(by bound))) (.ofNat _ ((i + 1) * bb)) false
  if kk = 0 then
    h := F h (words d[dd - 1]) (.ofNat _ ll) true
  else
    h := F h (words d[dd - 1]) (.ofNat _ (ll + bb)) true
  return first nn (bytes h) (by have := V.range; bound)

/-- 3.3: the digest of `data` under `key`, which is empty for unkeyed hashing. -/
def digest (nn : Nat) (key data : Bytes) (h : Ranges data.length key.length nn := by bound) : Vector Byte nn :=
  BLAKE2 (blocks key data) data.length key.length nn ⟨dd_pos .., h⟩

/-! ## 4 Standard parameter sets and algorithm identifiers -/

omit V

/-- 4: unkeyed hashing with digests of `nn` bytes. -/
abbrev BLAKE2b.bytes (nn : Nat) (h : 1 ≤ nn ∧ nn ≤ 64 := by bound) : Hash :=
  ⟨128, nn, 2 ^ 128, fun M _ => digest (V := BLAKE2b) nn [] M, by omega⟩
abbrev BLAKE2s.bytes (nn : Nat) (h : 1 ≤ nn ∧ nn ≤ 32 := by bound) : Hash :=
  ⟨64, nn, 2 ^ 64, fun M _ => digest (V := BLAKE2s) nn [] M, by omega⟩

/-- 4: object identifiers, as lists of arcs. -/
def hashAlgs : List Nat := [1, 3, 6, 1, 4, 1, 1722, 12, 2]
def macAlgs : List Nat := [1, 3, 6, 1, 4, 1, 1722, 12, 3]
def blake2b : List Nat := hashAlgs ++ [1]
def blake2s : List Nat := hashAlgs ++ [2]

/-- 4: the rows of the table, each an identifier and the function that it names. -/
def id_blake2b160 : List Nat × Hash := (blake2b ++ [5], BLAKE2b.bytes 20)
def id_blake2b256 : List Nat × Hash := (blake2b ++ [8], BLAKE2b.bytes 32)
def id_blake2b384 : List Nat × Hash := (blake2b ++ [12], BLAKE2b.bytes 48)
def id_blake2b512 : List Nat × Hash := (blake2b ++ [16], BLAKE2b.bytes 64)
def id_blake2s128 : List Nat × Hash := (blake2s ++ [4], BLAKE2s.bytes 16)
def id_blake2s160 : List Nat × Hash := (blake2s ++ [5], BLAKE2s.bytes 20)
def id_blake2s224 : List Nat × Hash := (blake2s ++ [7], BLAKE2s.bytes 28)
def id_blake2s256 : List Nat × Hash := (blake2s ++ [8], BLAKE2s.bytes 32)

end Standards.Rfc7693
