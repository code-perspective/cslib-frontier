import Standards.Rfc7748
import Standards.Fips180.Fast
import Standards.Fips202.Fast

/-!
# RFC 8032, Edwards-Curve Digital Signature Algorithm (January 2017), with the verified errata 5519, 5930, 5968 and 6348

The document gives EdDSA in general (section 3, `EdDSA`) and for two curves (section 5, `Ed25519` and `Ed448`).
Section 5 is the one to state theorems against. `Theorems.Rfc8032` shows where the two agree and where they do not.
-/
namespace Standards.Rfc8032
open Rfc7748

/-! ## 2 Notation and conventions -/

/-- 2. -/
def SHAKE256 (x : Bytes) (y : Nat) : Vector Byte y := bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb x) (8 * y))
def OCTET (x : Nat) (h : x ≤ 255 := by bound) : Byte := .ofNatLT x (by omega)
abbrev OLEN (x : Bytes) : Nat := x.length
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 8 c.toNat

/-- 2: a string of at most 255 octets. -/
abbrev Context := {y : Bytes // OLEN y ≤ 255}

/-- 2: `dom2` for the schemes other than Ed25519. `Ed25519.Scheme.dom2` has the blank case. -/
def dom2 (x : Byte) (y : Context) : Bytes :=
  ascii "SigEd25519 no Ed25519 collisions" ++ [x] ++ [OCTET (OLEN y) y.2] ++ y

def dom4 (x : Byte) (y : Context) : Bytes := ascii "SigEd448" ++ [x] ++ [OCTET (OLEN y) y.2] ++ y

/-- 2: bits to octets. The reverse is `bitsOfBytesLsb`. -/
def octets (s : Bits) : Vector Byte (ceilDiv s.length 8) :=
  have := le_ceilDiv_mul s.length 8
  bytesOfBitsLsb ((first s.length s ++ zeros (8 * ceilDiv s.length 8 - s.length)).cast (by omega))

/-! ## 3 EdDSA algorithm -/

/-- 3: the parameters. `H` and `PH` take fewer than `max` bits. -/
structure EdDSA
    -- 1., 2.
    (p b : Nat) where
  -- 3.
  encoding : GF p → Vector Bool (b - 1)
  -- 4.
  max : Nat
  H : (x : Bits) → (h : x.length < max := by bound) → Vector Bool (2 * b)
  -- 5., 6.
  (c n : Nat)
  -- 7., 8.
  (d a : GF p)
  -- 9.
  B : GF p × GF p
  -- 10.
  L : Nat
  -- 11.
  PH : (M : Bits) → (h : M.length < max := by bound) → Bits
  sizes : n < b ∧ 0 < L ∧ L ≤ 2 ^ b ∧ b < max

namespace EdDSA
variable {p b : Nat} [NeZero p] (X : EdDSA p b)

instance : NeZero X.L := ⟨Nat.ne_of_gt X.sizes.2.1⟩

/-- 3. -/
def E : Edwards (GF p) := { a := X.a, d := X.d }

/-- 3.1: `ENC(S)`. -/
def encInt (S : GF X.L) : Vector Bool b := bitsLsb (.ofNatLT S.val (Nat.lt_of_lt_of_le S.isLt X.sizes.2.2.1))

/-- 3.1. -/
def negative (x : GF p) : Bool := (X.encoding (-x)).toList < (X.encoding x).toList

/-- 3.1: `ENC(x,y)`. -/
def encPoint : GF p × GF p → Vector Bool b
  | (x, y) => ((X.encoding y).push (X.negative x)).cast (by have := X.sizes; omega)

/-- 3.2: `s` and `A` for a private key with the hash `h`. -/
def s (h : Vector Bool (2 * b)) : Nat :=
  have := X.sizes
  2 ^ X.n + (((List.finRange X.n).filter (X.c ≤ ·.val)).map fun i => 2 ^ i.val * h[i.val].toNat).sum

def A (h : Vector Bool (2 * b)) : GF p × GF p := X.E.mul (X.s h) X.B

def publicKey (k : Vector Bool b) : Vector Bool b :=
  have := X.sizes
  X.encPoint (X.A (X.H k))

/-- 3.3: the PureEdDSA signature under a private key with the hash `h`. -/
def pureSign (h : Vector Bool (2 * b)) (M : Bits) (hM : 2 * b + M.length < X.max := by bound) : Vector Bool (2 * b) :=
  let r := natOfBitsLsb (X.H (first b (h.toList.drop b) ++ M))
  let R := X.E.mul r X.B
  let S := GF.ofNat X.L (r + natOfBitsLsb (X.H (X.encPoint R ++ X.encPoint (X.A h) ++ M)) * X.s h)
  (X.encPoint R ++ X.encInt S).cast (by omega)

/-- 3.3: the messages on which `PH` and `H` are defined. -/
abbrev Short (M : Bits) : Prop := ∃ h : M.length < X.max, 2 * b + (X.PH M h).length < X.max

def sign (k : Vector Bool b) (M : Bits) (hM : X.Short M) : Vector Bool (2 * b) :=
  have := X.sizes
  X.pureSign (X.H k) (X.PH M hM.1) hM.2

/-- 3.4: the element of `E` that has the encoding `s`, found by search. It runs for small `p` only. -/
def parsePoint (s : Vector Bool b) : Option (GF p × GF p) :=
  ((GF.elements p).flatMap fun x => (GF.elements p).map fun y => (x, y)).find? fun (x, y) =>
    X.a * x ^ 2 + y ^ 2 = 1 + X.d * x ^ 2 * y ^ 2 ∧ X.encPoint (x, y) = s

/-- 3.4. -/
def pureVerify (encA : Vector Bool b) (M : Bits) (signature : Vector Bool (2 * b))
    (hM : 2 * b + M.length < X.max := by bound) : Bool := Id.run do
  let encR := first b signature.toList
  let some A := X.parsePoint encA | return false
  let some R := X.parsePoint encR | return false
  let some S := GF.ofNat? X.L (natOfBitsLsb (first b (signature.toList.drop b))) | return false
  let h := natOfBitsLsb (X.H (encR ++ encA ++ M))
  return X.E.mul (2 ^ X.c * S.val) X.B = X.E.add (X.E.mul (2 ^ X.c) R) (X.E.mul (2 ^ X.c * h) A)

def verify (encA : Vector Bool b) (M : Bits) (signature : Vector Bool (2 * b)) (hM : X.Short M) : Bool :=
  X.pureVerify encA (X.PH M hM.1) signature hM.2

end EdDSA

/-! ## 5 EdDSA instances -/

/-- 5.1.7, 5.2.7: the two group equations of step 3, multiplied by the cofactor or not. -/
inductive Equation | multiplied | plain

namespace Ed25519

/-- 5.1: the three schemes, with the context where there is one. -/
inductive Scheme | Ed25519 | Ed25519ctx (C : Context) | Ed25519ph (C : Context)

abbrev SHA512 := Fips180.SHA512.bytes

/-- 5.1: `dom2(F, C)`. -/
def Scheme.dom2 : Scheme → Bytes
  | .Ed25519 => []
  | .Ed25519ctx C => Rfc8032.dom2 0 C
  | .Ed25519ph C => Rfc8032.dom2 1 C

private theorem length_dom2 (v : Scheme) : v.dom2.length ≤ 289 := by
  have h (x C) : (dom2 x C).length ≤ 289 := by
    have : (ascii "SigEd25519 no Ed25519 collisions").length = 32 := by decide +kernel
    have : C.1.length ≤ 255 := C.2
    simp [dom2]; omega
  cases v <;> simp [Scheme.dom2, h]

/-- 5.1: the messages for which every input of SHA-512 is short enough. -/
abbrev Short (M : Bytes) : Prop := M.length + 353 < 2 ^ 125

/-- Table 1, on octets. -/
abbrev p := p25519
abbrev F := F25519
def Scheme.H (v : Scheme) (x : Bytes) (h : x.length + 289 < 2 ^ 125 := by bound) : Vector Byte 64 :=
  SHA512 (v.dom2 ++ x) (by have := length_dom2 v; bound)
abbrev d : F := edwards25519.d
abbrev B : F × F := edwards25519.P
abbrev L : Nat := edwards25519.order
def Scheme.PH (v : Scheme) (x : Bytes) (h : x.length < 2 ^ 125 := by bound) : Bytes :=
  match v with
  | .Ed25519ph _ => SHA512 x h
  | _ => x

private theorem length_PH (v : Scheme) (x h) : (v.PH x h).length ≤ max x.length 64 := by
  cases v <;> simp [Scheme.PH] <;> omega

instance : NeZero L := ⟨by decide +kernel⟩

/-- Table 1, as parameters of section 3. -/
def Scheme.parameters (v : Scheme) : EdDSA p 256 where
  encoding x := bitsLsb (.ofNatLT x.val (Nat.lt_trans x.isLt (by decide +kernel)))
  max := 8 * (2 ^ 125 - 290) + 1
  H x _ := first 512 (bitsOfBytesLsb (v.H (octets x) (by rw [Vector.length_toList, ceilDiv]; omega)))
  c := 3
  n := 254
  d := d
  a := -1
  B := B
  L := L
  PH x _ := match v with
    | .Ed25519ph _ => bitsOfBytesLsb (v.PH (octets x) (by rw [Vector.length_toList, ceilDiv]; omega))
    | _ => x
  sizes := by decide +kernel

/-- 5.1.1. -/
def sqrt (a : F) : Option F :=
  let x := a ^ ((p + 3) / 8)
  if x ^ 2 = a then some x
  else if x ^ 2 = -a then some (2 ^ ((p - 1) / 4) * x)
  else none

/-- 5.1.2. -/
def encode : F × F → Vector Byte 32
  | (x, y) =>
    let h := y.bytesLE 32
    h.set 31 (h[31] ||| BitVec.ofNat 8 (x.val % 2) <<< 7)

/-- 5.1.3. -/
def decode (s : Vector Byte 32) : Option (F × F) := do
  -- 1.
  let n := natOfBytesLE s
  let x_0 := (n.testBit 255).toNat
  let y ← GF.ofNat? p (n % 2 ^ 255)
  -- 2.
  let u := y ^ 2 - 1
  let v := d * y ^ 2 + 1
  let x := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
  let x ←
    -- 3.1.
    if v * x ^ 2 = u then some x
    -- 3.2.
    else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4))
    -- 3.3.
    else none
  -- 4.
  if x = 0 ∧ x_0 = 1 then none
  else some (if x_0 ≠ x.val % 2 then -x else x, y)

/-- 5.1.4. -/
def add : Extended F → Extended F → Extended F
  | ⟨X1, Y1, Z1, T1⟩, ⟨X2, Y2, Z2, T2⟩ =>
    let A := (Y1 - X1) * (Y2 - X2)
    let B := (Y1 + X1) * (Y2 + X2)
    let C := T1 * 2 * d * T2
    let D := Z1 * 2 * Z2
    let E := B - A
    let F := D - C
    let G := D + C
    let H := B + A
    { x := E * F, y := G * H, t := E * H, z := F * G }

def double : Extended F → Extended F
  | ⟨X1, Y1, Z1, _⟩ =>
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := 2 * Z1 ^ 2
    let H := A + B
    let E := H - (X1 + Y1) ^ 2
    let G := A - B
    let F := C + G
    { x := E * F, y := G * H, t := E * H, z := F * G }

/-- 5.1.4: `[n]X`, with this addition. -/
def mul (n : Nat) (X : F × F) : F × F := (iterate add (.ofAffine (0, 1)) (.ofAffine X) n).toAffine

/-- 5.1.5: the secret scalar. -/
def secretScalar (privateKey : Vector Byte 32) : Nat := Id.run do
  -- 1.
  let h := SHA512 privateKey (by bound)
  let mut buffer := first 32 h.toList
  -- 2.
  buffer := buffer.set 0 (buffer[0] &&& 0xF8)
  buffer := buffer.set 31 (buffer[31] &&& 0x7F)
  buffer := buffer.set 31 (buffer[31] ||| 0x40)
  -- 3.
  return natOfBytesLE buffer

/-- 5.1.5. -/
def publicKey (privateKey : Vector Byte 32) : Vector Byte 32 :=
  -- 3., 4.
  encode (mul (secretScalar privateKey) B)

def keyGeneration (random : RBG 32) : Option (Vector Byte 32 × Vector Byte 32) :=
  random.map fun privateKey => (privateKey, publicKey privateKey)

/-- 5.1.6. -/
def sign (v : Scheme) (privateKey : Vector Byte 32) (M : Bytes) (hM : Short M := by bound) : Vector Byte 64 :=
  have := length_PH v M (by omega)
  -- 1.
  let h := SHA512 privateKey (by bound)
  let s := secretScalar privateKey
  let A := publicKey privateKey
  let prefix' := first 32 (h.toList.drop 32)
  -- 2.
  let r := natOfBytesLE (v.H (prefix' ++ v.PH M) (by simp; omega))
  -- 3.
  let R := encode (mul (r % L) B)
  -- 4.
  let k := natOfBytesLE (v.H (R ++ A ++ v.PH M) (by simp; omega))
  -- 5.
  let S := GF.ofNat L (r + k % L * s)
  -- 6.
  R ++ S.bytesLE 32

/-- 5.1.7, with the names of erratum 6306: `R'` is the point that `R` encodes. -/
def verify (e : Equation) (v : Scheme) (A : Vector Byte 32) (M : Bytes) (signature : Vector Byte 64)
    (hM : Short M := by bound) : Bool := Id.run do
  have := length_PH v M (by omega)
  -- 1.
  let R := first 32 signature.toList
  let some R' := decode R | return false
  let some S := GF.ofNat? L (natOfBytesLE (first 32 (signature.toList.drop 32))) | return false
  let some A' := decode A | return false
  -- 2.
  let k := natOfBytesLE (v.H (R ++ A ++ v.PH M) (by simp; omega))
  -- 3.
  match e with
  | .multiplied => return mul 8 (mul S.val B) = edwards25519.add (mul 8 R') (mul 8 (mul k A'))
  | .plain => return mul S.val B = edwards25519.add R' (mul k A')

end Ed25519

namespace Ed448

/-- 5.2: the two schemes, with the context. -/
inductive Scheme | Ed448 (C : Context) | Ed448ph (C : Context)

/-- 5.2: `dom4(F, C)`. -/
def Scheme.dom4 : Scheme → Bytes
  | .Ed448 C => Rfc8032.dom4 0 C
  | .Ed448ph C => Rfc8032.dom4 1 C

/-- Table 2, on octets. -/
abbrev p := p448
abbrev F := F448
def Scheme.H (v : Scheme) (x : Bytes) : Vector Byte 114 := SHAKE256 (v.dom4 ++ x) 114
abbrev d : F := edwards448.d
abbrev B : F × F := edwards448.P
abbrev L : Nat := edwards448.order
def Scheme.PH (v : Scheme) (x : Bytes) : Bytes :=
  match v with
  | .Ed448 _ => x
  | .Ed448ph _ => SHAKE256 x 64

instance : NeZero L := ⟨by decide +kernel⟩

/-- Table 2, as parameters of section 3, for any limit on the length of the input. -/
def Scheme.parameters (v : Scheme) (max : Nat) (h : 456 < max := by bound) : EdDSA p 456 where
  encoding x := bitsLsb (.ofNatLT x.val (Nat.lt_trans x.isLt (by decide +kernel)))
  max := max
  H x _ := first 912 (bitsOfBytesLsb (v.H (octets x)))
  c := 2
  n := 447
  d := d
  a := 1
  B := B
  L := L
  PH x _ := match v with
    | .Ed448 _ => x
    | .Ed448ph _ => bitsOfBytesLsb (v.PH (octets x))
  sizes := ⟨by decide, by decide +kernel, by decide +kernel, h⟩

/-- 5.2.1. -/
def sqrt (a : F) : Option F :=
  let x := a ^ ((p + 1) / 4)
  if x ^ 2 = a then some x else none

/-- 5.2.2. -/
def encode : F × F → Vector Byte 57
  | (x, y) =>
    let h := y.bytesLE 57
    h.set 56 (h[56] ||| BitVec.ofNat 8 (x.val % 2) <<< 7)

/-- 5.2.3. -/
def decode (s : Vector Byte 57) : Option (F × F) := do
  -- 1.
  let n := natOfBytesLE s
  let x_0 := (n.testBit 455).toNat
  let y ← GF.ofNat? p (n % 2 ^ 455)
  -- 2.
  let u := y ^ 2 - 1
  let v := d * y ^ 2 - 1
  let x := u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)
  -- 3.
  if v * x ^ 2 ≠ u then none
  -- 4.
  else if x = 0 ∧ x_0 = 1 then none
  else some (if x_0 ≠ x.val % 2 then -x else x, y)

/-- 5.2.4: the point `(x / z, y / z)`. -/
structure Projective where
  (x y z : F)

def Projective.ofAffine : F × F → Projective
  | (x, y) => ⟨x, y, 1⟩

def Projective.toAffine (P : Projective) : F × F := (P.x / P.z, P.y / P.z)

def add : Projective → Projective → Projective
  | ⟨X1, Y1, Z1⟩, ⟨X2, Y2, Z2⟩ =>
    let A := Z1 * Z2
    let B := A ^ 2
    let C := X1 * X2
    let D := Y1 * Y2
    let E := d * C * D
    let F := B - E
    let G := B + E
    let H := (X1 + Y1) * (X2 + Y2)
    { x := A * F * (H - C - D), y := A * G * (D - C), z := F * G }

def double : Projective → Projective
  | ⟨X1, Y1, Z1⟩ =>
    let B := (X1 + Y1) ^ 2
    let C := X1 ^ 2
    let D := Y1 ^ 2
    let E := C + D
    let H := Z1 ^ 2
    let J := E - 2 * H
    { x := (B - E) * J, y := E * (C - D), z := E * J }

/-- 5.2.4: `[n]X`, with this addition. -/
def mul (n : Nat) (X : F × F) : F × F := (iterate add (.ofAffine (0, 1)) (.ofAffine X) n).toAffine

/-- 5.2.5: the secret scalar. -/
def secretScalar (privateKey : Vector Byte 57) : Nat := Id.run do
  -- 1.
  let h := SHAKE256 privateKey 114
  let mut buffer := first 57 h.toList
  -- 2.
  buffer := buffer.set 0 (buffer[0] &&& 0xFC)
  buffer := buffer.set 56 0
  buffer := buffer.set 55 (buffer[55] ||| 0x80)
  -- 3.
  return natOfBytesLE buffer

/-- 5.2.5. -/
def publicKey (privateKey : Vector Byte 57) : Vector Byte 57 :=
  -- 3., 4.
  encode (mul (secretScalar privateKey) B)

def keyGeneration (random : RBG 57) : Option (Vector Byte 57 × Vector Byte 57) :=
  random.map fun privateKey => (privateKey, publicKey privateKey)

/-- 5.2.6. -/
def sign (v : Scheme) (privateKey : Vector Byte 57) (M : Bytes) : Vector Byte 114 :=
  -- 1.
  let h := SHAKE256 privateKey 114
  let s := secretScalar privateKey
  let A := publicKey privateKey
  let prefix' := first 57 (h.toList.drop 57)
  -- 2.
  let r := natOfBytesLE (v.H (prefix' ++ v.PH M))
  -- 3.
  let R := encode (mul (r % L) B)
  -- 4.
  let k := natOfBytesLE (v.H (R ++ A ++ v.PH M))
  -- 5.
  let S := GF.ofNat L (r + k % L * s)
  -- 6.
  R ++ S.bytesLE 57

/-- 5.2.7, with `R'` as in 5.1.7. -/
def verify (e : Equation) (v : Scheme) (A : Vector Byte 57) (M : Bytes) (signature : Vector Byte 114) : Bool :=
  Id.run do
  -- 1.
  let R := first 57 signature.toList
  let some R' := decode R | return false
  let some S := GF.ofNat? L (natOfBytesLE (first 57 (signature.toList.drop 57))) | return false
  let some A' := decode A | return false
  -- 2.
  let k := natOfBytesLE (v.H (R ++ A ++ v.PH M))
  -- 3.
  match e with
  | .multiplied => return mul 4 (mul S.val B) = edwards448.add (mul 4 R') (mul 4 (mul k A'))
  | .plain => return mul S.val B = edwards448.add R' (mul k A')

end Ed448

/-! ## 6 Ed25519 Python illustration

The code is not transcribed. It signs as 5.1.6 does, and what its verification accepts is stated here in the terms
of 5.1. -/
namespace Illustration
open Ed25519

/-- 6: the one string that the code decodes and 5.1.3 refuses, y = p - 1 with the sign bit set. -/
def extra : Vector Byte 32 := bytesLE (.ofNat (8 * 32) (2 ^ 255 + (p - 1)))

def decode (s : Vector Byte 32) : Option (F × F) := if s = extra then some (0, -1) else Ed25519.decode s

/-- 6: the plain equation, with `k` reduced modulo `L`. -/
def verify (A : Vector Byte 32) (M : Bytes) (signature : Vector Byte 64) (hM : Short M := by bound) : Bool := Id.run do
  let R := first 32 signature.toList
  let some R' := decode R | return false
  let some S := GF.ofNat? L (natOfBytesLE (first 32 (signature.toList.drop 32))) | return false
  let some A' := decode A | return false
  let k := natOfBytesLE (SHA512 (R ++ A ++ M) (by simp; omega)) % L
  return mul S.val B = edwards25519.add R' (mul k A')

end Illustration
end Standards.Rfc8032
