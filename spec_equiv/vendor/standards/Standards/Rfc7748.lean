import Standards.Curve

/-!
# RFC 7748, Elliptic Curves for Security (January 2016), with the verified errata 4730, 5028, 7095 and 7625

The notation of section 3 appears as the fields of a curve (`A`, `d`) and as names under the curve's name
(`order`, `P`). `P.1` is U(P) or X(P), and `P.2` is V(P) or Y(P).
-/
namespace Standards.Rfc7748

/-! ## 4 Recommended curves -/

/-- 4.1. -/
def p25519 : Nat := 2 ^ 255 - 19

instance : NeZero p25519 := ⟨by decide +kernel⟩

abbrev F25519 := GF p25519

def curve25519 : Montgomery F25519 := { A := 486662, B := 1 }
def curve25519.order : Nat := 2 ^ 252 + 0x14def9dea2f79cd65812631a5cf5d3ed
def curve25519.cofactor : Nat := 8
def curve25519.P : F25519 × F25519 :=
  (9, 43114425171068552920764898935933967039370386198203806730763910166200978582548)

def edwards25519 : Edwards F25519 :=
  { a := -1, d := 37095705934669439343138083508754565189542113879843219016388785533085940283555 }
def edwards25519.order : Nat := 2 ^ 252 + 0x14def9dea2f79cd65812631a5cf5d3ed
def edwards25519.cofactor : Nat := 8
def edwards25519.P : F25519 × F25519 :=
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960)

/-- 4.1: the square root of -486664 with which the maps take one base point to the other. -/
def sqrtMinus486664 : F25519 :=
  6853475219497561581579357271197624642482790079785650197046958215289687604742

/-- 4.1: the birational maps. -/
def edwards25519.toMontgomery : F25519 × F25519 → F25519 × F25519
  | (x, y) => let u := (1 + y) / (1 - y); (u, sqrtMinus486664 * u / x)
def curve25519.toEdwards : F25519 × F25519 → F25519 × F25519
  | (u, v) => (sqrtMinus486664 * u / v, (u - 1) / (u + 1))

/-- 4.2. -/
def p448 : Nat := 2 ^ 448 - 2 ^ 224 - 1

instance : NeZero p448 := ⟨by decide +kernel⟩

abbrev F448 := GF p448

def curve448 : Montgomery F448 := { A := 156326, B := 1 }
def curve448.order : Nat := 2 ^ 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
def curve448.cofactor : Nat := 4
def curve448.P : F448 × F448 :=
  (5, 355293926785568175264127502063783334808976399387714271831880898435169088786967410002932673765864550910142774147268105838985595290606362)

/-- 4.2: the Edwards curve that is birationally equivalent to curve448, which the text does not name. -/
def E448 : Edwards F448 :=
  { a := 1, d := 611975850744529176160423220965553317543219696871016626328968936415087860042636474891785599283666020414768678979989378147065462815545017 }
def E448.order : Nat := 2 ^ 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
def E448.cofactor : Nat := 4
def E448.P : F448 × F448 :=
  (345397493039729516374008604150537410266655260075183290216406970281645695073672344430481787759340633221708391583424041788924124567700732,
   363419362147803445274661903944002267176820680343659030140745099590306164083365386343198191849338272965044442230921818680526749009182718)

/-- 4.2: the square root of 156324 with which the maps take one base point to the other. -/
def sqrt156324 : F448 :=
  197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428

/-- 4.2: the birational maps. -/
def E448.toMontgomery : F448 × F448 → F448 × F448
  | (x, y) => let u := (y - 1) / (y + 1); (u, sqrt156324 * u / x)
def curve448.toE448 : F448 × F448 → F448 × F448
  | (u, v) => (sqrt156324 * u / v, (1 + u) / (1 - u))

/-- 4.2. -/
def edwards448 : Edwards F448 := { a := 1, d := -39081 }
def edwards448.order : Nat := 2 ^ 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d
def edwards448.cofactor : Nat := 4
def edwards448.P : F448 × F448 :=
  (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/-- 4.2: the 4-isogeny maps. -/
def edwards448.toMontgomery : F448 × F448 → F448 × F448
  | (x, y) => (y ^ 2 / x ^ 2, (2 - x ^ 2 - y ^ 2) * y / x ^ 3)
def curve448.toEdwards448 : F448 × F448 → F448 × F448
  | (u, v) =>
    (4 * v * (u ^ 2 - 1) / (u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1),
     -(u ^ 5 - 2 * u ^ 3 - 4 * u * v ^ 2 + u) / (u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u))

/-! ## 5 The X25519 and X448 functions -/

/-- 5: the u-coordinate that an array of bytes gives. X25519 masks the most significant bit in the final byte,
and a non-canonical value is reduced. The encoding of `u` is `u.bytesLE`. -/
def decodeUCoordinate25519 (u : Vector Byte 32) : F25519 := .ofNat p25519 (natOfBytesLE (u.set 31 (u[31] &&& 0x7f)))
def decodeUCoordinate448 (u : Vector Byte 56) : F448 := .ofNat p448 (natOfBytesLE u)

/-- 5: the three least significant bits of the first byte and the most significant bit of the last become zero,
and the second most significant bit of the last becomes 1. -/
def decodeScalar25519 (k : Vector Byte 32) : Nat :=
  let k := k.set 0 (k[0] &&& 0xf8)
  let k := k.set 31 (k[31] &&& 0x7f)
  let k := k.set 31 (k[31] ||| 0x40)
  natOfBytesLE k

/-- 5: the two least significant bits of the first byte become 0, and the most significant bit of the last 1. -/
def decodeScalar448 (k : Vector Byte 56) : Nat :=
  let k := k.set 0 (k[0] &&& 0xfc)
  let k := k.set 55 (k[55] ||| 0x80)
  natOfBytesLE k

/-- 5. -/
def a24_25519 : F25519 := 121665
def a24_448 : F448 := 39081

def mask (n swap : Nat) : BitVec n := 0 - .ofNat n swap

/-- 5: `cswap` on words. -/
def cswapWords {n : Nat} (swap : Nat) (x_2 x_3 : BitVec n) : BitVec n × BitVec n := Id.run do
  let mut (x_2, x_3) := (x_2, x_3)
  let dummy := mask n swap &&& (x_2 ^^^ x_3)
  x_2 := x_2 ^^^ dummy
  x_3 := x_3 ^^^ dummy
  return (x_2, x_3)

variable {p : Nat} [NeZero p]

/-- 5: `cswap` on field elements, held in words of `bits` bits. -/
def cswap (bits swap : Nat) (x_2 x_3 : GF p) : GF p × GF p :=
  let (w_2, w_3) := cswapWords swap (.ofNat bits x_2.val) (.ofNat bits x_3.val)
  (.ofNat p w_2.toNat, .ofNat p w_3.toNat)

/-- 5: the procedure that both functions perform on the decoded scalar and coordinate. -/
def ladder (bits : Nat) (a24 : GF p) (k : Nat) (u : GF p) : GF p := Id.run do
  let x_1 := u
  let mut x_2 : GF p := 1
  let mut z_2 : GF p := 0
  let mut x_3 := u
  let mut z_3 : GF p := 1
  let mut swap := 0
  for t in (List.finRange bits).reverse do
    let k_t := (k >>> t.val) &&& 1
    swap := swap ^^^ k_t
    (x_2, x_3) := cswap bits swap x_2 x_3
    (z_2, z_3) := cswap bits swap z_2 z_3
    swap := k_t
    let A := x_2 + z_2
    let AA := A ^ 2
    let B := x_2 - z_2
    let BB := B ^ 2
    let E := AA - BB
    let C := x_3 + z_3
    let D := x_3 - z_3
    let DA := D * A
    let CB := C * B
    x_3 := (DA + CB) ^ 2
    z_3 := x_1 * (DA - CB) ^ 2
    x_2 := AA * BB
    z_2 := E * (AA + a24 * E)
  (x_2, x_3) := cswap bits swap x_2 x_3
  (z_2, z_3) := cswap bits swap z_2 z_3
  return x_2 * z_2 ^ (p - 2)

/-- 5. -/
def X25519 (k u : Vector Byte 32) : Vector Byte 32 :=
  (ladder 255 a24_25519 (decodeScalar25519 k) (decodeUCoordinate25519 u)).bytesLE 32

def X448 (k u : Vector Byte 56) : Vector Byte 56 :=
  (ladder 448 a24_448 (decodeScalar448 k) (decodeUCoordinate448 u)).bytesLE 56

/-! ## 6 Diffie-Hellman -/

/-- 6.1: the check for the all-zero value. -/
def isAllZero (K : Bytes) : Bool := K.foldl (· ||| ·) 0 = 0

/-- 6.1. -/
def base25519 : Vector Byte 32 := (Vector.replicate 32 0).set 0 9
def publicKey25519 (a : Vector Byte 32) : Vector Byte 32 := X25519 a base25519
def keyGeneration25519 (random : RBG 32) : Option (Vector Byte 32 × Vector Byte 32) :=
  random.map fun a => (a, publicKey25519 a)

/-- 6.1: the shared secret of a party that makes the check. One that does not takes `X25519 a K_B`. -/
def sharedSecret25519 (a K_B : Vector Byte 32) : Option (Vector Byte 32) :=
  let K := X25519 a K_B
  if isAllZero K then none else some K

/-- 6.2. -/
def base448 : Vector Byte 56 := (Vector.replicate 56 0).set 0 5
def publicKey448 (a : Vector Byte 56) : Vector Byte 56 := X448 a base448
def keyGeneration448 (random : RBG 56) : Option (Vector Byte 56 × Vector Byte 56) :=
  random.map fun a => (a, publicKey448 a)

def sharedSecret448 (a K_B : Vector Byte 56) : Option (Vector Byte 56) :=
  let K := X448 a K_B
  if isAllZero K then none else some K

/-! ## A Deterministic generation

Points are counted, and least values found, by going through GF(p), so these definitions run for small primes only. -/

/-- A: the trace of Frobenius of a curve with `n` points. -/
def trace (p n : Nat) : Int := p + 1 - n

/-- A: requirements 1 to 3, for a curve with `n` points and a subgroup of prime order `order`. -/
def Requirement1 (p n : Nat) : Prop := trace p n ≠ 0 ∧ trace p n ≠ 1
def Requirement2 (p order : Nat) : Prop := ∀ k : Nat, 0 < k → p ^ k % order = 1 → order < 100 * k + 1
def Requirement3 (p n : Nat) : Prop :=
  ∀ s D : Int, trace p n ^ 2 - 4 * p = s ^ 2 * D → D % 4 ≤ 1 → 2 ^ 100 < D.natAbs

/-- A.1: the number of points of the curve, with the point at infinity, and that of its twist. -/
def curveOrder (A : GF p) : Nat :=
  1 + ((GF.elements p).map fun u => (GF.elements p).countP fun v => v ^ 2 = u ^ 3 + A * u ^ 2 + u).sum
def twistOrder (A : GF p) : Nat := 2 * (p + 1) - curveOrder A

/-- A.1: a group of `n` points has the cofactor `h`. -/
def HasCofactor (n h : Nat) : Prop := h ∣ n ∧ IsPrime (n / h)

instance {n h : Nat} : Decidable (HasCofactor n h) := by unfold HasCofactor IsPrime; infer_instance

/-- A.1: what is asked of `A`, if the cofactors `h` of the curve and `h'` of the twist are desired. -/
def Suitable (h h' : Nat) (A : GF p) : Prop :=
  A.val > 2 ∧ 4 ∣ A.val - 2 ∧ HasCofactor (curveOrder A) h ∧ HasCofactor (twistOrder A) h'

instance {h h' : Nat} : DecidablePred (Suitable (p := p) h h') := fun _ => by unfold Suitable; infer_instance

/-- A.1. -/
def find1Mod4 (p : Nat) [NeZero p] (_h : p % 4 = 1 := by bound) : Option (GF p) :=
  (GF.elements p).find? fun A => Suitable 8 4 A

/-- A.2. -/
def find3Mod4 (p : Nat) [NeZero p] (_h : p % 4 = 3 := by bound) : Option (GF p) :=
  (GF.elements p).find? fun A => Suitable 4 4 A

/-- A.3: the u-coordinate of the base point, where `order` is the order of the subgroup. -/
def findBasepoint (A : GF p) (order : Nat) : Option (GF p) :=
  (GF.elements p).find? fun u => u.val > 0 ∧ ∃ v ∈ GF.elements p,
    v ^ 2 = u ^ 3 + A * u ^ 2 + u ∧ Montgomery.mul { A, B := 1 } order (some (u, v)) = none

end Standards.Rfc7748
