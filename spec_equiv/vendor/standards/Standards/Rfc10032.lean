import Standards.Rfc5116
import Standards.Rfc5869

/-!
# RFC 10032, The AEGIS Authenticated Encryption Algorithms (September 2026)

In the notation of 2, `{}` is `[]`, `|x|` is `x.length`, `^` is `^^^`, `&` is `&&&` and `||` is `++`. A byte is read
from its most significant bit, as in 3.3 of FIPS 197. The state is an argument of each function that reads it
and a result of each function that modifies it.
-/
namespace Standards.Rfc10032
open Fips197 (SUBBYTES SHIFTROWS MIXCOLUMNS ADDROUNDKEY toState toBlock columns)
open Rfc5116 (AEAD)
open Rfc5869 (HKDF_Extract HKDF_Expand)

/-- An index is a numeral or carries its bound. -/
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| first | decide | exact Fin.isLt _)

/-! ## 2 Conventions and definitions -/

scoped instance {n : Nat} : AndOp (Vector Bool n) := ⟨Vector.zipWith (· && ·)⟩

/-- 2: the primitives. -/
def LE64 (x : Nat) (h : x < 2 ^ 64 := by bound) : Vector Bool 64 :=
  first 64 (bitsOfBytesMsb (bytesLE (n := 8) (BitVec.ofNatLT x h)))

def Byte (x : Nat) (h : x < 2 ^ 8 := by bound) : Vector Bool 8 := binary x 8

abbrev Zeros (n : Nat) : Vector Bool n := zeros n

def ZeroPad (x : Bits) (n : Nat) [NeZero n] : Vector Bool (ceilDiv x.length n * n) :=
  first _ (x ++ (Zeros (ceilDiv x.length n * n - x.length)).toList)

def Truncate (x : Bits) (n : Nat) (h : n ≤ x.length := by bound) : Vector Bool n := MSB n x

def Split (x : Bits) (n : Nat) : Vector (Vector Bool n) (x.length / n) := .ofFn (block n x)

def Tail (x : Bits) (n : Nat) (h : n ≤ x.length := by bound) : Vector Bool n := LSB n x

/-- 2: an AES block. -/
abbrev Block := Vector Bool 128

/-- 2: the columns of the round key are filled as those of the state. -/
def AESRound («in» rk : Block) : Block :=
  let roundKey := columns (toState (bytesOfBitsMsb rk))
  onBits (fun x => toBlock (ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES (toState x)))) roundKey)) «in»

def Repeat {σ : Type} (n : Nat) (F : σ → σ) : σ → σ := n.repeat F

def CtEq {n : Nat} (a b : Vector Bool n) : Bool := a = b

/-- 2: `a, b = v`, for two blocks. -/
def pair {α : Type} {k : Nat} (v : Vector α k) (h : k = 2 := by bound) : α × α := (v[0], v[1])

/-- 2: the string `x` after `x = {}` and `x = x || f i` for each `i` in `0..k`. -/
def concat {n k : Nat} (f : Fin k → Vector Bool n) : Vector Bool (n * k) :=
  (Vector.ofFn f).flatten.cast (Nat.mul_comm ..)

/-- 2: the lengths of a tag, `tag_len_bits`. -/
class TagLength (tag_len_bits : Nat) : Prop where
  cases : tag_len_bits = 128 ∨ tag_len_bits = 256

instance : TagLength 128 := ⟨by decide⟩
instance : TagLength 256 := ⟨by decide⟩

/-- 2: the internal functions of a variant with keys and nonces of `K_LEN` bytes and input blocks of `R` bits. -/
structure Variant where
  K_LEN : Nat
  R : Nat
  State : Type
  Init : (key nonce : Vector Bool (8 * K_LEN)) → State
  Absorb : State → (ai : Vector Bool R) → State
  Enc : State → (xi : Vector Bool R) → State × Vector Bool R
  Dec : State → (ci : Vector Bool R) → State × Vector Bool R
  DecPartial : State → (cn : Bits) → (h : 0 < cn.length ∧ cn.length < R := by bound) → State × Vector Bool cn.length
  Finalize : State → (tag_len_bits : Nat) → [TagLength tag_len_bits] → (ad_len_bits msg_len_bits : Nat) →
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) → Vector Bool tag_len_bits
  sizes : (K_LEN = 16 ∨ K_LEN = 32) ∧ R ≠ 0 := by decide

instance (X : Variant) : NeZero X.R := ⟨X.sizes.2⟩

/-- 2: the constants. -/
def C0 : Block := first 128 (bitsOfBytesMsb
  [0x00, 0x01, 0x01, 0x02, 0x03, 0x05, 0x08, 0x0d, 0x15, 0x22, 0x37, 0x59, 0x90, 0xe9, 0x79, 0x62])

def C1 : Block := first 128 (bitsOfBytesMsb
  [0xdb, 0x3d, 0x18, 0x55, 0x6d, 0xc2, 0x2f, 0xf1, 0x20, 0x11, 0x31, 0x42, 0x73, 0xb5, 0x28, 0xdd])

/-- What the types below need: a string of at most one block is padded to one block. -/
theorem ceilDiv_block {m n : Nat} [NeZero n] (h : 0 < m ∧ m ≤ n) : ceilDiv m n = 1 :=
  Nat.le_antisymm (ceilDiv_le (by omega)) (Nat.pos_of_ne_zero fun e => by have := le_ceilDiv_mul m n; simp [e] at this; omega)

variable (tag_len_bits : Nat) [TagLength tag_len_bits]

/-! ## 3 The AEGIS-128L algorithm -/

/-- 3, 4: the limits in bytes, which are the same for all variants. -/
abbrev P_MAX : Nat := 2 ^ 61 - 1
abbrev A_MAX : Nat := 2 ^ 61 - 1
abbrev C_MAX : Nat := P_MAX + tag_len_bits / 8

/-- 3.1, 4.1, 5.2: the steps differ only in the length of a block, `R`. -/
def Variant.Encrypt (X : Variant) (msg ad : Bits) (key nonce : Vector Bool (8 * X.K_LEN))
    (h : msg.length ≤ 8 * P_MAX ∧ ad.length ≤ 8 * A_MAX := by bound) :
    Vector Bool msg.length × Vector Bool tag_len_bits := Id.run do
  let mut S := X.Init key nonce
  let ad_blocks := Split (ZeroPad ad X.R) X.R
  for ai in ad_blocks.toList do
    S := X.Absorb S ai
  let msg_blocks := Split (ZeroPad msg X.R) X.R
  let mut ct_blocks := msg_blocks.map fun _ => Zeros X.R
  for i in List.finRange msg_blocks.size do
    let (S', ci) := X.Enc S msg_blocks[i]
    S := S'
    ct_blocks := ct_blocks.set i ci
  let tag := X.Finalize S tag_len_bits ad.length msg.length
  let ct := Truncate ct_blocks.flatten msg.length (by
    have := le_ceilDiv_mul msg.length X.R; simpa [Nat.pos_of_neZero])
  return (ct, tag)

/-- 3.1, 4.1, 8, 9.1.1, 9.3: the nonces of all calls of `Encrypt` and `Stream` under a key, with any length of tag
and associated data. -/
def Variant.PermittedNonces (X : Variant) (nonces : List (Vector Bool (8 * X.K_LEN))) : Prop := nonces.Nodup

/-- 3.2, 4.2, 5.3: the error is `none`. -/
def Variant.Decrypt (X : Variant) (ct : Bits) (tag : Vector Bool tag_len_bits) (ad : Bits)
    (key nonce : Vector Bool (8 * X.K_LEN)) (h : ct.length ≤ 8 * P_MAX ∧ ad.length ≤ 8 * A_MAX := by bound) :
    Option (Vector Bool ct.length) := Id.run do
  let mut S := X.Init key nonce
  let ad_blocks := Split (ZeroPad ad X.R) X.R
  for ai in ad_blocks.toList do
    S := X.Absorb S ai
  let ct_blocks := Split ct X.R
  let cn := Tail ct (ct.length % X.R) (Nat.mod_le ..)
  let mut msg_blocks := ct_blocks.map fun _ => Zeros X.R
  for i in List.finRange ct_blocks.size do
    let (S', xi) := X.Dec S ct_blocks[i]
    S := S'
    msg_blocks := msg_blocks.set i xi
  let mut xn := cn
  if h : cn.toList ≠ [] then
    let (S', xn') := X.DecPartial S cn (by
      have := Nat.mod_lt ct.length (Nat.pos_of_neZero X.R); have := List.length_pos_iff.2 h; bound)
    S := S'
    xn := xn'.cast (by bound)
  let msg : Vector Bool ct.length := (msg_blocks.flatten ++ xn).cast (Nat.div_add_mod' ..)
  let expected_tag := X.Finalize S tag_len_bits ad.length msg.size
  if CtEq tag expected_tag = false then
    return none
  else
    return some msg

namespace AEGIS128L

/-- 3: `Si` is `S[i]`. -/
abbrev State := Vector Block 8

/-- 3.3. -/
def Update (S : State) (M0 M1 : Block) : State := #v[
  AESRound S[7] (S[0] ^^^ M0),
  AESRound S[0] S[1],
  AESRound S[1] S[2],
  AESRound S[2] S[3],
  AESRound S[3] (S[4] ^^^ M1),
  AESRound S[4] S[5],
  AESRound S[5] S[6],
  AESRound S[6] S[7]]

/-- 3.4. -/
def Init (key nonce : Block) : State :=
  let S := #v[key ^^^ nonce, C1, C0, C1, key ^^^ nonce, key ^^^ C0, key ^^^ C1, key ^^^ C0]
  Repeat 10 (Update · nonce key) S

/-- 3.5. -/
def Absorb (S : State) (ai : Vector Bool 256) : State :=
  let (t0, t1) := pair (Split ai 128)
  Update S t0 t1

/-- 3.6. -/
def Enc (S : State) (xi : Vector Bool 256) : State × Vector Bool 256 :=
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := pair (Split xi 128)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let S := Update S t0 t1
  let ci := out0 ++ out1
  (S, ci)

/-- 3.7. -/
def Dec (S : State) (ci : Vector Bool 256) : State × Vector Bool 256 :=
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := pair (Split ci 128)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let S := Update S out0 out1
  let xi := out0 ++ out1
  (S, xi)

/-- 3.8. -/
def DecPartial (S : State) (cn : Bits) (h : 0 < cn.length ∧ cn.length < 256 := by bound) :
    State × Vector Bool cn.length :=
  have : ceilDiv cn.length 256 = 1 := ceilDiv_block (by omega)
  let z0 := S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])
  let z1 := S[2] ^^^ S[5] ^^^ (S[6] &&& S[7])
  let (t0, t1) := pair (Split (ZeroPad cn 256) 128)
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let xn := Truncate (out0 ++ out1).toList cn.length
  let (v0, v1) := pair (Split (ZeroPad xn 256) 128)
  let S := Update S v0 v1
  (S, xn)

/-- 3.9. -/
def Finalize (S : State) (tag_len_bits : Nat) [TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits :=
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let t := S[2] ^^^ (LE64 ad_len_bits ++ LE64 msg_len_bits)
  let S := Repeat 7 (Update · t t) S
  if _ : tag_len_bits = 128 then
    (S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3] ^^^ S[4] ^^^ S[5] ^^^ S[6]).cast (by bound)
  else
    ((S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3]) ++ (S[4] ^^^ S[5] ^^^ S[6] ^^^ S[7])).cast (by bound)

end AEGIS128L

open AEGIS128L in
/-- 3. -/
abbrev AEGIS128L : Variant :=
  { K_LEN := 16, R := 256, State, Init, Absorb, Enc, Dec, DecPartial := @DecPartial, Finalize := @Finalize }

/-! ## 4 The AEGIS-256 algorithm -/

namespace AEGIS256

/-- 4. -/
abbrev State := Vector Block 6

/-- 4.3. -/
def Update (S : State) (M : Block) : State := #v[
  AESRound S[5] (S[0] ^^^ M),
  AESRound S[0] S[1],
  AESRound S[1] S[2],
  AESRound S[2] S[3],
  AESRound S[3] S[4],
  AESRound S[4] S[5]]

/-- 4.4. -/
def Init (key nonce : Vector Bool 256) : State :=
  let (k0, k1) := pair (Split key 128)
  let (n0, n1) := pair (Split nonce 128)
  let S := #v[k0 ^^^ n0, k1 ^^^ n1, C1, C0, k0 ^^^ C0, k1 ^^^ C1]
  Repeat 4 (fun S => Id.run do
    let mut S := S
    S := Update S k0
    S := Update S k1
    S := Update S (k0 ^^^ n0)
    S := Update S (k1 ^^^ n1)
    return S) S

/-- 4.5. -/
def Absorb (S : State) (ai : Block) : State := Update S ai

/-- 4.6. -/
def Enc (S : State) (xi : Block) : State × Block :=
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let S := Update S xi
  let ci := xi ^^^ z
  (S, ci)

/-- 4.7. -/
def Dec (S : State) (ci : Block) : State × Block :=
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let xi := ci ^^^ z
  let S := Update S xi
  (S, xi)

/-- 4.8. -/
def DecPartial (S : State) (cn : Bits) (h : 0 < cn.length ∧ cn.length < 128 := by bound) :
    State × Vector Bool cn.length :=
  have : ceilDiv cn.length 128 = 1 := ceilDiv_block (by omega)
  let z := S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])
  let t : Block := (ZeroPad cn 128).cast (by bound)
  let out := t ^^^ z
  let xn := Truncate out cn.length
  let v : Block := (ZeroPad xn 128).cast (by bound)
  let S := Update S v
  (S, xn)

/-- 4.9. -/
def Finalize (S : State) (tag_len_bits : Nat) [TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits :=
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let t := S[3] ^^^ (LE64 ad_len_bits ++ LE64 msg_len_bits)
  let S := Repeat 7 (Update · t) S
  if _ : tag_len_bits = 128 then
    (S[0] ^^^ S[1] ^^^ S[2] ^^^ S[3] ^^^ S[4] ^^^ S[5]).cast (by bound)
  else
    ((S[0] ^^^ S[1] ^^^ S[2]) ++ (S[3] ^^^ S[4] ^^^ S[5])).cast (by bound)

end AEGIS256

open AEGIS256 in
/-- 4. -/
abbrev AEGIS256 : Variant :=
  { K_LEN := 32, R := 128, State, Init, Absorb, Enc, Dec, DecPartial := @DecPartial, Finalize := @Finalize }

/-! ## 5 Parallel modes -/

/-- 5.1: the degrees of parallelism `D`, for which `D - 1` is a byte. -/
class Degree (D : Nat) : Prop where
  bounds : 1 ≤ D ∧ D ≤ 256

instance : Degree 1 := ⟨by decide⟩
instance : Degree 2 := ⟨by decide⟩
instance : Degree 4 := ⟨by decide⟩

instance (n D : Nat) [NeZero n] [Degree D] : NeZero (n * D) :=
  ⟨Nat.mul_ne_zero (NeZero.ne n) (by have := Degree.bounds (D := D); omega)⟩

/-- 5.1: `V[j, i]`, block `j` of state `i`. -/
scoped macro:max V:term noWs "[" j:term ", " i:term "]" : term => `($V[$i][$j])

/-- 5.1, 5.4.2, 5.5.2: `ctx[i]`. -/
def ctx {D : Nat} [Degree D] (i : Fin D) : Block :=
  have := Degree.bounds (D := D)
  (ZeroPad (Byte i ++ Byte (D - 1)).toList 128).cast (by simp [ceilDiv])

/-- What the types below need: `128 * D` bits are `D` AES blocks, and `256 * D` bits have two halves. -/
theorem halves (D : Nat) [Degree D] : 256 * D / (128 * D) = 2 :=
  Nat.div_eq_of_eq_mul_left (Nat.pos_of_neZero _) (by omega)

namespace AEGIS128X
variable {D : Nat} [Degree D]

/-- 5, 5.1. -/
abbrev State (D : Nat) := Vector AEGIS128L.State D
abbrev R (D : Nat) : Nat := 256 * D

/-- 5.4.1. -/
def Update (V : State D) (M0 M1 : Vector Bool (128 * D)) : State D :=
  let m0 : Vector Block D := (Split M0 128).cast (by bound)
  let m1 : Vector Block D := (Split M1 128).cast (by bound)
  .ofFn fun i => #v[
    AESRound V[7, i] (V[0, i] ^^^ m0[i]),
    AESRound V[0, i] V[1, i],
    AESRound V[1, i] V[2, i],
    AESRound V[2, i] V[3, i],
    AESRound V[3, i] (V[4, i] ^^^ m1[i]),
    AESRound V[4, i] V[5, i],
    AESRound V[5, i] V[6, i],
    AESRound V[6, i] V[7, i]]

/-- 5.4.2. -/
def Init (key nonce : Block) : State D :=
  let V := .ofFn fun _ => #v[key ^^^ nonce, C1, C0, C1, key ^^^ nonce, key ^^^ C0, key ^^^ C1, key ^^^ C0]
  let nonce_v := concat fun _ => nonce
  let key_v := concat fun _ => key
  Repeat 10 (fun V => Id.run do
    let mut V := V
    V := .ofFn fun i => (V[i].set 3 (V[3, i] ^^^ ctx i)).set 7 (V[7, i] ^^^ ctx i)
    V := Update V nonce_v key_v
    return V) V

/-- 5.4.3. -/
def Absorb (V : State D) (ai : Vector Bool (R D)) : State D :=
  have := halves D
  let (t0, t1) := pair (Split ai (128 * D))
  Update V t0 t1

/-- 5.4.4. -/
def Enc (V : State D) (xi : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  have := halves D
  let z0 := concat fun i : Fin D => V[1, i] ^^^ V[6, i] ^^^ (V[2, i] &&& V[3, i])
  let z1 := concat fun i : Fin D => V[2, i] ^^^ V[5, i] ^^^ (V[6, i] &&& V[7, i])
  let (t0, t1) := pair (Split xi (128 * D))
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let V := Update V t0 t1
  let ci := out0 ++ out1
  (V, ci.cast (by bound))

/-- 5.4.5. -/
def Dec (V : State D) (ci : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  have := halves D
  let z0 := concat fun i : Fin D => V[1, i] ^^^ V[6, i] ^^^ (V[2, i] &&& V[3, i])
  let z1 := concat fun i : Fin D => V[2, i] ^^^ V[5, i] ^^^ (V[6, i] &&& V[7, i])
  let (t0, t1) := pair (Split ci (128 * D))
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let V := Update V out0 out1
  let xi := out0 ++ out1
  (V, xi.cast (by bound))

/-- 5.4.6. -/
def DecPartial (V : State D) (cn : Bits) (h : 0 < cn.length ∧ cn.length < R D := by bound) :
    State D × Vector Bool cn.length :=
  have := halves D
  have : ceilDiv cn.length (R D) = 1 := ceilDiv_block (by omega)
  let z0 := concat fun i : Fin D => V[1, i] ^^^ V[6, i] ^^^ (V[2, i] &&& V[3, i])
  let z1 := concat fun i : Fin D => V[2, i] ^^^ V[5, i] ^^^ (V[6, i] &&& V[7, i])
  let (t0, t1) := pair (Split (ZeroPad cn (R D)) (128 * D)) (by simp [*])
  let out0 := t0 ^^^ z0
  let out1 := t1 ^^^ z1
  let xn := Truncate (out0 ++ out1).toList cn.length
  let (v0, v1) := pair (Split (ZeroPad xn (R D)) (128 * D)) (by simp [*])
  let V := Update V v0 v1
  (V, xn)

/-- 5.4.7. -/
def Finalize (V : State D) (tag_len_bits : Nat) [TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let u := LE64 ad_len_bits ++ LE64 msg_len_bits
  let t := concat fun i : Fin D => V[2, i] ^^^ u
  let V := Repeat 7 (Update · t t) V
  if _ : tag_len_bits = 128 then
    let mut tag := Zeros 128
    for i in List.finRange D do
      let ti := V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ V[6, i]
      tag := tag ^^^ ti
    return tag.cast (by bound)
  else
    let mut ti0 := Zeros 128
    let mut ti1 := Zeros 128
    for i in List.finRange D do
      ti0 := ti0 ^^^ V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i]
      ti1 := ti1 ^^^ V[4, i] ^^^ V[5, i] ^^^ V[6, i] ^^^ V[7, i]
    return (ti0 ++ ti1).cast (by bound)

end AEGIS128X

open AEGIS128X in
/-- 5.4. -/
abbrev AEGIS128X (D : Nat) [Degree D] : Variant :=
  { K_LEN := 16, R := R D, State := State D, Init, Absorb, Enc, Dec
    DecPartial := @DecPartial D _, Finalize := @Finalize D, sizes := ⟨by decide, NeZero.ne _⟩ }

namespace AEGIS256X
variable {D : Nat} [Degree D]

/-- 5, 5.1. -/
abbrev State (D : Nat) := Vector AEGIS256.State D
abbrev R (D : Nat) : Nat := 128 * D

/-- 5.5.1. -/
def Update (V : State D) (M : Vector Bool (128 * D)) : State D :=
  let m : Vector Block D := (Split M 128).cast (by bound)
  .ofFn fun i => #v[
    AESRound V[5, i] (V[0, i] ^^^ m[i]),
    AESRound V[0, i] V[1, i],
    AESRound V[1, i] V[2, i],
    AESRound V[2, i] V[3, i],
    AESRound V[3, i] V[4, i],
    AESRound V[4, i] V[5, i]]

/-- 5.5.2: the loop before each update. -/
def addContext (V : State D) : State D :=
  .ofFn fun i => (V[i].set 3 (V[3, i] ^^^ ctx i)).set 5 (V[5, i] ^^^ ctx i)

/-- 5.5.2. -/
def Init (key nonce : Vector Bool 256) : State D :=
  let (k0, k1) := pair (Split key 128)
  let (n0, n1) := pair (Split nonce 128)
  let V := .ofFn fun _ => #v[k0 ^^^ n0, k1 ^^^ n1, C1, C0, k0 ^^^ C0, k1 ^^^ C1]
  let k0_v := concat fun _ => k0
  let k1_v := concat fun _ => k1
  let k0n0_v := concat fun _ => k0 ^^^ n0
  let k1n1_v := concat fun _ => k1 ^^^ n1
  Repeat 4 (fun V => Id.run do
    let mut V := V
    V := Update (addContext V) k0_v
    V := Update (addContext V) k1_v
    V := Update (addContext V) k0n0_v
    V := Update (addContext V) k1n1_v
    return V) V

/-- 5.5.3. -/
def Absorb (V : State D) (ai : Vector Bool (R D)) : State D := Update V ai

/-- 5.5.4. -/
def Enc (V : State D) (xi : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z := concat fun i : Fin D => V[1, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ (V[2, i] &&& V[3, i])
  let V := Update V xi
  let ci := xi ^^^ z
  (V, ci)

/-- 5.5.5. -/
def Dec (V : State D) (ci : Vector Bool (R D)) : State D × Vector Bool (R D) :=
  let z := concat fun i : Fin D => V[1, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ (V[2, i] &&& V[3, i])
  let xi := ci ^^^ z
  let V := Update V xi
  (V, xi)

/-- 5.5.6. -/
def DecPartial (V : State D) (cn : Bits) (h : 0 < cn.length ∧ cn.length < R D := by bound) :
    State D × Vector Bool cn.length :=
  have : ceilDiv cn.length (R D) = 1 := ceilDiv_block (by omega)
  let z := concat fun i : Fin D => V[1, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ (V[2, i] &&& V[3, i])
  let t : Vector Bool (R D) := (ZeroPad cn (R D)).cast (by simp [*])
  let out := t ^^^ z
  let xn := Truncate out cn.length
  let v : Vector Bool (R D) := (ZeroPad xn (128 * D)).cast (by simp [*])
  let V := Update V v
  (V, xn)

/-- 5.5.7. -/
def Finalize (V : State D) (tag_len_bits : Nat) [TagLength tag_len_bits] (ad_len_bits msg_len_bits : Nat)
    (h : ad_len_bits < 2 ^ 64 ∧ msg_len_bits < 2 ^ 64 := by bound) : Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let u := LE64 ad_len_bits ++ LE64 msg_len_bits
  let t := concat fun i : Fin D => V[3, i] ^^^ u
  let V := Repeat 7 (Update · t) V
  if _ : tag_len_bits = 128 then
    let mut tag := Zeros 128
    for i in List.finRange D do
      let ti := V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i] ^^^ V[4, i] ^^^ V[5, i]
      tag := tag ^^^ ti
    return tag.cast (by bound)
  else
    let mut ti0 := Zeros 128
    let mut ti1 := Zeros 128
    for i in List.finRange D do
      ti0 := ti0 ^^^ V[0, i] ^^^ V[1, i] ^^^ V[2, i]
      ti1 := ti1 ^^^ V[3, i] ^^^ V[4, i] ^^^ V[5, i]
    return (ti0 ++ ti1).cast (by bound)

end AEGIS256X

open AEGIS256X in
/-- 5.5. -/
abbrev AEGIS256X (D : Nat) [Degree D] : Variant :=
  { K_LEN := 32, R := R D, State := State D, Init, Absorb, Enc, Dec
    DecPartial := @DecPartial D _, Finalize := @Finalize D, sizes := ⟨by decide, NeZero.ne _⟩ }

/-- 5.7: the degrees that implementations are encouraged to support. -/
def RecommendedDegree (D : Nat) : Prop := D = 2 ∨ D = 4

/-- 5.7. -/
abbrev AEGIS128X2 := AEGIS128X 2
abbrev AEGIS128X4 := AEGIS128X 4
abbrev AEGIS256X2 := AEGIS256X 2
abbrev AEGIS256X4 := AEGIS256X 4

/-- 5.7: the algorithm that a protocol chooses and those that the parties name, by the identifiers of Table 2. It is
AEGIS-128L or AEGIS-256 unless all parties name the same other one. -/
def RecommendedChoice (chosen : Nat) (named : List Nat) : Prop :=
  chosen = 32 ∨ chosen = 33 ∨ named ≠ [] ∧ ∀ id ∈ named, id = chosen

/-! ## 6 Encoding (ct, tag) tuples -/

/-- 6. -/
def combined_ct {n : Nat} (ct : Vector Bool n) (tag : Vector Bool tag_len_bits)
    (_h : n + tag_len_bits ≤ 8 * C_MAX tag_len_bits := by bound) : Vector Bool (n + tag_len_bits) :=
  ct ++ tag

/-- 3, 4, 6: a variant on bytes with the parameters of RFC 5116, and with the tag after the ciphertext. -/
abbrev Variant.aead (X : Variant) : AEAD where
  K_LEN := X.K_LEN
  P_MAX := P_MAX
  A_MAX := A_MAX
  N_MIN := X.K_LEN
  N_MAX := X.K_LEN
  C_MAX := C_MAX tag_len_bits
  C_LEN p := p + tag_len_bits / 8
  encrypt K N P A _ :=
    have := TagLength.cases (tag_len_bits := tag_len_bits)
    let (ct, tag) := X.Encrypt tag_len_bits (bitsOfBytesMsb P) (bitsOfBytesMsb A)
      (first _ (bitsOfBytesMsb K)) (first _ (bitsOfBytesMsb N))
    bytesOfBitsMsb ((combined_ct tag_len_bits ct tag (by simp [C_MAX] at *; omega)).cast (by bound))
  decrypt K N A C _ :=
    have := TagLength.cases (tag_len_bits := tag_len_bits)
    if _ : C.length < tag_len_bits / 8 then none else do
      let n := C.length - tag_len_bits / 8
      let ct := Truncate (bitsOfBytesMsb C) (8 * n)
      let tag := Tail (bitsOfBytesMsb C) tag_len_bits
      let msg ← X.Decrypt tag_len_bits ct tag (bitsOfBytesMsb A) (first _ (bitsOfBytesMsb K)) (first _ (bitsOfBytesMsb N))
        (by simp [n, C_MAX] at *; omega)
      return bytesOfBitsMsb (n := n) (msg.cast (by bound))
  sizes := by have := X.sizes; bound
  le_C_MAX _ := (Nat.add_le_add_right · _)
  eq_C_MAX := ⟨_, Nat.le_refl _, rfl⟩

/-! ## 7 AEGIS as a stream cipher -/

/-- 7. -/
def Variant.Stream (X : Variant) (len : Nat) (key : Vector Bool (8 * X.K_LEN))
    (nonce : Vector Bool (8 * X.K_LEN) := Zeros _) (h : len ≤ 8 * P_MAX := by bound) : Vector Bool len :=
  if _ : len = 0 then
    #v[].cast (by bound)
  else
    let (stream, _tag) := X.Encrypt 128 (Zeros len) [] key nonce
    stream.cast (by bound)

/-! ## 8 AEGIS as a message authentication code -/

/-- 8.1. -/
def AEGISMAC128L.Mac (data : Bits) (key nonce : Block) (h : data.length ≤ 8 * A_MAX := by bound) :
    Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let mut S := AEGIS128L.Init key nonce
  let data_blocks := Split (ZeroPad data 256) 256
  for di in data_blocks.toList do
    S := AEGIS128L.Absorb S di
  let tag := AEGIS128L.Finalize S tag_len_bits data.length tag_len_bits
  return tag

/-- 8.2. -/
def AEGISMAC256.Mac (data : Bits) (key nonce : Vector Bool 256) (h : data.length ≤ 8 * A_MAX := by bound) :
    Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let mut S := AEGIS256.Init key nonce
  let data_blocks := Split (ZeroPad data 128) 128
  for di in data_blocks.toList do
    S := AEGIS256.Absorb S di
  let tag := AEGIS256.Finalize S tag_len_bits data.length tag_len_bits
  return tag

/-- What the types below need: an AES block is padded to `128 * D` bits. -/
theorem ceilDiv_lanes (D : Nat) [Degree D] : ceilDiv 128 (128 * D) = 1 :=
  ceilDiv_block (by have := Degree.bounds (D := D); omega)

namespace AEGISMAC128X
open AEGIS128X
variable {D : Nat} [Degree D]

/-- 8.3.2: the steps as far as `tags`, which A.8 prints. -/
def finalizeInstances (V : State D) (data_len_bits : Nat) (h : data_len_bits < 2 ^ 64 := by bound) :
    State D × Bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let u := LE64 data_len_bits ++ LE64 tag_len_bits
  let t := concat fun i : Fin D => V[2, i] ^^^ u
  let V := Repeat 7 (Update · t t) V
  let mut tags : Bits := []
  if tag_len_bits = 128 then
    for i in List.finRange D do
      let ti := V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ V[6, i]
      tags := tags ++ ti.toList
  else
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti0 := V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i]
      let ti1 := V[4, i] ^^^ V[5, i] ^^^ V[6, i] ^^^ V[7, i]
      tags := tags ++ (ti0 ++ ti1).toList
  return (V, tags)

/-- 8.3.2. -/
def FinalizeMac (V : State D) (data_len_bits : Nat) (h : data_len_bits < 2 ^ 64 := by bound) :
    Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  have := Degree.bounds (D := D)
  have := ceilDiv_lanes D
  let mut (V, tags) := finalizeInstances tag_len_bits V data_len_bits
  if D > 1 then
    -- Only state 0 is read from here on.
    for v in (Split tags 256).toList do
      let (x0, x1) := pair (Split v 128)
      V := Absorb V ((ZeroPad x0 (128 * D) ++ ZeroPad x1 (128 * D)).cast (by simp [*, R]; omega))
    let u := LE64 D ++ LE64 tag_len_bits
    let t : Vector Bool (128 * D) := (ZeroPad (V[2, 0] ^^^ u).toList (128 * D)).cast (by simp [*])
    V := Repeat 7 (Update · t t) V
  if _ : tag_len_bits = 128 then
    let tag := V[0, 0] ^^^ V[1, 0] ^^^ V[2, 0] ^^^ V[3, 0] ^^^ V[4, 0] ^^^ V[5, 0] ^^^ V[6, 0]
    return tag.cast (by bound)
  else
    let t0 := V[0, 0] ^^^ V[1, 0] ^^^ V[2, 0] ^^^ V[3, 0]
    let t1 := V[4, 0] ^^^ V[5, 0] ^^^ V[6, 0] ^^^ V[7, 0]
    return (t0 ++ t1).cast (by bound)

/-- 8.3.1. -/
def Mac (D : Nat) [Degree D] (data : Bits) (key nonce : Block) (h : data.length ≤ 8 * A_MAX := by bound) :
    Vector Bool tag_len_bits := Id.run do
  let mut V : State D := Init key nonce
  let data_blocks := Split (ZeroPad data (R D)) (R D)
  for di in data_blocks.toList do
    V := Absorb V di
  let tag := FinalizeMac tag_len_bits V data.length
  return tag

end AEGISMAC128X

namespace AEGISMAC256X
open AEGIS256X
variable {D : Nat} [Degree D]

/-- 8.4.2: the steps as far as `tags`, which A.8 prints. -/
def finalizeInstances (V : State D) (data_len_bits : Nat) (h : data_len_bits < 2 ^ 64 := by bound) :
    State D × Bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  let u := LE64 data_len_bits ++ LE64 tag_len_bits
  let t := concat fun i : Fin D => V[3, i] ^^^ u
  let V := Repeat 7 (Update · t) V
  let mut tags : Bits := []
  if tag_len_bits = 128 then
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti := V[0, i] ^^^ V[1, i] ^^^ V[2, i] ^^^ V[3, i] ^^^ V[4, i] ^^^ V[5, i]
      tags := tags ++ ti.toList
  else
    for ⟨i, _⟩ in between 1 (D - 1) do
      let ti0 := V[0, i] ^^^ V[1, i] ^^^ V[2, i]
      let ti1 := V[3, i] ^^^ V[4, i] ^^^ V[5, i]
      tags := tags ++ (ti0 ++ ti1).toList
  return (V, tags)

/-- 8.4.2. -/
def FinalizeMac (V : State D) (data_len_bits : Nat) (h : data_len_bits < 2 ^ 64 := by bound) :
    Vector Bool tag_len_bits := Id.run do
  have := TagLength.cases (tag_len_bits := tag_len_bits)
  have := Degree.bounds (D := D)
  have := ceilDiv_lanes D
  let mut (V, tags) := finalizeInstances tag_len_bits V data_len_bits
  if D > 1 then
    -- Only state 0 is read from here on.
    for v in (Split tags 128).toList do
      V := Absorb V ((ZeroPad v (R D)).cast (by simp [*]))
    let u := LE64 D ++ LE64 tag_len_bits
    let t : Vector Bool (R D) := (ZeroPad (V[3, 0] ^^^ u).toList (R D)).cast (by simp [*])
    V := Repeat 7 (Update · t) V
  if _ : tag_len_bits = 128 then
    let tag := V[0, 0] ^^^ V[1, 0] ^^^ V[2, 0] ^^^ V[3, 0] ^^^ V[4, 0] ^^^ V[5, 0]
    return tag.cast (by bound)
  else
    let t0 := V[0, 0] ^^^ V[1, 0] ^^^ V[2, 0]
    let t1 := V[3, 0] ^^^ V[4, 0] ^^^ V[5, 0]
    return (t0 ++ t1).cast (by bound)

/-- 8.4.1. -/
def Mac (D : Nat) [Degree D] (data : Bits) (key nonce : Vector Bool 256) (h : data.length ≤ 8 * A_MAX := by bound) :
    Vector Bool tag_len_bits := Id.run do
  let mut V : State D := Init key nonce
  let data_blocks := Split (ZeroPad data (R D)) (R D)
  for di in data_blocks.toList do
    V := Absorb V di
  let tag := FinalizeMac tag_len_bits V data.length
  return tag

end AEGISMAC256X

/-! ## 9 Security considerations -/

/-- 9.1.1, 9.3: the number of messages under a key with random nonces, which is limited for nonces of 128 bits. -/
def Variant.RecommendedMessages (X : Variant) (messages : Nat) : Prop := X.K_LEN = 16 → messages ≤ 2 ^ 48

/-- 9.1.2: the output of a hash function that resists collisions and preimages at 128 bits. -/
def PermittedHash (H : Hash) : Prop := 2 * 128 ≤ 8 * H.L

/-- 9.1.2: the hash of the associated data is given as `ad`. -/
abbrev Variant.hashedAD (X : Variant) (H : Hash) (h : H.L ≤ A_MAX := by bound) : AEAD :=
  { X.aead tag_len_bits with
    A_MAX := H.max - 1
    encrypt K N P A _ := (X.aead tag_len_bits).encrypt K N P (H.hash A (by have := H.sizes; omega))
    decrypt K N A C _ := (X.aead tag_len_bits).decrypt K N (H.hash A (by have := H.sizes; omega)) C
    sizes := by have := X.sizes; have := H.sizes; bound }

/-- 9.1.2: the key is derived without a salt and with the associated data as `info`, and `ad` is empty. -/
abbrev Variant.derivedKey (X : Variant) (H : Hash)
    (h : H.B + X.K_LEN < H.max ∧ H.B + H.L + 2 < H.max := by bound) : AEAD :=
  have := X.sizes; have := H.sizes
  let A_MAX := H.max - (H.B + H.L + 2)
  let key (K : Vector Standards.Byte X.K_LEN) (A : Bytes) (h : A.length ≤ A_MAX) :=
    HKDF_Expand H (HKDF_Extract H (IKM := K)) A X.K_LEN
  { X.aead tag_len_bits with
    A_MAX
    encrypt K N P A h := (X.aead tag_len_bits).encrypt (key K A (by bound)) N P []
    decrypt K N A C h := (X.aead tag_len_bits).decrypt (key K A (by bound)) N [] C
    sizes := by bound }

/-! ## 10 IANA considerations -/

/-- Table 2: the names, for each length of tag. -/
abbrev AEAD_AEGIS128L : AEAD := AEGIS128L.aead tag_len_bits
abbrev AEAD_AEGIS256 : AEAD := AEGIS256.aead tag_len_bits
abbrev AEAD_AEGIS128X2 : AEAD := AEGIS128X2.aead tag_len_bits
abbrev AEAD_AEGIS128X4 : AEAD := AEGIS128X4.aead tag_len_bits
abbrev AEAD_AEGIS256X2 : AEAD := AEGIS256X2.aead tag_len_bits
abbrev AEAD_AEGIS256X4 : AEAD := AEGIS256X4.aead tag_len_bits

/-- Table 2: the entries of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 32 => AEAD_AEGIS128L tag_len_bits
  | 33 => AEAD_AEGIS256 tag_len_bits
  | 34 => AEAD_AEGIS128X2 tag_len_bits
  | 35 => AEAD_AEGIS128X4 tag_len_bits
  | 36 => AEAD_AEGIS256X2 tag_len_bits
  | 37 => AEAD_AEGIS256X4 tag_len_bits
  | _ => none

end Standards.Rfc10032
