import Standards.Basic

/-!
# SP 800-232, Ascon-Based Lightweight Cryptography Standards for Constrained Devices (August 2025)

In the notation of Table 4, `0^s` is `zeros s`, `|X|` is `X.length`, `⊕` is `^^` on bits and `^^^` on strings,
`‖` is `++` and `⋙` is `rotateRight`. A last block, which the text marks with a tilde, has a prime, and `λ` is
`lam`. The text gives each mode twice: as an algorithm, and as numbered steps, which are in `Steps`.
-/
namespace Standards.Sp800232

/-! ## 2 Preliminaries -/

/-- Table 4: `X_[i:j]`. The length `n` is taken from the place where the string is used. -/
def slice (X : Bits) (i : Nat) (j : Int) {n : Nat} (h : n = (j + 1 - i).toNat ∧ j < X.length := by bound) :
    Vector Bool n :=
  first n (X.drop i)

@[inherit_doc slice] scoped macro:max (priority := high) X:term noWs "[" i:term " : " j:term "]" : term =>
  `(slice $X $i $j)

/-- Table 4: `X` after `X_[i:j] ← Y`. -/
def assign {m n : Nat} (X : Vector Bool m) (i : Nat) (j : Int) (Y : Vector Bool n)
    (h : n = (j + 1 - i).toNat ∧ j < m := by bound) : Vector Bool m :=
  .ofFn fun k => if _ : i ≤ k ∧ k ≤ j then Y[k - i] else X[k]

/-- Table 4: the first bit is the least significant, as in A.1. -/
def int64 (x : Nat) (h : x < 2 ^ 64 := by bound) : Vector Bool 64 := bitsLsb (BitVec.ofNatLT x h)

/-- Algorithm 1. -/
def parse (X : Bits) (r : Nat) [NeZero r] : Vector (Vector Bool r) (X.length / r) × Vector Bool (X.length % r) :=
  let ℓ := X.length / r
  let blocks := Vector.ofFn fun i : Fin ℓ => block r X i
  have := Nat.div_add_mod' X.length r
  (blocks, X[ℓ * r : X.length - 1])

/-- What the type of `pad` needs: the length of the output is the next multiple of `r`. -/
theorem length_padded (x r : Nat) [NeZero r] : x + 1 + ((-x - 1) mod r).val = r * (x / r + 1) := by
  have hr := Nat.pos_of_neZero r; have := Nat.div_add_mod x r; have := Nat.mod_lt x hr
  have e : (-x - 1 : Int) = (r - 1 - x % r : Nat) + r * (-(x / r : Nat) - 1) := by
    rw [Int.mul_sub, Int.mul_neg, ← Int.natCast_mul]; omega
  simp only [Standards.mod, e, Int.add_mul_emod_self_left, Nat.mul_succ]
  rw [Int.emod_eq_of_lt] <;> omega

/-- Algorithm 2. -/
def pad (X : Bits) (r : Nat) [NeZero r] {n : Nat} (h : n = r * (X.length / r + 1) := by bound) : Vector Bool n :=
  let j := (-X.length - 1) mod r
  first n (X ++ [1] ++ (zeros j).toList) (by have := length_padded X.length r; bound)

/-! ## 3 Ascon permutations -/

/-- 3.1: the state as a string of bits, and as five words. -/
abbrev State := Vector Bool 320
abbrev Words := Vector (BitVec 64) 5

/-- A.1: the word whose bit `j` is `X[j]`. -/
def word (X : Vector Bool 64) : BitVec 64 := .ofNat 64 (natOfBitsLsb X)

/-- A: `S_i` is `S_[64i : 64i + 63]`. -/
def words (S : State) : Words := .ofFn fun i => word S[64 * i.val : 64 * i.val + 63]

/-- Equation 2. -/
def state (S : Words) : State :=
  bitsLsb S[0] ++ bitsLsb S[1] ++ bitsLsb S[2] ++ bitsLsb S[3] ++ bitsLsb S[4]

/-- Table 5. -/
def const : Vector (BitVec 64) 16 := #v[
  0x3c, 0x2d, 0x1e, 0x0f, 0xf0, 0xe1, 0xd2, 0xc3,
  0xb4, 0xa5, 0x96, 0x87, 0x78, 0x69, 0x5a, 0x4b]

/-- Equation 3. -/
def c (rnd : Nat) (i : Fin rnd) (h : rnd ≤ 16 := by bound) : BitVec 64 := const[16 - rnd + i]

/-- Equation 4. -/
def p_C (cᵢ : BitVec 64) (S : Words) : Words := S.set 2 (S[2] ^^^ cᵢ)

/-- Equations 6 and 7. A product of bits is `&&`, which binds more tightly than `^^`. -/
def SBOX (x : Vector Bool 5) : Vector Bool 5 :=
  let (x₀, x₁, x₂, x₃, x₄) := (x[0], x[1], x[2], x[3], x[4])
  let y₀ := x₄ && x₁ ^^ x₃ ^^ x₂ && x₁ ^^ x₂ ^^ x₁ && x₀ ^^ x₁ ^^ x₀
  let y₁ := x₄ ^^ x₃ && x₂ ^^ x₃ && x₁ ^^ x₃ ^^ x₂ && x₁ ^^ x₂ ^^ x₁ ^^ x₀
  let y₂ := x₄ && x₃ ^^ x₄ ^^ x₂ ^^ x₁ ^^ 1
  let y₃ := x₄ && x₀ ^^ x₄ ^^ x₃ && x₀ ^^ x₃ ^^ x₂ ^^ x₁ ^^ x₀
  let y₄ := x₄ && x₁ ^^ x₄ ^^ x₃ ^^ x₁ && x₀ ^^ x₁
  #v[y₀, y₁, y₂, y₃, y₄]

/-- Table 6. -/
def Table6.SBOX (x : Vector Bool 5) : Vector Bool 5 :=
  let table : Vector (BitVec 5) 32 := #v[
    0x04, 0x0b, 0x1f, 0x14, 0x1a, 0x15, 0x09, 0x02, 0x1b, 0x05, 0x08, 0x12, 0x1d, 0x03, 0x06, 0x1c,
    0x1e, 0x13, 0x07, 0x0e, 0x00, 0x0d, 0x11, 0x18, 0x10, 0x0c, 0x01, 0x19, 0x16, 0x0a, 0x0f, 0x17]
  bitsMsb table[natOfBitsMsb x mod 32]

/-- Equation 5. -/
def p_S (S : Words) : Words :=
  let y := Vector.ofFn fun j : Fin 64 => SBOX #v[S[0][j], S[1][j], S[2][j], S[3][j], S[4][j]]
  .ofFn fun i => word (.ofFn fun j => y[j][i])

/-- Equations 8 to 12. -/
def Sigma0 (S₀ : BitVec 64) : BitVec 64 := S₀ ^^^ S₀.rotateRight 19 ^^^ S₀.rotateRight 28
def Sigma1 (S₁ : BitVec 64) : BitVec 64 := S₁ ^^^ S₁.rotateRight 61 ^^^ S₁.rotateRight 39
def Sigma2 (S₂ : BitVec 64) : BitVec 64 := S₂ ^^^ S₂.rotateRight 1 ^^^ S₂.rotateRight 6
def Sigma3 (S₃ : BitVec 64) : BitVec 64 := S₃ ^^^ S₃.rotateRight 10 ^^^ S₃.rotateRight 17
def Sigma4 (S₄ : BitVec 64) : BitVec 64 := S₄ ^^^ S₄.rotateRight 7 ^^^ S₄.rotateRight 41

/-- 3.4. -/
def p_L (S : Words) : Words := #v[Sigma0 S[0], Sigma1 S[1], Sigma2 S[2], Sigma3 S[3], Sigma4 S[4]]

/-- Equation 1, with the constant of the round. -/
def p (cᵢ : BitVec 64) : Words → Words := p_L ∘ p_S ∘ p_C cᵢ

/-- 3: `Ascon-p[rnd]`. -/
def Ascon_p (rnd : Nat) (S : State) (h : 1 ≤ rnd ∧ rnd ≤ 16 := by bound) : State := Id.run do
  let mut S := words S
  for i in List.finRange rnd do
    S := p (c rnd i) S
  return state S

/-! ## 4 Authenticated encryption scheme: Ascon-AEAD128 -/

/-- 4.3, R4: the bit lengths `λ` of a tag. -/
class TagLength (lam : Nat) : Prop where
  bounds : 32 ≤ lam ∧ lam ≤ 128

instance : TagLength 128 := ⟨by decide⟩

namespace Ascon_AEAD128

/-- 4.1.1. -/
def IV := int64 0x00001000808c0001

/-- Algorithm 3. -/
def enc (K N : Vector Bool 128) (A P : Bits) : Vector Bool P.length × Vector Bool 128 := Id.run do
  -- Initialization
  let mut S : State := IV ++ K ++ N
  S := Ascon_p 12 S
  S := S ^^^ (zeros 192 ++ K)
  -- Processing associated data
  if A.length > 0 then
    let m := A.length / 128
    let (A, A') := parse A 128
    let A := A.push (pad A' 128)
    for i in List.finRange (m + 1) do
      S := Ascon_p 8 ((S[0 : 127] ^^^ A[i]) ++ (S[128 : 319] : Vector Bool 192))
  S := S ^^^ (zeros 319 ++ #v[(1 : Bool)])
  -- Processing plaintext
  let n := P.length / 128
  let (P, P') := parse P 128
  let ℓ := P'.size
  let mut C : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  for i in List.finRange n do
    S := assign S 0 127 (S[0 : 127] ^^^ P[i])
    C := C.set i S[0 : 127]
    S := Ascon_p 8 S
  S := assign S 0 127 (S[0 : 127] ^^^ (pad P' 128 : Vector Bool 128))
  let C' : Vector Bool ℓ := S[0 : ℓ - 1]
  let ciphertext := C.flatten ++ C'
  -- Finalization
  S := Ascon_p 12 (S ^^^ (zeros 128 ++ K ++ zeros 64))
  let T := S[192 : 319] ^^^ K
  return (ciphertext.cast (by bound), T)

/-- Algorithm 4, for a tag of `λ` bits (4.2.1). `fail` is `none`. -/
def dec {lam : Nat} [TagLength lam] (K N : Vector Bool 128) (A C : Bits) (T : Vector Bool lam) :
    Option (Vector Bool C.length) := Id.run do
  -- Initialization
  let mut S : State := IV ++ K ++ N
  S := Ascon_p 12 S
  S := S ^^^ (zeros 192 ++ K)
  -- Processing associated data
  if A.length > 0 then
    let m := A.length / 128
    let (A, A') := parse A 128
    let A := A.push (pad A' 128)
    for i in List.finRange (m + 1) do
      S := Ascon_p 8 ((S[0 : 127] ^^^ A[i]) ++ (S[128 : 319] : Vector Bool 192))
  S := S ^^^ (zeros 319 ++ #v[(1 : Bool)])
  -- Processing ciphertext
  let n := C.length / 128
  let (C, C') := parse C 128
  let mut P : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  for i in List.finRange n do
    P := P.set i (S[0 : 127] ^^^ C[i])
    S := assign S 0 127 C[i]
    S := Ascon_p 8 S
  let ℓ := C'.size
  let P' := S[0 : ℓ - 1] ^^^ C'
  S := assign S ℓ 127 (S[ℓ : 127] ^^^ (#v[(1 : Bool)] ++ zeros (127 - ℓ)))
  S := assign S 0 (ℓ - 1) C'
  -- Finalization
  S := Ascon_p 12 (S ^^^ (zeros 128 ++ K ++ zeros 64))
  let T' : Vector Bool 128 := S[192 : 319] ^^^ K
  have := TagLength.bounds (lam := lam)
  if T'[0 : lam - 1] = T then
    return some ((P.flatten ++ P').cast (by bound))
  else
    return none

end Ascon_AEAD128

namespace Steps

/-- 4.1.1 and 4.1.2, step 1. -/
def initialization (K N : Vector Bool 128) : State := Id.run do
  -- (15), (33)
  let mut S : State := Ascon_AEAD128.IV ++ K ++ N
  -- (16), (34)
  S := Ascon_p 12 S
  -- (17), (35)
  return S ^^^ (zeros 192 ++ K)

/-- 4.1.1 and 4.1.2, step 2. -/
def associatedData (S : State) (A : Bits) : State := Id.run do
  let mut S := S
  if A.length > 0 then
    -- (18), (36)
    let m := A.length / 128
    let (A, A') := parse A 128
    -- (19), (37)
    let A := A.push (pad A' 128)
    for i in List.finRange (m + 1) do
      -- (20), (38)
      S := assign S 0 127 (S[0 : 127] ^^^ A[i])
      -- (21), (39)
      S := Ascon_p 8 S
  -- (22), (40)
  return S ^^^ (zeros 319 ++ #v[(1 : Bool)])

/-- 4.1.1 and 4.1.2, step 4: the tag. -/
def finalization (K : Vector Bool 128) (S : State) : Vector Bool 128 := Id.run do
  -- (30), (49)
  let mut S := S ^^^ (zeros 128 ++ K ++ zeros 64)
  -- (31), (50)
  S := Ascon_p 12 S
  -- (32), (51)
  return S[192 : 319] ^^^ K

/-- 4.1.1. -/
def enc (K N : Vector Bool 128) (A P : Bits) : Vector Bool P.length × Vector Bool 128 := Id.run do
  let mut S := associatedData (initialization K N) A
  -- (23)
  let n := P.length / 128
  let (P, P') := parse P 128
  let ℓ := P'.size
  let mut C : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  for i in List.finRange n do
    -- (24)
    S := assign S 0 127 (S[0 : 127] ^^^ P[i])
    -- (25)
    C := C.set i S[0 : 127]
    -- (26)
    S := Ascon_p 8 S
  -- (27)
  S := assign S 0 127 (S[0 : 127] ^^^ (pad P' 128 : Vector Bool 128))
  -- (28)
  let C' : Vector Bool ℓ := S[0 : ℓ - 1]
  -- (29)
  return ((C.flatten ++ C').cast (by bound), finalization K S)

/-- 4.1.2. -/
def dec (K N : Vector Bool 128) (A C : Bits) (T : Vector Bool 128) : Option (Vector Bool C.length) := Id.run do
  let mut S := associatedData (initialization K N) A
  -- (41)
  let n := C.length / 128
  let (C, C') := parse C 128
  let ℓ := C'.size
  let mut P : Vector (Vector Bool 128) n := .replicate n (zeros 128)
  for i in List.finRange n do
    -- (42)
    P := P.set i (S[0 : 127] ^^^ C[i])
    -- (43)
    S := assign S 0 127 C[i]
    -- (44)
    S := Ascon_p 8 S
  -- (45)
  let P' := S[0 : ℓ - 1] ^^^ C'
  -- (46)
  S := assign S 0 (ℓ - 1) C'
  -- (47)
  S := assign S ℓ 127 (S[ℓ : 127] ^^^ (#v[(1 : Bool)] ++ zeros (127 - ℓ)))
  -- (48)
  let plaintext := P.flatten ++ P'
  return if finalization K S = T then some (plaintext.cast (by bound)) else none

end Steps

/-- 4.2.1. -/
def truncate (lam : Nat) [TagLength lam] (T : Vector Bool 128) : Vector Bool lam :=
  have := TagLength.bounds (lam := lam)
  T[0 : lam - 1]

/-- Equation 52. -/
def E (K : Vector Bool 256) (N : Vector Bool 128) (A P : Bits) :=
  let (K₁, K₂) := (K[0 : 127], K[128 : 255])
  Ascon_AEAD128.enc K₁ (N ^^^ K₂) A P

/-- Equation 53. -/
def D {lam : Nat} [TagLength lam] (K : Vector Bool 256) (N : Vector Bool 128) (A C : Bits) (T : Vector Bool lam) :=
  let (K₁, K₂) := (K[0 : 127], K[128 : 255])
  Ascon_AEAD128.dec K₁ (N ^^^ K₂) A C T

/-! ## 5 Hash and extendable-output functions -/

/-- 5.1. -/
def Ascon_Hash256.IV := int64 0x0000080100cc0002

/-- Algorithm 5. -/
def Ascon_Hash256 (M : Bits) : Vector Bool 256 := Id.run do
  -- Initialization
  let mut S := Ascon_p 12 (Ascon_Hash256.IV ++ zeros 256)
  -- Absorbing
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push (pad M' 64)
  for i in List.finRange n do
    S := assign S 0 63 (S[0 : 63] ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (S[0 : 63] ^^^ M[n])
  -- Squeezing
  S := Ascon_p 12 S
  let mut H : Vector (Vector Bool 64) 4 := .replicate 4 (zeros 64)
  for i in List.finRange 3 do
    H := H.set i S[0 : 63]
    S := Ascon_p 12 S
  H := H.set 3 S[0 : 63]
  return H[0] ++ H[1] ++ H[2] ++ H[3]

/-- 5.2. -/
def Ascon_XOF128.IV := int64 0x0000080000cc0003

/-- Algorithm 6. -/
def Ascon_XOF128 (M : Bits) (L : Nat) (hL : L > 0 := by bound) : Vector Bool L := Id.run do
  -- Initialization
  let mut S := Ascon_p 12 (Ascon_XOF128.IV ++ zeros 256)
  -- Absorbing
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push (pad M' 64)
  for i in List.finRange n do
    S := assign S 0 63 (S[0 : 63] ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (S[0 : 63] ^^^ M[n])
  -- Squeezing
  S := Ascon_p 12 S
  let h := ceilDiv L 64 - 1
  let mut H : Vector (Vector Bool 64) (h + 1) := .replicate (h + 1) (zeros 64)
  for i in List.finRange h do
    H := H.set i S[0 : 63]
    S := Ascon_p 12 S
  H := H.set h S[0 : 63]
  let H' := H.flatten
  have := le_ceilDiv_mul L 64
  return H'[0 : L - 1]

/-- 5.3. -/
def Ascon_CXOF128.IV := int64 0x0000080000cc0004

/-- Algorithm 7. -/
def Ascon_CXOF128 (M : Bits) (L : Nat) (Z : Bits) (hL : L > 0 ∧ Z.length ≤ 2048 := by bound) :
    Vector Bool L := Id.run do
  -- Initialization
  let mut S := Ascon_p 12 (Ascon_CXOF128.IV ++ zeros 256)
  -- Customization
  let Z₀ := int64 Z.length
  let m := Z.length / 64 + 1
  let (Z, Z') := parse Z 64
  let Z : Vector _ (m + 1) := (#v[Z₀] ++ Z.push (pad Z' 64)).cast (by bound)
  for i in List.finRange (m + 1) do
    S := assign S 0 63 (S[0 : 63] ^^^ Z[i])
    S := Ascon_p 12 S
  -- Absorbing
  let n := M.length / 64
  let (M, M') := parse M 64
  let M := M.push (pad M' 64)
  for i in List.finRange n do
    S := assign S 0 63 (S[0 : 63] ^^^ M[i])
    S := Ascon_p 12 S
  S := assign S 0 63 (S[0 : 63] ^^^ M[n])
  -- Squeezing
  S := Ascon_p 12 S
  let h := ceilDiv L 64 - 1
  let mut H : Vector (Vector Bool 64) (h + 1) := .replicate (h + 1) (zeros 64)
  for i in List.finRange h do
    H := H.set i S[0 : 63]
    S := Ascon_p 12 S
  H := H.set h S[0 : 63]
  let H' := H.flatten
  have := le_ceilDiv_mul L 64
  return H'[0 : L - 1]

namespace Steps

/-- 5.1 to 5.3: the blocks of a message or a customization string. -/
def blocks (M : Bits) : Vector (Vector Bool 64) (M.length / 64 + 1) :=
  -- (55), (65), (76)
  let (M, M') := parse M 64
  -- (56), (66), (77)
  M.push (pad M' 64)

/-- 5.1 and 5.2, step 2. -/
def absorbing {n : Nat} (S : State) (M : Vector (Vector Bool 64) (n + 1)) : State := Id.run do
  let mut S := S
  for i in List.finRange (n + 1) do
    -- (57), (67)
    S := assign S 0 63 (S[0 : 63] ^^^ M[i])
    -- (58), (68)
    if i < n then S := Ascon_p 12 S
  return S

/-- 5.1 and 5.2, step 3: `H_0 ‖ … ‖ H_h`. -/
def squeezing (S : State) (h : Nat) : Vector Bool ((h + 1) * 64) := Id.run do
  -- (59), (69)
  let mut S := Ascon_p 12 S
  let mut H : Vector (Vector Bool 64) (h + 1) := .replicate (h + 1) (zeros 64)
  for i in List.finRange h do
    -- (60), (70)
    H := H.set i S[0 : 63]
    -- (61), (71)
    S := Ascon_p 12 S
  -- (62), (72)
  H := H.set h S[0 : 63]
  -- (63), (73)
  return H.flatten

/-- 5.1. -/
def Ascon_Hash256 (M : Bits) : Vector Bool 256 :=
  -- (54)
  let S := Ascon_p 12 (Ascon_Hash256.IV ++ zeros 256)
  squeezing (absorbing S (blocks M)) 3

/-- 5.2. -/
def Ascon_XOF128 (M : Bits) (L : Nat) (_hL : L > 0 := by bound) : Vector Bool L :=
  -- (64)
  let S := Ascon_p 12 (Ascon_XOF128.IV ++ zeros 256)
  let h := ceilDiv L 64
  let H' := squeezing (absorbing S (blocks M)) h
  have := le_ceilDiv_mul L 64
  -- (74)
  H'[0 : L - 1]

/-- 5.3. -/
def Ascon_CXOF128 (M : Bits) (L : Nat) (Z : Bits) (hL : L > 0 ∧ Z.length ≤ 2048 := by bound) : Vector Bool L :=
  let S := Ascon_p 12 (Ascon_CXOF128.IV ++ zeros 256)
  -- (75)
  let Z₀ := int64 Z.length
  let h := ceilDiv L 64
  -- (78)
  let H' := squeezing (absorbing (n := _ + M.length / 64) S (#v[Z₀] ++ blocks Z ++ blocks M)) h
  have := le_ceilDiv_mul L 64
  H'[0 : L - 1]

end Steps

/-- 5.4: a context in the absorbing phase holds what has been absorbed. -/
structure Absorbing where
  str : Bits

/-- 5.4: a context in the squeezing phase also holds the number of bits extracted. -/
structure Squeezing extends Absorbing where
  extracted : Nat

instance : Coe Absorbing Squeezing := ⟨fun ctx => ⟨ctx, 0⟩⟩

/-- 5.4: the streaming interface, defined by the output of Algorithm 6. -/
def Ascon_XOF128.Init : Absorbing := ⟨[]⟩
def Ascon_XOF128.Absorb (ctx : Absorbing) (str : Bits) : Absorbing := ⟨ctx.str ++ str⟩
def Ascon_XOF128.Squeeze (ctx : Squeezing) (L : Nat) (hL : L > 0 := by bound) : Squeezing × Vector Bool L :=
  let H := Ascon_XOF128 ctx.str (ctx.extracted + L)
  ({ctx with extracted := ctx.extracted + L}, H[ctx.extracted : ctx.extracted + L - 1])

/-! ## B Determination of the initial values -/

/-- Equation 79. Each field has its least significant bit first, and `r8` is `r / 8`. -/
def initialValue (v : BitVec 8) (a b : BitVec 4) (t : BitVec 16) (r8 : BitVec 8) : Vector Bool 64 :=
  bitsLsb v ++ zeros 8 ++ bitsLsb a ++ bitsLsb b ++ bitsLsb t ++ bitsLsb r8 ++ zeros 16

end Standards.Sp800232
