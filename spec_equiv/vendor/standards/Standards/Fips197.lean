import Standards.Basic

/-!
# FIPS 197, Advanced Encryption Standard (update 1, May 2023)

In the notation of 2.3, `⊕` is `^^` on bits and `^^^` on bytes and words, and the byte `{a3}` is `0xa3`.
Blocks and keys are sequences of bytes, which 3.3 obtains from sequences of bits by `bytesOfBitsMsb`.
-/
namespace Standards.Fips197

/-! ## 3 Notation and conventions -/

/-- 3.2: the byte `{b7 b6 b5 b4 b3 b2 b1 b0}`. The bit `bᵢ` of a byte `b` is `b[i]`. -/
def byte (bits : Vector Bool 8) : Byte := (bytesOfBitsMsb (n := 1) bits)[0]

/-- Equation 3.4. -/
abbrev Block := Vector Byte 16

/-- 3.4: `s[r, c]` is `s[r][c]`. -/
abbrev State := Vector (Vector Byte 4) 4

/-- 3.4: the state with `s[r, c] = f r c` for all pairs. -/
def array (f : Fin 4 → Fin 4 → Byte) : State := .ofFn fun r => .ofFn fun c => f r c

/-- Equation 3.6. -/
def toState («in» : Block) : State := array fun r c => «in»[r.val + 4 * c.val]

/-- Equation 3.7, at the index `i = r + 4c`. -/
def toBlock (s : State) : Block := .ofFn fun i => s[i.val % 4][i.val / 4]

/-- 3.5. -/
abbrev Word := Vector Byte 4

/-- Equation 3.8: the state as an array of four words, and back. -/
def columns (s : State) : Vector Word 4 := .ofFn fun c => #v[s[0][c], s[1][c], s[2][c], s[3][c]]

def ofColumns (v : Vector Word 4) : State := array fun r c => v[c][r]

/-- 3.5: `u[i..i + 3]`. -/
def four {α : Type} {n : Nat} (u : Vector α n) (i : Nat) (h : i + 3 < n := by bound) : Vector α 4 :=
  #v[u[i], u[i + 1], u[i + 2], u[i + 3]]

/-! ## 4 Mathematical preliminaries -/

/-- Equation 4.1: a polynomial of degree below 15, the degree of a product of two bytes. Bit `i` is the
coefficient of `x^i`, so that addition is `^^^` and multiplication by `x^i` is `<<< i`. -/
abbrev Poly := BitVec 15

/-- Equation 4.1: `b(x)`. -/
def poly (b : Byte) : Poly := 0#7 ++ b

/-- Equation 4.3. -/
def m : Poly :=
  let x (i : Nat) := 1#15 <<< i
  x 8 ^^^ x 4 ^^^ x 3 ^^^ x 1 ^^^ x 0

/-- Equation 4.4: `b • c`, in the two steps of 4.2. -/
def mul (b c : Byte) : Byte := Id.run do
  -- 1)
  let mut p : Poly := 0
  for i in List.finRange 8 do
    if c[i] then p := p ^^^ poly b <<< i.val
  -- 2) Long division.
  for i in (List.finRange 7).reverse do
    if p[8 + i.val] then p := p ^^^ m <<< i.val
  return p.setWidth 8

@[inherit_doc] scoped infixr:73 (priority := high) " • " => mul

/-- Equation 4.5. -/
def XTIMES (b : Byte) : Byte :=
  if b[7] = 0 then byte #v[b[6], b[5], b[4], b[3], b[2], b[1], b[0], 0]
  else byte #v[b[6], b[5], b[4], b[3], b[2], b[1], b[0], 0] ^^^ byte #v[0, 0, 0, 1, 1, 0, 1, 1]

/-- Equation 4.8. -/
def mulWord (a b : Word) : Word := #v[
  a[0] • b[0] ^^^ a[3] • b[1] ^^^ a[2] • b[2] ^^^ a[1] • b[3],
  a[1] • b[0] ^^^ a[0] • b[1] ^^^ a[3] • b[2] ^^^ a[2] • b[3],
  a[2] • b[0] ^^^ a[1] • b[1] ^^^ a[0] • b[2] ^^^ a[3] • b[3],
  a[3] • b[0] ^^^ a[2] • b[1] ^^^ a[1] • b[2] ^^^ a[0] • b[3]]

/-- Equation 4.11: `b^n`, and `b⁻¹`. -/
def pow (b : Byte) : Nat → Byte
  | 0 => 0x01
  | n + 1 => pow b n • b

def inverse (b : Byte) (_h : b ≠ 0x00 := by bound) : Byte := pow b 254

/-! ## 5 Algorithm specifications -/

/-- Table 3. -/
class Combination (Nk : Nat) (Nr : outParam Nat) : Prop where
  mem : (Nk, Nr) ∈ [(4, 10), (6, 12), (8, 14)]

instance : Combination 4 10 := ⟨by decide⟩
instance : Combination 6 12 := ⟨by decide⟩
instance : Combination 8 14 := ⟨by decide⟩

/-- 5.1: a key schedule. -/
abbrev Schedule (Nr : Nat) := Vector Word (4 * (Nr + 1))

/-- 5.1.1. -/
def SBOX (b : Byte) : Byte :=
  let c := byte #v[0, 1, 1, 0, 0, 0, 1, 1]
  -- 1.
  let b' := if h : b = 0x00 then 0x00 else inverse b
  -- 2.
  byte (Vector.ofFn fun i : Fin 8 =>
    b'[i] ^^ b'[(i + 4) mod 8] ^^ b'[(i + 5) mod 8] ^^ b'[(i + 6) mod 8] ^^ b'[(i + 7) mod 8] ^^ c[i]).reverse

/-- 5.1.1. -/
def SUBBYTES (s : State) : State := array fun r c => SBOX s[r][c]

/-- Equation 5.5. -/
def SHIFTROWS (s : State) : State := array fun r c => s[r][(c + r) mod 4]

/-- Equation 5.6. -/
def MIXCOLUMNS (s : State) : State := ofColumns ((columns s).map (mulWord #v[0x02, 0x01, 0x01, 0x03]))

/-- Equation 5.9. The second argument is the round key. -/
def ADDROUNDKEY (s : State) (k : Vector Word 4) : State := ofColumns (.ofFn fun c => (columns s)[c] ^^^ k[c])

/-- Algorithm 1. -/
def CIPHER («in» : Block) (Nr : Nat) (w : Schedule Nr) : Block := Id.run do
  -- 2.
  let mut state := toState «in»
  -- 3.
  state := ADDROUNDKEY state (four w 0)
  -- 4.
  for ⟨round, _⟩ in between 1 (Nr - 1) do
    -- 5., 6., 7., 8.
    state := SUBBYTES state
    state := SHIFTROWS state
    state := MIXCOLUMNS state
    state := ADDROUNDKEY state (four w (4 * round))
  -- 10., 11., 12.
  state := SUBBYTES state
  state := SHIFTROWS state
  state := ADDROUNDKEY state (four w (4 * Nr))
  -- 13.
  return toBlock state

/-- Table 5. -/
def Rcon (j : Nat) (h : 1 ≤ j ∧ j ≤ 10 := by bound) : Word :=
  let table : Vector Word 10 := #v[
    #v[0x01, 0x00, 0x00, 0x00], #v[0x02, 0x00, 0x00, 0x00], #v[0x04, 0x00, 0x00, 0x00],
    #v[0x08, 0x00, 0x00, 0x00], #v[0x10, 0x00, 0x00, 0x00], #v[0x20, 0x00, 0x00, 0x00],
    #v[0x40, 0x00, 0x00, 0x00], #v[0x80, 0x00, 0x00, 0x00], #v[0x1b, 0x00, 0x00, 0x00],
    #v[0x36, 0x00, 0x00, 0x00]]
  table[j - 1]

/-- Equation 5.10. -/
def ROTWORD (a : Word) : Word := #v[a[1], a[2], a[3], a[0]]

/-- Equation 5.11. -/
def SUBWORD (a : Word) : Word := #v[SBOX a[0], SBOX a[1], SBOX a[2], SBOX a[3]]

/-- What the indices below need of Table 3. -/
theorem table3 (Nk : Nat) {Nr : Nat} [Combination Nk Nr] :
    Nk = 4 ∧ Nr = 10 ∨ Nk = 6 ∧ Nr = 12 ∨ Nk = 8 ∧ Nr = 14 := by
  simpa using Combination.mem (Nk := Nk)

instance (Nk : Nat) {Nr : Nat} [Combination Nk Nr] : NeZero Nk := ⟨by have := table3 Nk; omega⟩

theorem Rcon_index {Nk Nr i : Nat} [Combination Nk Nr] (h : Nk ≤ i ∧ i ≤ 4 * Nr + 3) :
    1 ≤ i / Nk ∧ i / Nk ≤ 10 := by
  rcases table3 Nk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Algorithm 2. Words of `w` are zero until a step sets them. -/
def KEYEXPANSION (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) : Schedule Nr := Id.run do
  have := table3 Nk
  let mut w : Schedule Nr := .replicate _ (.replicate _ 0x00)
  -- 2., 3., 5.
  for i in List.finRange Nk do
    -- 4.
    w := w.set i (four key (4 * i))
  -- 7., 15.
  for ⟨i, hi⟩ in between Nk (4 * Nr + 3) do
    -- 8.
    let mut temp := w[i - 1]
    -- 9., 10.
    if (i mod Nk).val = 0 then
      temp := SUBWORD (ROTWORD temp) ^^^ Rcon (i / Nk) (Rcon_index hi)
    -- 11., 12.
    else if Nk > 6 ∧ (i mod Nk).val = 4 then
      temp := SUBWORD temp
    -- 14.
    w := w.set i (w[i - Nk] ^^^ temp)
  -- 17.
  return w

/-- Equation 5.1. -/
def AES_128 («in» : Block) (key : Vector Byte 16) : Block := CIPHER «in» 10 (KEYEXPANSION 4 key)
def AES_192 («in» : Block) (key : Vector Byte 24) : Block := CIPHER «in» 12 (KEYEXPANSION 6 key)
def AES_256 («in» : Block) (key : Vector Byte 32) : Block := CIPHER «in» 14 (KEYEXPANSION 8 key)

/-- Equation 5.12. -/
def INVSHIFTROWS (s : State) : State := array fun r c => s[r][(c - r) mod 4]

/-- 5.3.2: the table of `SBOX` with inputs and outputs switched. Entries are zero until the loop sets them. -/
def switched : Vector Byte 256 := Id.run do
  let mut table := Vector.replicate 256 0x00
  for b in List.finRange 256 do
    table := table.set (SBOX (.ofFin b)).toFin (.ofFin b)
  return table

/-- 5.3.2. -/
def INVSBOX (b : Byte) : Byte := switched[b.toFin]

def INVSUBBYTES (s : State) : State := array fun r c => INVSBOX s[r][c]

/-- Equation 5.13. -/
def INVMIXCOLUMNS (s : State) : State := ofColumns ((columns s).map (mulWord #v[0x0e, 0x09, 0x0d, 0x0b]))

/-- Algorithm 3. -/
def INVCIPHER («in» : Block) (Nr : Nat) (w : Schedule Nr) : Block := Id.run do
  -- 2.
  let mut state := toState «in»
  -- 3.
  state := ADDROUNDKEY state (four w (4 * Nr))
  -- 4.
  for ⟨round, _⟩ in (between 1 (Nr - 1)).reverse do
    -- 5., 6., 7., 8.
    state := INVSHIFTROWS state
    state := INVSUBBYTES state
    state := ADDROUNDKEY state (four w (4 * round))
    state := INVMIXCOLUMNS state
  -- 10., 11., 12.
  state := INVSHIFTROWS state
  state := INVSUBBYTES state
  state := ADDROUNDKEY state (four w 0)
  -- 13.
  return toBlock state

/-- 5: the inverse permutations. -/
def INVAES_128 («in» : Block) (key : Vector Byte 16) : Block := INVCIPHER «in» 10 (KEYEXPANSION 4 key)
def INVAES_192 («in» : Block) (key : Vector Byte 24) : Block := INVCIPHER «in» 12 (KEYEXPANSION 6 key)
def INVAES_256 («in» : Block) (key : Vector Byte 32) : Block := INVCIPHER «in» 14 (KEYEXPANSION 8 key)

/-- Algorithm 4. -/
def EQINVCIPHER («in» : Block) (Nr : Nat) (dw : Schedule Nr) : Block := Id.run do
  -- 2.
  let mut state := toState «in»
  -- 3.
  state := ADDROUNDKEY state (four dw (4 * Nr))
  -- 4.
  for ⟨round, _⟩ in (between 1 (Nr - 1)).reverse do
    -- 5., 6., 7., 8.
    state := INVSUBBYTES state
    state := INVSHIFTROWS state
    state := INVMIXCOLUMNS state
    state := ADDROUNDKEY state (four dw (4 * round))
  -- 10., 11., 12.
  state := INVSUBBYTES state
  state := INVSHIFTROWS state
  state := ADDROUNDKEY state (four dw 0)
  -- 13.
  return toBlock state

/-- 3.5: the array `u` after `u[i..i + 3] ← v`. -/
def setFour {n : Nat} (u : Vector Word n) (i : Nat) (v : Vector Word 4) (h : i + 3 < n := by bound) : Vector Word n :=
  (((u.set i v[0]).set (i + 1) v[1]).set (i + 2) v[2]).set (i + 3) v[3]

/-- Algorithm 5. Words of `w` and `dw` are zero until a step sets them. -/
def KEYEXPANSIONEIC (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) : Schedule Nr := Id.run do
  have := table3 Nk
  let mut w : Schedule Nr := .replicate _ (.replicate _ 0x00)
  let mut dw : Schedule Nr := .replicate _ (.replicate _ 0x00)
  -- 2., 3., 6.
  for i in List.finRange Nk do
    -- 4., 5.
    w := w.set i (four key (4 * i))
    dw := dw.set i w[i]
  -- 8., 17.
  for ⟨i, hi⟩ in between Nk (4 * Nr + 3) do
    -- 9.
    let mut temp := w[i - 1]
    -- 10., 11.
    if (i mod Nk).val = 0 then
      temp := SUBWORD (ROTWORD temp) ^^^ Rcon (i / Nk) (Rcon_index hi)
    -- 12., 13.
    else if Nk > 6 ∧ (i mod Nk).val = 4 then
      temp := SUBWORD temp
    -- 15., 16.
    w := w.set i (w[i - Nk] ^^^ temp)
    dw := dw.set i w[i]
  -- 19.
  for ⟨round, _⟩ in between 1 (Nr - 1) do
    -- 20.
    let i := 4 * round
    -- 21.
    dw := setFour dw i (columns (INVMIXCOLUMNS (ofColumns (four dw i))))
  -- 23.
  return dw

end Standards.Fips197
