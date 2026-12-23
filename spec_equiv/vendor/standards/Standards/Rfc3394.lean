import Standards.X690
import Standards.Fips197.Fast
import Standards.Modes

/-!
# RFC 3394, Advanced Encryption Standard (AES) Key Wrap Algorithm (September 2002)

In the notation of 2.1, `^` is `^^^` and `|` is `++`. The text numbers the plaintext blocks from 1, so that its
`P[i]` is `P[i - 1]`. The registers keep their numbers, and `R[0]` is not used. The second description of each
algorithm is in the namespace `Indexed`.
-/
namespace Standards.Rfc3394
open X690 (OID)
open Fips197 (Combination CIPHER INVCIPHER KEYEXPANSION)

/-- 1: a KEK of `Nk` words. -/
abbrev KEK (Nk : Nat) := Vector Byte (4 * Nk)

/-- 2. -/
abbrev Block64 := Vector Bool 64

variable {Nk Nr n : Nat} [Combination Nk Nr]

/-- 2.1: `AES(K, W)` and `AES-1(K, W)`. -/
def AES (K : KEK Nk) (W : Vector Bool 128) : Vector Bool 128 :=
  onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk K)) W

def AES_1 (K : KEK Nk) (W : Vector Bool 128) : Vector Bool 128 :=
  onBits (n := 16) (INVCIPHER · Nr (KEYEXPANSION Nk K)) W

/-- 2.2.1: key wrap. In step 2, `A'` and `R'` are `A[t - 1]` and `R[t - 1]`. -/
def wrap (K : KEK Nk) (IV : Block64) (P : Vector Block64 n) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) :
    Vector Block64 (n + 1) := Id.run do
  -- 1.
  let mut A := IV
  let mut R : Vector Block64 (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 1 n do
    R := R.set i P[i - 1]
  -- 2.
  let s := 6 * n
  for ⟨t, _⟩ in between 1 s do
    let (A', R') := (A, R)
    A := MSB 64 (AES K (A' ++ R'[1])) ^^^ binary t 64
    for ⟨i, _⟩ in between 1 (n - 1) do
      R := R.set i R'[i + 1]
    R := R.set n (LSB 64 (AES K (A' ++ R'[1])))
  -- 3.
  return .ofFn fun i => if i.val = 0 then A else R[i]

/-- 2.2.1: key wrap by indexing. -/
def Indexed.wrap (K : KEK Nk) (IV : Block64) (P : Vector Block64 n) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) :
    Vector Block64 (n + 1) := Id.run do
  -- 1.
  let mut A := IV
  let mut R : Vector Block64 (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 1 n do
    R := R.set i P[i - 1]
  -- 2.
  for ⟨j, hj⟩ in between 0 5 do
    for ⟨i, _⟩ in between 1 n do
      let B := AES K (A ++ R[i])
      let t := n * j + i
      A := MSB 64 B ^^^ binary t 64 (by have := Nat.mul_le_mul_left n hj.2; omega)
      R := R.set i (LSB 64 B)
  -- 3.
  return .ofFn fun i => if i.val = 0 then A else R[i]

/-- 2.2.2: `A[0]` and `R[0]` in key unwrap. In step 2, `A'` and `R'` are `A[t]` and `R[t]`. -/
def unwrapRegisters (K : KEK Nk) (C : Vector Block64 (n + 1)) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) :
    Block64 × Vector Block64 (n + 1) := Id.run do
  -- 1.
  let s := 6 * n
  let mut A := C[0]
  let mut R : Vector Block64 (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 1 n do
    R := R.set i C[i]
  -- 2.
  for ⟨t, _⟩ in (between 1 s).reverse do
    let (A', R') := (A, R)
    A := MSB 64 (AES_1 K ((A' ^^^ binary t 64) ++ R'[n]))
    R := R.set 1 (LSB 64 (AES_1 K ((A' ^^^ binary t 64) ++ R'[n])))
    for ⟨i, _⟩ in between 2 n do
      R := R.set i R'[i - 1]
  return (A, R)

/-- 2.2.2: key unwrap, where `IV` is the expected value of 2.2.3. The error is `none`. -/
def unwrap (K : KEK Nk) (IV : Block64) (C : Vector Block64 (n + 1)) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) :
    Option (Vector Block64 n) :=
  let (A, R) := unwrapRegisters K C
  -- 3.
  if A = IV then some (.ofFn fun i => R[i.val + 1]) else none

/-- 2.2.2: key unwrap by indexing. -/
def Indexed.unwrap (K : KEK Nk) (IV : Block64) (C : Vector Block64 (n + 1))
    (h : 2 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) : Option (Vector Block64 n) := Id.run do
  -- 1.
  let mut A := C[0]
  let mut R : Vector Block64 (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 1 n do
    R := R.set i C[i]
  -- 2.
  for ⟨j, hj⟩ in (between 0 5).reverse do
    for ⟨i, _⟩ in (between 1 n).reverse do
      let t := n * j + i
      let B := AES_1 K ((A ^^^ binary t 64 (by have := Nat.mul_le_mul_left n hj.2; omega)) ++ R[i])
      A := MSB 64 B
      R := R.set i (LSB 64 B)
  -- 3.
  return if A = IV then some (.ofFn fun i => R[i.val + 1]) else none

/-- 2.2.3.1. -/
def defaultIV : Block64 := bitsMsb 0xA6A6A6A6A6A6A6A6#64

/-- 3. -/
def aes : OID := [2, 16, 840, 1, 101, 3, 4, 1]

def id_aes128_wrap : OID := aes ++ [5]
def id_aes192_wrap : OID := aes ++ [25]
def id_aes256_wrap : OID := aes ++ [45]

end Standards.Rfc3394
