import Standards.Rfc2104
import Standards.Rfc8017
import Standards.Rfc8032
import Standards.Sp800186

/-!
# FIPS 186-5, Digital Signature Standard (February 2023)

In the notation of 2.3, `||` is `++`, `⊕` is `^^^`, `GCD` and `LCM` are `gcd` and `lcm`, `⌈a / b⌉` is `ceilDiv a b`,
`a^b mod n` is `powMod a b n` and `[n]X` is `D.mul n X`. FAILURE, ERROR and INVALID are `none`. "Accept", PROBABLY
PRIME and PERFECT SQUARE are `true`. A clause stands before the first clause that uses it, so the order is B, A.1,
5, A.4, A.2, A.3, 6 and 7. Steps that destroy or zeroize a value compute nothing.
-/
namespace Standards.Fips186
open Rfc8017 (Positive)

/-! ## 2 Terms and symbols -/

/-- 2.3. -/
def len (a : Nat) : Nat := if a = 0 then 0 else a.log2 + 1

theorem lt_two_pow_len (a : Nat) : a < 2 ^ len a := by
  unfold len; split
  · omega
  · exact Nat.lt_log2_self

/-- 2.3: `⌈log₂ a⌉`. -/
def ceilLog2 (a : Nat) : Nat := len (a - 1)

theorem ceilLog2_le_len (a : Nat) : ceilLog2 a ≤ len a := by
  unfold ceilLog2 len; split <;> split <;> try omega
  exact Nat.succ_le_succ ((Nat.le_log2 ‹_›).2 (Nat.le_trans (Nat.log2_self_le ‹_›) (Nat.sub_le ..)))

/-- 2.3: the interval `[1, n - 1]`. -/
abbrev Interval (n : Nat) := {x : Nat // 1 ≤ x ∧ x ≤ n - 1}

/-- 2.1: a hash function, or an XOF with a fixed output length, with blocks of `B` and outputs of `L` octets. It
takes fewer than `2^B` bits. -/
structure HashFunction where
  (B L : Nat)
  Hash : (M : Bits) → (h : M.length < 2 ^ B := by bound) → Vector Bool (8 * L)
  sizes : 0 < L ∧ L ≤ B ∧ B + L < 2 ^ B / 8 := by decide

namespace HashFunction
variable (H : HashFunction)

abbrev hashlen : Nat := 8 * H.L

/-- 2.1: the function on octet strings. -/
abbrev bytes : Standards.Hash := .ofBitsMsb H.B H.L (2 ^ H.B / 8) (fun M _ => H.Hash M) H.sizes

/-- 2.1: the bits of each octet in the reverse order, and those after the last whole octet likewise. -/
def reverseOctets (X : Bits) : Vector Bool X.length :=
  ((Vector.ofFn fun i => (block 8 X i).reverse).flatten ++
    (first (X.length % 8) (X.drop (8 * (X.length / 8)))).reverse).cast (by omega)

/-- 2.1: a function of FIPS 202, which begins an octet with its least significant bit. -/
def ofFips202 (B L : Nat) (f : Bits → Vector Bool (8 * L)) (sizes : 0 < L ∧ L ≤ B ∧ B + L < 2 ^ B / 8 := by decide) :
    HashFunction :=
  ⟨B, L, fun M _ => (reverseOctets (f (reverseOctets M))).cast (by simp), sizes⟩

end HashFunction

/-- 2.3: `SHA-x`. -/
def SHA1 : HashFunction := { B := 64, L := 20, Hash := @Fips180.SHA1 }
def SHA224 : HashFunction := { B := 64, L := 28, Hash := @Fips180.SHA224 }
def SHA256 : HashFunction := { B := 64, L := 32, Hash := @Fips180.SHA256 }
def SHA384 : HashFunction := { B := 128, L := 48, Hash := @Fips180.SHA384 }
def SHA512 : HashFunction := { B := 128, L := 64, Hash := @Fips180.SHA512 }
def SHA512_224 : HashFunction := { B := 128, L := 28, Hash := @Fips180.SHA512_224 }
def SHA512_256 : HashFunction := { B := 128, L := 32, Hash := @Fips180.SHA512_256 }
def SHA3_224 : HashFunction := .ofFips202 Fips202.SHA3_224.B 28 Fips202.SHA3_224
def SHA3_256 : HashFunction := .ofFips202 Fips202.SHA3_256.B 32 Fips202.SHA3_256
def SHA3_384 : HashFunction := .ofFips202 Fips202.SHA3_384.B 48 Fips202.SHA3_384
def SHA3_512 : HashFunction := .ofFips202 Fips202.SHA3_512.B 64 Fips202.SHA3_512

/-- 6.4, and 5.4 (b): the XOFs in the place of a hash function. -/
def SHAKE128 : HashFunction := .ofFips202 168 32 (Fips202.SHAKE128 · 256)
def SHAKE256 : HashFunction := .ofFips202 136 64 (Fips202.SHAKE256 · 512)

/-! ## B Generation of other quantities -/

/-- B.1, entered at step 3: the values `i` and `y₂` at step 8. -/
def inverse.repeat (i j : Nat) (y₂ y₁ : Int) (_h : 0 < j := by bound) : Nat × Int :=
  -- 3.
  let quotient := i / j
  -- 4.
  let remainder := i - j * quotient
  -- 5.
  let y := y₂ - y₁ * quotient
  -- 6., 7.
  if h : remainder > 0 then inverse.repeat j remainder y₁ y else (j, y₁)
termination_by j
decreasing_by have := Nat.mod_lt i ‹0 < j›; rw [Nat.mod_def] at this; exact this

/-- B.1. -/
def inverse (z a : Nat) : Option Nat :=
  -- 1.
  if h : ¬(0 < a ∧ 0 < z ∧ z < a) then none else
  have : NeZero a := ⟨by omega⟩
  -- 2.
  let (i, y₂) := inverse.repeat (i := a) (j := z) (y₂ := 0) (y₁ := 1)
  -- 8.
  if i ≠ 1 then none else
  -- 9.
  some (y₂ mod a)

/-- B.2.1. -/
def bitStringToInteger (b : Bits) : Nat :=
  -- 1., 2., 3.
  natOfBitsMsb b

/-- B.2.2. -/
def integerToBitString (n C : Nat) (h : C < 2 ^ n := by bound) : Vector Bool n :=
  -- 1., 2., 3.
  bitsMsb (.ofNatLT C h)

/-- B.2.3. -/
def integerToOctetString (C L : Nat) (h : C < 256 ^ L := by bound) : Vector Byte L :=
  -- 1., 2., 3.
  bytesBE (.ofNatLT C (by rw [Nat.pow_mul]; exact h))

/-- B.2.4: the length `L` for the modulus `N`. -/
def octetLength (N : Nat) : Nat := ceilDiv (len N) 8

theorem lt_pow_octetLength {C N : Nat} (h : C ≤ N) : C < 256 ^ octetLength N := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (le_ceilDiv_mul (len N) 8)
  have := lt_two_pow_len N
  rw [octetLength, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm]; omega

/-- B.2.4. -/
def bitStringToOctetString (b : Bits) (N : Nat) [NeZero N] : Vector Byte (octetLength N) :=
  let n := b.length
  let b : Vector Bool (len N) :=
    -- 1a.
    if h : n < len N then (zeros (len N - n) ++ first n b).cast (by omega)
    -- 1b.
    else first (len N) b
  -- 2.
  let C := bitStringToInteger b
  -- 3.
  let C : Fin (N + 1) := if h : C > N then (C mod N).castSucc else ⟨C, by omega⟩
  -- 4., 5., 6.
  integerToOctetString C (octetLength N) (lt_pow_octetLength (by omega))

/-! ### B.4, B.5 Squares and the Jacobi symbol -/

/-- B.4: step 5.2. -/
def perfectSquare.next (C : Nat) (X : Rat) : Rat :=
  -- 5.1., 5.2.
  (X ^ 2 + C) / (2 * X)

private theorem next_lt (C : Nat) (X : Rat) (h : 1 + C ≤ X ^ 2) :
    (perfectSquare.next C X ^ 2 - C).floor.toNat < (X ^ 2 - C).floor.toNat := by
  have hC : (0 : Rat) ≤ C := Rat.natCast_nonneg
  have hX : X ≠ 0 := by rintro rfl; grind
  have e : 4 * (perfectSquare.next C X ^ 2 - C) = (X ^ 2 - C) * (1 - C * (X ^ 2)⁻¹) := by
    unfold perfectSquare.next; grind
  have : 0 ≤ (X ^ 2 - C) * (C * (X ^ 2)⁻¹) :=
    Rat.mul_nonneg (by grind) (Rat.mul_nonneg hC (Rat.le_of_lt (Rat.inv_pos.2 (by grind))))
  have h1 : 1 ≤ (X ^ 2 - C).floor := Rat.le_floor_iff.2 (by grind)
  have h2 := Rat.lt_floor_add_one (X ^ 2 - C)
  have h3 : ((1 : Int) : Rat) ≤ (X ^ 2 - C).floor := Rat.intCast_le_intCast.2 h1
  have : (perfectSquare.next C X ^ 2 - C).floor < (X ^ 2 - C).floor := Rat.floor_lt_iff.2 (by grind)
  omega

/-- B.4, entered at the condition of step 5. -/
def perfectSquare.until (C m : Nat) (X : Rat) : Rat :=
  if X ^ 2 < 2 ^ m + C then X else perfectSquare.until C m (next C X)
termination_by (X ^ 2 - C).floor.toNat
decreasing_by
  have : (1 : Rat) ≤ 2 ^ m := by exact_mod_cast Nat.one_le_two_pow
  exact next_lt C X (by grind)

/-- B.4. -/
def perfectSquare.m (C : Nat) : Nat :=
  -- 1.
  let n := len C
  -- 2.
  ceilDiv n 2

open perfectSquare in
/-- B.4. -/
def perfectSquare (C X₀ : Nat)
    -- 3., 4.
    (_h : 2 ^ m C > X₀ ∧ 2 * X₀ ≥ 2 ^ m C := by bound) : Bool :=
  let X := «until» C (m C) (next C X₀)
  -- 6., 7.
  C = X.floor ^ 2

open Sp800186 (factorTwos)

private theorem factorTwos_spec (k : Nat) (h : k ≠ 0) : (factorTwos k).1 % 2 = 1 ∧ (factorTwos k).1 ≤ k := by
  fun_induction factorTwos k <;> grind

/-- B.5. -/
def Jacobi (a : Int) (n : Nat) (odd : n % 2 = 1 := by bound) : Int :=
  have : NeZero n := ⟨by omega⟩
  -- 1.
  let a := a mod n
  -- 2.
  if a.val = 1 ∨ n = 1 then 1 else
  -- 3.
  if h : a.val = 0 then 0 else
  -- 4.
  let a₁ := (factorTwos a).1
  let e := (factorTwos a).2
  -- 5.
  let s : Int := if e % 2 = 0 then 1 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
  -- 6.
  let s := if n % 4 = 3 ∧ a₁ % 4 = 3 then -s else s
  -- 7.
  let n₁ := n % a₁
  -- 8.
  s * Jacobi n₁ a₁ (factorTwos_spec a h).1
termination_by n
decreasing_by exact Nat.lt_of_le_of_lt (factorTwos_spec _ ‹_›).2 (Fin.isLt _)

/-! ### B.7, B.8 Trial division and sieves -/

/-- B.8: entry `i` stands for `Y₀ + i`. -/
def sieve (base : List Positive) (Y₀ J : Nat) : Vector Bool (J + 1) := Id.run do
  -- 2.
  let mut array := zeros (J + 1)
  for p in base do
    -- 1.
    let S := Y₀ % p
    -- 3.
    if S = 0 then array := array.set 0 1
    for k in List.finRange (J / p + 1) do
      if h : p - S + k * p ≤ J then array := array.set (p - S + k * p) 1
  -- 4.
  return array

/-- B.8: entry `i` stands for `Y₀ + i h`. -/
def sieveProgression (base : List Positive) (Y₀ h J : Nat) : Vector Bool (J + 1) := Id.run do
  -- 1.
  let mut array := zeros (J + 1)
  for p in base do
    -- 2.
    let S := Y₀ % p
    -- 3.
    let T := h % p
    let some T' := inverse T p | continue
    let r := ((-S * T') mod p).val
    -- 4.
    for k in List.finRange (J / p + 1) do
      if h : r + k * p ≤ J then array := array.set (r + k * p) 1
  -- 5.
  return array

/-- B.7: the primes up to `L`. Those up to `√L` sieve the numbers above `√L`. -/
def primesUpTo (L : Nat) : List Positive :=
  if L < 2 then [] else
    let base := primesUpTo L.sqrt
    let array := sieve base (L.sqrt + 1) (L - (L.sqrt + 1))
    base ++ ((List.finRange (L - (L.sqrt + 1) + 1)).filter (array[·] = 0)).map fun i => ⟨L.sqrt + 1 + i, by omega⟩
termination_by L
decreasing_by
  refine Nat.lt_of_not_le fun h => ?_
  have := Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le L); have := Nat.mul_le_mul_right L (show 2 ≤ L by omega); omega

/-- B.7. -/
def trialDivision (c : Nat) : Bool :=
  -- 1.
  let table := primesUpTo c.sqrt
  -- 2.
  if ∃ p ∈ table, p.val ∣ c then false
  -- 3.
  else true

/-! ### B.3 Probabilistic primality tests -/

/-- B.3.1: the strings that the DRBG returns in a test of `w`. -/
abbrev Bases (w : Nat) := Nat → Vector Bool (len w)

/-- B.3.1, and B.3.2: `b` from the `j`-th string on, and the number of the next string. -/
def base (w : Nat) (DRBG : Bases w) (j : Nat) : IfEnds (Nat × Nat) :=
  -- 3., 4.1.
  let b := bitStringToInteger (DRBG j)
  -- 4.2.
  if b ≤ 1 ∨ b ≥ w - 1 then base w DRBG (j + 1) else some (b, j + 1)
partial_fixpoint

/-- B.3.1: whether the round with `b` reaches step 4.7. -/
def MillerRabin.round (w a m b : Nat) [NeZero w] : Bool := Id.run do
  -- 4.3.
  let mut z := powMod b m w
  -- 4.4.
  if z = 1 ∨ z = w - 1 then return true
  for _ in between 1 (a - 1) do
    -- 4.5.1.
    z := z ^ 2 % w
    -- 4.5.2.
    if z = w - 1 then return true
    -- 4.5.3.
    if z = 1 then break
  return false

/-- B.3.1. -/
def MillerRabin (w iterations : Nat) (DRBG : Bases w) (odd : w % 2 = 1 := by bound) : IfEnds Bool := do
  have : NeZero w := ⟨by omega⟩
  -- 1.
  let a := (factorTwos (w - 1)).2
  -- 2.
  let m := (w - 1) / 2 ^ a
  let mut j := 0
  for _ in between 1 iterations do
    let (b, next) ← base w DRBG j
    j := next
    -- 4.6., 4.7.
    if ¬MillerRabin.round w a m b then return false
  -- 5.
  return true

/-- B.3.2. -/
inductive Status
  | probablyPrime | compositeWithFactor (g : Nat) | compositeNotPrimePower
  deriving DecidableEq

/-- B.3.2: the result of the round with `b`, and `probablyPrime` if it reaches step 4.15. -/
def EnhancedMillerRabin.round (w a m b : Nat) [NeZero w] : Status := Id.run do
  -- 4.3.
  let g := b.gcd w
  -- 4.4.
  if g > 1 then return .compositeWithFactor g
  -- 4.5.
  let mut z := powMod b m w
  -- 4.6.
  if z = 1 ∨ z = w - 1 then return .probablyPrime
  let mut x := z
  for _ in between 1 (a - 1) do
    -- 4.7.1.
    x := z
    -- 4.7.2.
    z := x ^ 2 % w
    -- 4.7.3.
    if z = w - 1 then return .probablyPrime
    -- 4.7.4.
    if z = 1 then break
  if z ≠ 1 then
    -- 4.8.
    x := z
    -- 4.9.
    z := x ^ 2 % w
    -- 4.10., 4.11.
    if z ≠ 1 then x := z
  -- 4.12.
  let g := Int.gcd (x - 1) w
  -- 4.13.
  if g > 1 then return .compositeWithFactor g
  -- 4.14.
  return .compositeNotPrimePower

/-- B.3.2. -/
def EnhancedMillerRabin (w iterations : Nat) (DRBG : Bases w) (odd : w % 2 = 1 := by bound) : IfEnds Status := do
  have : NeZero w := ⟨by omega⟩
  -- 1.
  let a := (factorTwos (w - 1)).2
  -- 2.
  let m := (w - 1) / 2 ^ a
  let mut j := 0
  for _ in between 1 iterations do
    -- 3., 4.1., 4.2.
    let (b, next) ← base w DRBG j
    j := next
    let status := EnhancedMillerRabin.round w a m b
    -- 4.15.
    if status ≠ .probablyPrime then return status
  -- 5.
  return .probablyPrime

/-- B.3.3: term `i` of the sequence `5, -7, 9, -11, …`. -/
def Lucas.sequence (i : Nat) : Int := (-1) ^ i * (5 + 2 * i)

private theorem Jacobi_sequence {C i : Nat} (odd : C % 2 = 1) (h : 1 < C) (e : 5 + 2 * i = 3 * C) :
    Jacobi (Lucas.sequence i) C = 0 := by
  have : Lucas.sequence i % C = 0 := by
    rw [Lucas.sequence, show (5 + 2 * i : Int) = 3 * C by omega, ← Int.mul_assoc, Int.mul_emod_left]
  rw [Jacobi]; simp [Standards.mod, this]; omega

/-- B.3.3: `D` from term `i` on, and `none` for COMPOSITE. -/
def Lucas.find (C i : Nat) (h : C % 2 = 1 ∧ 1 < C ∧ 5 + 2 * i ≤ 3 * C := by bound) : Option Int :=
  -- 2.
  let D := sequence i
  if Jacobi D C = -1 ∧ Int.gcd C ((1 - D) / 4) = 1 then some D
  else if h0 : Jacobi D C = 0 then none
  else find C (i + 1) (by have := mt (Jacobi_sequence h.1 h.2.1) h0; omega)
termination_by 3 * C - 2 * i

/-- B.3.3: `A/2 mod C`, in the two ways of the last paragraph. -/
def Lucas.half (A : Int) (C : Nat) [NeZero C] : Int := ((if A % 2 = 0 then A / 2 else (A + C) / 2) mod C).val
def Lucas.half' (A : Int) (C : Nat) [NeZero C] : Int := ((A * ((C + 1) / 2)) mod C).val

private theorem perfectSquare_one : perfectSquare 1 1 (by decide) := by
  rw [perfectSquare, perfectSquare.until]; decide +kernel

open Lucas in
/-- B.3.3. -/
def Lucas (C : Nat) (odd : C % 2 = 1 := by bound) : Bool := Id.run do
  have : NeZero C := ⟨by omega⟩
  have : 2 ^ perfectSquare.m C = 2 * 2 ^ (perfectSquare.m C - 1) := by
    rw [← Nat.pow_succ']; congr; simp [perfectSquare.m, len, ceilDiv]; split <;> omega
  have := Nat.two_pow_pos (perfectSquare.m C - 1)
  -- 1.
  if h : perfectSquare C (2 ^ (perfectSquare.m C - 1)) then return false else
  have : C ≠ 1 := by rintro rfl; exact h perfectSquare_one
  let some D := find C 0 | return false
  -- 3.
  let K := C + 1
  -- 4.
  let r := K.log2
  -- 5.
  let mut (U, V) : Int × Int := (1, 1)
  for i in (List.finRange r).reverse do
    -- 6.1.
    let Utemp : Int := ((U * V) mod C).val
    -- 6.2.
    let Vtemp := half (V ^ 2 + D * U ^ 2) C
    if K.testBit i then
      -- 6.3.1.
      U := half (Utemp + Vtemp) C
      -- 6.3.2.
      V := half (Vtemp + D * Utemp) C
    else
      -- 6.3.3.
      U := Utemp
      -- 6.3.4.
      V := Vtemp
  -- 7.
  return U = 0

/-- B.3: one use of a test. Each use has its own, since it draws new bases. -/
abbrev Test := Nat → IfEnds Bool

/-- B.3: the options. `limit` is the limit `L` of the trial division, if there is one. -/
structure Testing where
  limit : Option {L : Nat // 10 ^ 3 ≤ L ∧ L ≤ 10 ^ 5}
  enhanced : Bool
  iterations : Nat
  lucas : Bool

/-- B.3. -/
def Testing.test (T : Testing) (DRBG : (w : Nat) → Bases w) : Test := fun w => do
  if odd : ¬w % 2 = 1 then return false else
  if let some L := T.limit then
    if ∃ p ∈ primesUpTo L, p.val ∣ w ∧ p.val ≠ w then return false
  let passed ←
    if T.enhanced then (decide <| · = .probablyPrime) <$> EnhancedMillerRabin w T.iterations (DRBG w)
    else MillerRabin w T.iterations (DRBG w)
  return passed && (!T.lucas || Lucas w)

/-- Table B.1: a row has the lengths of the auxiliary primes and of `p` and `q`. A cell has the `s` of the error
probability `2^-s` and the rounds for these two lengths. -/
def TableB1 : List ((Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((140, 1024), (100, 32, 4), (112, 38, 5)),
  ((170, 1536), (100, 27, 3), (128, 41, 4)),
  ((200, 2048), (100, 22, 2), (144, 44, 4))]

/-! ### B.6 Shawe-Taylor Random_Prime routine

A seed is a number of `seedlen` bits, which stands for its bit string. -/

/-- B.6: the hash function takes the seeds. -/
class Takes (H : HashFunction) (seedlen : Nat) : Prop where
  lt : seedlen < 2 ^ H.B

section
variable (H : HashFunction) {seedlen : Nat} [takes : Takes H seedlen]

/-- B.6. -/
def Hash (seed : BitVec seedlen) : Vector Bool H.hashlen := H.Hash (bitsMsb seed) (by simpa using takes.lt)

/-- B.6: `⌈length / hashlen⌉ - 1`. -/
def iterations (length : Nat) : Nat :=
  have : NeZero H.hashlen := ⟨by have := H.sizes; bound⟩
  ceilDiv length H.hashlen - 1

/-- B.6: the sum of steps 18 and 19, and of 26 and 27. -/
def hashSum (seed : BitVec seedlen) (iterations : Nat) : Nat := Id.run do
  let mut x := 0
  for i in between 0 iterations do
    x := x + bitStringToInteger (Hash H (seed + .ofNat _ i)) * 2 ^ (i * H.hashlen)
  return x

/-- B.6: `prime`, `prime_seed` and `prime_gen_counter`. -/
abbrev Prime (seedlen : Nat) := Positive × BitVec seedlen × Nat

/-- B.6, entered at step 5. -/
def ST_Random_Prime.short (length : Nat) (prime_seed : BitVec seedlen) (prime_gen_counter : Nat) :
    Option (Prime seedlen) :=
  -- 5.
  let c := bitStringToInteger (Hash H prime_seed ^^^ Hash H (prime_seed + 1))
  -- 6.
  let c := 2 ^ (length - 1) + c % 2 ^ (length - 1)
  -- 7.
  let c := 2 * (c / 2) + 1
  -- 8.
  let prime_gen_counter := prime_gen_counter + 1
  -- 9.
  let prime_seed := prime_seed + 2
  -- 10., 11.1., 11.2.
  if trialDivision c then some (⟨c, by omega⟩, prime_seed, prime_gen_counter) else
  -- 12.
  if prime_gen_counter > 4 * length then none else
  -- 13.
  short length prime_seed prime_gen_counter
termination_by 4 * length - prime_gen_counter

/-- B.6, entered at step 23. -/
def ST_Random_Prime.long (length : Nat) (c₀ : Positive) (old_counter t : Nat) (prime_seed : BitVec seedlen)
    (prime_gen_counter : Nat) : Option (Prime seedlen) :=
  let iterations := iterations H length
  -- 23.
  let t := if 2 * t * c₀ + 1 > 2 ^ length then ceilDiv (2 ^ (length - 1)) (2 * c₀) else t
  -- 24.
  let c : Positive := ⟨2 * t * c₀ + 1, by omega⟩
  -- 25.
  let prime_gen_counter := prime_gen_counter + 1
  -- 26., 27.
  let a := hashSum H prime_seed iterations
  -- 28.
  let prime_seed := prime_seed + .ofNat _ iterations + 1
  -- 29.
  let a := 2 + a % (c - 3)
  -- 30.
  let z := powMod a (2 * t) c
  -- 31.1., 31.2.
  if 1 = Int.gcd (z - 1) c ∧ 1 = powMod z c₀ c then some (c, prime_seed, prime_gen_counter) else
  -- 32.
  if prime_gen_counter ≥ 4 * length + old_counter then none else
  -- 33., 34.
  long length c₀ old_counter (t + 1) prime_seed prime_gen_counter
termination_by 4 * length + old_counter - prime_gen_counter

open ST_Random_Prime in
/-- B.6. -/
def ST_Random_Prime (length : Nat) (input_seed : BitVec seedlen) : Option (Prime seedlen) :=
  -- 1.
  if length < 2 then none else
  -- 2., 3., 4.
  if ¬length ≥ 33 then short H length (prime_seed := input_seed) (prime_gen_counter := 0) else do
  -- 14., 15.
  let (c₀, prime_seed, prime_gen_counter) ← ST_Random_Prime (ceilDiv length 2 + 1) input_seed
  -- 16.
  let iterations := iterations H length
  -- 17.
  let old_counter := prime_gen_counter
  -- 18., 19.
  let x := hashSum H prime_seed iterations
  -- 20.
  let prime_seed := prime_seed + .ofNat _ iterations + 1
  -- 21.
  let x := 2 ^ (length - 1) + x % 2 ^ (length - 1)
  -- 22.
  let t := ceilDiv x (2 * c₀)
  long H length c₀ old_counter t prime_seed prime_gen_counter
termination_by length
decreasing_by unfold ceilDiv; omega

end

/-! ### B.9, B.10 Prime factors of an RSA modulus -/

/-- B.10: `⌊√2 · 2^(L - 1)⌋`. Since `√2 · 2^(L - 1)` is irrational, `x` is less than it if and only if `x ≤ floorRoot L`. -/
def floorRoot (L : Nat) : Nat := (2 * (2 ^ (L - 1)) ^ 2).sqrt

/-- A.1.1: `√2 · 2^(L - 1) ≤ x ≤ 2^L - 1`. -/
abbrev InRange (L x : Nat) : Prop := floorRoot L < x ∧ x ≤ 2 ^ L - 1

/-- A.1.3: the optional parameters `a`, `b` and `c`. -/
abbrev Residue := Option {c : Nat // c ∈ [1, 3, 5, 7]}

/-- Table A.1: the bound that the length of an auxiliary prime exceeds, and the greatest sums of two lengths. -/
structure Lengths where
  (min probable provable : Nat)

def TableA1 (nlen : Nat) (c : Residue := none) : Lengths :=
  let row : Lengths :=
    if nlen ≤ 3071 then ⟨140, 1007, 494⟩ else if nlen ≤ 4095 then ⟨170, 1518, 750⟩ else ⟨200, 2030, 1005⟩
  if c.isSome then {row with probable := row.probable - 3} else row

def Lengths.Probable (T : Lengths) (N₁ N₂ : Nat) : Prop := N₁ > T.min ∧ N₂ > T.min ∧ N₁ + N₂ ≤ T.probable
def Lengths.Provable (T : Lengths) (N₁ N₂ : Nat) : Prop := N₁ > T.min ∧ N₂ > T.min ∧ N₁ + N₂ ≤ T.provable

/-- B.9: how steps 6 to 11 end. -/
inductive Scan
  | toStep3 | failure | success (Y : Nat)

/-- B.9, entered at step 6, where `test i` serves turn `i`. -/
def probablePrimeFactor.scan (test : Nat → Test) (r₁ r₂ nlen e : Nat) (c : Residue) (Y i : Nat) : IfEnds Scan := do
  -- 6.
  if Y ≥ 2 ^ (nlen / 2) then return .toStep3
  if (Y - 1).gcd e = 1 then
    -- 7.1., 7.2., 7.3.
    if ← test i Y then return .success Y
  -- 8.
  let i := i + 1
  -- 9.
  if i ≥ 20 * (nlen / 2) then return .failure else
  -- 10.
  let Y := if c.isSome then Y + 8 * r₁ * r₂ else Y + 2 * r₁ * r₂
  -- 11.
  scan test r₁ r₂ nlen e c Y i
termination_by 20 * (nlen / 2) - i

/-- B.9: a number that step 3 generates, and the tests of the candidates that follow it. -/
structure Start (nlen : Nat) where
  X : {X : Nat // InRange (nlen / 2) X}
  test : Nat → Test

abbrev Starts (nlen : Nat) := Nat → Start nlen

/-- B.9, entered at step 3 with the `j`-th number. -/
def probablePrimeFactor.search (r₁ r₂ : Positive) (nlen e : Nat) (c : Residue) (R : Int) (starts : Starts nlen)
    (j : Nat) : IfEnds (Option (Nat × Nat)) := do
  -- 3.
  let X := (starts j).X.val
  -- 4.
  let Y := X + ((R - X) mod (2 * r₁ * r₂)).val
  -- 4.1.
  let some Y := (match c with
    | none => some Y
    | some c => [Y, Y + 2 * r₁ * r₂, Y + 4 * r₁ * r₂, Y + 6 * r₁ * r₂].find? (· % 8 = c)) | return none
  -- 5.
  match ← scan (starts j).test r₁ r₂ nlen e c Y (i := 0) with
  | .toStep3 => search r₁ r₂ nlen e c R starts (j + 1)
  | .failure => return none
  | .success Y => return some (Y, X)
partial_fixpoint

/-- B.9: `private_prime_factor` and `X`. -/
def probablePrimeFactor (r₁ r₂ : Positive) (nlen e : Nat) (c : Residue) (starts : Starts nlen) :
    IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if (2 * r₁.val).gcd r₂ ≠ 1 then return none
  -- 2.
  let (some u, some v) := (inverse (r₂ % (2 * r₁)) (2 * r₁), inverse (2 * r₁ % r₂) r₂) | return none
  let R : Int := u * r₂ - v * (2 * r₁)
  probablePrimeFactor.search r₁ r₂ nlen e c R starts 0

section
variable (H : HashFunction) {seedlen : Nat} [Takes H seedlen]

/-- B.10, entered at step 16: `p` and `pseed`. -/
def Provable_Prime_Construction.search (L e : Nat) (p₀ p₁ p₂ : Positive) (y t : Nat) (pseed : BitVec seedlen)
    (pgen_counter : Nat) : Option (Nat × BitVec seedlen) := Id.run do
  let iterations := iterations H L
  let mut pseed := pseed
  -- 16.
  let t := if 2 * (t * p₂ - y) * p₀ * p₁ + 1 > 2 ^ L then
    ceilDiv (2 * y * p₀ * p₁ + floorRoot L) (2 * p₀ * p₁ * p₂) else t
  -- 17.
  let p : Positive := ⟨2 * (t * p₂ - y) * p₀ * p₁ + 1, by omega⟩
  -- 18.
  let pgen_counter := pgen_counter + 1
  if (p.val - 1).gcd e = 1 then
    -- 19.1., 19.2.
    let a := hashSum H pseed iterations
    -- 19.3.
    pseed := pseed + .ofNat _ iterations + 1
    -- 19.4.
    let a := 2 + a % (p - 3)
    -- 19.5.
    let z := powMod a (2 * (t * p₂ - y) * p₁) p
    -- 19.6.
    if 1 = Int.gcd (z - 1) p ∧ 1 = powMod z p₀ p then return some (p, pseed)
  -- 20.
  if pgen_counter ≥ 5 * L then return none else
  -- 21., 22.
  search L e p₀ p₁ p₂ y (t + 1) pseed pgen_counter
termination_by 5 * L - pgen_counter

/-- B.10: an auxiliary prime, or 1, and the next seed. -/
def Provable_Prime_Construction.auxiliary (N : Nat) (seed : BitVec seedlen) : Option (Positive × BitVec seedlen) :=
  -- 2.1., 2.2., 4.1., 4.2.
  if N = 1 then some (⟨1, by omega⟩, seed) else do
  -- 3.1., 3.2., 5.1., 5.2.
  let (p, seed, _) ← ST_Random_Prime H N seed
  return (p, seed)

/-- B.10, entered at step 2: `p`, `p₁`, `p₂` and `pseed`. -/
def Provable_Prime_Construction.construct (L N₁ N₂ : Nat) (firstseed : BitVec seedlen) (e : Nat) :
    Option (Nat × Nat × Nat × BitVec seedlen) := do
  let (p₁, p2seed) ← auxiliary H N₁ firstseed
  let (p₂, p0seed) ← auxiliary H N₂ p2seed
  -- 6.
  let (p₀, pseed, _) ← ST_Random_Prime H (ceilDiv L 2 + 1) p0seed
  -- 7.
  if (p₀.val * p₁).gcd p₂ ≠ 1 then none else
  -- 8.
  let iterations := iterations H L
  -- 9.
  let pgen_counter := 0
  -- 10., 11.
  let x := hashSum H pseed iterations
  -- 12.
  let pseed := pseed + .ofNat _ iterations + 1
  -- 13.
  let x := floorRoot L + x % (2 ^ L - floorRoot L)
  -- 14.
  let y ← if p₂.val = 1 then some 1 else inverse (p₀ * p₁ % p₂) p₂
  -- 15.
  let t := ceilDiv (2 * y * p₀ * p₁ + x) (2 * p₀ * p₁ * p₂)
  let (p, pseed) ← search H L e p₀ p₁ p₂ y t pseed pgen_counter
  return (p, p₁, p₂, pseed)

/-- B.10: the acceptable lengths. -/
def Provable_Prime_Construction.acceptable (L N₁ N₂ : Nat) : Bool :=
  let T := TableA1 (2 * L)
  2 * L ≥ 2048 ∧ (N₁ = 1 ∨ N₁ > T.min) ∧ (N₂ = 1 ∨ N₂ > T.min) ∧ N₁ + N₂ ≤ T.provable

open Provable_Prime_Construction in
/-- B.10. -/
def Provable_Prime_Construction (L N₁ N₂ : Nat) (firstseed : BitVec seedlen) (e : Nat) :
    Option (Nat × Nat × Nat × BitVec seedlen) :=
  -- 1.
  if ¬acceptable L N₁ N₂ then none else construct H L N₁ N₂ firstseed e

end

/-! ## A.1 IFC key pair generation

`security_strength` is an argument where a step computes with it, since SP 800-57 sets it. -/

/-- 5.1. -/
def validLength (nlen : Nat) : Bool := nlen % 2 = 0 ∧ nlen ≥ 2048

/-- A.1.1, 1 (b), and 5.4 (e). -/
def validExponent (e : Nat) : Bool := e % 2 = 1 ∧ 2 ^ 16 < e ∧ e < 2 ^ 256

/-- A.1.1: `|p - q| ≤ 2^(nlen/2 - 100)`. -/
def close (nlen p q : Nat) : Bool := (p - q : Int).natAbs ≤ 2 ^ (nlen / 2 - 100)

/-- A.1.1: the criteria on numbers. -/
def criteria (nlen e p q d : Nat) : Bool :=
  -- 1b.
  validExponent e ∧
  -- 2a.
  ((p - 1).gcd e = 1 ∧ (q - 1).gcd e = 1) ∧
  -- 2b., 2c.
  InRange (nlen / 2) p ∧ InRange (nlen / 2) q ∧
  -- 2d.
  ¬close nlen p q ∧
  -- 3a.
  (2 ^ (nlen / 2) < d ∧ d < (p - 1).lcm (q - 1)) ∧
  -- 3b.
  e * d % (p - 1).lcm (q - 1) = 1

/-- A.1.1, 3: `d`, and `none` if new values have to be determined. -/
def privateExponent (nlen e p q : Nat) : Option Nat := do
  let d ← inverse e ((p - 1).lcm (q - 1))
  if d ≤ 2 ^ (nlen / 2) then none else d

/-- A.1.1, B: `p₁` and `p₂` are auxiliary primes of `p`. -/
def Auxiliary (p p₁ p₂ : Nat) : Prop := IsPrime p₁ ∧ IsPrime p₂ ∧ p₁ ∣ p - 1 ∧ p₂ ∣ p + 1

/-- 5.1, and 5.4 (a), (d): an RSA key pair with the prime factors `p` and `q`. -/
def KeyPair (nlen n e d p q : Nat) : Prop :=
  validLength nlen ∧ IsPrime p ∧ IsPrime q ∧ n = p * q ∧ criteria nlen e p q d

/-- A.1.2.1. -/
def getSeed (nlen security_strength : Nat) {seedlen : Nat} (DRBG : BitVec seedlen)
    -- 2.
    (_h : seedlen ≥ 2 * security_strength := by bound) : Option (BitVec seedlen) :=
  -- 1.
  if ¬validLength nlen then none else
  -- 3., 4.
  some DRBG

section
variable (H : HashFunction) {seedlen : Nat} [Takes H seedlen]

omit [Takes H seedlen] in
/-- 5.1: what no step of A.1.2.2, A.1.4 or A.1.5 checks. -/
abbrev Suits (nlen security_strength : Nat) : Prop := nlen % 2 = 0 ∧ H.hashlen ≥ security_strength

/-- A.1.2.2, and A.1.4: `q`, entered at step 7. -/
def provableQ (nlen e N₁ N₂ p : Nat) (working_seed : BitVec seedlen) : IfEnds (Option Nat) :=
  -- 7.1.
  match Provable_Prime_Construction H (nlen / 2) N₁ N₂ working_seed e with
  | none => some none
  | some (q, _, _, qseed) =>
    -- 7.2.
    let working_seed := qseed
    -- 8.
    if close nlen p q then provableQ nlen e N₁ N₂ p working_seed else some (some q)
partial_fixpoint

/-- A.1.2.2. -/
def provablePrimes (nlen e security_strength : Nat) (seed : BitVec seedlen)
    (_h : Suits H nlen security_strength := by bound) : IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if nlen < 2048 then return none
  -- 2.
  if ¬validExponent e then return none
  -- 3., 4.
  if seedlen < 2 * security_strength then return none
  -- 5.
  let working_seed := seed
  -- 6.1.
  let some (p, _, _, pseed) := Provable_Prime_Construction H (nlen / 2) 1 1 working_seed e | return none
  -- 6.2.
  let working_seed := pseed
  let some q ← provableQ H nlen e 1 1 p working_seed | return none
  -- 9., 10.
  return some (p, q)

end

/-- A.1.3: steps 4.3 and 5.3. -/
def adjust (a : Residue) (p : Nat) : Nat :=
  match a with
  | some a => p + ((a - p) mod 8).val
  | none => if p % 2 ≠ 1 then p + 1 else p

/-- A.1.3: a string that the DRBG returns for `p` or for `q`, after step 4.2.1 or 5.2.1, and the test of its number. -/
structure Candidate (nlen : Nat) where
  string : Vector Bool (nlen / 2)
  test : Test

abbrev Candidates (nlen : Nat) := Nat → Candidate nlen

/-- A.1.3, entered at step 4.2 with the `j`-th string. -/
def probableP (nlen e : Nat) (a : Residue) (DRBG : Candidates nlen) (i j : Nat) : IfEnds (Option Nat) := do
  -- 4.2., 4.2.1.
  let p := bitStringToInteger (DRBG j).string
  -- 4.3.
  let p := adjust a p
  -- 4.4.
  if p ≤ floorRoot (nlen / 2) then probableP nlen e a DRBG i (j + 1) else
  -- 4.5.1., 4.5.2.
  if ← (if (p - 1).gcd e = 1 then (DRBG j).test p else pure false) then return some p else
  -- 4.6.
  let i := i + 1
  -- 4.7.
  if i ≥ 5 * nlen then return none else probableP nlen e a DRBG i (j + 1)
partial_fixpoint

/-- A.1.3, entered at step 5.2 with the `j`-th string. -/
def probableQ (nlen e : Nat) (b : Residue) (p : Nat) (DRBG : Candidates nlen) (i j : Nat) : IfEnds (Option Nat) := do
  -- 5.2., 5.2.1.
  let q := bitStringToInteger (DRBG j).string
  -- 5.3.
  let q := adjust b q
  -- 5.4.
  if q ≤ floorRoot (nlen / 2) then probableQ nlen e b p DRBG i (j + 1) else
  -- 5.5.
  if close nlen p q then probableQ nlen e b p DRBG i (j + 1) else
  -- 5.6.1., 5.6.2.
  if ← (if (q - 1).gcd e = 1 then (DRBG j).test q else pure false) then return some q else
  -- 5.7.
  let i := i + 1
  -- 5.8.
  if i ≥ 10 * nlen then return none else probableQ nlen e b p DRBG i (j + 1)
partial_fixpoint

/-- A.1.3. -/
def probablePrimes (nlen e : Nat) (a b : Residue) (DRBGp DRBGq : Candidates nlen)
    (_even : nlen % 2 = 0 := by bound) : IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if nlen < 2048 then return none
  -- 2., 3.
  if ¬validExponent e then return none
  -- 4.1.
  let some p ← probableP nlen e a DRBGp (i := 0) 0 | return none
  -- 5.1.
  let some q ← probableQ nlen e b p DRBGq (i := 0) 0 | return none
  return some (p, q)

section
variable (H : HashFunction) {seedlen : Nat} [Takes H seedlen]

/-- A.1.4. -/
def provableWithProvable (nlen e security_strength : Nat) (seed : BitVec seedlen)
    (bitlen₁ bitlen₂ bitlen₃ bitlen₄ : Nat) (_h : Suits H nlen security_strength := by bound)
    (_lengths : (TableA1 nlen).Provable bitlen₁ bitlen₂ ∧ (TableA1 nlen).Provable bitlen₃ bitlen₄ := by bound) :
    IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if nlen < 2048 then return none
  -- 2.
  if ¬validExponent e then return none
  -- 3., 4.
  if seedlen < 2 * security_strength then return none
  -- 5.
  let working_seed := seed
  -- 6.1.
  let some (p, _, _, pseed) := Provable_Prime_Construction H (nlen / 2) bitlen₁ bitlen₂ working_seed e | return none
  -- 6.2.
  let working_seed := pseed
  -- 7.1., 7.2., 8.
  let some q ← provableQ H nlen e bitlen₃ bitlen₄ p working_seed | return none
  -- 9., 10.
  return some (p, q)

/-- A.1.5, entered at step 6 for the `j`-th time. -/
def probableWithProvable.q (nlen e : Nat) (b : Residue) (bitlen₃ bitlen₄ p Xp : Nat)
    (starts : Nat → Starts nlen) (prime_seed : BitVec seedlen) (j : Nat) : IfEnds (Option Nat) := do
  -- 6.1.
  let some (q₁, prime_seed, _) := ST_Random_Prime H bitlen₃ prime_seed | return none
  -- 6.2.
  let some (q₂, prime_seed, _) := ST_Random_Prime H bitlen₄ prime_seed | return none
  -- 6.3.
  let some (q, Xq) ← probablePrimeFactor q₁ q₂ nlen e b (starts j) | return none
  -- 7.
  if close nlen p q ∨ close nlen Xp Xq then
    probableWithProvable.q nlen e b bitlen₃ bitlen₄ p Xp starts prime_seed (j + 1)
  else return some q
partial_fixpoint

/-- A.1.5. -/
def probableWithProvable (nlen e security_strength : Nat) (seed : BitVec seedlen) (a b : Residue)
    (bitlen₁ bitlen₂ bitlen₃ bitlen₄ : Nat) (startsp : Starts nlen) (startsq : Nat → Starts nlen)
    (_h : Suits H nlen security_strength := by bound)
    (_lengths : (TableA1 nlen a).Probable bitlen₁ bitlen₂ ∧ (TableA1 nlen b).Probable bitlen₃ bitlen₄ := by bound) :
    IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if nlen < 2048 then return none
  -- 2.
  if ¬validExponent e then return none
  -- 3., 4.
  if seedlen < 2 * security_strength then return none
  -- 5.1.
  let some (p₁, prime_seed, _) := ST_Random_Prime H bitlen₁ seed | return none
  -- 5.2.
  let some (p₂, prime_seed, _) := ST_Random_Prime H bitlen₂ prime_seed | return none
  -- 5.3.
  let some (p, Xp) ← probablePrimeFactor p₁ p₂ nlen e a startsp | return none
  let some q ← probableWithProvable.q H nlen e b bitlen₃ bitlen₄ p Xp startsq prime_seed 0 | return none
  -- 8., 9.
  return some (p, q)

end

/-- A.1.6: an odd integer of `bitlen` bits. -/
abbrev OddOfLength (bitlen : Nat) := {X : Positive // X.val % 2 = 1 ∧ len X = bitlen}

/-- A.1.6: the first probable prime among `X, X + 2, …`, entered at turn `i`, which `test i` serves. -/
def firstPrime (test : Nat → Test) (X : Positive) (i : Nat) : IfEnds Positive := do
  if ← test i X then return X else firstPrime test ⟨X + 2, by omega⟩ (i + 1)
partial_fixpoint

/-- A.1.6: an integer that step 4.1 or 5.1 generates, and the tests of the search from it. -/
structure Search (bitlen : Nat) where
  X : OddOfLength bitlen
  test : Nat → Test

def Search.prime {bitlen : Nat} (S : Search bitlen) : IfEnds Positive := firstPrime S.test S.X 0

/-- A.1.6, entered at step 5 for the `j`-th time. -/
def probableWithProbable.q (nlen e : Nat) (b : Residue) {bitlen₃ bitlen₄ : Nat} (p Xp : Nat)
    (Xq₁ : Nat → Search bitlen₃) (Xq₂ : Nat → Search bitlen₄) (starts : Nat → Starts nlen) (j : Nat) :
    IfEnds (Option Nat) := do
  -- 5.1., 5.2.
  let q₁ ← (Xq₁ j).prime
  let q₂ ← (Xq₂ j).prime
  -- 5.3.
  let some (q, Xq) ← probablePrimeFactor q₁ q₂ nlen e b (starts j) | return none
  -- 6.
  if close nlen Xp Xq ∨ close nlen p q then
    probableWithProbable.q nlen e b p Xp Xq₁ Xq₂ starts (j + 1)
  else return some q
partial_fixpoint

/-- A.1.6. -/
def probableWithProbable (nlen e : Nat) (a b : Residue) {bitlen₁ bitlen₂ bitlen₃ bitlen₄ : Nat}
    (Xp₁ : Search bitlen₁) (Xp₂ : Search bitlen₂) (startsp : Starts nlen)
    (Xq₁ : Nat → Search bitlen₃) (Xq₂ : Nat → Search bitlen₄) (startsq : Nat → Starts nlen)
    (_even : nlen % 2 = 0 := by bound)
    (_lengths : (TableA1 nlen a).Probable bitlen₁ bitlen₂ ∧ (TableA1 nlen b).Probable bitlen₃ bitlen₄ := by bound) :
    IfEnds (Option (Nat × Nat)) := do
  -- 1.
  if nlen < 2048 then return none
  -- 2., 3.
  if ¬validExponent e then return none
  -- 4.1., 4.2.
  let p₁ ← Xp₁.prime
  let p₂ ← Xp₂.prime
  -- 4.3.
  let some (p, Xp) ← probablePrimeFactor p₁ p₂ nlen e a startsp | return none
  let some q ← probableWithProbable.q nlen e b p Xp Xq₁ Xq₂ startsq 0 | return none
  -- 7., 8.
  return some (p, q)

/-! ## 5.4 PKCS #1 -/

section
open Rfc8017

/-- 5.4.1. -/
def MGF_SHAKE128 : MGF := fun H maskLen => some (bytesOfBitsLsb (Fips202.SHAKE128 (bitsOfBytesLsb H) (8 * maskLen)))
def MGF_SHAKE256 : MGF := fun H maskLen => some (bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb H) (8 * maskLen)))

variable (H : HashFunction)

/-- 5.4 (g), for the signer. -/
def RSASSA_PSS_SIGN (MGF : MGF) (sLen : Nat) (K : PrivateKey) (M : Bytes) (salt : RBG sLen)
    (h : sLen ≤ H.L ∧ 8 + 2 * H.L < H.bytes.max := by bound) : Option (Vector Byte (k K.n)) :=
  Rfc8017.RSASSA_PSS_SIGN H.bytes MGF sLen K M salt (by bound)

/-- 5.4 (g): the recovered `DB`, by steps 2a to 2c of 8.1.2 and steps 5 and 7 to 9 of 9.1.2 in RFC 8017. -/
def recoveredDB (MGF : MGF) (P : PublicKey) (S : Bytes) : Option Bytes := do
  let emBits := modBits P.n - 1
  let emLen := ceilDiv emBits 8
  let EM ← I2OSP (← RSAVP1 P (OS2IP S)) emLen
  if h : emLen < H.L + 2 then none else
  let maskedDB := first (emLen - H.L - 1) EM.toList
  let dbMask ← MGF (first H.L (EM.toList.drop (emLen - H.L - 1))) (emLen - H.L - 1)
  return clearLeft (8 * emLen - emBits) (maskedDB ^^^ dbMask)

/-- 5.4 (g): the length of what follows the leftmost nonzero byte. -/
def actualSaltLength (DB : Bytes) : Option Nat :=
  match DB.dropWhile (· = 0x00) with
  | [] => none
  | _ :: salt => some salt.length

/-- 5.4 (g), for the verifier. -/
def RSASSA_PSS_VERIFY (MGF : MGF) (sLen : Nat) (P : PublicKey) (M S : Bytes)
    (h : 8 + H.L + sLen < H.bytes.max := by bound) : Bool :=
  Rfc8017.RSASSA_PSS_VERIFY H.bytes MGF sLen P M S h ∧
  ∃ actual ∈ recoveredDB H MGF P S >>= actualSaltLength, actual ≤ H.L

/-- 5.4 (h): the expected length of `DigestInfo`. -/
def expectedLength (id : X690.OID) : Option Nat :=
  (X690.encode (DigestInfo.mk ⟨id, some .null⟩ (.replicate H.L 0x00))).map (·.length)

/-- 5.4 (h): the two ways to extract `DigestInfo`, which has `tLen` bytes. -/
def extractRightmost (tLen : Nat) (EM : Bytes) : Option Bytes :=
  if tLen ≤ EM.length then some (EM.drop (EM.length - tLen)) else none

def extractAfterPadding (tLen : Nat) (EM : Bytes) : Option Bytes := do
  let 0x00 :: 0x01 :: rest := EM | none
  let 0x00 :: T := rest.dropWhile (· = 0xff) | none
  if T.length = tLen then T else none

/-- 5.4 (h): the recovered hash value. -/
def recoveredHash (extract : Nat → Bytes → Option Bytes) (id : X690.OID) (EM : Bytes) : Option Bytes := do
  let D : DigestInfo ← X690.decode (← extract (← expectedLength H id) EM)
  -- 1.
  if D.digestAlgorithm ≠ ⟨id, some .null⟩ then none else
  -- 2.
  if D.digest.length ≠ H.L then none else D.digest

end

/-! ## A.4 Random values mod n -/

/-- A.4.1. -/
def modularReduction (X : Bits) (n : Nat) (ε : Rat) (h : 2 ≤ n ∧ 0 ≤ ε := by bound) : Option (Interval n) :=
  have : NeZero (n - 1) := ⟨by omega⟩
  -- 1.
  let l := X.length
  let N := 2 ^ l
  let r := N % (n - 1)
  let ρ : Rat := r / (n - 1)
  if N < n then none else
  -- 2.
  if 2 * ρ * (1 - ρ) * (n - 1) > ε * N ∨ ε > 1 / 2 ^ 64 then none else
  -- 3.
  let x := bitStringToInteger X
  -- 4.
  let x := x mod (n - 1)
  -- 5., 6.
  some ⟨x + 1, by omega⟩

/-- A.4.2. -/
def discard (X : Bits) (n : Nat) : Option (Interval n) :=
  -- 1.
  let N := 2 ^ X.length
  -- 2.
  if h : n ≤ 1 ∨ n ≥ N then none else
  -- 3.
  let x := bitStringToInteger X
  -- 4.
  if h : ¬x ≤ n - 2 then none else
  -- 5., 6.
  some ⟨x + 1, by omega⟩

/-! ## 6.1, A.2, A.3 ECDSA parameters, keys and per-message secret numbers -/

/-- Table 1: the least security strength for a bit length of `n`. -/
def Table1 (N : Nat) : Option Nat :=
  if N < 224 then none else if N ≤ 255 then some 112 else if N ≤ 383 then some 128
  else if N ≤ 511 then some 192 else some 256

/-- Table A.2: the prime, and the required and the recommended output size. -/
def TableA2 : List (Nat × Nat × Nat) := open Sp800186 Rfc7748 in [
  (P224.p, 224, 224), (P256.p, 288, 352), (P384.p, 384, 384), (P521.p, 521, 521), (p25519, 252, 252),
  (p448, 446, 446)]

/-- A.2: a string of `l` bits from a DRBG, where `none` is its ERROR indication. -/
abbrev Returned (l : Nat) := Option (Vector Bool l)

private theorem two_le {n : Nat} (h : ¬len n < 224) : 2 ≤ n := by
  rcases n with _ | _ | n
  all_goals first | omega | exact absurd (by decide) h

private theorem nonneg (t : Nat) : (0 : Rat) ≤ 1 / 2 ^ t := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))

section
variable {K : Fq} (D : Domain K)

/-- A.2.1. -/
def keyPairExtraBits {l : Nat} (t : Nat) (returned_bits : Returned l) (_h : t ≥ 64 := by bound) :
    Option (Interval D.n × Point K) := do
  -- 1.
  let N := len D.n
  -- 2.
  if h : N < 224 then none else
  -- 3.
  let returned_bits ← returned_bits
  -- 4.
  let d ← modularReduction returned_bits D.n (1 / 2 ^ t) ⟨two_le h, nonneg t⟩
  -- 5.
  let Q := D.mul d D.G
  -- 6.
  return (d, Q)

/-- A.2.2. -/
def keyPairRejection (returned_bits : Returned (len D.n)) : Option (Interval D.n × Point K) := do
  -- 1.
  let N := len D.n
  -- 2.
  if N < 224 then none else
  -- 3.
  let returned_bits ← returned_bits
  -- 4.
  let d ← discard returned_bits D.n
  -- 5.
  let Q := D.mul d D.G
  -- 6.
  return (d, Q)

end

/-- A.3.1. -/
def secretExtraBits (n t : Nat) (returned_bits : Returned (len n + t)) : Option (Interval n) := do
  -- 1.
  let N := len n
  if h : N < 224 then none else
  -- 2.
  if t < 64 then none else
  -- 3.
  let returned_bits ← returned_bits
  -- 4., 5.
  modularReduction returned_bits n (1 / 2 ^ t) ⟨two_le h, nonneg t⟩

/-- A.3.2. -/
def secretRejection (n : Nat) (returned_bits : Returned (len n)) : Option (Interval n) := do
  -- 1.
  let N := len n
  if N < 224 then none else
  -- 2.
  let returned_bits ← returned_bits
  -- 3., 4.
  discard returned_bits n

section
open Rfc2104 (HMAC)
variable (Hash : HashFunction)

/-- A.3.3: `V` and `temp` after the inner loop. -/
def secretDeterministic.fill (nlen : Nat) (Key V : Vector Byte Hash.L) (temp : Bits) :
    Vector Byte Hash.L × {temp : Bits // nlen ≤ temp.length} :=
  have := Hash.sizes
  if h : temp.length < nlen then
    -- 4.2.1.
    let V := HMAC Hash.bytes Key V
    -- 4.2.2.
    fill nlen Key V (temp ++ bitsOfBytesMsb V)
  else (V, ⟨temp, by omega⟩)
termination_by nlen - temp.length
decreasing_by simp; omega

/-- A.3.3: the outer loop, entered with a `k` that is 0 or at least `n`. -/
def secretDeterministic.while (n nlen : Nat) (Key V : Vector Byte Hash.L)
    (h : Hash.B + Hash.L + 1 < Hash.bytes.max := by bound) : IfEnds (Interval n) :=
  -- 4.1.
  let (V, ⟨temp, _⟩) := fill Hash nlen Key V []
  -- 4.3.
  let k := bitStringToInteger (first nlen temp)
  -- 4.4., 5.
  if hk : 0 < k ∧ k < n then some ⟨k, by omega⟩ else
    -- 4.5.
    let Key := HMAC Hash.bytes Key (V.toList ++ [0x00])
    -- 4.6.
    let V := HMAC Hash.bytes Key V
    secretDeterministic.while n nlen Key V
partial_fixpoint

/-- A.3.3. -/
def secretDeterministic (n : Nat) [NeZero n] (d : Interval n) (H : Vector Bool Hash.hashlen)
    (h : Hash.B + Hash.L + 1 + 2 * octetLength n < Hash.bytes.max := by bound) : IfEnds (Interval n) := Id.run do
  -- 1.1.
  let d := integerToOctetString d (octetLength n) (lt_pow_octetLength (by omega))
  -- 1.2.
  let H := bitStringToOctetString H n
  -- 1.3.
  let seed_material := (d ++ H).toList
  -- 1.4.
  let mut Key : Vector Byte Hash.L := .replicate Hash.L 0x00
  -- 1.5.
  let mut V : Vector Byte Hash.L := .replicate Hash.L 0x01
  -- 1.6.
  Key := HMAC Hash.bytes Key (V.toList ++ [0x00] ++ seed_material)
  -- 1.7.
  V := HMAC Hash.bytes Key V
  -- 1.8.
  Key := HMAC Hash.bytes Key (V.toList ++ [0x01] ++ seed_material)
  -- 1.9.
  V := HMAC Hash.bytes Key V
  -- 2.
  let nlen := len n
  -- 3.
  return secretDeterministic.while Hash n nlen Key V

end

/-! ## 6.4 ECDSA digital signature generation and verification -/

namespace ECDSA
open Sp800186 (fieldElementToInteger)
variable {K : Fq} (D : Domain K)

/-- 6.4.1: the integer `e`. -/
def sign.e (n : Nat) (H : Bits) : Nat :=
  have := ceilLog2_le_len n
  -- 2a.
  let E : Bits := if h : len n ≥ H.length then H else first (ceilLog2 n) H
  -- 2b.
  bitStringToInteger E

/-- 6.4.1: the pair `(r, s)` for a given `k`. -/
def sign.pair (d : Interval D.n) (e : Nat) (k : Interval D.n) : Option (Nat × Nat) := do
  -- 4.
  let k' ← inverse k D.n
  -- 5.
  let R := D.mul k D.G
  -- 6.
  let (xR, _) ← R
  -- 7.
  let r₁ := fieldElementToInteger xR
  -- 8.
  let r := r₁ % D.n
  -- 9.
  let s := k' * (e + r * d) % D.n
  -- 10.
  return (r, s)

/-- 6.4.1, entered at step 3 with the `i`-th random number. -/
def sign.repeat (d : Interval D.n) (e : Nat) (k : Nat → Interval D.n) (i : Nat) : IfEnds (Option (Nat × Nat)) :=
  -- 3.
  match pair D d e (k i) with
  | none => some none
  | some (r, s) =>
    -- 11., 12.
    if r = 0 ∨ s = 0 then sign.repeat d e k (i + 1) else some (some (r, s))
partial_fixpoint

variable (Hash : HashFunction)

/-- 6.4.1, where `k 0, k 1, …` are the numbers that A.3.1 or A.3.2 returns. -/
def sign (M : Bits) (d : Interval D.n) (k : Nat → Interval D.n) (h : M.length < 2 ^ Hash.B := by bound) :
    IfEnds (Option (Nat × Nat)) :=
  -- 1.
  let H := Hash.Hash M
  sign.repeat D d (sign.e D.n H) k 0

/-- 6.4.1, with the procedure in 6.3.2. -/
def signDeterministic (M : Bits) (d : Interval D.n)
    (h : M.length < 2 ^ Hash.B ∧ Hash.B + Hash.L + 1 + 2 * octetLength D.n < Hash.bytes.max := by bound) :
    IfEnds (Option (Nat × Nat)) := do
  -- 1.
  let H := Hash.Hash M
  -- 3.
  let k ← secretDeterministic Hash D.n d H
  let some (r, s) := sign.pair D d (sign.e D.n H) k | return none
  -- 11., 12.
  return if r = 0 ∨ s = 0 then none else some (r, s)

/-- 6.4.2: the integer `e`. -/
def verify.e (n : Nat) (H : Bits) : Nat :=
  -- 3a.
  let E : Bits := if h : ceilLog2 n ≥ H.length then H else first (ceilLog2 n) H
  -- 3b.
  bitStringToInteger E

/-- 6.4.2. -/
def verify (M : Bits) (r s : Int) (Q : Point K) (h : M.length < 2 ^ Hash.B := by bound) : Bool := Id.run do
  -- 1.
  if ¬((1 ≤ r ∧ r ≤ D.n - 1) ∧ (1 ≤ s ∧ s ≤ D.n - 1)) then return false
  -- 2.
  let H := Hash.Hash M
  let e := verify.e D.n H
  -- 4.
  let some s' := inverse s.toNat D.n | return false
  -- 5.
  let u := (e * s') mod D.n
  let v := (r * s') mod D.n
  -- 6.
  let R₁ := D.add (D.mul u D.G) (D.mul v Q)
  -- 7.
  let some (xR, _) := R₁ | return false
  -- 8.
  let r₁ := fieldElementToInteger xR
  -- 9.
  return r = r₁ % D.n

end ECDSA

/-! ## 7 EdDSA -/

/-- 7.1: the two parameter sets. -/
inductive EdDSA
  | Ed25519 | Ed448
  deriving DecidableEq

namespace EdDSA
open Rfc7748 (p25519 p448)
open Rfc8032 (Context Equation dom2 dom4)
open Sp800186

/-- 7.1. -/
@[reducible] def p : EdDSA → Nat
  | Ed25519 => p25519
  | Ed448 => p448

instance (E : EdDSA) : NeZero E.p := ⟨by cases E <;> decide +kernel⟩

def D : (E : EdDSA) → EdwardsDomain E.p
  | Ed25519 => Edwards25519
  | Ed448 => Edwards448

instance (E : EdDSA) : NeZero E.D.n := ⟨by cases E <;> decide +kernel⟩

def c : EdDSA → Nat
  | Ed25519 => 3
  | Ed448 => 2

/-- 7.4: `b`, in octets and in bits. -/
@[reducible] def octets : EdDSA → Nat
  | Ed25519 => 32
  | Ed448 => 57

abbrev b (E : EdDSA) : Nat := 8 * E.octets

private theorem sizes (E : EdDSA) : 32 ≤ E.octets ∧ E.octets ≤ 57 ∧ E.p ≤ 2 ^ E.b ∧ E.D.n ≤ 2 ^ E.b := by
  cases E <;> decide +kernel

/-- 7.1: the functions on octet strings, with the output length of SHAKE256 in bits. -/
abbrev SHA512 := Fips180.SHA512.bytes
def SHAKE256 (x : Bytes) (d : Nat) : Vector Byte (d / 8) := Rfc8032.SHAKE256 x (d / 8)

variable (E : EdDSA)

abbrev Point := GF E.p × GF E.p

/-- 7.2. -/
def encode : E.Point → Vector Byte E.octets
  | (x, y) =>
    have := sizes E
    let h := y.bytesLE E.octets this.2.2.1
    h.set (E.octets - 1) (h[E.octets - 1] ||| BitVec.ofNat 8 (x.val % 2) <<< 7)

/-- 7.3: a square root of `u / v`. -/
def root : (E : EdDSA) → (u v : GF E.p) → Option (GF E.p)
  -- 2a.
  | Ed448, u, v => sqrtRatio3Mod4 u v
  -- 2b.
  | Ed25519, u, v => sqrtRatio5Mod8 u v

/-- 7.3. -/
def decode (s : Vector Byte E.octets) : Option E.Point := do
  -- 1.
  let n := natOfBytesLE s
  let x₀ := (n / 2 ^ (E.b - 1)) mod 2
  let y ← GF.ofNat? E.p (n % 2 ^ (E.b - 1))
  let u := y ^ 2 - 1
  let v := E.D.d * y ^ 2 - E.D.a
  let x ← selectRoot (← E.root u v) x₀
  -- 3.
  return (x, y)

/-- A.2.3: `H(d) = (h₀, h₁, …, h_(2b - 1))`. -/
def H : (E : EdDSA) → (d : Vector Byte E.octets) → Vector Bool (2 * E.b)
  -- 2.
  | Ed25519, d => first 512 (bitsOfBytesLsb (SHA512 d (by have := sizes Ed25519; bound)))
  | Ed448, d => first 912 (bitsOfBytesLsb (SHAKE256 d 912))

/-- A.2.3: the integer `s`. -/
def s (h : Vector Bool (2 * E.b)) : Nat := Id.run do
  have : 256 ≤ E.b := by have := sizes E; bound
  let mut hdigest1 := first E.b h.toList
  if E = Ed25519 then
    -- 3.1.
    for i in List.finRange 3 do hdigest1 := hdigest1.set i 0
    hdigest1 := hdigest1.set (E.b - 2) 1
    hdigest1 := hdigest1.set (E.b - 1) 0
  else
    -- 3.2.
    for i in List.finRange 2 do hdigest1 := hdigest1.set i 0
    hdigest1 := hdigest1.set (E.b - 9) 1
    for ⟨i, _⟩ in between (E.b - 8) (E.b - 1) do hdigest1 := hdigest1.set i 0
  -- 4.
  return natOfBytesLE (bytesOfBitsLsb hdigest1)

/-- A.2.3: the public key. -/
def publicKey (d : Vector Byte E.octets) : Vector Byte E.octets :=
  -- 5.
  E.encode (E.D.mul (E.s (E.H d)) E.D.G)

/-- A.2.3. -/
def keyPair (DRBG : RBG E.octets) : Option (Vector Byte E.octets × Vector Byte E.octets) := do
  -- 1.
  let d ← DRBG
  return (d, E.publicKey d)

/-- 7.6: `h_b || … || h_(2b - 1)`. -/
def hdigest2 (h : Vector Bool (2 * E.b)) : Vector Byte E.octets := bytesOfBitsLsb (first E.b (h.toList.drop E.b))

/-- 7.6: the little-endian encoding of `S`. -/
def encodeInteger (S : Fin E.D.n) : Vector Byte E.octets := GF.bytesLE E.octets S (sizes E).2.2.2

/-- 7.6: the messages that SHA-512 takes after `extra` octets. -/
abbrev Short (extra : Nat) (M : Bytes) : Prop := E = Ed25519 → extra + M.length < 2 ^ 125

private theorem octets_eq {E : EdDSA} (h : E = Ed25519) : E.octets = 32 := by rw [h, octets]

/-- 7.6. -/
def sign (M : Bytes) (d Q : Vector Byte E.octets) (context : Context := ⟨[], by decide⟩)
    (hM : E.Short 64 M := by bound) : Vector Byte (E.octets + E.octets) :=
  -- 1.
  let h := E.H d
  let hdigest2 := (E.hdigest2 h).toList
  let r := natOfBytesLE <|
    -- 2.1.
    if e : E = Ed25519 then SHA512 (hdigest2 ++ M) (by have := octets_eq e; have := hM e; bound)
    -- 2.2.
    else SHAKE256 (dom4 0 context ++ hdigest2 ++ M) 912
  -- 3.
  let R := E.encode (E.D.mul r E.D.G)
  let s := E.s h
  let digest := natOfBytesLE <|
    -- 4.1.
    if e : E = Ed25519 then SHA512 (R ++ Q ++ M) (by have := octets_eq e; have := hM e; bound)
    -- 4.2.
    else SHAKE256 (dom4 0 context ++ R ++ Q ++ M) 912
  -- 5.
  let S := E.encodeInteger ((r + digest * s) mod E.D.n)
  -- 6.
  R ++ S

/-- 7.7, and 7.8.2 with other names: the verification equation in its two forms. -/
def holds (equation : Equation) (t u : Nat) (R Q' : E.Point) : Bool :=
  match equation with
  | .multiplied => E.D.mul (2 ^ E.c * t) E.D.G = E.D.add (E.D.mul (2 ^ E.c) R) (E.D.mul (2 ^ E.c * u) Q')
  | .plain => E.D.mul t E.D.G = E.D.add R (E.D.mul u Q')

/-- 7.7. -/
def verify (equation : Equation) (M : Bytes) (signature : Vector Byte (E.octets + E.octets)) (Q : Vector Byte E.octets)
    (context : Context := ⟨[], by decide⟩) (hM : E.Short 64 M := by bound) : Bool := Id.run do
  -- 1.
  let R := first E.octets signature.toList
  let some R' := E.decode R | return false
  let t := natOfBytesLE (first E.octets (signature.toList.drop E.octets))
  if ¬t < E.D.n then return false
  let some Q' := E.decode Q | return false
  let u := natOfBytesLE <|
    -- 2.1.
    if e : E = Ed25519 then SHA512 (R ++ Q ++ M) (by have := octets_eq e; have := hM e; bound)
    -- 2.2.
    else SHAKE256 (dom4 0 context ++ R ++ Q ++ M) 912
  -- 3.
  return E.holds equation t u R' Q'

/-- 7.8.1: `h(M)`. -/
def prehash (M : Bytes) (hM : E.Short 0 M := by bound) : Vector Byte 64 :=
  -- 1.
  if e : E = Ed25519 then SHA512 M (by have := hM e; bound) else SHAKE256 M 512

private theorem length_dom2 (C : Context) : (dom2 1 C).length ≤ 289 := by
  have : (Rfc8032.ascii "SigEd25519 no Ed25519 collisions").length = 32 := by decide +kernel
  have : C.1.length ≤ 255 := C.2
  simp [dom2]; omega

/-- 7.8.1. -/
def signPrehash (M : Bytes) (d Q : Vector Byte E.octets) (context : Context := ⟨[], by decide⟩)
    (hM : E.Short 0 M := by bound) : Vector Byte (E.octets + E.octets) :=
  have := length_dom2 context
  have := sizes E
  let hM := E.prehash M
  -- 2.
  let h := E.H d
  let hdigest2 := (E.hdigest2 h).toList
  let r := natOfBytesLE <|
    -- 3.1.
    if E = Ed25519 then SHA512 (dom2 1 context ++ hdigest2 ++ hM) (by bound)
    -- 3.2.
    else SHAKE256 (dom4 1 context ++ hdigest2 ++ hM) 912
  -- 4.
  let R := E.encode (E.D.mul r E.D.G)
  let digest := natOfBytesLE <|
    -- 5.1.
    if E = Ed25519 then SHA512 (dom2 1 context ++ R ++ Q ++ hM) (by bound)
    -- 5.2.
    else SHAKE256 (dom4 1 context ++ R ++ Q ++ hM) 912
  -- 6.
  let S := E.encodeInteger ((r + digest * E.s h) mod E.D.n)
  -- 7.
  R ++ S

/-- 7.8.2. -/
def verifyPrehash (equation : Equation) (M : Bytes) (signature : Vector Byte (E.octets + E.octets))
    (Q : Vector Byte E.octets) (context : Context := ⟨[], by decide⟩) (hM : E.Short 0 M := by bound) : Bool :=
  Id.run do
  have := length_dom2 context
  have := sizes E
  -- 1.
  let R := first E.octets signature.toList
  let some R' := E.decode R | return false
  let s := natOfBytesLE (first E.octets (signature.toList.drop E.octets))
  if ¬s < E.D.n then return false
  let some Q' := E.decode Q | return false
  -- 2.
  let HashData := (R ++ Q ++ E.prehash M).toList
  let t := natOfBytesLE <|
    -- 3.1.
    if E = Ed25519 then SHA512 (dom2 1 context ++ HashData) (by bound)
    -- 3.2.
    else SHAKE256 (dom4 1 context ++ HashData) 912
  -- 4.
  return E.holds equation s t R' Q'

end EdDSA

end Standards.Fips186
