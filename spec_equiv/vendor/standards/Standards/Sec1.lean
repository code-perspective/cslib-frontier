import Standards.Fips198
import Standards.Rfc3394
import Standards.Rfc8017
import Standards.Sp800186
import Standards.Sp80038b

/-!
# SEC 1, Elliptic Curve Cryptography, version 2.0 (May 2009)

The fields and curves of 2.1 and 2.2 are in `Standards.Domain` and the files that it imports, where `none` is the point
at infinity. As a result, `none` is "invalid" or "failure", `true` is "valid" and `false` is "invalid". An optional octet
string that is absent is the empty string. Section 3.5 comes before 3.1, which uses it.
-/
namespace Standards.Sec1

/-! ## 2 Mathematical foundations -/

/-- 2.1.1: `⌈log₂ x⌉`. -/
def clog2 (x : Nat) : Nat := if x ≤ 1 then 0 else (x - 1).log2 + 1

theorem le_two_pow_clog2 (x : Nat) : x ≤ 2 ^ clog2 x := by
  unfold clog2; split
  · omega
  · have := @Nat.lt_log2_self (x - 1); omega

theorem clog2_two_pow (m : Nat) : clog2 (2 ^ m) = m := by
  rcases m with _ | m
  · rfl
  have := Nat.two_pow_pos m
  have h : 2 ^ (m + 1) - 1 ≠ 0 := by omega
  have := (Nat.log2_lt h (k := m + 1)).2 (by omega); have := (Nat.le_log2 h (k := m)).2 (by omega)
  unfold clog2; split <;> omega

/-- Table 1: each `m` with `f(2)`. -/
def table1 : List (Nat × Nat) := [
  (163, 2 ^ 163 + 2 ^ 7 + 2 ^ 6 + 2 ^ 3 + 1),
  (233, 2 ^ 233 + 2 ^ 74 + 1),
  (239, 2 ^ 239 + 2 ^ 36 + 1), (239, 2 ^ 239 + 2 ^ 158 + 1),
  (283, 2 ^ 283 + 2 ^ 12 + 2 ^ 7 + 2 ^ 5 + 1),
  (409, 2 ^ 409 + 2 ^ 87 + 1),
  (571, 2 ^ 571 + 2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1)]

variable {K : Fq}

/-- 2.3: the leftmost and the rightmost elements of a string. -/
abbrev leftmost {α : Type} (s : Nat) (X : List α) (h : s ≤ X.length := by bound) : Vector α s := first s X
def rightmost {α : Type} (s : Nat) (X : List α) (h : s ≤ X.length := by bound) : Vector α s :=
  first s (X.drop (X.length - s))

/-- 2.3: the octet with the bits `f 0, …, f 7` from the left. -/
def octet (f : Fin 8 → Bool) : Byte := .ofNat 8 (natOfBitsMsb (Vector.ofFn f))

/-- 2.3.1. -/
def bitsToOctets {blen : Nat} (B : Vector Bool blen) : Vector Byte (ceilDiv blen 8) :=
  let mlen := ceilDiv blen 8
  have : blen ≤ 8 * mlen ∧ 8 * mlen < blen + 8 := by simp only [mlen, ceilDiv]; omega
  -- 3.
  .ofFn fun i => octet fun j =>
    -- 1.
    if h : 0 < i.val then B[blen - 8 - 8 * (mlen - 1 - i) + j]
    -- 2.
    else if h : j < 8 * mlen - blen then 0 else B[j - (8 * mlen - blen)]

theorem ceilDiv_octets (n : Nat) : ceilDiv (8 * n) 8 = n := by unfold ceilDiv; omega

/-- 2.3.2. -/
def octetsToBits {mlen : Nat} (M : Vector Byte mlen) : Vector Bool (8 * mlen) :=
  -- 1., 2.
  .ofFn fun i => (bitsMsb M[i.val / 8])[i.val % 8]

/-- 2.3.2: a string of any length as a vector. -/
abbrev whole {α : Type} (X : List α) : Vector α X.length := first X.length X

/-- 2.3.7. -/
def integerToOctets (x mlen : Nat) (h : x < 2 ^ (8 * mlen) := by bound) : Vector Byte mlen :=
  -- 1., 2.
  bytesBE (.ofNatLT x h)

/-- 2.3.8. -/
def octetsToInteger (M : Bytes) : Nat :=
  -- 1., 2.
  natOfBytesBE M

/-- 2.3.5: `⌈(log₂ q) / 8⌉`. -/
def mlen (K : Fq) : Nat := ceilDiv (clog2 K.q) 8

theorem q_le (K : Fq) : K.q ≤ 2 ^ (8 * mlen K) :=
  Nat.le_trans (le_two_pow_clog2 _) (Nat.pow_le_pow_right (by omega) (Nat.mul_comm .. ▸ le_ceilDiv_mul _ 8))

/-- 2.3.5. -/
def elementToOctets : {K : Fq} → K → Vector Byte (mlen K)
  -- 1.
  | Fq.prime p, a => integerToOctets a.val _ (Nat.lt_of_lt_of_le (Fin.isLt a) (q_le (.prime p)))
  -- 2., 2.1., 2.2., 2.3.
  | Fq.binary m r odd, a =>
    .ofFn fun i => octet fun j => a.val.testBit (7 - j + 8 * (mlen (.binary m r odd) - 1 - i))

/-- 2.3.6. -/
def octetsToElement : (K : Fq) → Vector Byte (mlen K) → Option K
  -- 1.
  | Fq.prime p, M => GF.ofNat? p (octetsToInteger M)
  -- 2.
  | Fq.binary m r odd, M =>
    let mlen := mlen (.binary m r odd)
    have : m ≤ 8 * mlen := by simp only [mlen, Sec1.mlen, Fq.q, clog2_two_pow, ceilDiv]; omega
    let a : Vector Bool m := .ofFn fun i => (bitsMsb M[mlen - 1 - i / 8])[7 + 8 * (i.val / 8) - i]
    if ∀ j : Fin 8, j < 8 * mlen - m → (bitsMsb M[0])[j] = 0 then some (BitVec.ofNat m (natOfBitsLsb a)) else none

/-- 2.3.9. -/
def elementToInteger (a : K) : Nat :=
  -- 1., 2.
  Fq.val a

/-- 2.3.3: the bit `ỹ_P`. -/
def compressedY : {K : Fq} → K × K → Fin 2
  -- 2.2.1.
  | Fq.prime _, (_, yP) => yP.val mod 2
  -- 2.2.2.
  | Fq.binary .., (xP, yP) => if xP = 0 then 0 else (yP * xP⁻¹).val mod 2

/-- 2.3.3. -/
def pointToOctets (compress : Bool) : Point K → Bytes
  -- 1.
  | none => [0x00]
  | some (xP, yP) =>
    -- 2.
    if compress then
      -- 2.1.
      let X := elementToOctets xP
      -- 2.2., 2.3.
      let Y : Byte := if compressedY (xP, yP) = 0 then 0x02 else 0x03
      -- 2.4.
      Y :: X
    -- 3.
    else
      -- 3.1.
      let X := elementToOctets xP
      -- 3.2.
      let Y := elementToOctets yP
      -- 3.3.
      0x04 :: (X ++ Y).toList

/-- 2.3.4: `y_P` from `x_P` and `ỹ_P`. -/
def recoverY : {K : Fq} → Curve K → K → Fin 2 → Option K
  -- 2.4.1.
  | Fq.prime _, E, xP, yP' => do
    let β ← Sp800186.sqrt (xP ^ 3 + E.a * xP + E.b)
    return if β.val mod 2 = yP' then β else -β
  | Fq.binary m .., E, xP, yP' => do
    -- 2.4.2.
    if xP = 0 then return E.b ^ 2 ^ (m - 1)
    -- 2.4.3.
    let z ← Sp800186.solveQuadratic (xP + E.a + E.b * xP⁻¹ ^ 2)
    return if z.val mod 2 = yP' then xP * z else xP * (z + 1)

/-- 2.3.4. -/
def octetsToPoint (E : Curve K) (M : Bytes) : Option (Point K) :=
  -- 1.
  if M = [0x00] then some none
  -- 2.
  else if h : M.length = mlen K + 1 then do
    -- 2.1.
    let (Y, X) := (M[0], rightmost (mlen K) M)
    -- 2.2.
    let xP ← octetsToElement K X
    -- 2.3.
    let yP' ← if Y = 0x02 then some 0 else if Y = 0x03 then some 1 else none
    -- 2.4.
    let yP ← recoverY E xP yP'
    -- 2.5.
    return some (xP, yP)
  -- 3.
  else if h : M.length = 2 * mlen K + 1 then do
    -- 3.1.
    let (W, X, Y) := (M[0], leftmost (mlen K) M.tail, rightmost (mlen K) M)
    -- 3.2.
    guard (W = 0x04)
    -- 3.3.
    let xP ← octetsToElement K X
    -- 3.4.
    let yP ← octetsToElement K Y
    -- 3.5.
    guard (E.OnCurve (some (xP, yP)))
    -- 3.6.
    return some (xP, yP)
  else none

/-! ## 3 Cryptographic components -/

/-- 3.5: a hash function on octet strings from the algorithm on bit strings. `B` is the length of its blocks. -/
abbrev hashFunction (B hashlen hashmaxlen : Nat)
    (Hash : (M : Bits) → M.length < 8 * hashmaxlen → Vector Bool (8 * hashlen))
    (sizes : 0 < hashlen ∧ hashlen ≤ B ∧ B + hashlen < hashmaxlen := by decide) : Standards.Hash where
  B := B
  L := hashlen
  max := hashmaxlen
  -- 2., 3., 4., 5.
  hash M h := (bitsToOctets (Hash (octetsToBits (whole M)) (by bound))).cast (ceilDiv_octets _)
  sizes := sizes

abbrev SHA1 := hashFunction 64 20 (2 ^ 61 - 1) fun M h => Fips180.SHA1 M
abbrev SHA224 := hashFunction 64 28 (2 ^ 61 - 1) fun M h => Fips180.SHA224 M
abbrev SHA256 := hashFunction 64 32 (2 ^ 61 - 1) fun M h => Fips180.SHA256 M
abbrev SHA384 := hashFunction 128 48 (2 ^ 125 - 1) fun M h => Fips180.SHA384 M
abbrev SHA512 := hashFunction 128 64 (2 ^ 125 - 1) fun M h => Fips180.SHA512 M

/-- 3.5. -/
def hash (Hash : Hash) (M : Bytes) : Option (Vector Byte Hash.L) :=
  -- 1.
  if h : M.length < Hash.max then some (Hash M h) else none

/-- 3.1.1.1: the security levels `t`. -/
abbrev Level := {t : Nat // t ∈ [80, 112, 128, 192, 256]}

/-- 3.1.1.1: the value of `⌈log₂ p⌉`. -/
def primeSize (t : Level) : Nat := if t.val = 256 then 521 else if t.val = 80 then 192 else 2 * t

/-- 3.1.1.1: `r` is a prime factor of `x` with `log_n(r) > 19/20`. -/
def largeFactor (isPrime : Nat → Bool) (n x r : Nat) : Bool := isPrime r ∧ r ∣ x ∧ r ^ 20 > n ^ 19

/-- 3.1.1.1: whether a selection meets the conditions. The text leaves open how primes are recognized, how the
number `card` of points is counted and how the factors `r₁` of `n - 1` and `r₂` of `n + 1` are found. -/
def generatedPrime (isPrime : Nat → Bool) (t : Level) {p : Nat} [NeZero p] (T : Domain (.prime p))
    (card r₁ r₂ : Nat) : Bool :=
  -- 1.
  (isPrime p ∧ clog2 p = primeSize t) ∧
  -- 2., 3.
  (T.OnCurve T.G ∧ isPrime T.n ∧ T.mul T.n T.G = none ∧ card = T.h * T.n) ∧
  4 * T.a ^ 3 + 27 * T.b ^ 2 ≠ 0 ∧
  card ≠ p ∧
  (∀ B ∈ between 1 99, GF.ofNat T.n p ^ B.val ≠ 1) ∧
  T.h ≤ 2 ^ (t.val / 8) ∧
  largeFactor isPrime T.n (T.n - 1) r₁ ∧ largeFactor isPrime T.n (T.n + 1) r₂

/-- 3.1.1.2.1: `⌊(√q + 1)² / n⌋`. -/
def cofactor (q n : Nat) : Nat := (q + 1 + (4 * q).sqrt) / n

/-- 3.1.1.2.1. -/
def validatePrime (isPrime : Nat → Bool) (t : Level) (p a b xG yG n h : Nat) [NeZero p] [NeZero n] : Bool := Id.run do
  -- 1.
  if ¬(isPrime p ∧ p % 2 = 1 ∧ clog2 p = primeSize t) then return false
  -- 2.
  let (some a, some b, some xG, some yG) := (GF.ofNat? p a, GF.ofNat? p b, GF.ofNat? p xG, GF.ofNat? p yG)
    | return false
  let E : Curve (.prime p) := { a, b }
  -- 3., 4., 5., 6., 7., 8., 9.
  return 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
    yG ^ 2 = xG ^ 3 + a * xG + b ∧
    isPrime n ∧
    (h ≤ 2 ^ (t.val / 8) ∧ h = cofactor p n) ∧
    E.mul n (some (xG, yG)) = none ∧
    (∀ B ∈ between 1 99, GF.ofNat n p ^ B.val ≠ 1) ∧ n ≠ p

/-- 3.1.2.1: the condition on `m`. -/
def binarySize (t : Level) (m : Nat) : Bool :=
  m ∈ [163, 233, 239, 283, 409, 571] ∧
    ([112, 128, 192, 256, 512].find? (t.val < ·)).any fun t' => 2 * t.val < m ∧ m < 2 * t'

/-- 3.1.2.1: whether a selection meets the conditions, as for 3.1.1.1. -/
def generatedBinary (isPrime : Nat → Bool) (t : Level) {m r odd} (T : Domain (.binary m r odd))
    (card r₁ r₂ : Nat) : Bool :=
  -- 1.
  binarySize t m ∧
  -- 2.
  (m, 2 ^ m + r.toNat) ∈ table1 ∧
  -- 3., 4.
  (T.OnCurve T.G ∧ isPrime T.n ∧ T.mul T.n T.G = none ∧ card = T.h * T.n) ∧
  T.b ≠ 0 ∧
  card ≠ 2 ^ m ∧
  (∀ B ∈ between 1 (100 * m - 1), (2 : GF T.n) ^ B.val ≠ 1) ∧
  T.h ≤ 2 ^ (t.val / 8) ∧
  largeFactor isPrime T.n (T.n - 1) r₁ ∧ largeFactor isPrime T.n (T.n + 1) r₂

/-- 3.1.2.2.1. A polynomial is given as its value at 2. -/
def validateBinary (isPrime : Nat → Bool) (t : Level) (m f a b xG yG n h : Nat) [NeZero n] : Bool := Id.run do
  -- 1., 2.
  if listed : binarySize t m ∧ (m, f) ∈ table1 then
    let K : Fq := .binary m (.ofNat m f) (by simp [binarySize] at listed; omega)
    -- 3.
    let (some a, some b, some xG, some yG) := (K.ofNat? a, K.ofNat? b, K.ofNat? xG, K.ofNat? yG) | return false
    let E : Curve K := { a, b }
    -- 4., 5., 6., 7., 8., 9., 10.
    return b ≠ 0 ∧
      E.OnCurve (some (xG, yG)) ∧
      isPrime n ∧
      (h ≤ 2 ^ (t.val / 8) ∧ h = cofactor (2 ^ m) n) ∧
      E.mul n (some (xG, yG)) = none ∧
      (∀ B ∈ between 1 (100 * m - 1), (2 : GF n) ^ B.val ≠ 1) ∧ n * h ≠ 2 ^ m
  else return false

/-- 3.1.3.1: `b` from `a` and `r`. -/
def coefficient : {K : Fq} → (a r : K) → Option K
  -- 9., 9.1., 9.2.
  | Fq.binary .., _, r => if r = 0 then none else r
  -- 10.
  | Fq.prime _, a, r =>
    -- 10.1.
    if a = 0 then none
    -- 10.2.
    else if r = 0 ∨ 4 * r + 27 = 0 then none
    -- 10.3., 10.4.
    else Sp800186.sqrt (a ^ 3 / r)

/-- 3.1.3.1. -/
def selectCurve (S : Bytes) (K : Fq) (Hash : Hash) (a : K) : Option K := do
  let g := 8 * S.length
  -- 1.
  let m := clog2 K.q
  -- 2.
  let t := 8 * Hash.L
  -- 3.
  let s := (m - 1) / t
  -- 4.
  let k := if K.q % 2 = 0 then m - s * t else m - s * t - 1
  -- 5.
  let s₀ := octetsToInteger S
  -- 6., 6.1., 6.2., 6.3., 6.4.
  let e ← (between 0 s).mapM fun ⟨j, _⟩ => do
    let Hj ← hash Hash (integerToOctets ((s₀ + j) mod 2 ^ g) S.length (Fin.isLt _))
    return octetsToInteger Hj * 2 ^ (t * (s - j))
  -- 7.
  let e := e.sum mod 2 ^ (k + s * t)
  -- 8., 8.1., 8.2.
  let r ← octetsToElement K (integerToOctets e (mlen K) (Nat.lt_of_lt_of_le e.isLt (Nat.pow_le_pow_right (by omega) (by
    have : s * t ≤ m - 1 := Nat.div_mul_le_self ..
    have : m ≤ mlen K * 8 := le_ceilDiv_mul ..
    simp only [k]; split <;> omega))))
  coefficient a r

/-- 3.1.3.2, entered at step 4. -/
def selectPoint (S : Bytes) (Hash : Hash) (E : Curve K) (h : Nat) (c : Nat := 1) : IfEnds (Option (Point K)) :=
  -- 1.
  let A : Bytes := [0x42, 0x61, 0x73, 0x65, 0x20, 0x70, 0x6F, 0x69, 0x6E, 0x74]
  -- 2.
  let B : Bytes := [0x01]
  -- 3., 4.
  let C := integerToOctets c (1 + c.log2 / 8)
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega)))
  -- 5.
  match hash Hash (A ++ B ++ C ++ S) with
  | none => some none
  | some H =>
    -- 6.
    let e := octetsToInteger H
    -- 7.
    let t := e % (2 * K.q)
    -- 8.
    let u := t % K.q
    let z : Fin 2 := ⟨t / K.q, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ Nat.mod_lt _ (by have := Nat.pos_of_neZero K.q; omega))⟩
    -- 9.
    let x := Sp800186.integerToFieldElement K u
    -- 10.
    match recoverY E x z with
    -- 11.
    | none => selectPoint S Hash E h (c + 1)
    -- 12., 13., 14.
    | some y => some (some (E.mul h (some (x, y))))
partial_fixpoint

variable (T : Domain K)

/-- 3.2: the interval `[1, n - 1]`. -/
abbrev Interval (n : Nat) := {d : Nat // 1 ≤ d ∧ d ≤ n - 1}

structure KeyPair where
  d : Interval T.n
  Q : Point K

/-- 3.2.1. -/
def generateKeyPair (d : Interval T.n) : KeyPair T :=
  -- 1., 2., 3.
  { d, Q := T.mul d T.G }

/-- 3.2.2.1. The coordinates are given as numbers. -/
def validatePublicKey (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  let some (xQ, yQ) := Q | return false
  -- 2., 3.
  let (some xQ, some yQ) := (K.ofNat? xQ, K.ofNat? yQ) | return false
  -- 4., 5.
  return T.OnCurve (some (xQ, yQ)) ∧ T.mul T.n (some (xQ, yQ)) = none

/-- 3.2.3.1. -/
def partiallyValidatePublicKey (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  let some (xQ, yQ) := Q | return false
  -- 2., 3.
  let (some xQ, some yQ) := (K.ofNat? xQ, K.ofNat? yQ) | return false
  -- 4.
  return T.OnCurve (some (xQ, yQ))

/-- 3.3.1. -/
def DH (dU : Interval T.n) (QV : Point K) : Option K := do
  -- 1., 2.
  let (xP, _) ← T.mul dU QV
  -- 3.
  return xP

/-- 3.3.2. -/
def cofactorDH (dU : Interval T.n) (QV : Point K) : Option K := do
  -- 1., 2.
  let (xP, _) ← T.mul (T.h * dU) QV
  -- 3.
  return xP

/-- 3.4: the integer that the text writes as the point with a bar. -/
def bar (Q : K × K) : Nat :=
  -- 2.1., 4.1.
  let x := elementToInteger Q.1
  -- 2.2., 4.2.
  let x' := x % 2 ^ ceilDiv (clog2 T.n) 2
  -- 2.3., 4.3.
  x' + 2 ^ ceilDiv (clog2 T.n) 2

/-- 3.4. -/
def MQV (U₁ U₂ : KeyPair T) (Q₁V Q₂V : Point K) : Option K := do
  -- 1., 2.
  let Q₂U' := bar T (← U₂.Q)
  -- 3.
  let s := (U₂.d.val + Q₂U' * U₁.d.val) mod T.n
  -- 4.
  let Q₂V' := bar T (← Q₂V)
  -- 5., 6.
  let (xP, _) ← T.mul (T.h * s) (T.add Q₂V (T.mul Q₂V' Q₁V))
  -- 7.
  return xP

/-- 3.6. -/
abbrev KDF := (Z : Bytes) → (keydatalen : Nat) → (SharedInfo : Bytes) → Option (Vector Byte keydatalen)

instance (Hash : Hash) : NeZero Hash.L := ⟨Nat.ne_of_gt Hash.sizes.1⟩

/-- 3.6.1. -/
def ANSI_X9_63_KDF (Hash : Hash) : KDF := fun Z keydatalen SharedInfo =>
  -- 1.
  if h₁ : Z.length + SharedInfo.length + 4 < Hash.max then
    -- 2.
    if h₂ : keydatalen < Hash.L * (2 ^ 32 - 1) then
      have : ceilDiv keydatalen Hash.L ≤ 2 ^ 32 - 1 := ceilDiv_le (Nat.mul_comm .. ▸ Nat.le_of_lt h₂)
      -- 3., 4., 4.1., 4.2., 4.3.
      let K := Vector.ofFn fun i : Fin (ceilDiv keydatalen Hash.L) =>
        let Counter := integerToOctets (i + 1) 4
        Hash (Z ++ Counter ++ SharedInfo) (by bound)
      -- 5., 6.
      some (leftmost keydatalen K.flatten.toList (by simpa using le_ceilDiv_mul ..))
    else none
  else none

/-- 3.7.1. -/
structure MAC where
  (mackeylen maclen : Nat)
  mac : Vector Bool (8 * mackeylen) → Bits → Option (Vector Bool (8 * maclen))

/-- 3.7: HMAC–Hash–x, with keys of the length of a hash value. -/
abbrev HMAC (B L : Nat) (Hash : Fips198.HashFunction B L) (x : Nat)
    (h : L ≤ B ∧ 8 * L < 2 ^ B - 8 * B ∧ x ≤ 8 * L ∧ 8 ∣ x := by decide) : MAC where
  mackeylen := L
  maclen := x / 8
  mac K M := if _ : M.length < 2 ^ B - 8 * B then some (Fips198.truncate _ (Fips198.HMAC bitsMsb @Hash K M)) else none

abbrev HMAC_SHA_1_160 := HMAC 64 20 @Fips180.SHA1 160
abbrev HMAC_SHA_1_80 := HMAC 64 20 @Fips180.SHA1 80
abbrev HMAC_SHA_224_112 := HMAC 64 28 @Fips180.SHA224 112
abbrev HMAC_SHA_224_224 := HMAC 64 28 @Fips180.SHA224 224
abbrev HMAC_SHA_256_128 := HMAC 64 32 @Fips180.SHA256 128
abbrev HMAC_SHA_256_256 := HMAC 64 32 @Fips180.SHA256 256
abbrev HMAC_SHA_384_192 := HMAC 128 48 @Fips180.SHA384 192
abbrev HMAC_SHA_384_384 := HMAC 128 48 @Fips180.SHA384 384
abbrev HMAC_SHA_512_256 := HMAC 128 64 @Fips180.SHA512 256
abbrev HMAC_SHA_512_512 := HMAC 128 64 @Fips180.SHA512 512

section
variable (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr]

/-- 3.7: AES with a key of `Nk` words, given as a bit string. -/
def AES (K : Vector Bool (8 * (4 * Nk))) := Rfc3394.AES (bytesOfBitsMsb K)
def AES_1 (K : Vector Bool (8 * (4 * Nk))) := Rfc3394.AES_1 (bytesOfBitsMsb K)

/-- 3.7: CMAC–AES–x with `x = 32 Nk`. -/
abbrev CMAC_AES : MAC where
  mackeylen := 4 * Nk
  maclen := 16
  mac K M := some (Sp80038b.CMAC (AES Nk K) M 128)
end

/-- 3.7.3. -/
def MAC.tag (S : MAC) (K : Vector Byte S.mackeylen) (M : Bytes) : Option (Vector Byte S.maclen) := do
  -- 1., 2.
  let D ← S.mac (octetsToBits K) (octetsToBits (whole M))
  -- 3., 4.
  return (bitsToOctets D).cast (ceilDiv_octets _)

/-- 3.7.4. -/
def MAC.check (S : MAC) (K : Vector Byte S.mackeylen) (M D : Bytes) : Bool := Id.run do
  -- 1., 2.
  let some D' := S.mac (octetsToBits K) (octetsToBits (whole M)) | return false
  -- 3.
  return D'.toList = octetsToBits (whole D)

/-- 3.8.1. The length of a key may depend on the length `l` of the message or ciphertext. -/
structure ENC where
  enckeylen : (l : Nat) → Nat
  (enc dec : {l : Nat} → Vector Bool (8 * enckeylen l) → Vector Bool (8 * l) → Option Bits)
  isXOR : Bool := false

/-- 3.8. -/
abbrev XOR : ENC where
  enckeylen l := l
  enc K M := some (K ^^^ M)
  dec K C := some (K ^^^ C)
  isXOR := true

section
open Sp80038a
variable (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr]

/-- 3.8: a function on one or more whole blocks, applied to a string. -/
def onBlocks (f : {n : Nat} → Vector (Block 128) n → 1 ≤ n → Vector (Block 128) n) (X : Bits) : Option Bits :=
  if h : 1 ≤ X.length / 128 ∧ X.length = X.length / 128 * 128 then some (f (segments _ 128 X h.2) h.1).flatten else none

abbrev AES_CBC : ENC where
  enckeylen _ := 4 * Nk
  enc K M := onBlocks (fun P h => CBC_Encryption (AES Nk K) (zeros 128) P h) M
  dec K C := onBlocks (fun C h => CBC_Decryption (AES_1 Nk K) (zeros 128) C h) C

/-- 3.8: the counter blocks for a string of `l` bits. -/
def counterBlocks (l : Nat) (h : 1 ≤ l := by bound) : Vector (Block 128) (count l 128) :=
  counters increment (zeros 128) _ (count_rest 128 h).2.1

abbrev AES_CTR : ENC where
  enckeylen _ := 4 * Nk
  enc K M := if h : _ then some (CTR_Encryption (AES Nk K) (counterBlocks _ h) (.ofBits 128 M h)).toBits else none
  dec K C := if h : _ then some (CTR_Decryption (AES Nk K) (counterBlocks _ h) (.ofBits 128 C h)).toBits else none
end

/-- 3.8.3. -/
def ENC.encrypt (S : ENC) (M : Bytes) (K : Vector Byte (S.enckeylen M.length)) : Option Bytes := do
  -- 1., 2.
  let C ← S.enc (octetsToBits K) (octetsToBits (whole M))
  -- 3., 4.
  return bitsToOctets (whole C)

/-- 3.8.4. -/
def ENC.decrypt (S : ENC) (C : Bytes) (K : Vector Byte (S.enckeylen C.length)) : Option Bytes := do
  -- 1., 2.
  let M ← S.dec (octetsToBits K) (octetsToBits (whole C))
  -- 3., 4.
  return bitsToOctets (whole M)

/-- 3.9.1. -/
structure WRAP where
  wrapkeylen : Nat
  (wrapBits unwrapBits : Vector Bool (8 * wrapkeylen) → Bits → Option Bits)

/-- 3.9: the AES key wrap algorithm. -/
abbrev AES_KW (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] : WRAP where
  wrapkeylen := 4 * Nk
  wrapBits K C :=
    let n := C.length / 64
    if h : C.length = n * 64 ∧ 2 ≤ n ∧ 6 * n < 2 ^ 64 then
      some (Rfc3394.wrap (bytesOfBitsMsb K) Rfc3394.defaultIV (Sp80038a.segments n 64 C h.1) h.2).flatten
    else none
  unwrapBits K W :=
    let n := W.length / 64 - 1
    if h : W.length = (n + 1) * 64 ∧ 2 ≤ n ∧ 6 * n < 2 ^ 64 then
      (Rfc3394.unwrap (bytesOfBitsMsb K) Rfc3394.defaultIV (Sp80038a.segments (n + 1) 64 W h.1) h.2).map (·.flatten)
    else none

/-- 3.9.3. -/
def WRAP.wrap (S : WRAP) (K : Vector Byte S.wrapkeylen) (C : Bytes) : Option Bytes := do
  -- 1., 2.
  let W ← S.wrapBits (octetsToBits K) (octetsToBits (whole C))
  -- 3., 4.
  return bitsToOctets (whole W)

/-- 3.9.4. -/
def WRAP.unwrap (S : WRAP) (K : Vector Byte S.wrapkeylen) (W : Bytes) : Option Bytes := do
  -- 1., 2.
  let C ← S.unwrapBits (octetsToBits K) (octetsToBits (whole W))
  -- 3., 4.
  return bitsToOctets (whole C)

/-- 3.10.3: the alternative method, entered at the `i`-th string. A draw of `none` is a failure of the generator. -/
def randomNumber (n m : Nat) [NeZero (n - 1)] (draw : Nat → Option (Vector Bool m)) (i : Nat := 0)
    (h : clog2 (n - 1) ≤ m := by bound) : IfEnds (Option (Interval n)) :=
  match draw i with
  | none => some none
  | some B =>
    let b := natOfBitsMsb B
    let q := 2 ^ m / (n - 1)
    if b < q * (n - 1) then some (some ⟨1 + (b mod (n - 1)).val, by omega⟩) else randomNumber n m draw (i + 1) h
partial_fixpoint

/-! ## 4 Signature schemes -/

/-- 4.1.3: the integer `e`. -/
def deriveInteger {hashlen : Nat} (H : Vector Byte hashlen) : Nat :=
  -- 5.1.
  let H' := octetsToBits H
  -- 5.2.
  let E' : Bits := if h : clog2 T.n ≥ 8 * hashlen then H' else leftmost (clog2 T.n) H'.toList
  -- 5.3.
  let E := bitsToOctets (whole E')
  -- 5.4.
  octetsToInteger E

/-- 4.1.3, entered at the `i`-th selection of `k`. -/
def sign (Hash : Hash) (dU : Interval T.n) (M : Bytes) (draw : Nat → Interval T.n)
    (criteria : Nat → Bool) (i : Nat := 0) : IfEnds (Option (Nat × Nat)) :=
  -- 1.
  let ⟨k, R⟩ := generateKeyPair T (draw i)
  match R with
  | none => sign Hash dU M draw criteria (i + 1)
  | some (xR, _) =>
    -- 2.
    let xR' := elementToInteger xR
    -- 3.
    let r := xR' % T.n
    if r = 0 ∨ ¬criteria r then sign Hash dU M draw criteria (i + 1) else
    -- 4.
    match hash Hash M with
    | none => some none
    | some H =>
      -- 5.
      let e := deriveInteger T H
      -- 6.
      let s := (GF.ofNat T.n k)⁻¹ * .ofNat T.n (e + r * dU)
      if s = 0 then sign Hash dU M draw criteria (i + 1)
      -- 7.
      else some (some (r, s.val))
partial_fixpoint

/-- 4.1.4, with the point of step 5 as a function of `u₁` and `u₂`. -/
def verifyWith (Hash : Hash) (M : Bytes) (r s : Int) (R : (u₁ u₂ : Nat) → Point K) : Bool := Id.run do
  -- 1.
  if ¬((1 ≤ r ∧ r ≤ T.n - 1) ∧ (1 ≤ s ∧ s ≤ T.n - 1)) then return false
  -- 2.
  let some H := hash Hash M | return false
  -- 3., 3.1., 3.2., 3.3., 3.4.
  let e := deriveInteger T H
  -- 4.
  let (e', r', s') : GF T.n × GF T.n × GF T.n := (e mod T.n, r mod T.n, s mod T.n)
  let (u₁, u₂) := (e' * s'⁻¹, r' * s'⁻¹)
  -- 5.
  let some (xR, _) := R u₁.val u₂.val | return false
  -- 6.
  let xR' := elementToInteger xR
  -- 7.
  let v := xR' % T.n
  -- 8.
  return v = r

def verify (Hash : Hash) (QU : Point K) (M : Bytes) (r s : Int) : Bool :=
  verifyWith T Hash M r s fun u₁ u₂ => T.add (T.mul u₁ T.G) (T.mul u₂ QU)

/-- 4.1.5. -/
def verifyAlternative (Hash : Hash) (d : Interval T.n) (M : Bytes) (r s : Int) : Bool :=
  verifyWith T Hash M r s fun u₁ u₂ => T.mul (u₁ + u₂ * d) T.G

/-- 4.1.6. -/
def recover (Hash : Hash) (M : Bytes) (r s : Interval T.n) (authentic : Point K → Bool) : Option (Point K) := Id.run do
  -- 1.
  for j in between 0 T.h do
    -- 1.1.
    let x := r.val + j * T.n
    if h : x < 2 ^ (8 * mlen K) then
      -- 1.2.
      let X := integerToOctets x (mlen K)
      -- 1.3.
      let some R := octetsToPoint T.toCurve (0x02 :: X) | continue
      -- 1.4.
      if T.mul T.n R ≠ none then continue
      -- 1.5.
      let some H := hash Hash M | return none
      let e := deriveInteger T H
      -- 1.6.
      let mut R := R
      for _ in between 1 2 do
        -- 1.6.1.
        let Q := T.mul (GF.ofNat T.n r)⁻¹.val (T.sub (T.mul s R) (T.mul e T.G))
        -- 1.6.2.
        if authentic Q then return some Q
        -- 1.6.3.
        R := Curve.neg R
  -- 2.
  return none

/-- 4.1.7, entered at the `i`-th selection of `k`. -/
def selfSign (Hash : Hash) (I : Bytes) (form : Bytes → Nat × Nat → Bytes) (draw : Nat → Interval T.n)
    (s : Interval T.n) (i : Nat := 0) : IfEnds (Option (KeyPair T × Bytes)) :=
  -- 1.
  let ⟨k, R⟩ := generateKeyPair T (draw i)
  match R with
  | none => selfSign Hash I form draw s (i + 1)
  | some (xR, _) =>
    -- 2.
    let r := elementToInteger xR % T.n
    if hr : r = 0 then selfSign Hash I form draw s (i + 1) else some do
      -- 3., 4.
      let M := form I (r, s)
      -- 6.
      let e := deriveInteger T (← hash Hash M)
      let d := ((GF.ofNat T.n r)⁻¹ * (.ofNat T.n (s * k) - .ofNat T.n e)).val
      -- 5.
      have : r < T.n := Nat.mod_lt _ (Nat.pos_of_neZero _)
      let Q ← recover T Hash M ⟨r, by omega⟩ s (· = T.mul d T.G)
      if h : 1 ≤ d ∧ d ≤ T.n - 1 then some (⟨⟨d, h⟩, Q⟩, M) else none
partial_fixpoint

/-! ## 5 Encryption and key transport schemes -/

/-- 5.1.1, 4 and 6.1.1, 2: the Diffie-Hellman primitive that is used. -/
def chosenDH (cofactor : Bool) : Interval T.n → Point K → Option K := if cofactor then cofactorDH T else DH T

/-- 5.1.1. -/
structure ECIES (K : Fq) where
  KDF : KDF
  MAC : MAC
  ENC : ENC
  cofactor : Bool
  T : Domain K
  compress : Bool
  backwards : Bool

namespace ECIES
variable (S : ECIES K)

/-- 5.1.3: `EK` and `MK` for a message of `l` octets. -/
def keys (z : K) (l : Nat) (SharedInfo₁ : Bytes) :
    Option (Vector Byte (S.ENC.enckeylen l) × Vector Byte S.MAC.mackeylen) := do
  -- 4.
  let Z := elementToOctets z
  -- 5.
  let K ← S.KDF Z (S.ENC.enckeylen l + S.MAC.mackeylen) SharedInfo₁
  -- 6.
  if S.ENC.isXOR ∧ ¬S.backwards then return (rightmost _ K.toList, leftmost _ K.toList)
  else return (leftmost _ K.toList, rightmost _ K.toList)

/-- 5.1.3. -/
def encrypt (QV : Point K) (M SharedInfo₁ SharedInfo₂ : Bytes) (k : Interval S.T.n) :
    Option (Bytes × Bytes × Bytes) := do
  -- 1.
  let ⟨k, R⟩ := generateKeyPair S.T k
  -- 2.
  let R' := pointToOctets S.compress R
  -- 3.
  let z ← chosenDH S.T S.cofactor k QV
  let (EK, MK) ← S.keys z M.length SharedInfo₁
  -- 7.
  let EM ← S.ENC.encrypt M EK
  -- 8.
  let D ← S.MAC.tag MK (EM ++ SharedInfo₂)
  -- 9.
  return (R', EM, D)

def concatenate : Bytes × Bytes × Bytes → Bytes
  | (R', EM, D) => R' ++ EM ++ D

/-- 5.1.4: the triple in an octet string. -/
def parse (C : Bytes) : Option (Bytes × Bytes × Bytes) := do
  -- 1.
  let C₀ ← C.head?
  let l ← if C₀ = 0x02 ∨ C₀ = 0x03 then some (mlen K + 1) else if C₀ = 0x04 then some (2 * mlen K + 1) else none
  if h : l + S.MAC.maclen ≤ C.length then
    return (leftmost l C, leftmost (C.length - l - S.MAC.maclen) (rightmost (C.length - l) C).toList,
      rightmost S.MAC.maclen C)
  else none

/-- 5.1.4. -/
def decrypt (dV : Interval S.T.n) (C : Bytes × Bytes × Bytes) (SharedInfo₁ SharedInfo₂ : Bytes) : Option Bytes := do
  let (R', EM, D) := C
  -- 2.
  let R ← octetsToPoint S.T.toCurve R'
  -- 3.
  guard (if S.cofactor then partiallyValidatePublicKey S.T R.val else validatePublicKey S.T R.val)
  -- 4.
  let z ← chosenDH S.T S.cofactor dV R
  -- 5., 6., 7.
  let (EK, MK) ← S.keys z EM.length SharedInfo₁
  -- 8.
  guard (S.MAC.check MK (EM ++ SharedInfo₂) D)
  -- 9., 10.
  S.ENC.decrypt EM EK

end ECIES

/-- 5.2: a key agreement operation, as a function of `keydatalen`. -/
abbrev Agreement := (keydatalen : Nat) → Option (Vector Byte keydatalen)

def wrapKey (agree : Agreement) (S : WRAP) (C : Bytes) : Option Bytes := do S.wrap (← agree _) C
def unwrapKey (agree : Agreement) (S : WRAP) (W : Bytes) : Option Bytes := do S.unwrap (← agree _) W

/-! ## 6 Key agreement schemes -/

/-- 6.1.3. -/
def agreeDH (KDF : KDF) (cofactor : Bool) (dU : Interval T.n) (QV : Point K) (SharedInfo : Bytes) : Agreement :=
  fun keydatalen => do
    -- 1.
    let z ← chosenDH T cofactor dU QV
    -- 2.
    let Z := elementToOctets z
    -- 3., 4.
    KDF Z keydatalen SharedInfo

/-- 6.2.3. -/
def agreeMQV (KDF : KDF) (U₁ U₂ : KeyPair T) (Q₁V Q₂V : Point K) (SharedInfo : Bytes) : Agreement :=
  fun keydatalen => do
    -- 1.
    let z ← MQV T U₁ U₂ Q₁V Q₂V
    -- 2.
    let Z := elementToOctets z
    -- 3., 4.
    KDF Z keydatalen SharedInfo

/-! ## C ASN.1 for elliptic curve cryptography

A hyphen in a name is written as an underscore. -/

namespace ASN1
open X690
open Rfc8017 (AlgorithmIdentifier)

/-- C: an optional component with the tag `[n]`, and its value among the components of a sequence. -/
def optional (n : Fin 31) (v : Option Value) : List Value := (v.map (.tagged n)).toList
def find (n : Fin 31) (l : List Value) : Option Value :=
  l.findSome? fun | .tagged m v => if m = n then v else none | _ => none

scoped instance : Syntax Bytes := ⟨.octetString, fun | .octetString x => x | _ => none⟩
scoped instance : Syntax Bits := ⟨.bitString, fun | .bitString x => x | _ => none⟩
scoped instance : Syntax Int := ⟨.integer, fun | .integer i => i | _ => none⟩

/-- C: SEQUENCE OF. -/
def sequenceOf {α : Type} [Syntax α] (l : List α) : Value := .sequence (l.map value)
def ofSequence {α : Type} [Syntax α] : Value → Option (List α)
  | .sequence l => l.mapM ofValue
  | _ => none

/-- C.1. -/
def ansi_X9_62 : OID := [1, 2, 840, 10045]
def id_fieldType : OID := ansi_X9_62 ++ [1]
def prime_field : OID := id_fieldType ++ [1]
def characteristic_two_field : OID := id_fieldType ++ [2]
def id_characteristic_two_basis : OID := characteristic_two_field ++ [3]
def gnBasis : OID := id_characteristic_two_basis ++ [1]
def tpBasis : OID := id_characteristic_two_basis ++ [2]
def ppBasis : OID := id_characteristic_two_basis ++ [3]

/-- C.1: `BasisTypes`, each with its parameters. -/
inductive Basis
  | gn
  | tp (k : Int)
  | pp (k1 k2 k3 : Int)

inductive FieldID
  | prime (p : Int)
  | characteristicTwo (m : Int) (basis : Basis)

instance FieldID.syntax : Syntax FieldID where
  value
    | .prime p => .sequence [.oid prime_field, .integer p]
    | .characteristicTwo m basis => .sequence [.oid characteristic_two_field, .sequence (.integer m :: match basis with
      | .gn => [.oid gnBasis, .null]
      | .tp k => [.oid tpBasis, .integer k]
      | .pp k1 k2 k3 => [.oid ppBasis, .sequence [.integer k1, .integer k2, .integer k3]])]
  guess
    | .sequence [_, .integer p] => some (.prime p)
    | .sequence [_, .sequence [.integer m, _, .null]] => some (.characteristicTwo m .gn)
    | .sequence [_, .sequence [.integer m, _, .integer k]] => some (.characteristicTwo m (.tp k))
    | .sequence [_, .sequence [.integer m, _, .sequence [.integer k1, .integer k2, .integer k3]]] =>
      some (.characteristicTwo m (.pp k1 k2 k3))
    | _ => none

/-- C.1: the field that is identified, if it has a representation of 2.1. -/
def FieldID.field : FieldID → Option Fq
  | prime (.ofNat (p + 1)) => some (.prime (p + 1))
  | characteristicTwo (.ofNat m) (.tp (.ofNat k)) =>
    if h : m % 2 = 1 ∧ 0 < k ∧ k < m then some (.binary m (2 ^ k + 1) h.1) else none
  | characteristicTwo (.ofNat m) (.pp (.ofNat k1) (.ofNat k2) (.ofNat k3)) =>
    if h : m % 2 = 1 ∧ 0 < k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < m then some (.binary m (2 ^ k3 + 2 ^ k2 + 2 ^ k1 + 1) h.1)
    else none
  | _ => none

def FieldElement (a : K) : Bytes := elementToOctets a

/-- C.1: the element that a value represents. -/
def FieldElement.element (K : Fq) (M : Bytes) : Option K :=
  if h : M.length = mlen K then octetsToElement K ((whole M).cast h) else none

/-- C.2. -/
structure Curve where
  (a b : Bytes)
  seed : Option Bits

instance Curve.syntax : Syntax Curve where
  value c := .sequence ([value c.a, value c.b] ++ (c.seed.map value).toList)
  guess
    | .sequence (a :: b :: seed) => do return ⟨← ofValue a, ← ofValue b, ← seed.head?.mapM ofValue⟩
    | _ => none

def ECPoint (compress : Bool) (P : Point K) : Bytes := pointToOctets compress P

structure SpecifiedECDomain where
  version : Int
  fieldID : FieldID
  curve : Curve
  base : Bytes
  order : Int
  cofactor : Option Int
  hash : Option AlgorithmIdentifier
  constraint : version = 1 ∨ (version = 2 ∨ version = 3) ∧ curve.seed.isSome

instance SpecifiedECDomain.syntax : Syntax SpecifiedECDomain where
  value D := .sequence ([value D.version, value D.fieldID, value D.curve, value D.base, value D.order] ++
    (D.cofactor.map value).toList ++ (D.hash.map value).toList)
  guess
    | .sequence (.integer version :: fieldID :: curve :: base :: order :: rest) => do
      let curve : Curve ← ofValue curve
      if h : _ then
        return ⟨version, ← ofValue fieldID, curve, ← ofValue base, ← ofValue order,
          rest.findSome? ofValue, rest.findSome? ofValue, h⟩
      else none
    | _ => none

/-- C.2: the parameters that the components specify, which are still to be validated. -/
def SpecifiedECDomain.domain (D : SpecifiedECDomain) : Option (Σ K, Domain K) := do
  let K ← D.fieldID.field
  let E : Standards.Curve K := ⟨← FieldElement.element K D.curve.a, ← FieldElement.element K D.curve.b⟩
  let G ← (octetsToPoint E D.base).join
  let .ofNat (n + 1) := D.order | none
  let .ofNat h := D.cofactor.elim (Sec1.cofactor K.q (n + 1) : Int) id | none
  return ⟨K, { E with G, n := n + 1, h }⟩

inductive ECDomainParameters
  | specified (D : SpecifiedECDomain)
  | named (id : OID)
  | implicitCA

instance ECDomainParameters.syntax : Syntax ECDomainParameters where
  value
    | .specified D => value D
    | .named id => .oid id
    | .implicitCA => .null
  guess
    | .oid id => some (.named id)
    | .null => some .implicitCA
    | v => .specified <$> ofValue v

/-- C.3: the types that follow PARMS. -/
inductive Parms
  | absent | NULL | HashAlgorithm | KeyDerivationFunction | ECDomainParameters | ECPKRestrictions | ECPKSupplements
  | ECIESParameters | ECWKTParameters

abbrev ALGORITHM := OID × Parms

/-- C.2. -/
def sha_1 : OID := [1, 3, 14, 3, 2, 26]
def id_sha : OID := [2, 16, 840, 1, 101, 3, 4, 2]
def id_sha224 : OID := id_sha ++ [4]
def id_sha256 : OID := id_sha ++ [1]
def id_sha384 : OID := id_sha ++ [2]
def id_sha512 : OID := id_sha ++ [3]

def HashFunctions : List ALGORITHM := [
  (sha_1, .NULL), (id_sha224, .NULL), (id_sha256, .NULL), (id_sha384, .NULL), (id_sha512, .NULL)]

/-- C.3. -/
structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : Bits
  constraint : algorithm.parameters.isSome

instance SubjectPublicKeyInfo.syntax : Syntax SubjectPublicKeyInfo where
  value I := .sequence [value I.algorithm, value I.subjectPublicKey]
  guess
    | .sequence [algorithm, key] => do
      let algorithm : AlgorithmIdentifier ← ofValue algorithm
      if h : _ then return ⟨algorithm, ← ofValue key, h⟩ else none
    | _ => none

def subjectPublicKey (point : Bytes) : Bits := octetsToBits (whole point)

def id_publicKeyType : OID := ansi_X9_62 ++ [2]
def id_ecPublicKey : OID := id_publicKeyType ++ [1]
def id_ecPublicKeyTypeRestricted : OID := id_publicKeyType ++ [2]
def secg_scheme : OID := [1, 3, 132, 1]
def id_ecPublicKeyTypeSupplemented : OID := secg_scheme ++ [0]
def ecdh : OID := secg_scheme ++ [12]
def ecmqv : OID := secg_scheme ++ [13]

def ECPKAlgorithms : List ALGORITHM := [
  (id_ecPublicKey, .ECDomainParameters), (id_ecPublicKeyTypeRestricted, .ECPKRestrictions),
  (id_ecPublicKeyTypeSupplemented, .ECPKSupplements), (ecdh, .ECDomainParameters), (ecmqv, .ECDomainParameters)]

structure ECPKRestrictions where
  ecDomain : ECDomainParameters
  eccAlgorithms : List AlgorithmIdentifier

instance ECPKRestrictions.syntax : Syntax ECPKRestrictions where
  value R := .sequence [value R.ecDomain, sequenceOf R.eccAlgorithms]
  guess
    | .sequence [D, A] => do return ⟨← ofValue D, ← ofSequence A⟩
    | _ => none

/-- C.3: a component of `SpecifiedMultiples`. -/
instance multiple : Syntax (Int × Bytes) where
  value x := .sequence [value x.1, value x.2]
  guess
    | .sequence [k, P] => do return (← ofValue k, ← ofValue P)
    | _ => none

inductive ECCSupplements
  | namedMultiples (multiples : OID) (points : List Bytes)
  | specifiedMultiples (multiples : List (Int × Bytes))

instance ECCSupplements.syntax : Syntax ECCSupplements where
  value
    | .namedMultiples multiples points => .tagged 0 (.sequence [.oid multiples, sequenceOf points])
    | .specifiedMultiples multiples => .tagged 1 (sequenceOf multiples)
  guess
    | .tagged 0 (.sequence [.oid multiples, points]) => .namedMultiples multiples <$> ofSequence points
    | .tagged _ multiples => .specifiedMultiples <$> ofSequence multiples
    | _ => none

structure ECPKSupplements extends ECPKRestrictions where
  eccSupplements : ECCSupplements

instance ECPKSupplements.syntax : Syntax ECPKSupplements where
  value S := .sequence [value S.ecDomain, sequenceOf S.eccAlgorithms, value S.eccSupplements]
  guess
    | .sequence [D, A, S] => do return ⟨⟨← ofValue D, ← ofSequence A⟩, ← ofValue S⟩
    | _ => none

/-- C.4. -/
structure ECPrivateKey where
  privateKey : Bytes
  parameters : Option ECDomainParameters
  publicKey : Option Bits

instance ECPrivateKey.syntax : Syntax ECPrivateKey where
  value k := .sequence ([.integer 1, value k.privateKey] ++
    optional 0 (k.parameters.map value) ++ optional 1 (k.publicKey.map value))
  guess
    | .sequence (_ :: d :: rest) => do return ⟨← ofValue d, ← (find 0 rest).mapM ofValue, ← (find 1 rest).mapM ofValue⟩
    | _ => none

def privateKey (d : Interval T.n) : Vector Byte (ceilDiv (clog2 T.n) 8) :=
  integerToOctets d _ (Nat.lt_of_lt_of_le (show d.val < T.n by omega) (q_le (.prime T.n)))

/-- C.5. -/
def id_ecSigType : OID := ansi_X9_62 ++ [4]
def ecdsa_with_SHA1 : OID := id_ecSigType ++ [1]
def ecdsa_with_Recommended : OID := id_ecSigType ++ [2]
def ecdsa_with_Specified : OID := id_ecSigType ++ [3]
def ecdsa_with_Sha224 : OID := id_ecSigType ++ [3, 1]
def ecdsa_with_Sha256 : OID := id_ecSigType ++ [3, 2]
def ecdsa_with_Sha384 : OID := id_ecSigType ++ [3, 3]
def ecdsa_with_Sha512 : OID := id_ecSigType ++ [3, 4]
def x9_63_scheme : OID := [1, 2, 840, 63, 0]
def dhSinglePass_stdDH_sha1kdf : OID := x9_63_scheme ++ [2]
def dhSinglePass_cofactorDH_sha1kdf : OID := x9_63_scheme ++ [3]
def mqvSinglePass_sha1kdf : OID := x9_63_scheme ++ [16]
def mqvFull_sha1kdf : OID := x9_63_scheme ++ [17]
def dhSinglePass_cofactorDH_recommendedKDF : OID := secg_scheme ++ [1]
def dhSinglePass_cofactorDH_specifiedKDF : OID := secg_scheme ++ [2]
def dhSinglePass_stdDH_sha256kdf_scheme : OID := secg_scheme ++ [11, 1]
def dhSinglePass_stdDH_sha384kdf_scheme : OID := secg_scheme ++ [11, 2]
def dhSinglePass_stdDH_sha224kdf_scheme : OID := secg_scheme ++ [11, 0]
def dhSinglePass_stdDH_sha512kdf_scheme : OID := secg_scheme ++ [11, 3]
def dhSinglePass_cofactorDH_sha256kdf_scheme : OID := secg_scheme ++ [14, 1]
def dhSinglePass_cofactorDH_sha384kdf_scheme : OID := secg_scheme ++ [14, 2]
def dhSinglePass_cofactorDH_sha224kdf_scheme : OID := secg_scheme ++ [14, 0]
def dhSinglePass_cofactorDH_sha512kdf_scheme : OID := secg_scheme ++ [14, 3]
def mqvSinglePass_recommendedKDF : OID := secg_scheme ++ [3]
def mqvSinglePass_specifiedKDF : OID := secg_scheme ++ [4]
def mqvFull_recommendedKDF : OID := secg_scheme ++ [5]
def mqvFull_specifiedKDF : OID := secg_scheme ++ [6]
def mqvSinglePass_sha256kdf_scheme : OID := secg_scheme ++ [15, 1]
def mqvSinglePass_sha384kdf_scheme : OID := secg_scheme ++ [15, 2]
def mqvSinglePass_sha224kdf_scheme : OID := secg_scheme ++ [15, 0]
def mqvSinglePass_sha512kdf_scheme : OID := secg_scheme ++ [15, 3]
def mqvFull_sha256kdf_scheme : OID := secg_scheme ++ [16, 1]
def mqvFull_sha384kdf_scheme : OID := secg_scheme ++ [16, 2]
def mqvFull_sha224kdf_scheme : OID := secg_scheme ++ [16, 0]
def mqvFull_sha512kdf_scheme : OID := secg_scheme ++ [16, 3]
def x9_63_kdf : OID := secg_scheme ++ [17, 0]
def nist_concatenation_kdf : OID := secg_scheme ++ [17, 1]
def tls_kdf : OID := secg_scheme ++ [17, 2]
def ikev2_kdf : OID := secg_scheme ++ [17, 3]
def ecies_recommendedParameters : OID := secg_scheme ++ [7]
def ecies_specifiedParameters : OID := secg_scheme ++ [8]
def xor_in_ecies : OID := secg_scheme ++ [18]
def tdes_cbc_in_ecies : OID := secg_scheme ++ [19]
def aes128_cbc_in_ecies : OID := secg_scheme ++ [20, 0]
def aes192_cbc_in_ecies : OID := secg_scheme ++ [20, 1]
def aes256_cbc_in_ecies : OID := secg_scheme ++ [20, 2]
def aes128_ctr_in_ecies : OID := secg_scheme ++ [21, 0]
def aes192_ctr_in_ecies : OID := secg_scheme ++ [21, 1]
def aes256_ctr_in_ecies : OID := secg_scheme ++ [21, 2]
def hmac_full_ecies : OID := secg_scheme ++ [22]
def hmac_half_ecies : OID := secg_scheme ++ [23]
def cmac_aes128_ecies : OID := secg_scheme ++ [24, 0]
def cmac_aes192_ecies : OID := secg_scheme ++ [24, 1]
def cmac_aes256_ecies : OID := secg_scheme ++ [24, 2]
def ecwkt_recommendedParameters : OID := secg_scheme ++ [9]
def ecwkt_specifiedParameters : OID := secg_scheme ++ [10]
def aes128_key_wrap : OID := secg_scheme ++ [25, 0]
def aes192_key_wrap : OID := secg_scheme ++ [25, 1]
def aes256_key_wrap : OID := secg_scheme ++ [25, 2]

def ECDSAAlgorithmSet : List ALGORITHM := [
  (ecdsa_with_SHA1, .NULL), (ecdsa_with_Recommended, .NULL), (ecdsa_with_Specified, .HashAlgorithm),
  (ecdsa_with_Sha224, .NULL), (ecdsa_with_Sha256, .NULL), (ecdsa_with_Sha384, .NULL), (ecdsa_with_Sha512, .NULL)]
def ECDHAlgorithmSet : List ALGORITHM := [
  (dhSinglePass_stdDH_sha1kdf, .NULL), (dhSinglePass_cofactorDH_sha1kdf, .NULL),
  (dhSinglePass_cofactorDH_recommendedKDF, .absent),
  (dhSinglePass_cofactorDH_specifiedKDF, .KeyDerivationFunction), (ecdh, .absent),
  (dhSinglePass_stdDH_sha256kdf_scheme, .absent), (dhSinglePass_stdDH_sha384kdf_scheme, .absent),
  (dhSinglePass_stdDH_sha224kdf_scheme, .absent), (dhSinglePass_stdDH_sha512kdf_scheme, .absent),
  (dhSinglePass_cofactorDH_sha256kdf_scheme, .absent), (dhSinglePass_cofactorDH_sha384kdf_scheme, .absent),
  (dhSinglePass_cofactorDH_sha224kdf_scheme, .absent), (dhSinglePass_cofactorDH_sha512kdf_scheme, .absent)]
def ECMQVAlgorithmSet : List ALGORITHM := [
  (mqvSinglePass_sha1kdf, .absent), (mqvSinglePass_recommendedKDF, .absent),
  (mqvSinglePass_specifiedKDF, .KeyDerivationFunction), (mqvFull_sha1kdf, .absent),
  (mqvFull_recommendedKDF, .absent), (mqvFull_specifiedKDF, .KeyDerivationFunction), (ecmqv, .absent),
  (mqvSinglePass_sha256kdf_scheme, .absent), (mqvSinglePass_sha384kdf_scheme, .absent),
  (mqvSinglePass_sha224kdf_scheme, .absent), (mqvSinglePass_sha512kdf_scheme, .absent),
  (mqvFull_sha256kdf_scheme, .absent), (mqvFull_sha384kdf_scheme, .absent), (mqvFull_sha224kdf_scheme, .absent),
  (mqvFull_sha512kdf_scheme, .absent)]
def KDFSet : List ALGORITHM := [
  (x9_63_kdf, .HashAlgorithm), (nist_concatenation_kdf, .HashAlgorithm), (tls_kdf, .HashAlgorithm),
  (ikev2_kdf, .HashAlgorithm)]
def ECIESAlgorithmSet : List ALGORITHM := [
  (ecies_recommendedParameters, .absent), (ecies_specifiedParameters, .ECIESParameters)]
def SYMENCSet : List ALGORITHM := [
  (xor_in_ecies, .absent), (tdes_cbc_in_ecies, .absent), (aes128_cbc_in_ecies, .absent),
  (aes192_cbc_in_ecies, .absent), (aes256_cbc_in_ecies, .absent), (aes128_ctr_in_ecies, .absent),
  (aes192_ctr_in_ecies, .absent), (aes256_ctr_in_ecies, .absent)]
def MACSet : List ALGORITHM := [
  (hmac_full_ecies, .HashAlgorithm), (hmac_half_ecies, .HashAlgorithm), (cmac_aes128_ecies, .absent),
  (cmac_aes192_ecies, .absent), (cmac_aes256_ecies, .absent)]
def ECWKTAlgorithmSet : List ALGORITHM := [
  (ecwkt_recommendedParameters, .absent), (ecwkt_specifiedParameters, .ECWKTParameters)]
def KeyWrapSet : List ALGORITHM := [
  (aes128_key_wrap, .absent), (aes192_key_wrap, .absent), (aes256_key_wrap, .absent)]
def ECCAlgorithmSet : List ALGORITHM :=
  ECDSAAlgorithmSet ++ ECDHAlgorithmSet ++ ECMQVAlgorithmSet ++ ECIESAlgorithmSet ++ ECWKTAlgorithmSet

structure ECIESParameters where
  (kdf sym mac : Option AlgorithmIdentifier)

instance ECIESParameters.syntax : Syntax ECIESParameters where
  value P := .sequence (optional 0 (P.kdf.map value) ++ optional 1 (P.sym.map value) ++ optional 2 (P.mac.map value))
  guess
    | .sequence l => do return ⟨← (find 0 l).mapM ofValue, ← (find 1 l).mapM ofValue, ← (find 2 l).mapM ofValue⟩
    | _ => none

structure ECWKTParameters where
  (kdf wrap : Option AlgorithmIdentifier)

instance ECWKTParameters.syntax : Syntax ECWKTParameters where
  value P := .sequence (optional 0 (P.kdf.map value) ++ optional 1 (P.wrap.map value))
  guess
    | .sequence l => do return ⟨← (find 0 l).mapM ofValue, ← (find 1 l).mapM ofValue⟩
    | _ => none

/-- C.5: the component `y`. -/
instance y : Syntax (Bool ⊕ Bytes) where
  value
    | .inl b => .boolean b
    | .inr f => value f
  guess
    | .boolean b => some (.inl b)
    | v => .inr <$> ofValue v

structure ECDSA_Sig_Value where
  (r s : Int)
  a : Option Int := none
  y : Option (Bool ⊕ Bytes) := none

instance ECDSA_Sig_Value.syntax : Syntax ECDSA_Sig_Value where
  value S := .sequence ([value S.r, value S.s] ++ (S.a.map value).toList ++ (S.y.map value).toList)
  guess
    | .sequence (r :: s :: rest) => do return ⟨← ofValue r, ← ofValue s, rest.findSome? ofValue, rest.findSome? ofValue⟩
    | _ => none

/-- C.5: the second choice is of the type ECDSA-Full-R. -/
inductive ECDSA_Signature
  | two_ints_plus (S : ECDSA_Sig_Value)
  | point_int (r : Bytes) (s : Int)

instance ECDSA_Signature.syntax : Syntax ECDSA_Signature where
  value
    | .two_ints_plus S => value S
    | .point_int r s => .tagged 0 (.sequence [value r, value s])
  guess
    | .tagged _ (.sequence [r, s]) => do return .point_int (← ofValue r) (← ofValue s)
    | v => .two_ints_plus <$> ofValue v

/-- C.5: a signature as certificates and CRLs represent it. -/
def ECDSA_Signature.bitString (S : ECDSA_Signature) : Option Bits := do return octetsToBits (whole (← encode S))

structure ECIES_Ciphertext_Value where
  (ephemeralPublicKey symmetricCiphertext macTag : Bytes)

instance ECIES_Ciphertext_Value.syntax : Syntax ECIES_Ciphertext_Value where
  value C := .sequence [value C.ephemeralPublicKey, value C.symmetricCiphertext, value C.macTag]
  guess
    | .sequence [R, EM, D] => do return ⟨← ofValue R, ← ofValue EM, ← ofValue D⟩
    | _ => none

/-- C.6. -/
structure ASN1SharedInfo where
  keyInfo : AlgorithmIdentifier
  (entityUInfo entityVInfo suppPubInfo suppPrivInfo : Option Bytes)

instance ASN1SharedInfo.syntax : Syntax ASN1SharedInfo where
  value I := .sequence (value I.keyInfo :: optional 0 (I.entityUInfo.map value) ++ optional 1 (I.entityVInfo.map value) ++
    optional 2 (I.suppPubInfo.map value) ++ optional 3 (I.suppPrivInfo.map value))
  guess
    | .sequence (keyInfo :: l) => do
      return ⟨← ofValue keyInfo, ← (find 0 l).mapM ofValue, ← (find 1 l).mapM ofValue, ← (find 2 l).mapM ofValue,
        ← (find 3 l).mapM ofValue⟩
    | _ => none

/-- C.7. -/
inductive SEC1_PDU
  | privateKey (x : ECPrivateKey)
  | spki (x : SubjectPublicKeyInfo)
  | ecdsa (x : ECDSA_Signature)
  | ecies (x : ECIES_Ciphertext_Value)
  | sharedinfo (x : ASN1SharedInfo)

instance SEC1_PDU.syntax : Syntax SEC1_PDU where
  value
    | .privateKey x => .tagged 0 (value x)
    | .spki x => .tagged 1 (value x)
    | .ecdsa x => .tagged 2 (value x)
    | .ecies x => .tagged 3 (value x)
    | .sharedinfo x => .tagged 4 (value x)
  guess
    | .tagged 0 v => .privateKey <$> ofValue v
    | .tagged 1 v => .spki <$> ofValue v
    | .tagged 2 v => .ecdsa <$> ofValue v
    | .tagged 3 v => .ecies <$> ofValue v
    | .tagged _ v => .sharedinfo <$> ofValue v
    | _ => none

end ASN1

end Standards.Sec1
