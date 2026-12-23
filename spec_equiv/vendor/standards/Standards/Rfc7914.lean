import Standards.Rfc8018.Fast

/-!
# RFC 7914, The scrypt Password-Based Key Derivation Function (August 2016)

`||` is `++` or `flatten`, and `xor` is `^^^`. On words, `+` is addition modulo 2^32.
-/
namespace Standards.Rfc7914
open X690 Fips180
open Rfc8017 (Positive AlgorithmIdentifier)
open Rfc8018 (KDF KeyDerivation PBKDF2 PBKDF2Algorithms HMAC.PRF)

/-- 2 and 5: the range of `N`. -/
def Cost (N r : Nat) : Prop := 1 < N ∧ N.isPowerOfTwo ∧ N < 2 ^ (128 * r / 8)

theorem Cost.pos {N r : Nat} (h : Cost N r) : 0 < N ∧ 0 < r := by
  cases r <;> simp [Cost] at h ⊢ <;> omega

/-- 2 and 6: the ranges of all parameters. -/
def Parameters (N r p dkLen : Nat) : Prop :=
  Cost N r ∧ (0 < p ∧ p ≤ ((2 ^ 32 - 1) * 32) / (128 * r)) ∧ (0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32)

/-- 2: the salts of the keys that are derived, one for each. -/
def RecommendedSalts (salts : List Bytes) : Prop := salts.Nodup

/-- 2: the values of `r` and `p` that appear to yield good results. -/
def RecommendedParameters (r p : Nat) : Prop := r = 8 ∧ p = 1

/-- 3, in the terms of [SALSA20SPEC]. -/
abbrev Word := BitVec 32

/-- 3: on the words in places `a`, `b`, `c` and `d`. -/
def quarterround (a b c d : Fin 16) (x : Vector Word 16) : Vector Word 16 :=
  let (y0, y1, y2, y3) := (x[a], x[b], x[c], x[d])
  let z1 := y1 ^^^ (y0 + y3).rotateLeft 7
  let z2 := y2 ^^^ (z1 + y0).rotateLeft 9
  let z3 := y3 ^^^ (z2 + z1).rotateLeft 13
  let z0 := y0 ^^^ (z3 + z2).rotateLeft 18
  x.set a z0 |>.set b z1 |>.set c z2 |>.set d z3

def columnround (x : Vector Word 16) : Vector Word 16 :=
  x |> quarterround 0 4 8 12 |> quarterround 5 9 13 1 |> quarterround 10 14 2 6 |> quarterround 15 3 7 11

def rowround (x : Vector Word 16) : Vector Word 16 :=
  x |> quarterround 0 1 2 3 |> quarterround 5 6 7 4 |> quarterround 10 11 8 9 |> quarterround 15 12 13 14

def doubleround (x : Vector Word 16) : Vector Word 16 := rowround (columnround x)

/-- 3: the function on words. -/
def core (x : Vector Word 16) : Vector Word 16 := Nat.repeat doubleround 4 x + x

/-- 3: the function on octets, with the words in little-endian order. -/
def Salsa (T : Vector Byte 64) : Vector Byte 64 :=
  let x := Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (natOfBytesLE (block 4 T.toList ⟨i, by bound⟩))
  ((core x).map (bytesLE (n := 4))).flatten

/-- 4: `B[0], …, B[2 * r - 1]`. -/
def blocks (r : Nat) (B : Vector Byte (128 * r)) : Vector (Vector Byte 64) (2 * r) :=
  .ofFn fun i => block 64 B.toList ⟨i, by bound⟩

/-- 4. -/
def scryptBlockMix (r : Nat) (B : Vector Byte (128 * r)) (h : 0 < r := by bound) : Vector Byte (128 * r) := Id.run do
  let B := blocks r B
  let mut Y := Vector.replicate (2 * r) (.replicate 64 0)
  -- 1.
  let mut X := B[2 * r - 1]
  -- 2.
  for i in List.finRange (2 * r) do
    let T := X ^^^ B[i]
    X := Salsa T
    Y := Y.set i X
  -- 3.
  let B' := (Vector.ofFn fun i : Fin r => Y[2 * i.val]) ++ (Vector.ofFn fun i : Fin r => Y[2 * i.val + 1])
  return B'.flatten.cast (by omega)

/-- 5, step 3. -/
def Integerify (r : Nat) (B : Vector Byte (128 * r)) (h : 0 < r := by bound) : Nat :=
  natOfBytesLE (blocks r B)[2 * r - 1]

/-- 5. -/
def scryptROMix (r : Nat) (B : Vector Byte (128 * r)) (N : Nat) (h : Cost N r := by bound) :
    Vector Byte (128 * r) := Id.run do
  have := h.pos
  have : NeZero N := ⟨by omega⟩
  let mut V := Vector.replicate N (.replicate (128 * r) 0)
  -- 1.
  let mut X := B
  -- 2.
  for i in List.finRange N do
    V := V.set i X
    X := scryptBlockMix r X
  -- 3.
  for _ in List.finRange N do
    let j := Integerify r X mod N
    let T := X ^^^ V[j]
    X := scryptBlockMix r T
  -- 4.
  return X

/-- 6: HMAC-SHA-256 takes the passphrase as its key and the salt, with four more octets, as its text. -/
abbrev Takes (P S : Bytes) : Prop := P.length < 2 ^ 61 ∧ S.length + 4 < 2 ^ 61 - 64

/-- 6: `PBKDF2-HMAC-SHA256`, on inputs that it does not refuse. -/
def PBKDF2_HMAC_SHA256 (P S : Bytes) (c dkLen : Nat)
    (h : Takes P S ∧ 0 < c ∧ 0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32 := by bound) : Vector Byte dkLen :=
  (PBKDF2 (HMAC.PRF SHA256.bytes) P S ⟨c, h.2.1⟩ ⟨dkLen, h.2.2.1⟩).get (by simp [PBKDF2, h])

/-- 6. -/
def scrypt (P S : Bytes) (N r p dkLen : Nat) (h : Parameters N r p dkLen := by bound) (hP : Takes P S := by bound) :
    Vector Byte dkLen := Id.run do
  have : 0 < p * (128 * r) ∧ p * (128 * r) ≤ (2 ^ 32 - 1) * 32 :=
    have := h.1.pos; ⟨Nat.mul_pos h.2.1.1 (by omega), (Nat.le_div_iff_mul_le (by omega)).1 h.2.1.2⟩
  -- 1.
  let B₀ := PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r))
  let mut B := Vector.ofFn fun i : Fin p =>
    block (128 * r) B₀.toList (i.cast (by have := h.1.pos; simp [*]))
  -- 2.
  for i in List.finRange p do
    B := B.set i (scryptROMix r B[i] N h.1)
  -- 3.
  return PBKDF2_HMAC_SHA256 P B.flatten 1 dkLen (by have := h.2.2; bound)

/-! ## 7 ASN.1 syntax -/

/-- 7. -/
def id_scrypt : OID := [1, 3, 6, 1, 4, 1, 11591, 4, 11]

structure Scrypt_params where
  salt : Bytes
  (costParameter blockSize parallelizationParameter : Positive)
  keyLength : Option Positive := none

instance Scrypt_params.syntax : Syntax Scrypt_params where
  value p := .sequence ([.octetString p.salt, value p.costParameter, value p.blockSize,
    value p.parallelizationParameter] ++ (p.keyLength.map value).toList)
  guess
    | .sequence (.octetString salt :: N :: r :: p :: rest) => do
      return ⟨salt, ← ofValue N, ← ofValue r, ← ofValue p, rest.head? >>= ofValue⟩
    | _ => none

instance (N r : Nat) : Decidable (Cost N r) := inferInstanceAs (Decidable (_ ∧ _))
instance (N r p dkLen : Nat) : Decidable (Parameters N r p dkLen) := inferInstanceAs (Decidable (_ ∧ _))

/-- 7: scrypt where RFC 8018 has PBKDF2, with `N` in the place of the iteration count. -/
def scrypt.KDF (r p : Nat) : KDF := fun P S N dkLen =>
  if h : _ ∧ _ then some (scrypt P S N r p dkLen h.1 h.2) else none

/-- 7: the set of RFC 8018 with its extension. -/
def PBES2_KDFs (a : AlgorithmIdentifier) : Option KeyDerivation := do
  if a.algorithm ≠ id_scrypt then PBKDF2Algorithms a else
  let p : Scrypt_params ← ofValue (← a.parameters)
  return ⟨scrypt.KDF p.blockSize p.parallelizationParameter, p.salt, p.costParameter, p.keyLength⟩

end Standards.Rfc7914
