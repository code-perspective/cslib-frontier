import Standards.Sp800232

/-! # SP 800-232: requirements that no algorithm states -/
namespace Standards.Sp800232

/-- 1: the four algorithms. -/
inductive Algorithm | AEAD128 | Hash256 | XOF128 | CXOF128
  deriving DecidableEq

/-- Table 2: the capacity that goes with a rate. -/
def capacity (rate : Nat) (_h : rate ≤ 320 := by bound) : Nat := 320 - rate

/-- 4.1.1 and 5: the rates. -/
def rate : Algorithm → Nat
  | .AEAD128 => 128
  | .Hash256 | .XOF128 | .CXOF128 => 64

/-- 4.2.2: the use of nonce masking, by whether context commitment and related-key security are concerns. -/
def RecommendedMasking (commitment relatedKey : Bool) : Prop := ¬commitment ∧ ¬relatedKey

/-- 4.3, R1: the generator of a key or a nonce-masking key, and the security strength that it supports. -/
def PermittedGenerator (approved : Bool) (supported : Nat) : Prop := approved ∧ supported ≥ 128

/-- 4.3, R1: a key or a nonce-masking key, beside the keys used for other purposes. -/
def PermittedKey (K : Vector Bool 128) (others : List Bits) : Prop := K.toList ∉ others

/-- 4.3, R3: the nonces of all encryptions under a key. -/
def PermittedNonces (nonces : List (Vector Bool 128)) : Prop := nonces.Nodup

/-- 4.3, R4: the lengths that may be selected, without or after a careful risk analysis. -/
def PermittedTruncation (analysed : Bool) (lam : Nat) [TagLength lam] : Prop := lam < 64 → analysed

/-- 4.3, R4: the lengths of all tags under a key. -/
def PermittedTagLengths (lams : List Nat) : Prop := lams.Pairwise (· = ·)

/-- 4.3, R5: the limit on decryption failures under a key, which is required for `64 ≤ λ` and recommended below. -/
def failureLimit (analysed : Bool) (lam : Nat) [TagLength lam] : Nat :=
  if 64 ≤ lam ∨ analysed then 2 ^ (lam - 32) else 1

def PermittedFailures (lam failures : Nat) : Prop := 64 ≤ lam → failures ≤ 2 ^ (lam - 32)

def RecommendedFailures (analysed : Bool) (lam : Nat) [TagLength lam] (failures : Nat) : Prop :=
  failures ≤ failureLimit analysed lam

/-- 4.3, R6: the number of bits that encryptions and decryptions process. Each is given by its nonce, its associated
data and its plaintext or ciphertext. -/
def processed (calls : List (Vector Bool 128 × Bits × Bits)) : Nat :=
  (calls.map fun (N, A, X) => N.size + A.length + X.length).sum

/-- 4.3, R6: the number of bits processed under a key. -/
def PermittedData (total : Nat) : Prop := total ≤ 8 * 2 ^ 54

/-- 4.3, R7: a key that stays in use after this many bits, and after this many failures. -/
def PermittedUse (total : Nat) : Prop := total < 8 * 2 ^ 54

def RecommendedUse (analysed : Bool) (lam : Nat) [TagLength lam] (failures : Nat) : Prop :=
  failures < failureLimit analysed lam

/-- 4.4.3: what Tables 7 and 8 assume of the pairs `(N, A)` of all encryptions under a key. -/
def Table7.Assumed (pairs : List (Vector Bool 128 × Bits)) : Prop :=
  pairs.Nodup ∧ ∀ pair ∈ pairs, (pairs.map (·.1)).count pair.1 ≤ 2 ^ 8

def Table8.Assumed (pairs : List (Vector Bool 128 × Bits)) : Prop := ∀ pair ∈ pairs, pairs.count pair ≤ 2 ^ 8

/-- 5.4: the functions of the streaming interface. -/
inductive Call | Init | Absorb | Squeeze
  deriving DecidableEq

/-- 5.4: the calls for a context, in order. -/
def PermittedCalls (calls : List Call) : Prop :=
  calls.head? = some .Init ∧ calls.count .Init = 1 ∧
    calls.Pairwise fun earlier later => earlier = .Squeeze → later ≠ .Absorb

/-- 6: the roles whose approval the text states. -/
inductive Role | hashFunction | XOF | withinHMAC

/-- 6: the algorithms approved for each role. -/
def PermittedRole (f : Algorithm) : Role → Prop
  | .hashFunction => f = .Hash256
  | .XOF => f = .XOF128 ∨ f = .CXOF128
  | .withinHMAC => False

/-- Table 13: `v`, `a`, `b`, `t` and `r / 8`. -/
def Table13 : Algorithm → BitVec 8 × BitVec 4 × BitVec 4 × BitVec 16 × BitVec 8
  | .AEAD128 => (1, 12, 8, 128, 16)
  | .Hash256 => (2, 12, 12, 256, 8)
  | .XOF128 => (3, 12, 12, 0, 8)
  | .CXOF128 => (4, 12, 12, 0, 8)

end Standards.Sp800232
