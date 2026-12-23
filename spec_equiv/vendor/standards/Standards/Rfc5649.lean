import Standards.Pkix
import Standards.Rfc3394

/-!
# RFC 5649, Advanced Encryption Standard (AES) Key Wrap with Padding Algorithm (August 2009)

In the notation of 2, `ENC` and `DEC` are `AES` and `AES_1` of RFC 3394, and `|` is `++`. The text numbers the
plaintext octets and blocks from 1, so that its `P[i]` is `P[i - 1]`.
-/
namespace Standards.Rfc5649
open X690 (OID)
open Fips197 (Combination byte)
open Rfc3394 (KEK Block64 AES AES_1 wrap unwrapRegisters aes id_aes128_wrap id_aes192_wrap id_aes256_wrap)
open Rfc8017 (AlgorithmIdentifier)

variable {Nk Nr n : Nat} [Combination Nk Nr]

/-- 3: the high-order half of the AIV. -/
def constant : Vector Bool 32 := bitsMsb 0xA65959A6#32

/-- 3. -/
def AIV (MLI : Nat) (h : MLI < 2 ^ 32 := by bound) : Block64 := constant ++ binary MLI 32

/-- 3: the integrity check of the AIV in `A` for the output data `P`. It gives the MLI if the AIV is valid. -/
def checkAIV (A : Block64) (P : Vector Block64 n) : Option {MLI : Nat // MLI ≤ 8 * n} :=
  -- 1.
  if MSB 32 A ≠ constant then none else
  -- 2.
  if h : ¬(8 * (n - 1 : Int) < int (LSB 32 A) ∧ int (LSB 32 A) ≤ 8 * n) then none else
  let MLI := int (LSB 32 A)
  -- 3.
  let b := 8 * n - MLI
  if LSB (8 * b) P.flatten ≠ zeros (8 * b) then none else
  some ⟨MLI, by omega⟩

/-- 4.1: the length of `m` octets with their padding. -/
def r (m : Nat) : Nat := if 8 ∣ m then m else 8 * (m / 8 + 1)

/-- 4.1: the extended key wrapping process. -/
def extendedWrap (K : KEK Nk) (Q : Bytes) (h : 1 ≤ Q.length ∧ Q.length < 2 ^ 32 := by bound) :
    Vector Block64 (r Q.length / 8 + 1) :=
  let m := Q.length
  -- 1.
  let Q := Q ++ .replicate (r m - m) 0
  have : Q.length = r m ∧ m ≤ r m ∧ r m < m + 8 ∧ 8 ∣ r m := (by simp +zetaDelta [r]; split <;> omega)
  let n := r m / 8
  let P : Vector Block64 n := .ofFn fun i => first 64 (bitsOfBytesMsb (block 8 Q ⟨i, by bound⟩))
  -- 2.
  let A := AIV m
  if h : Q.length = 8 then
    let C := AES K (A ++ P[0])
    #v[MSB 64 C, LSB 64 C].cast (by bound)
  else wrap K A P

/-- 4.2: the extended key unwrapping process. The error is `none`. -/
def extendedUnwrap (K : KEK Nk) (C : Vector Block64 (n + 1)) (h : 1 ≤ n ∧ 6 * n < 2 ^ 64 := by bound) :
    Option Bytes := do
  -- 1.
  let (A, P) : Block64 × Vector Block64 n :=
    if h : n = 1 then
      let B := AES_1 K (C[0] ++ C[1])
      (MSB 64 B, #v[LSB 64 B].cast (by omega))
    else
      let (A, R) := unwrapRegisters K C
      (A, .ofFn fun i => R[i.val + 1])
  -- 2.
  let ⟨m, _⟩ ← checkAIV A P
  -- 3.
  let P := P.flatten
  return (between 1 m).map fun ⟨i, _⟩ => byte (LSB 8 (MSB (8 * i) P))

/-- 5. -/
def id_aes128_wrap_pad : OID := aes ++ [8]
def id_aes192_wrap_pad : OID := aes ++ [28]
def id_aes256_wrap_pad : OID := aes ++ [48]

/-- 5: each identifier with the size of its KEK in bits. -/
def sizesOfKEK : List (OID × Nat) :=
  [(id_aes128_wrap_pad, 128), (id_aes192_wrap_pad, 192), (id_aes256_wrap_pad, 256)]

/-- 5: the six algorithm identifiers, whose parameters are absent. -/
def identifiers : List AlgorithmIdentifier := List.map Pkix.absent
  [id_aes128_wrap, id_aes128_wrap_pad, id_aes192_wrap, id_aes192_wrap_pad, id_aes256_wrap, id_aes256_wrap_pad]

/-- 7: the strength of a KEK, and those of the keys that it protects and of the other algorithms in a system. -/
def PermittedStrength (KEK : Nat) (others : List Nat) : Prop := ∀ other ∈ others, other ≤ KEK

/-- 7: the bound on the security of data under a wrapped key. -/
def effectiveSecurity (KEK wrapped : Nat) : Nat := min KEK wrapped

end Standards.Rfc5649
