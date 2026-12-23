import Standards.Fips202.Fast

/-!
# SP 800-185, SHA-3 Derived Functions (December 2016)

In the notation of 2.2, `0^s` is `zeros s`, `len(X)` is `X.length` and `||` is `++`. The empty string `""` is `[]`.
The validity conditions of a function are its argument `h`, but for `w > 0` and `0 < B`, which are `NeZero`, and
`0 ≤ x` and `0 ≤ L`, which hold in `Nat`.
Lean evaluates `2 ^ 2040` in them only with the option that is set below.
Appendix A, a second definition of KMAC, TupleHash and ParallelHash, is in the namespace `Sp800185.A`.
-/
namespace Standards.Sp800185
open Fips202
set_option exponentiation.threshold 2040

/-! ## 2 Glossary -/

/-- 2.2. -/
def enc8 (i : Nat) (h : i ≤ 255 := by bound) : Vector Bool 8 := bitsLsb (.ofNatLT i (by omega))

/-- 2: a character string in double quotes, with one byte for each character. -/
def ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 2 ^ 7 := by decide) : Bits :=
  s.toList.attach.flatMap fun c => enc8 c.val.toNat (by have := h c c.2; omega)

/-- 2. -/
@[simp] theorem length_ascii (s : String) (h) : (ascii s h).length = 8 * s.toList.length := by
  simp [ascii, List.map_const', Nat.mul_comm]

/-- 2.3.1. The smallest integer from `n` on for which `2^(8n) > x`. The search ends because `n < 2^(8n)`. -/
def smallest (x n : Nat) : Nat :=
  if 2 ^ (8 * n) > x then n else smallest x (n + 1)
termination_by x - n
decreasing_by have := Nat.lt_two_pow_self (n := 8 * n); omega

/-- 2.3.1. What steps 2 and 4 need of step 1. -/
theorem smallest_bounds (x n : Nat) (h : x < 2 ^ 2040) (hn : n ≤ 255) :
    x < 2 ^ (8 * smallest x n) ∧ smallest x n ≤ 255 := by
  fun_induction smallest x n with
  | case1 => omega
  | case2 n _ ih => exact ih (Nat.lt_of_le_of_ne hn (by rintro rfl; omega))

/-- 2.3.1. -/
def right_encode (x : Nat) (h : x < 2 ^ 2040 := by bound) : Bits :=
  have := smallest_bounds x 1 h (by omega)
  -- 1.
  let n := smallest x 1
  -- 2.
  let x := bytesBE (n := n) (.ofNatLT x this.1)
  -- 3.
  let O (i : Fin n) : Bits := enc8 x[i].toNat
  -- 4., 5.
  (List.finRange n).flatMap O ++ (enc8 n this.2).toList

/-- 2.3.1. -/
def left_encode (x : Nat) (h : x < 2 ^ 2040 := by bound) : Bits :=
  have := smallest_bounds x 1 h (by omega)
  -- 1.
  let n := smallest x 1
  -- 2.
  let x := bytesBE (n := n) (.ofNatLT x this.1)
  -- 3.
  let O (i : Fin n) : Bits := enc8 x[i].toNat
  -- 4., 5.
  (enc8 n this.2).toList ++ (List.finRange n).flatMap O

/-- 2.3.2. -/
def encode_string (S : Bits) (h : S.length < 2 ^ 2040 := by bound) : Bits :=
  -- 1.
  left_encode S.length ++ S

/-- 2.3.3. The first loop, which ends because a multiple of 8 comes nearer. -/
def padToByte (z : Bits) : Bits :=
  -- 2.
  if z.length mod 8 ≠ 0 then padToByte (z ++ [0]) else z
termination_by (-z.length mod 8).val
decreasing_by simp [Standards.mod, Fin.ext_iff] at *; omega

/-- 2.3.3. The second loop, which ends because a multiple of `w` comes nearer. -/
def padToBlock (w : Nat) [NeZero w] (z : Bits) : Bits :=
  -- 3.
  if (z.length / 8) mod w ≠ 0 then padToBlock w (z ++ [0, 0, 0, 0, 0, 0, 0, 0]) else z
termination_by (-(z.length / 8) mod w).val
decreasing_by
  have := Nat.pos_of_neZero w
  have (q e : Int) (h : 0 ≤ w - q % w - e ∧ w - q % w - e < w) : -(q + e) % w = w - q % w - e := by
    rw [← Int.emod_eq_of_lt h.1 h.2, Int.emod_def q, ← Int.add_mul_emod_self_left _ w (1 + q / w)]
    congr 1; grind
  have h0 := this (z.length / 8) 0; have h1 := this (z.length / 8) 1
  have := Int.emod_lt_of_pos (z.length / 8) (b := w)
  have : ((z.length : Int) + 8) / 8 = z.length / 8 + 1 := by omega
  simp [Standards.mod, Fin.ext_iff, this] at *; omega

/-- 2.3.3. -/
def bytepad (X : Bits) (w : Nat) [NeZero w] (h : w < 2 ^ 2040 := by bound) : Bits :=
  -- 1.
  let z := left_encode w ++ X
  -- 2.
  let z := padToByte z
  -- 3., 4.
  padToBlock w z

/-- 2.3.4. -/
def substring (X : Bits) (a b : Nat) : Bits :=
  -- 1.
  if _ : a ≥ b ∨ a ≥ X.length then []
  -- 2.
  else if _ : b ≤ X.length then first (b - a) (X.drop a)
  -- 3.
  else first (X.length - a) (X.drop a)

/-! ## 3 cSHAKE -/

/-- 3.3. -/
def cSHAKE128 (X : Bits) (L : Nat) (N S : Bits) (h : N.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L :=
  -- 1.
  if N = [] ∧ S = [] then SHAKE128 X L
  -- 2.
  else KECCAK 256 (bytepad (encode_string N ++ encode_string S) 168 ++ X ++ [0, 0]) L

/-- 3.3. -/
def cSHAKE256 (X : Bits) (L : Nat) (N S : Bits) (h : N.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L :=
  -- 1.
  if N = [] ∧ S = [] then SHAKE256 X L
  -- 2.
  else KECCAK 512 (bytepad (encode_string N ++ encode_string S) 136 ++ X ++ [0, 0]) L

/-! ## 4 KMAC -/

/-- 4.3. -/
def KMAC128 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 168 ++ X ++ right_encode L
  -- 2.
  cSHAKE128 newX L (ascii "KMAC") S

/-- 4.3. -/
def KMAC256 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 136 ++ X ++ right_encode L
  -- 2.
  cSHAKE256 newX L (ascii "KMAC") S

/-- 4.3.1. -/
def KMACXOF128 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 168 ++ X ++ right_encode 0
  -- 2.
  cSHAKE128 newX L (ascii "KMAC") S

/-- 4.3.1. -/
def KMACXOF256 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 136 ++ X ++ right_encode 0
  -- 2.
  cSHAKE256 newX L (ascii "KMAC") S

/-! ## 5 TupleHash -/

/-- 5.3. -/
def TupleHash128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode L
  -- 5.
  return cSHAKE128 newX L (ascii "TupleHash") S

/-- 5.3. -/
def TupleHash256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode L
  -- 5.
  return cSHAKE256 newX L (ascii "TupleHash") S

/-- 5.3.1. -/
def TupleHashXOF128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode 0
  -- 5.
  return cSHAKE128 newX L (ascii "TupleHash") S

/-- 5.3.1. -/
def TupleHashXOF256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode 0
  -- 5.
  return cSHAKE256 newX L (ascii "TupleHash") S

/-! ## 6 ParallelHash -/

/-- 6.3. The number of blocks is in the range of `right_encode`. -/
theorem blocks_lt {m B : Nat} [NeZero B] (h : ceilDiv m B < 2 ^ 2040) : ceilDiv m (8 * B) < 2 ^ 2040 :=
  Nat.lt_of_le_of_lt (ceilDiv_le (Nat.le_trans (le_ceilDiv_mul m B) (Nat.mul_le_mul_left _ (by omega)))) h

/-- 6.3. -/
def ParallelHash128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ cSHAKE128 (substring X (i.val * B * 8) ((i.val + 1) * B * 8)) 256 [] []
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode L
  -- 5.
  let newX := z
  -- 6.
  return cSHAKE128 newX L (ascii "ParallelHash") S

/-- 6.3. -/
def ParallelHash256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ cSHAKE256 (substring X (i.val * B * 8) ((i.val + 1) * B * 8)) 512 [] []
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode L
  -- 5.
  let newX := z
  -- 6.
  return cSHAKE256 newX L (ascii "ParallelHash") S

/-- 6.3.1. -/
def ParallelHashXOF128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ cSHAKE128 (substring X (i.val * B * 8) ((i.val + 1) * B * 8)) 256 [] []
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode 0
  -- 5.
  let newX := z
  -- 6.
  return cSHAKE128 newX L (ascii "ParallelHash") S

/-- 6.3.1. -/
def ParallelHashXOF256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ cSHAKE256 (substring X (i.val * B * 8) ((i.val + 1) * B * 8)) 512 [] []
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode 0
  -- 5.
  let newX := z
  -- 6.
  return cSHAKE256 newX L (ascii "ParallelHash") S

/-! ## 8 Security considerations -/

/-- 8.4.1: the keys that an application may select, if it requires the security strength `s`. -/
def PermittedKey (s : Nat) (K : Bits) : Prop := ¬K.length < s

/-- 8.4.2: the output lengths that an application may select for a MAC, without or after a risk analysis. -/
def PermittedLength (analysed : Bool) (L : Nat) : Prop := ¬L < 32 ∧ (L < 64 → analysed)

/-! ## A KMAC, TupleHash and ParallelHash in terms of KECCAK[c] -/

namespace A

/-- A. -/
def KMAC128 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 168 ++ X ++ right_encode L
  -- 2.
  let T := bytepad (encode_string (ascii "KMAC") ++ encode_string S) 168
  -- 3.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def KMAC256 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 136 ++ X ++ right_encode L
  -- 2.
  let T := bytepad (encode_string (ascii "KMAC") ++ encode_string S) 136
  -- 3.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def KMACXOF128 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 168 ++ X ++ right_encode 0
  -- 2.
  let T := bytepad (encode_string (ascii "KMAC") ++ encode_string S) 168
  -- 3.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def KMACXOF256 (K X : Bits) (L : Nat) (S : Bits)
    (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K) 136 ++ X ++ right_encode 0
  -- 2.
  let T := bytepad (encode_string (ascii "KMAC") ++ encode_string S) 136
  -- 3.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def TupleHash128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode L
  -- 5.
  let T := bytepad (encode_string (ascii "TupleHash") ++ encode_string S) 168
  -- 6.
  return KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def TupleHash256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode L
  -- 5.
  let T := bytepad (encode_string (ascii "TupleHash") ++ encode_string S) 136
  -- 6.
  return KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def TupleHashXOF128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode 0
  -- 5.
  let T := bytepad (encode_string (ascii "TupleHash") ++ encode_string S) 168
  -- 6.
  return KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def TupleHashXOF256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ Y ∈ X, Y.length < 2 ^ 2040) ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in List.finRange n do
    z := z ++ encode_string X[i] (h.1 _ (List.getElem_mem _))
  -- 4.
  let newX := z ++ right_encode 0
  -- 5.
  let T := bytepad (encode_string (ascii "TupleHash") ++ encode_string S) 136
  -- 6.
  return KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def ParallelHash128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ KECCAK 256 (substring X (i.val * B * 8) ((i.val + 1) * B * 8) ++ [1, 1, 1, 1]) 256
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode L
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string (ascii "ParallelHash") ++ encode_string S) 168
  -- 7.
  return KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def ParallelHash256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ KECCAK 512 (substring X (i.val * B * 8) ((i.val + 1) * B * 8) ++ [1, 1, 1, 1]) 512
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode L
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string (ascii "ParallelHash") ++ encode_string S) 136
  -- 7.
  return KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def ParallelHashXOF128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ KECCAK 256 (substring X (i.val * B * 8) ((i.val + 1) * B * 8) ++ [1, 1, 1, 1]) 256
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode 0
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string (ascii "ParallelHash") ++ encode_string S) 168
  -- 7.
  return KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def ParallelHashXOF256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ S.length < 2 ^ 2040 := by bound) :
    Vector Bool L := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B
  -- 3.
  for i in List.finRange n do
    z := z ++ KECCAK 512 (substring X (i.val * B * 8) ((i.val + 1) * B * 8) ++ [1, 1, 1, 1]) 512
  -- 4.
  z := z ++ right_encode n (blocks_lt h.2.1) ++ right_encode 0
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string (ascii "ParallelHash") ++ encode_string S) 136
  -- 7.
  return KECCAK 512 (T ++ newX ++ [0, 0]) L

end A

/-! ## B Hashing into a range -/

/-- B: `⌈lg(R)⌉`. -/
def ceilLg (R : Nat) [NeZero R] : Nat := (2 * R - 1).log2

/-- B. -/
def bits_to_integer (b : Bits) : Nat :=
  -- 1., 2., 3.
  natOfBitsMsb b

/-- B. The hash function `H` has all its inputs but the length, which has to be `Valid` for it, and `k + extra` bits
are requested. -/
def hashIntoRange {Valid : Nat → Prop} (H : (L : Nat) → Valid L → Vector Bool L) (R : Nat) [NeZero R]
    (extra : Nat := 0) (h : Valid (ceilLg R + 128 + extra) := by bound) : Fin R :=
  -- 1.
  let k := ceilLg R + 128
  -- 2.
  let Z := H (k + extra) h
  -- 3.
  bits_to_integer Z mod R

end Standards.Sp800185
