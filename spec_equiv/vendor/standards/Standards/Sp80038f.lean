import Standards.Modes

/-!
# SP 800-38F, Methods for Key Wrapping (December 2012)

In the notation of 4.4, `0^s` is `zeros s`, `[x]_s` is `binary x s`, `⊕` is `^^^`, `||` is `++` and `⌈x / 64⌉` is
`ceilDiv x 64`. The block cipher, the KEK and the designation enter every algorithm together, as the function
`CIPH_K` or its inverse `CIPH_K_inv`. Every length of Table 1 is valid.
-/
namespace Standards.Sp80038f

/-! ## 4 Definitions and notation -/

/-- 4.3. -/
def ICV1 : Vector Bool 64 := bitsMsb 0xA6A6A6A6A6A6A6A6#64
def ICV2 : Vector Bool 32 := bitsMsb 0xA65959A6#32

/-! ## 5 Preliminaries -/

/-- 5.1. -/
abbrev Block := Vector Bool 128

/-- 5.1: the transformation that is specified as the designated cipher function. -/
inductive Designation
  | forward
  | inverse

/-- 5.1: `CIPH_K` and its inverse, where `E` is the forward transformation and `D` the inverse transformation. -/
def Designation.CIPH (E D : Block → Block) : Designation → (Block → Block) × (Block → Block)
  | forward => (E, D)
  | inverse => (D, E)

/-- 5.1: the bit length of a KEK for AES. -/
def PermittedKEK (len : Nat) : Prop := len ∈ [128, 192, 256]

/-- 5.2. -/
abbrev Semiblock := Vector Bool 64

/-- 5.2: `n` semiblocks. -/
abbrev Semiblocks (n : Nat) := Vector Bool (64 * n)

/-- Table 1. The plaintext of KWP is counted in octets, and the others in semiblocks. -/
def KW_plaintext (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 2 ^ 54 - 1
def KW_ciphertext (n : Nat) : Prop := 3 ≤ n ∧ n ≤ 2 ^ 54
def KWP_plaintext (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 2 ^ 32 - 1
def KWP_ciphertext (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 2 ^ 29

/-- 5.3.2, 8: the valid lengths of a function under a KEK, where `limits` is the entry of Table 1. -/
def PermittedLengths (limits : Nat → Prop) (valid : List Nat) : Prop := valid ≠ [] ∧ ∀ n ∈ valid, limits n

/-- 5.3.2: the valid lengths `P` of plaintexts and `C` of ciphertexts, counted as in Table 1, correspond. -/
def RecommendedKWLengths (P C : List Nat) : Prop := P.map (· + 1) ⊆ C ∧ C ⊆ P.map (· + 1)
def RecommendedKWPLengths (P C : List Nat) : Prop := P.map (ceilDiv · 8 + 1) ⊆ C ∧ C ⊆ P.map (ceilDiv · 8 + 1)

/-! ## 6 Specifications of KW and KWP -/

variable {n : Nat}

/-- Algorithm 1: `W(S)`. In step 2, `A'` and `R'` have the superscript `t - 1`. `R[0]` and `R[1]` are not used. -/
def W (CIPH_K : Block → Block) (S : Semiblocks n) (h : 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := by bound) :
    Semiblocks n := Id.run do
  -- 1a.
  let s := 6 * (n - 1)
  -- 1b.
  let S (i : Nat) (h : 1 ≤ i ∧ i ≤ n := by omega) : Semiblock := block 64 S ⟨i - 1, by bound⟩
  -- 1c.
  let mut A := S 1
  -- 1d.
  let mut R : Vector Semiblock (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 2 n do
    R := R.set i (S i)
  for ⟨t, _⟩ in between 1 s do
    let (A', R') := (A, R)
    -- 2a.
    A := MSB 64 (CIPH_K (A' ++ R'[2])) ^^^ binary t 64
    -- 2b.
    for ⟨i, _⟩ in between 2 (n - 1) do
      R := R.set i R'[i + 1]
    -- 2c.
    R := R.set n (LSB 64 (CIPH_K (A' ++ R'[2])))
  -- 3a., 3b.
  let C (i : Nat) (h : 1 ≤ i ∧ i ≤ n) : Semiblock := if i = 1 then A else R[i]
  -- 3c.
  return (Vector.ofFn fun i : Fin n => C (i + 1) (by omega)).flatten.cast (by omega)

/-- Algorithm 2: `W⁻¹(C)`. In step 2, `A'` and `R'` have the superscript `t`. `R[0]` and `R[1]` are not used. -/
def W_inv (CIPH_K_inv : Block → Block) (C : Semiblocks n) (h : 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := by bound) :
    Semiblocks n := Id.run do
  -- 1a.
  let s := 6 * (n - 1)
  -- 1b.
  let C (i : Nat) (h : 1 ≤ i ∧ i ≤ n := by omega) : Semiblock := block 64 C ⟨i - 1, by bound⟩
  -- 1c.
  let mut A := C 1
  -- 1d.
  let mut R : Vector Semiblock (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 2 n do
    R := R.set i (C i)
  for ⟨t, _⟩ in (between 1 s).reverse do
    let (A', R') := (A, R)
    -- 2a.
    A := MSB 64 (CIPH_K_inv ((A' ^^^ binary t 64) ++ R'[n]))
    -- 2b.
    R := R.set 2 (LSB 64 (CIPH_K_inv ((A' ^^^ binary t 64) ++ R'[n])))
    -- 2c.
    for ⟨i, _⟩ in between 2 (n - 1) do
      R := R.set (i + 1) R'[i]
  -- 3a., 3b.
  let S (i : Nat) (h : 1 ≤ i ∧ i ≤ n) : Semiblock := if i = 1 then A else R[i]
  -- 3c.
  return (Vector.ofFn fun i : Fin n => S (i + 1) (by omega)).flatten.cast (by omega)

/-- Algorithm 3: `KW-AE(P)`. -/
def KW_AE (CIPH_K : Block → Block) (P : Semiblocks n) (h : KW_plaintext n) : Semiblocks (n + 1) :=
  -- 1., 2.
  let S : Semiblocks (n + 1) := (ICV1 ++ P).cast (by omega)
  -- 3.
  W CIPH_K S (by unfold KW_plaintext at h; omega)

/-- Algorithm 4: `KW-AD(C)`. FAIL is `none`. -/
def KW_AD (CIPH_K_inv : Block → Block) (C : Semiblocks n) (h : KW_ciphertext n) : Option (Semiblocks (n - 1)) :=
  have : 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := (by unfold KW_ciphertext at h; omega)
  -- 1., 2.
  let S := W_inv CIPH_K_inv C
  -- 3.
  if MSB 64 S ≠ ICV1 then none else
  -- 4.
  some (LSB (64 * (n - 1)) S)

/-- Algorithm 5: `KWP-AE(P)`. -/
def KWP_AE (CIPH_K : Block → Block) (P : Bits) (h : 8 ∣ len(P) ∧ KWP_plaintext (len(P) / 8)) :
    Semiblocks (ceilDiv len(P) 64 + 1) :=
  have : 8 ∣ len(P) ∧ 1 ≤ len(P) / 8 ∧ len(P) / 8 < 2 ^ 32 := (by unfold KWP_plaintext at h; omega)
  -- 1., 2.
  let padlen := 8 * ceilDiv len(P) 64 - len(P) / 8
  -- 3.
  let PAD := zeros (8 * padlen)
  -- 4.
  let S : Semiblocks (ceilDiv len(P) 64 + 1) :=
    (ICV2 ++ binary (len(P) / 8) 32 ++ first len(P) P ++ PAD).cast (by simp +zetaDelta [ceilDiv]; omega)
  -- 5.
  if h : len(P) ≤ 64 then (CIPH_K (S.cast (by unfold ceilDiv; omega))).cast (by unfold ceilDiv; omega)
  else W CIPH_K S (by unfold ceilDiv; omega)

/-- Algorithm 6: `KWP-AD(C)`. FAIL is `none`. -/
def KWP_AD (CIPH_K_inv : Block → Block) (C : Semiblocks n) (h : KWP_ciphertext n) : Option Bits :=
  have : 2 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := (by unfold KWP_ciphertext at h; omega)
  -- 1., 2., 3.
  let S : Semiblocks n :=
    if h : n = 2 then (CIPH_K_inv (C.cast (by omega))).cast (by omega) else W_inv CIPH_K_inv C
  -- 4.
  if MSB 32 S ≠ ICV2 then none else
  -- 5.
  let Plen := int (LSB 32 (MSB 64 S))
  -- 6.
  let padlen : Int := 8 * (n - 1) - Plen
  -- 7.
  if h : padlen < 0 ∨ padlen > 7 then none else
  -- 8.
  if LSB (8 * padlen.toNat) S ≠ zeros (8 * padlen.toNat) then none else
  -- 9.
  some (MSB (8 * Plen) (LSB (64 * (n - 1)) S))

/-! ## Appendices -/

/-- A.1: the plaintexts in all invocations of the authenticated-encryption function under a KEK. -/
def RecommendedPlaintexts (plaintexts : List Bits) : Prop := plaintexts.Nodup

/-- A.1: the data with a nonce of `s` bits before encryption, and without it after decryption. -/
def prepend {s : Nat} (nonce : Vector Bool s) (data : Bits) : Bits := nonce.toList ++ data

def discard (s : Nat) (P : Bits) (h : s ≤ len(P) := by bound) : Vector Bool (len(P) - s) := LSB (len(P) - s) P

/-- A.2: the bound on the strength of a protected key, from its own strength, the resistance of the KEK to brute force
search and the length of the KEK. -/
def impliedStrength (key resistance len : Nat) : Nat := min key (min resistance len)

/-- A.2: the strength of the generation and management of a KEK, and those of the keys that it protects. -/
def RecommendedStrength (management : Nat) (keys : List Nat) : Prop := ∀ key ∈ keys, key ≤ management

end Standards.Sp80038f
