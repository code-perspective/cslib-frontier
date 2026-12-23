import Standards.Modes

/-!
# SP 800-38A, Block Cipher Modes of Operation: Methods and Techniques (December 2001)

In the notation of 4.2.2, `|` is `++` and `⊕` is `^^^`. The block cipher and the key enter every mode
together, as the function `CIPH_K` or its inverse `CIPH_K_inv`.
-/
namespace Standards.Sp80038a

variable {α : Type} {b n s u m : Nat}

/-! ## 4 Definitions, abbreviations, and symbols -/

/-- 4.2.1: `X_j` in a sequence `X_1, …, X_n`, written `X⟦j⟧`. -/
def term (X : Vector α n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n := by bound) : α := X[j - 1]

@[inherit_doc term] scoped macro:max X:term noWs "⟦" j:term "⟧" : term => `((term $X $j :))

/-- 4.2.1: the sequence `X` after `X_j = x`. -/
def assign (X : Vector α n) (j : Nat) (x : α) (h : 1 ≤ j ∧ j ≤ n := by bound) : Vector α n := X.set (j - 1) x

/-- 4.2.1: the sequence with `X_j = f j` for `j = 1 … n`. -/
def sequence (n : Nat) (f : (j : Nat) → 1 ≤ j ∧ j ≤ n → α) : Vector α n := .ofFn fun i => f (i + 1) (by omega)

/-! ## 5 Preliminaries -/

/-- 5.1. -/
abbrev Block (b : Nat) := Vector Bool b

/-- 5.2, for ECB, CBC and CFB: a string of `ns` bits as `n` strings of `s` bits. -/
def segments (n s : Nat) [NeZero s] (X : Bits) (h : len(X) = n * s := by bound) : Vector (Vector Bool s) n :=
  .ofFn fun i => block s X (i.cast (by simp [h, Nat.pos_of_neZero]))

/-- 5.2, for OFB and CTR: `X_1, …, X_(n-1), X*_n`. -/
structure Blocks (b n u : Nat) where
  complete : Vector (Block b) (n - 1)
  last : Vector Bool u
  sizes : 1 ≤ n ∧ 1 ≤ u ∧ u ≤ b

/-- 5.2: `n` and `u` for a message of `l` bits. -/
abbrev count (l b : Nat) [NeZero b] : Nat := ceilDiv l b
abbrev rest (l b : Nat) [NeZero b] : Nat := l - (count l b - 1) * b

theorem count_rest {l : Nat} (b : Nat) [NeZero b] (h : 1 ≤ l) :
    l = (count l b - 1) * b + rest l b ∧ 1 ≤ count l b ∧ 1 ≤ rest l b ∧ rest l b ≤ b := by
  have := Nat.pos_of_neZero b; have := le_ceilDiv_mul l b; have := Nat.div_mul_le_self (l + (b - 1)) b
  simp only [rest, count, ceilDiv] at *
  generalize (l + (b - 1)) / b = k at *
  cases k <;> simp [Nat.succ_mul] at * <;> omega

/-- 5.2: a string as such a sequence, and the sequence as a string. -/
def Blocks.ofBits (b : Nat) [NeZero b] (X : Bits) (h : 1 ≤ len(X) := by bound) :
    Blocks b (count len(X) b) (rest len(X) b) :=
  have := count_rest b h
  { complete := segments _ b (MSB ((count len(X) b - 1) * b) X)
    last := LSB _ X
    sizes := this.2 }

def Blocks.toBits (X : Blocks b n u) : Vector Bool ((n - 1) * b + u) := X.complete.flatten ++ X.last

/-! ## 6 Block cipher modes of operation

Terms of a sequence are zero until an equation sets them. -/

/-- 6.1. -/
def ECB_Encryption (CIPH_K : Block b → Block b) (P : Vector (Block b) n) (_h : 1 ≤ n := by bound) :
    Vector (Block b) n :=
  sequence n fun j _ => CIPH_K P⟦j⟧

def ECB_Decryption (CIPH_K_inv : Block b → Block b) (C : Vector (Block b) n) (_h : 1 ≤ n := by bound) :
    Vector (Block b) n :=
  sequence n fun j _ => CIPH_K_inv C⟦j⟧

/-- 6.2. -/
def CBC_Encryption (CIPH_K : Block b → Block b) (IV : Block b) (P : Vector (Block b) n)
    (h : 1 ≤ n := by bound) : Vector (Block b) n := Id.run do
  let mut C := Vector.replicate n (zeros b)
  C := assign C 1 (CIPH_K (P⟦1⟧ ^^^ IV))
  for ⟨j, _⟩ in between 2 n do
    C := assign C j (CIPH_K (P⟦j⟧ ^^^ C⟦j - 1⟧))
  return C

def CBC_Decryption (CIPH_K_inv : Block b → Block b) (IV : Block b) (C : Vector (Block b) n)
    (h : 1 ≤ n := by bound) : Vector (Block b) n := Id.run do
  let mut P := Vector.replicate n (zeros b)
  P := assign P 1 (CIPH_K_inv C⟦1⟧ ^^^ IV)
  for ⟨j, _⟩ in between 2 n do
    P := assign P j (CIPH_K_inv C⟦j⟧ ^^^ C⟦j - 1⟧)
  return P

/-- 6.3. `P` and `C` are the sequences of segments `P#` and `C#`. -/
def CFB_Encryption (CIPH_K : Block b → Block b) (IV : Block b) (P : Vector (Vector Bool s) n)
    (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b := by bound) : Vector (Vector Bool s) n := Id.run do
  let mut I := Vector.replicate n (zeros b)
  let mut O := Vector.replicate n (zeros b)
  let mut C := Vector.replicate n (zeros s)
  for ⟨j, _⟩ in between 1 n do
    I := assign I j (if h₁ : j = 1 then IV else (LSB (b - s) I⟦j - 1⟧ ++ C⟦j - 1⟧).cast (by omega))
    O := assign O j (CIPH_K I⟦j⟧)
    C := assign C j (P⟦j⟧ ^^^ MSB s O⟦j⟧)
  return C

def CFB_Decryption (CIPH_K : Block b → Block b) (IV : Block b) (C : Vector (Vector Bool s) n)
    (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b := by bound) : Vector (Vector Bool s) n := Id.run do
  let mut I := Vector.replicate n (zeros b)
  let mut O := Vector.replicate n (zeros b)
  let mut P := Vector.replicate n (zeros s)
  for ⟨j, _⟩ in between 1 n do
    I := assign I j (if h₁ : j = 1 then IV else (LSB (b - s) I⟦j - 1⟧ ++ C⟦j - 1⟧).cast (by omega))
    O := assign O j (CIPH_K I⟦j⟧)
    P := assign P j (C⟦j⟧ ^^^ MSB s O⟦j⟧)
  return P

/-- 6.4. -/
def OFB_Encryption (CIPH_K : Block b → Block b) (IV : Block b) (P : Blocks b n u) : Blocks b n u := Id.run do
  have := P.sizes
  let mut I := Vector.replicate n (zeros b)
  let mut O := Vector.replicate n (zeros b)
  for ⟨j, _⟩ in between 1 n do
    I := assign I j (if h₁ : j = 1 then IV else O⟦j - 1⟧)
    O := assign O j (CIPH_K I⟦j⟧)
  let C := sequence (n - 1) fun j _ => P.complete⟦j⟧ ^^^ O⟦j⟧
  let C' := P.last ^^^ MSB u O⟦n⟧
  return ⟨C, C', this⟩

def OFB_Decryption (CIPH_K : Block b → Block b) (IV : Block b) (C : Blocks b n u) : Blocks b n u := Id.run do
  have := C.sizes
  let mut I := Vector.replicate n (zeros b)
  let mut O := Vector.replicate n (zeros b)
  for ⟨j, _⟩ in between 1 n do
    I := assign I j (if h₁ : j = 1 then IV else O⟦j - 1⟧)
    O := assign O j (CIPH_K I⟦j⟧)
  let P := sequence (n - 1) fun j _ => C.complete⟦j⟧ ^^^ O⟦j⟧
  let P' := C.last ^^^ MSB u O⟦n⟧
  return ⟨P, P', this⟩

/-- 6.5. -/
def CTR_Encryption (CIPH_K : Block b → Block b) (T : Vector (Block b) n) (P : Blocks b n u) : Blocks b n u :=
  have := P.sizes
  let O := sequence n fun j _ => CIPH_K T⟦j⟧
  let C := sequence (n - 1) fun j _ => P.complete⟦j⟧ ^^^ O⟦j⟧
  let C' := P.last ^^^ MSB u O⟦n⟧
  ⟨C, C', this⟩

def CTR_Decryption (CIPH_K : Block b → Block b) (T : Vector (Block b) n) (C : Blocks b n u) : Blocks b n u :=
  have := C.sizes
  let O := sequence n fun j _ => CIPH_K T⟦j⟧
  let P := sequence (n - 1) fun j _ => C.complete⟦j⟧ ^^^ O⟦j⟧
  let P' := C.last ^^^ MSB u O⟦n⟧
  ⟨P, P', this⟩

/-! ## Appendices -/

/-- A: the example of a padding method, for blocks or segments of `s` bits. -/
def pad (s : Nat) [NeZero s] (X : Bits) : Bits := X ++ ([1] : Bits) ++ zeros (-(len(X) + 1) mod s)

/-- B.1: the standard incrementing function. -/
def increment (X : Vector Bool m) : Vector Bool m :=
  let x := (int X + 1) mod 2 ^ m
  binary x m x.isLt

/-- B.1: the specific part of a block that is incremented, with a one at the position of each of its bits. -/
structure Part (b : Nat) where
  mask : Block b
  positive : 1 ∈ mask

/-- B.1: the positions of the part from left to right, their number `m`, and the string of `m` bits in a block. -/
def Part.positions (part : Part b) : List (Fin b) := (List.finRange b).filter (part.mask[·])

abbrev Part.size (part : Part b) : Nat := part.positions.length

def Part.bits (part : Part b) (X : Block b) : Vector Bool part.size := .ofFn fun i => X[part.positions[i]]

/-- B.1: the standard incrementing function, applied to the part. -/
def Part.increment (part : Part b) (X : Block b) : Block b :=
  let Y := Sp80038a.increment (part.bits X)
  .ofFn fun p => if h : p ∈ part.positions then Y[part.positions.idxOf p]'(List.idxOf_lt_length_of_mem h) else X[p]

/-- B.1: the same for the `m` least significant bits, as in the example. -/
def incrementLSB (m : Nat) (X : Block b) (_h : 1 ≤ m ∧ m ≤ b := by bound) : Block b :=
  (MSB (b - m) X ++ increment (LSB m X)).cast (by omega)

/-- B.1: the counter blocks `T_1, …, T_n` that an incrementing function derives from `T_1`. -/
def counters (inc : Block b → Block b) (T₁ : Block b) (n : Nat) (h : 1 ≤ n := by bound) :
    Vector (Block b) n := Id.run do
  let mut T := Vector.replicate n (zeros b)
  T := assign T 1 T₁
  for ⟨j, _⟩ in between 2 n do
    T := assign T j (inc T⟦j - 1⟧)
  return T

/-- B.2, first approach: the initial counter block of the message after one with the counter blocks `T`, for any
part and for the `m` least significant bits, and the total number of blocks under a key. -/
def Part.nextInitial (part : Part b) (T : Vector (Block b) n) (h : 1 ≤ n := by bound) : Block b :=
  part.increment T⟦n⟧

def nextInitial (m : Nat) (T : Vector (Block b) n) (h : 1 ≤ n ∧ 1 ≤ m ∧ m ≤ b := by bound) : Block b :=
  incrementLSB m T⟦n⟧

def PermittedBlocks (m total : Nat) : Prop := total ≤ 2 ^ m

/-- B.2, second approach: `T_j = N | [j]_m`. -/
def nonceCounters (N : Vector Bool (ceilDiv b 2)) (n : Nat)
    (h : 1 ≤ n ∧ n < 2 ^ (b - ceilDiv b 2) := by bound) : Vector (Block b) n :=
  let m := b - ceilDiv b 2
  sequence n fun j hj => (N ++ binary j m (Nat.lt_of_le_of_lt hj.2 h.2)).cast (by simp only [m, ceilDiv]; omega)

/-- C, first method: the IV for a nonce. -/
def nonceIV (CIPH_K : Block b → Block b) (nonce : Block b) : Block b := CIPH_K nonce

end Standards.Sp80038a
