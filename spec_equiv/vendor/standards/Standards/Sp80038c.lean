import Standards.Modes

/-!
# SP 800-38C, the CCM Mode for Authentication and Confidentiality (May 2004, updated July 2007)

In the notation of 4.2.2, `[x]_s` is `binary x s`, `⊕` is `^^^`, `||` is `++` and `⌈x / 128⌉` is `ceilDiv x 128`.
The block cipher and the key enter both processes together, as the function `CIPH_K`.
-/
namespace Standards.Sp80038c

/-! ## 5 Preliminaries -/

/-- 5.1. -/
abbrev Block := Vector Bool 128

/-- 5.1: the total number of invocations of the block cipher under a key. -/
def PermittedInvocations (total : Nat) : Prop := total ≤ 2 ^ 61

/-- 5.3: among the inputs `(N, P, A)` under a key, distinct data pairs have distinct nonces. -/
def NonRepeating (inputs : List (Bits × Bits × Bits)) : Prop :=
  ∀ x ∈ inputs, ∀ y ∈ inputs, x.2 ≠ y.2 → x.1 ≠ y.1

/-- 5.3: the values of `Tlen` in all invocations under a key. -/
def PermittedMacLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-- 5.4: a formatting function for a valid MAC length `Tlen`, its restrictions on `N`, `A` and `P`, and the
counter generation function that goes with it. `format` gives `r` and `B₀, …, B_r`. `counters N m` gives
`Ctr₀, …, Ctr_m`, or `none` if there are no such blocks, which valid inputs never meet. -/
structure Formatting (Tlen : Nat) where
  validTlen : 32 ≤ Tlen ∧ Tlen ≤ 128
  validN : Bits → Bool
  validA : Bits → Bool
  validP : Bits → Bool
  format : (N A P : Bits) → validN N ∧ validA A ∧ validP P → (r : Nat) × Vector Block (r + 1)
  counters : (N : Bits) → (m : Nat) → Option (Vector Block (m + 1))
  enough : ∀ N P, validN N ∧ validP P → (counters N (ceilDiv len(P) 128)).isSome

/-- 5.4, 5.2: what the two functions have to satisfy. -/
structure Formatting.Properties {Tlen : Nat} (F : Formatting Tlen) : Prop where
  distinctCounters : ∀ N N' m m' Ctr Ctr', F.counters N m = some Ctr → F.counters N' m' = some Ctr' →
    ∀ (i : Fin (m + 1)) (i' : Fin (m' + 1)), Ctr[i] = Ctr'[i'] → N = N' ∧ i.val = i'.val
  -- 1.
  determinesN : ∀ N A P h N' A' P' h', (F.format N A P h).2[0] = (F.format N' A' P' h').2[0] → N = N'
  -- 2.
  determinesPA : ∀ N A P h N' A' P' h', F.format N A P h = F.format N' A' P' h' → P = P' ∧ A = A'
  differs : ∀ N A P h A' P' h', (P, A) ≠ (P', A') →
    ∃ i, ∃ hi : i ≤ (F.format N A P h).1 ∧ i ≤ (F.format N A' P' h').1,
      (F.format N A P h).2[i] ≠ (F.format N A' P' h').2[i]
  -- 3.
  notCounter : ∀ N A P h N' m Ctr, F.counters N' m = some Ctr → (F.format N A P h).2[0] ∉ Ctr

/-! ## 6 CCM specification -/

/-- 6.1. -/
def generationEncryption (CIPH_K : Block → Block) {Tlen : Nat} (F : Formatting Tlen) (N P A : Bits)
    (h : F.validN N ∧ F.validA A ∧ F.validP P) : Vector Bool (len(P) + Tlen) := Id.run do
  have := F.validTlen
  let Plen := len(P)
  -- 1.
  let ⟨r, B⟩ := F.format N A P h
  -- 2.
  let mut Y := CIPH_K B[0]
  -- 3.
  for ⟨i, _⟩ in between 1 r do
    Y := CIPH_K (B[i] ^^^ Y)
  -- 4.
  let T := MSB Tlen Y
  -- 5.
  let m := ceilDiv Plen 128
  let Ctr := (F.counters N m).get (F.enough N P ⟨h.1, h.2.2⟩)
  -- 6.
  let S_ (j : Nat) (_ : j ≤ m) := CIPH_K Ctr[j]
  -- 7.
  let S := (Vector.ofFn fun j : Fin m => S_ (j + 1) j.isLt).flatten
  -- 8.
  return (first Plen P ^^^ MSB Plen S (by simpa using le_ceilDiv_mul Plen 128)) ++ (T ^^^ MSB Tlen (S_ 0 m.zero_le))

/-- 6.2, with `<` in step 1, where the text has `≤`. INVALID is `none`. -/
def decryptionVerification (CIPH_K : Block → Block) {Tlen : Nat} (F : Formatting Tlen) (N A C : Bits) :
    Option (Vector Bool (len(C) - Tlen)) := Id.run do
  have := F.validTlen
  let Clen := len(C)
  -- 1.
  if _ : Clen < Tlen then return none else
  -- 2.
  let m := ceilDiv (Clen - Tlen) 128
  let some Ctr := F.counters N m | return none
  -- 3.
  let S_ (j : Nat) (_ : j ≤ m) := CIPH_K Ctr[j]
  -- 4.
  let S := (Vector.ofFn fun j : Fin m => S_ (j + 1) j.isLt).flatten
  -- 5.
  let P := MSB (Clen - Tlen) C ^^^ MSB (Clen - Tlen) S (by simpa using le_ceilDiv_mul (Clen - Tlen) 128)
  -- 6.
  let T := LSB Tlen C ^^^ MSB Tlen (S_ 0 m.zero_le)
  -- 7.
  if h : ¬(F.validN N ∧ F.validA A ∧ F.validP P) then return none else
  let ⟨r, B⟩ := F.format N A P (Decidable.not_not.1 h)
  -- 8.
  let mut Y := CIPH_K B[0]
  -- 9.
  for ⟨i, _⟩ in between 1 r do
    Y := CIPH_K (B[i] ^^^ Y)
  -- 10.
  if T ≠ MSB Tlen Y then return none else return some P

/-! ## Appendix A: example of a formatting and counter generation function -/

/-- A.1: the conditions on the parameters `t` and `q`. -/
class Parameters (t q : Nat) : Prop where
  t_mem : t ∈ [4, 6, 8, 10, 12, 14, 16]
  q_mem : q ∈ [2, 3, 4, 5, 6, 7, 8]

/-- A.1: the conditions on the bit lengths of `N`, `A` and `P`. -/
def validNlen (q Nlen : Nat) : Bool := let n := Nlen / 8; 8 ∣ Nlen ∧ n ∈ [7, 8, 9, 10, 11, 12, 13] ∧ n + q = 15
def validAlen (Alen : Nat) : Bool := let a := Alen / 8; 8 ∣ Alen ∧ a < 2 ^ 64
def validPlen (q Plen : Nat) : Bool := let p := Plen / 8; 8 ∣ Plen ∧ p < 2 ^ (8 * q)

/-- What the formatting needs of these conditions. -/
theorem Parameters.bounds (t q : Nat) [h : Parameters t q] : 4 ≤ t ∧ t ≤ 16 ∧ 2 ≤ q ∧ q ≤ 8 := by
  have := h.t_mem; have := h.q_mem; simp at *; omega

theorem validNlen.sizes {q Nlen : Nat} (h : validNlen q Nlen) : Nlen + 8 * q = 120 ∧ 2 ≤ q ∧ q ≤ 8 := by
  simp [validNlen] at h; omega

theorem validAlen.sizes {Alen : Nat} (h : validAlen Alen) : 8 ∣ Alen ∧ Alen / 8 < 2 ^ 64 := of_decide_eq_true h

theorem validPlen.sizes {q Plen : Nat} (h : validPlen q Plen) : 8 ∣ Plen ∧ Plen / 8 < 2 ^ (8 * q) :=
  of_decide_eq_true h

/-- A.1. -/
def Q (q : Nat) (P : Bits) (h : validPlen q len(P)) : Vector Bool (8 * q) :=
  let p := len(P) / 8
  binary p (8 * q) (validPlen.sizes h).2

/-- Table 1, from bit 7 on the left to bit 0 on the right. -/
def flagsB (t q : Nat) [Parameters t q] (a : Nat) : Vector Bool 8 :=
  have := Parameters.bounds t q
  let Reserved : Bool := 0
  let Adata : Bool := if a = 0 then 0 else 1
  #v[Reserved, Adata] ++ binary ((t - 2) / 2) 3 ++ binary (q - 1) 3

/-- Table 2. -/
def B₀ (t q : Nat) [Parameters t q] (N A P : Bits) (h : validNlen q len(N) ∧ validPlen q len(P)) : Block :=
  first 128 (flagsB t q (len(A) / 8) ++ N ++ Q q P h.2) (by have := validNlen.sizes h.1; bound)

/-- A.2.2: the encoding of `a`. -/
def encoding (a : Nat) (h : 0 < a ∧ a < 2 ^ 64 := by bound) : Bits :=
  if _ : a < 2 ^ 16 - 2 ^ 8 then binary a 16
  else if _ : a < 2 ^ 32 then bitsMsb 0xff#8 ++ bitsMsb 0xfe#8 ++ binary a 32
  else bitsMsb 0xff#8 ++ bitsMsb 0xff#8 ++ binary a 64

/-- A.2.2: the first two octets of reserved encodings. -/
def Reserved (lead : Vector Bool 16) : Prop := int lead = 0x0000 ∨ 0xff00 ≤ int lead ∧ int lead ≤ 0xfffd

/-- A.2.2, A.2.3: `X` and the minimum number of zero bits, in blocks. -/
def padded (X : Bits) : Vector Block (ceilDiv len(X) 128) :=
  let X' := X ++ zeros (128 * ceilDiv len(X) 128 - len(X))
  .ofFn fun i => block 128 X' ⟨i, by have := i.isLt; simp [X', ceilDiv] at *; omega⟩

/-- A.2.2: `u` and `B₁, …, B_u`. -/
def blocksA (A : Bits) (h : validAlen len(A)) : (u : Nat) × Vector Block u :=
  let a := len(A) / 8
  if _ : a = 0 then ⟨0, #v[]⟩
  else ⟨_, padded (encoding a ⟨by omega, (validAlen.sizes h).2⟩ ++ A)⟩

/-- A.2. -/
def format (t q : Nat) [Parameters t q] (N A P : Bits)
    (h : validNlen q len(N) ∧ validAlen len(A) ∧ validPlen q len(P)) : (r : Nat) × Vector Block (r + 1) :=
  let ⟨u, B⟩ := blocksA A h.2.1
  let p := len(P) / 8
  ⟨u + ceilDiv p 16, (#v[B₀ t q N A P ⟨h.1, h.2.2⟩] ++ B ++ padded P).cast
    (by have := validPlen.sizes h.2.2; simp [p, ceilDiv]; omega)⟩

/-- Table 4, from bit 7 on the left to bit 0 on the right. -/
def flagsCtr (q : Nat) (h : 2 ≤ q ∧ q ≤ 8 := by bound) : Vector Bool 8 :=
  let Reserved : Bool := 0
  #v[Reserved, Reserved, 0, 0, 0] ++ binary (q - 1) 3

/-- Table 3. -/
def Ctr (q : Nat) (N : Bits) (i : Nat) (h : validNlen q len(N) ∧ i < 2 ^ (8 * q)) : Block :=
  have := validNlen.sizes h.1
  first 128 (flagsCtr q ++ N ++ binary i (8 * q))

/-- A.3. -/
def counters (q : Nat) (N : Bits) (m : Nat) : Option (Vector Block (m + 1)) :=
  if h : validNlen q len(N) ∧ m < 2 ^ (8 * q) then some (.ofFn fun i => Ctr q N i ⟨h.1, by omega⟩) else none

/-- A: the two functions for the parameters `t` and `q`. -/
def appendixA (t q : Nat) [Parameters t q] : Formatting (8 * t) where
  validTlen := by have := Parameters.bounds t q; omega
  validN N := validNlen q len(N)
  validA A := validAlen len(A)
  validP P := validPlen q len(P)
  format := format t q
  counters := counters q
  enough N P h := by
    have : ceilDiv len(P) 128 < 2 ^ (8 * q) := by simp [validPlen, ceilDiv] at *; omega
    simp [counters, h, this]

/-! ## Appendix B: length of the MAC -/

/-- B.2: the lengths that may be used, without or after a careful analysis of the risks. -/
def PermittedLength (analysed : Bool) (Tlen : Nat) : Prop := Tlen < 64 → analysed

/-- B.2: the lengths that should be used, where `restricted` says that the number of times that
decryption-verification can return INVALID is sufficiently restricted. -/
def RecommendedLength (restricted : Bool) (Tlen : Nat) : Prop := Tlen < 64 → restricted

/-- B.2: the number of times that decryption-verification returns INVALID under a key. -/
def RecommendedErrors (MaxErrs errors : Nat) : Prop := errors ≤ MaxErrs

/-- B.2: `Tlen ≥ lg(MaxErrs / Risk)`. -/
def LongEnough (Tlen MaxErrs : Nat) (Risk : Rat) (_h : 0 < MaxErrs ∧ 0 < Risk := by bound) : Prop :=
  MaxErrs / Risk ≤ 2 ^ Tlen

end Standards.Sp80038c
