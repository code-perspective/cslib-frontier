import Standards.Sp80038a

/-!
# SP 800-38B, the CMAC Mode for Authentication (May 2005, updated October 2016)

In the notation of 4.2.2, `0^s` is `zeros s`, `⊕` is `^^^`, `||` is `++` and `⌈x / b⌉` is `ceilDiv x b`. Blocks
and their sequences are those of SP 800-38A. The block cipher and the key enter every algorithm together, as
the function `CIPH_K`.
-/
namespace Standards.Sp80038b
open Sp80038a

/-! ## 5 Preliminaries -/

/-- 5.1: `X << 1`. -/
def shiftLeft {Xlen : Nat} (X : Vector Bool Xlen) : Vector Bool Xlen := LSB Xlen (X ++ ([0] : Bits))

/-- 5.3: the block sizes for which `R_b` is given. -/
class BlockSize (b : Nat) : Prop where
  mem : b ∈ [128, 64]

instance : BlockSize 128 := ⟨by decide⟩
instance : BlockSize 64 := ⟨by decide⟩

variable {b : Nat} [BlockSize b]

theorem BlockSize.eq (b : Nat) [BlockSize b] : b = 128 ∨ b = 64 := by simpa using BlockSize.mem (b := b)

instance : NeZero b := ⟨by have := BlockSize.eq b; omega⟩

/-- 5.3. -/
def R₁₂₈ : Block 128 := zeros 120 ++ (#v[1, 0, 0, 0, 0, 1, 1, 1] : Vector Bool 8)

def R₆₄ : Block 64 := zeros 59 ++ (#v[1, 1, 0, 1, 1] : Vector Bool 5)

def R (b : Nat) [BlockSize b] : Block b :=
  if h : b = 128 then R₁₂₈.cast h.symm else R₆₄.cast (by have := BlockSize.eq b; omega)

/-! ## 6 CMAC specification -/

/-- 6.1: `SUBK(K)`. -/
def SUBK (CIPH_K : Block b → Block b) : Block b × Block b :=
  have := BlockSize.eq b
  -- 1.
  let L := CIPH_K (zeros b)
  -- 2.
  let K1 := if MSB 1 L = #v[0] then shiftLeft L else shiftLeft L ^^^ R b
  -- 3.
  let K2 := if MSB 1 K1 = #v[0] then shiftLeft K1 else shiftLeft K1 ^^^ R b
  -- 4.
  (K1, K2)

/-- What steps 3 and 4 of 6.2 need of step 2. -/
theorem step2 (b Mlen n : Nat) [NeZero b] (h : n = if Mlen = 0 then 1 else ceilDiv Mlen b) :
    1 ≤ n ∧ (n - 1) * b ≤ Mlen ∧ Mlen ≤ n * b ∧ n * b = (n - 1) * b + b := by
  have := Nat.pos_of_neZero b
  split at h
  · simp_all
  · have := count_rest b (l := Mlen) (by omega)
    simp only [rest, count, ← h] at this
    cases n <;> simp [Nat.succ_mul] at * <;> omega

/-- 6.2: `CMAC(K, M, Tlen)`. `Mn'` is `M_n*`. -/
def CMAC (CIPH_K : Block b → Block b) (M : Bits) (Tlen : Nat) (h : Tlen ≤ b := by bound) :
    Vector Bool Tlen := Id.run do
  let Mlen := len(M)
  -- 1.
  let (K1, K2) := SUBK CIPH_K
  -- 2.
  let n := if Mlen = 0 then 1 else ceilDiv Mlen b
  have := step2 b Mlen n rfl
  -- 3.
  let complete := segments (n - 1) b (MSB ((n - 1) * b) M)
  let Mn' := LSB (Mlen - (n - 1) * b) M
  -- 4.
  let j := n * b - Mlen - 1
  let Mn : Block b :=
    if whole : Mlen - (n - 1) * b = b then K1 ^^^ Mn'.cast whole
    else K2 ^^^ (Mn' ++ (#v[1] : Vector Bool 1) ++ zeros j).cast (by omega)
  let M : Vector (Block b) n := (complete.push Mn).cast (by omega)
  -- 5.
  let mut C := zeros b
  -- 6.
  for ⟨i, _⟩ in between 1 n do
    C := CIPH_K (C ^^^ M⟦i⟧)
  -- 7.
  let T := MSB Tlen C
  -- 8.
  return T

/-- 6.3: `VER(K, M, T')`. VALID is `true` and INVALID is `false`. -/
def VER (CIPH_K : Block b → Block b) (Tlen : Nat) (M T' : Bits) (h : Tlen ≤ b := by bound) : Bool :=
  -- 1.
  let T := CMAC CIPH_K M Tlen
  -- 2.
  if T.toList = T' then true else false

/-! ## Appendices -/

/-- A.2: the lengths that may be used, without or after a careful analysis of the risks. -/
def PermittedLength (analysed : Bool) (Tlen : Nat) : Prop := Tlen < 64 → analysed

/-- A.2: `Tlen ≥ lg(MaxInvalids / Risk)`, with both sides as exponents of 2. -/
def SufficientLength (Tlen MaxInvalids : Nat) (Risk : Rat) (_h : 0 < MaxInvalids ∧ 0 < Risk := by bound) : Prop :=
  2 ^ Tlen ≥ MaxInvalids / Risk

/-- B: the recommended limit on the number of messages, or of message blocks, under a key. -/
def messageSpan (b : Nat) [BlockSize b] : Nat := if b = 128 then 2 ^ 48 else 2 ^ 21

end Standards.Sp80038b
