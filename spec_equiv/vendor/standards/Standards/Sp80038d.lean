import Standards.Modes

/-!
# SP 800-38D, Galois/Counter Mode (GCM) and GMAC (November 2007)

In the notation of 4.2.2, `0^s` is `zeros s`, `⊕` is `^^^`, `||` is `++` and `⌈x / 128⌉`
is `ceilDiv x 128`. The block cipher and the key enter every algorithm together, as the function `CIPH_K`.
-/
namespace Standards.Sp80038d

/-! ## 5 Elements of GCM -/

/-- 5.1. -/
abbrev Block := Vector Bool 128

/-- 5.1: the key size in bits. -/
def PermittedKeySize (len : Nat) : Prop := 128 ≤ len

/-- 5.2.1.1: the requirements on bit lengths. -/
def PermittedP (len : Nat) : Prop := len ≤ 2 ^ 39 - 256 ∧ 8 ∣ len
def PermittedA (len : Nat) : Prop := len ≤ 2 ^ 64 - 1 ∧ 8 ∣ len
def PermittedIV (len : Nat) : Prop := 1 ≤ len ∧ len ≤ 2 ^ 64 - 1 ∧ 8 ∣ len

/-- 5.2.1.1: the recommended bit length of an IV. -/
def RecommendedIV (len : Nat) : Prop := len = 96

/-- 5.2.1.1: the bit lengths that an implementation supports. -/
structure Supported where
  P : Nat → Bool
  A : Nat → Bool
  IV : Nat → Bool
  permittedP : ∀ len, P len → PermittedP len
  permittedA : ∀ len, A len → PermittedA len
  permittedIV : ∀ len, IV len → PermittedIV len

/-- 5.2.1.1: support that is restricted to the recommended length. -/
def Supported.RecommendedIVs (L : Supported) : Prop := ∀ len, L.IV len → RecommendedIV len

/-- 5.2.1.1: the supported lengths under each key of an implementation. -/
def RecommendedSupport (lengths : List Supported) : Prop := lengths.Pairwise (· = ·)

/-- 5.2.1.2. -/
class TagLength (t : Nat) : Prop where
  mem : t ∈ [128, 120, 112, 104, 96, 64, 32]

instance : TagLength 128 := ⟨by decide⟩
instance : TagLength 120 := ⟨by decide⟩
instance : TagLength 112 := ⟨by decide⟩
instance : TagLength 104 := ⟨by decide⟩
instance : TagLength 96 := ⟨by decide⟩
instance : TagLength 64 := ⟨by decide⟩
instance : TagLength 32 := ⟨by decide⟩

/-- 5.2.1.2: the values of `t` in all invocations under a key. -/
def PermittedTagLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-! ## 6 Mathematical components of GCM -/

/-- 6.1: `X >> 1`. The other operations are in `Standards.Modes`. -/
def shiftRight {n : Nat} (X : Vector Bool n) : Vector Bool n := MSB n (([0] : Bits) ++ X)

/-- 6.2: `inc_s(X)`. -/
def inc (s : Nat) {n : Nat} (X : Vector Bool n) (h : s ≤ n := by bound) : Vector Bool n :=
  let x := (int (LSB s X) + 1) mod 2 ^ s
  (MSB (n - s) X ++ binary x s x.isLt).cast (by omega)

/-- 6.3. -/
def R : Block := (#v[1, 1, 1, 0, 0, 0, 0, 1] : Vector Bool 8) ++ zeros 120

/-- Algorithm 1: `X • Y`. -/
def mul (X Y : Block) : Block := Id.run do
  -- 1.
  let x (i : Fin 128) := X[i]
  -- 2.
  let mut Z := zeros 128
  let mut V := Y
  -- 3.
  for i in List.finRange 128 do
    Z := if x i = 0 then Z else Z ^^^ V
    V := if LSB 1 V = #v[0] then shiftRight V else shiftRight V ^^^ R
  -- 4.
  return Z

@[inherit_doc] scoped infixr:73 (priority := high) " • " => mul

/-- 6.3: `X^i`. -/
def pow (X : Block) : (i : Nat) → (h : 0 < i := by bound) → Block
  | 1, _ => X
  | i + 2, _ => pow X (i + 1) • X

/-- Algorithm 2: `GHASH_H(X)`. -/
def GHASH (H : Block) (X : Bits) (_h : 0 < len(X) ∧ 128 ∣ len(X) := by bound) : Block := Id.run do
  -- 1.
  let m := len(X) / 128
  let X (i : Nat) (h : 1 ≤ i ∧ i ≤ m) : Block := block 128 X ⟨i - 1, by omega⟩
  -- 2.
  let mut Y := zeros 128
  -- 3.
  for ⟨i, hi⟩ in between 1 m do
    Y := (Y ^^^ X i hi) • H
  -- 4.
  return Y

/-- Algorithm 3: `GCTR_K(ICB, X)`. Counter blocks are zero until a step sets them, and `CB[0]` is not used. -/
def GCTR (CIPH_K : Block → Block) (ICB : Block) (X : Bits) : Vector Bool len(X) := Id.run do
  -- 1.
  if empty : X = [] then return #v[].cast (by simp [empty]) else
  -- 2.
  let n := ceilDiv len(X) 128
  have : 1 ≤ n ∧ 128 * (n - 1) < len(X) ∧ len(X) ≤ 128 * n :=
    (by have := List.length_pos_iff.2 empty; simp only [n, ceilDiv]; omega)
  -- 3.
  let X' := LSB (len(X) - 128 * (n - 1)) X
  let X (i : Nat) (h : 1 ≤ i ∧ i ≤ n - 1) : Block := block 128 X ⟨i - 1, by omega⟩
  -- 4.
  let mut CB : Vector Block (n + 1) := .replicate _ (zeros 128)
  CB := CB.set 1 ICB
  -- 5.
  for ⟨i, _⟩ in between 2 n do
    CB := CB.set i (inc 32 CB[i - 1])
  -- 6.
  let Y (i : Nat) (h : 1 ≤ i ∧ i ≤ n - 1) : Block := X i h ^^^ CIPH_K CB[i]
  -- 7.
  let Y' := X' ^^^ MSB _ (CIPH_K CB[n])
  -- 8., 9.
  return ((Vector.ofFn fun i : Fin (n - 1) => Y (i + 1) (by omega)).flatten ++ Y').cast (by omega)

/-! ## 7 GCM specification -/

/-- What `[len(·)]_64` needs of 5.2.1.1. -/
theorem Supported.lt (L : Supported) {iv p a : Nat} (h : L.IV iv ∧ L.P p ∧ L.A a) :
    iv < 2 ^ 64 ∧ p < 2 ^ 64 ∧ a < 2 ^ 64 := by
  have := (L.permittedIV _ h.1).2.1; have := (L.permittedP _ h.2.1).1; have := (L.permittedA _ h.2.2).1; omega

/-- What `MSB_t` needs of 5.2.1.2. -/
theorem TagLength.le (t : Nat) [TagLength t] : t ≤ 128 := by
  have := TagLength.mem (t := t); simp at this; omega

/-- Algorithm 4: `GCM-AE_K(IV, P, A)`. -/
def GCM_AE (CIPH_K : Block → Block) (L : Supported) (t : Nat) [TagLength t] (IV P A : Bits)
    (h : L.IV len(IV) ∧ L.P len(P) ∧ L.A len(A)) : Vector Bool len(P) × Vector Bool t :=
  have := L.lt h
  -- 1.
  let H := CIPH_K (zeros 128)
  -- 2.
  let J₀ : Block :=
    if h : len(IV) = 96 then first 128 (IV ++ zeros 31 ++ ([1] : Bits))
    else
      let s := 128 * ceilDiv len(IV) 128 - len(IV)
      GHASH H (IV ++ zeros (s + 64) ++ binary len(IV) 64) (by simp [s, ceilDiv]; omega)
  -- 3.
  let C := GCTR CIPH_K (inc 32 J₀) P
  -- 4.
  let u := 128 * ceilDiv len(C) 128 - len(C)
  let v := 128 * ceilDiv len(A) 128 - len(A)
  -- 5.
  let S := GHASH H (A ++ zeros v ++ C ++ zeros u ++ binary len(A) 64 ++ binary len(C) 64)
    (by simp [u, v, ceilDiv]; omega)
  -- 6.
  let T := MSB t (GCTR CIPH_K J₀ S) (by simpa using TagLength.le t)
  -- 7.
  (C, T)

/-- Algorithm 5: `GCM-AD_K(IV, C, A, T)`. FAIL is `none`. -/
def GCM_AD (CIPH_K : Block → Block) (L : Supported) (t : Nat) [TagLength t] (IV C A T : Bits) :
    Option (Vector Bool len(C)) :=
  -- 1.
  if h : ¬(L.IV len(IV) ∧ L.P len(C) ∧ L.A len(A)) ∨ len(T) ≠ t then none else
  have := L.lt (Decidable.not_not.1 (not_or.1 h).1)
  -- 2.
  let H := CIPH_K (zeros 128)
  -- 3.
  let J₀ : Block :=
    if h : len(IV) = 96 then first 128 (IV ++ zeros 31 ++ ([1] : Bits))
    else
      let s := 128 * ceilDiv len(IV) 128 - len(IV)
      GHASH H (IV ++ zeros (s + 64) ++ binary len(IV) 64) (by simp [s, ceilDiv]; omega)
  -- 4.
  let P := GCTR CIPH_K (inc 32 J₀) C
  -- 5.
  let u := 128 * ceilDiv len(C) 128 - len(C)
  let v := 128 * ceilDiv len(A) 128 - len(A)
  -- 6.
  let S := GHASH H (A ++ zeros v ++ C ++ zeros u ++ binary len(A) 64 ++ binary len(C) 64)
    (by simp [u, v, ceilDiv]; omega)
  -- 7.
  let T' := MSB t (GCTR CIPH_K J₀ S) (by simpa using TagLength.le t)
  -- 8.
  if T = T'.toList then some P else none

/-- 5.2: GMAC generates and verifies a tag on `A` alone. -/
def GMAC (CIPH_K : Block → Block) (L : Supported) (t : Nat) [TagLength t] (IV A : Bits)
    (h : L.IV len(IV) ∧ L.P 0 ∧ L.A len(A)) : Vector Bool t :=
  (GCM_AE CIPH_K L t IV [] A h).2

def GMAC_verify (CIPH_K : Block → Block) (L : Supported) (t : Nat) [TagLength t] (IV A T : Bits) : Bool :=
  (GCM_AD CIPH_K L t IV [] A T).isSome

/-! ## 8 Uniqueness requirement on IVs and keys -/

/-- 8: among the inputs `(IV, P, A)` under a key, distinct sets of input data have distinct IVs. -/
def NonRepeating (inputs : List (Bits × Bits × Bits)) : Prop :=
  ∀ x ∈ inputs, ∀ y ∈ inputs, x.2 ≠ y.2 → x.1 ≠ y.1

/-- 8.1, 9.1, D: a key, an IV or a direct random string that is unequal to all previous ones. -/
def Fresh (previous : List Bits) (X : Bits) : Prop := X ∉ previous

/-- 8.2: a construction, with the position and length of the fixed field, or the length of the random field. -/
inductive Construction
  | deterministic (leading : Bool) (f : Nat)
  | rbg (r : Nat)
  deriving DecidableEq

/-- 8.2, 8.2.1, 8.2.2: the IV length and the construction of each invocation under a key. -/
def PermittedConstructions (uses : List (Nat × Construction)) : Prop :=
  (∀ x ∈ uses, x.1 < 96 → x.2 matches .deterministic ..) ∧ ∀ x ∈ uses, ∀ y ∈ uses, x.1 = y.1 → x.2 = y.2

/-- 8.2.1, 8.2.2: the length of the fixed or the random field, for an IV of `len` bits. -/
def Construction.Permitted (len : Nat) : Construction → Prop
  | deterministic _ f => f ≤ len
  | rbg r => 96 ≤ r ∧ r ≤ len

/-- 8.2.1, 8.2.2: the suggested fields of an IV of 96 bits, and the empty free field. -/
def Construction.Recommended (len : Nat) : Construction → Prop
  | deterministic leading f => len = 96 → leading ∧ f = 32
  | rbg r => r = len

/-- 8.2.1: the fixed field of each device under a key, with the invocation fields of its distinct sets of inputs. -/
def PermittedFields {f s : Nat} (devices : List (Vector Bool f × List (Vector Bool s))) : Prop :=
  (devices.map (·.1)).Nodup ∧ ∀ device ∈ devices, device.2.Nodup

/-- 8.2.1: the IV, with the fixed field in the leading or in the trailing bits. -/
def deterministicIV {f s : Nat} (leading : Bool) (fixed : Vector Bool f) (invocation : Vector Bool s) :
    Vector Bool (f + s) :=
  if leading then fixed ++ invocation else (invocation ++ fixed).cast (by omega)

/-- 8.2.1: the next value of an invocation field that is an integer counter. -/
def nextInvocation {s : Nat} (invocation : Vector Bool s) : Vector Bool s := inc s invocation

/-- 8.2.2: the IV, and the random field that follows a random field of `r` bits. -/
def randomIV {r f : Nat} (random : Vector Bool r) (free : Vector Bool f) (_h : 96 ≤ r := by bound) :
    Vector Bool (r + f) :=
  random ++ free

def successor {r : Nat} (random : Vector Bool r) : Vector Bool r := inc r random

/-- 8.3: the IV length and the construction of each invocation of an implementation to which the limit does not apply. -/
def Exempt (uses : List (Nat × Construction)) : Prop := ∀ x ∈ uses, x.1 = 96 ∧ x.2 matches .deterministic ..

/-- 8.3: the total number of invocations of GCM-AE under a key, where `exempt` says that every IV has 96 bits and
comes from the deterministic construction. -/
def PermittedInvocations (exempt : Bool) (total : Nat) : Prop := exempt ∨ total ≤ 2 ^ 32

/-! ## 10 Conformance -/

/-- 10: an implementation of the category GMAC, and not GCM. -/
def Supported.OnlyGMAC (L : Supported) : Prop := ∀ len, L.P len → len = 0

/-! ## Appendix B Authentication assurance -/

/-- B: the total number of blocks of plaintext and AAD under a key. -/
def RecommendedBlocks (total : Nat) : Prop := total ≤ 2 ^ 64

/-! ## Appendix C Requirements and guidelines for using short tags -/

/-- Table 1: the most bytes of ciphertext and AAD in a packet, and the most invocations of GCM-AD under a key. -/
def table1 : List (Nat × Nat) :=
  [(2 ^ 5, 2 ^ 22), (2 ^ 6, 2 ^ 20), (2 ^ 7, 2 ^ 18), (2 ^ 8, 2 ^ 15), (2 ^ 9, 2 ^ 13), (2 ^ 10, 2 ^ 11)]

/-- Table 2. -/
def table2 : List (Nat × Nat) :=
  [(2 ^ 15, 2 ^ 32), (2 ^ 17, 2 ^ 29), (2 ^ 19, 2 ^ 26), (2 ^ 21, 2 ^ 23), (2 ^ 23, 2 ^ 20), (2 ^ 25, 2 ^ 17)]

/-- C: the supported lengths and the number of invocations of GCM-AD under a key keep to a row of the table. -/
def Supported.Enforces (L : Supported) (invocations : Nat) (table : List (Nat × Nat)) : Prop :=
  ∃ row ∈ table, (∀ c, L.P c → ∀ a, L.A a → c + a ≤ 8 * row.1) ∧ invocations ≤ row.2

def Supported.PermitsTag (L : Supported) (invocations t : Nat) : Prop :=
  (t = 32 → L.Enforces invocations table1) ∧ (t = 64 → L.Enforces invocations table2)

end Standards.Sp80038d
