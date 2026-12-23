import Standards.Basic.Lemmas
import Standards.Sp80038a

/-!
# SP 800-38G, Methods for Format-Preserving Encryption (March 2016, updated August 2016)

In the notation of 3.3, `0^s` is `zeros s`, `⊕` is `^^^`, `||` is `++`, `⌈x / b⌉` is `ceilDiv x b` and `X[i]` is `X⟦i⟧`
of SP 800-38A. A string is a vector, with `LEN(X)` in its type, and a byte string is represented in bits. The
block cipher and the key enter as the function `CIPH_K`, but for FF3, which reverses the key.
-/
namespace Standards.Sp80038g
open Sp80038a

variable {α : Type} {radix n : Nat}

/-! ## 4 Preliminaries -/

/-- 4.1: a finite set of two or more symbols, listed without repetition. The base is their number. -/
def Alphabet (symbols : Vector α radix) : Prop := symbols.toList.Nodup ∧ radix ≥ 2

/-- 4.1: a sequence of characters from an alphabet. -/
def CharacterString (alphabet : Vector α radix) (X : Vector α n) : Prop := ∀ c ∈ X, c ∈ alphabet

/-- 4.1. -/
class Base (radix : Nat) : Prop where
  ge : radix ≥ 2

instance : Base 2 := ⟨by decide⟩
instance [Base radix] : NeZero radix := ⟨by have := Base.ge (radix := radix); omega⟩

/-- 4.1: the numeral strings of length `n`. -/
abbrev Numerals (radix n : Nat) := Vector (Fin radix) n

/-- 4.1: each character is represented by a distinct numeral. -/
def PermittedRepresentation (alphabet : Vector α radix) (numeral : α → Fin radix) : Prop :=
  (alphabet.toList.map numeral).Nodup

/-- 4.1: the natural representation of a character string, by the places of its characters in the alphabet. -/
def natural [DecidableEq α] (alphabet : Vector α radix) (X : Vector α n)
    (h : Alphabet alphabet ∧ CharacterString alphabet X := by bound) : Numerals radix n :=
  .ofFn fun i => ⟨alphabet.toList.idxOf X[i], by
    simpa using List.idxOf_lt_length_of_mem (Vector.mem_toList_iff.2 (h.2 X[i] (Vector.getElem_mem _)))⟩

/-- 4.2: `⌈LOG(x)⌉` for a positive integer `x`. -/
def ceilLOG (x : Nat) (_h : 0 < x := by bound) : Nat := (2 * x - 1).log2

/-- 4.2: `BYTELEN(X)`. -/
def BYTELEN (_X : Vector Bool n) (_h : 8 ∣ n := by bound) : Nat := n / 8

/-- 4.2: `X[i .. j]`, written `X⟦i‥j⟧`. -/
def substring (X : Vector α n) (i j : Nat) (h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n := by bound) : Vector α (j + 1 - i) :=
  sequence _ fun k _ => X⟦i + k - 1⟧

@[inherit_doc substring] scoped macro:max X:term noWs "⟦" i:term "‥" j:term "⟧" : term =>
  `((substring $X $i $j :))

/-- 4.3: the key lengths in bits of AES, the one block cipher that fits at present. -/
def PermittedKeyLength (len : Nat) : Prop := len ∈ [128, 192, 256]

/-- 4.5: the lengths of `A_i` are `u` and `v` in turn. -/
abbrev length (u v i : Nat) : Nat := if i % 2 = 0 then u else v

/-- 4.5: `A_i` and `B_i`, which becomes `A_(i+1)`. -/
abbrev Parts (radix u v i : Nat) := Numerals radix (length u v i) × Numerals radix (length u v (i + 1))

namespace Feistel
variable [Base radix] {u v : Nat} (num : {m : Nat} → Numerals radix m → Nat)
  (str : (m : Nat) → Fin (radix ^ m) → Numerals radix m)
  (r : Nat) (F_K : (i : Nat) → i < r → Numerals radix (length u v (i + 1)) → Nat)

/-- Figure 1, with `r` rounds: encryption takes `(A_0, B_0)` to `(A_r, B_r)`. The loop is `Nat.dfold`, since the
lengths change with `i`. `num` and `str` convert between strings and the numbers that they represent. -/
def Encryption (A₀B₀ : Parts radix u v 0) : Parts radix u v r :=
  Nat.dfold r (α := fun i _ => Parts radix u v i) (init := A₀B₀) fun i h (A, B) =>
    let C := str (length u v i) ((num A + F_K i h B) mod radix ^ length u v i)
    (B, C.cast (by bound))

/-- Figure 1: decryption takes `(A_r, B_r)` to `(A_0, B_0)`, by the same loop in reverse order. -/
def Decryption (AᵣBᵣ : Parts radix u v r) : Parts radix u v 0 :=
  Nat.dfoldRev r (α := fun i _ => Parts radix u v i) (init := AᵣBᵣ) fun i h (A, B) =>
    (str (length u v i) ((num B - F_K i h A) mod radix ^ length u v i), A)

end Feistel

/-- Algorithm 1: `NUM_radix(X)`. -/
def NUM_radix (X : Numerals radix n) : Nat := Id.run do
  -- 1.
  let mut x := 0
  -- 2.
  for ⟨i, _⟩ in between 1 n do
    x := x * radix + X⟦i⟧.val
  -- 3.
  return x

/-- Algorithm 2: `NUM(X)`. -/
def NUM (X : Vector Bool n) (_h : 8 ∣ n := by bound) : Nat := Id.run do
  -- 1.
  let mut x := 0
  -- 2.
  for ⟨i, _⟩ in between 1 n do
    x := 2 * x + X⟦i⟧.toNat
  -- 3.
  return x

/-- Algorithm 3: `STR^m_radix(x)`. Numerals are 0 until a step sets them. -/
def STR (radix : Nat) [Base radix] (m x : Nat) (_h : x < radix ^ m := by bound) : Numerals radix m := Id.run do
  let mut X := Vector.replicate m 0
  let mut x := x
  -- 1.
  for ⟨i, _⟩ in between 1 m do
    -- 1i.
    X := assign X (m + 1 - i) (x mod radix)
    -- 1ii.
    x := x / radix
  -- 2.
  return X

/-- 4.2: `[x]^s`. -/
def bytes (x s : Nat) (h : x < 256 ^ s := by bound) : Vector Bool (8 * s) :=
  (STR 2 (8 * s) x (by rwa [Nat.pow_mul])).map (· = 1)

@[inherit_doc bytes] scoped macro:max "[" x:term "]^" s:term:max : term => `((bytes $x $s :))

/-- Algorithm 4. -/
def REV (X : Numerals radix n) : Numerals radix n :=
  -- 1., 2.
  sequence n fun i _ => X⟦n + 1 - i⟧

/-- Algorithm 5. Bits are 0 until a step sets them. -/
def REVB (X : Vector Bool n) (h : 8 ∣ n := by bound) : Vector Bool n := Id.run do
  have : 8 * BYTELEN X = n := Nat.mul_div_cancel' h
  let mut Y := zeros n
  -- 1.
  for i in List.finRange (BYTELEN X) do
    for ⟨j, _⟩ in between 1 8 do
      Y := assign Y (8 * i + j) X⟦8 * (BYTELEN X - 1 - i) + j⟧
  -- 2.
  return Y

/-- Algorithm 6. -/
def PRF (CIPH_K : Block 128 → Block 128) (X : Bits) (h : 128 ∣ len(X) := by bound) : Block 128 := Id.run do
  -- 1.
  let m := len(X) / 128
  -- 2.
  let X := segments m 128 X
  -- 3.
  let mut Y := zeros 128
  for ⟨j, _⟩ in between 1 m do
    Y := CIPH_K (Y ^^^ X⟦j⟧)
  -- 4.
  return Y

/-! ## 5 Mode specifications

The loops over the rounds are those of Figure 1. -/

/-- What the encoding of a part needs of Algorithm 1. -/
theorem NUM_radix_lt [Base radix] (X : Numerals radix n) {k : Nat} (h : n ≤ k) : NUM_radix X < radix ^ k := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (Nat.pos_of_neZero _) h)
  simp only [NUM_radix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine foldl_between (fun i x => x < radix ^ (i - 1)) _ (by omega) (by simp) fun i hi x hx => ?_
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have := Nat.mul_le_mul_right radix (Nat.succ_le_of_lt hx)
  have := (term X (i + 1)).isLt
  simp [Nat.pow_succ, Nat.succ_mul] at *; omega

variable (radix minlen maxlen maxTlen : Nat) [Base radix] {t k : Nat}

namespace FF1

/-- 5.1, where `2 ≤ radix` is in `Base`. -/
class Parameters : Prop where
  base : radix ≤ 2 ^ 16
  size : radix ^ minlen ≥ 100
  lengths : 2 ≤ minlen ∧ minlen ≤ maxlen ∧ maxlen < 2 ^ 32

omit [Base radix] in
/-- What steps 6i and 6iii need of step 3. -/
theorem step3 (v b : Nat) (h) (hr : radix < 256 ^ 3) (hb : ceilLOG (radix ^ v) h ≤ b * 8) :
    radix ^ v ≤ 256 ^ b ∧ ceilLOG (radix ^ v) h ≤ 24 * v := by
  have := Nat.lt_log2_self (n := 2 * radix ^ v - 1)
  have := Nat.pow_le_pow_right (n := 2) (by omega) hb
  have : (2 * radix ^ v - 1).log2 < 24 * v + 1 := (Nat.log2_lt (by omega)).2 (by
    have := Nat.pow_le_pow_left (show radix ≤ 2 ^ 24 by omega) v; rw [← Nat.pow_mul] at this; omega)
  have : 256 ^ b = 2 ^ (b * 8) := by rw [Nat.mul_comm, Nat.pow_mul]
  simp only [ceilLOG, Nat.pow_succ] at *; omega

/-- What step 6iii needs of step 4. The first hypothesis is footnote 6. -/
theorem step4 (b d : Nat) (longer : b + 4 ≤ d) (h : d ≤ 256 ^ 16) :
    1 ≤ ceilDiv d 16 ∧ ceilDiv d 16 ≤ 256 ^ 16 ∧ d ≤ 16 + (ceilDiv d 16 - 1) * 16 := by
  unfold ceilDiv; omega

variable [p : Parameters radix minlen maxlen]

/-- Algorithm 7: `FF1.Encrypt(K, T, X)`. -/
def Encrypt (CIPH_K : Block 128 → Block 128) (T : Vector Bool (8 * t)) (X : Numerals radix n)
    (h : (minlen ≤ n ∧ n ≤ maxlen) ∧ t ≤ maxTlen ∧ t < 2 ^ 32 := by bound) : Numerals radix n :=
  have := p.base; have := p.lengths
  -- 1.
  let u := n / 2
  let v := n - u
  -- 2.
  let A : Numerals radix u := X⟦1‥u⟧
  let B : Numerals radix v := X⟦u + 1‥n⟧.cast (by omega)
  -- 3.
  let b := ceilDiv (ceilLOG (radix ^ v) (Nat.pos_of_neZero _)) 8
  have := step3 radix v b _ (by omega) (by simp only [b, ceilDiv]; omega)
  -- 4.
  let d := 4 * ceilDiv b 4 + 4
  have := step4 b d (by simp only [d, ceilDiv]; omega) (by simp only [b, d, ceilDiv]; omega)
  -- 5.
  let P := [1]^1 ++ [2]^1 ++ [1]^1 ++ [radix]^3 ++ [10]^1 ++ [u mod 256]^1 ++ [n]^4 ++ [t]^4
  -- 6.
  let (A, B) := Nat.dfold 10 (α := fun i _ => Parts radix u v i) (init := (A, B)) fun i _ (A, B) =>
    have := NUM_radix_lt B (k := v) (by bound)
    -- 6i.
    let Q := T ++ [0]^((-t - b - 1) mod 16) ++ [i]^1 ++ [NUM_radix B]^b
    -- 6ii.
    let R := PRF CIPH_K (P ++ Q)
    -- 6iii.
    let S := MSB (8 * d) (R ++ (sequence (ceilDiv d 16 - 1) fun j _ => CIPH_K (R ^^^ [j]^16)).flatten)
    -- 6iv.
    let y := NUM S
    -- 6v.
    let m := if i % 2 = 0 then u else v
    -- 6vi.
    let c := (NUM_radix A + y) mod radix ^ m
    -- 6vii.
    let C := STR radix m c c.isLt
    -- 6viii.
    let A := B
    -- 6ix.
    let B := C.cast (by bound)
    (A, B)
  -- 7.
  (A ++ B).cast (by bound)

/-- Algorithm 8: `FF1.Decrypt(K, T, X)`. -/
def Decrypt (CIPH_K : Block 128 → Block 128) (T : Vector Bool (8 * t)) (X : Numerals radix n)
    (h : (minlen ≤ n ∧ n ≤ maxlen) ∧ t ≤ maxTlen ∧ t < 2 ^ 32 := by bound) : Numerals radix n :=
  have := p.base; have := p.lengths
  -- 1.
  let u := n / 2
  let v := n - u
  -- 2.
  let A : Numerals radix u := X⟦1‥u⟧
  let B : Numerals radix v := X⟦u + 1‥n⟧.cast (by omega)
  -- 3.
  let b := ceilDiv (ceilLOG (radix ^ v) (Nat.pos_of_neZero _)) 8
  have := step3 radix v b _ (by omega) (by simp only [b, ceilDiv]; omega)
  -- 4.
  let d := 4 * ceilDiv b 4 + 4
  have := step4 b d (by simp only [d, ceilDiv]; omega) (by simp only [b, d, ceilDiv]; omega)
  -- 5.
  let P := [1]^1 ++ [2]^1 ++ [1]^1 ++ [radix]^3 ++ [10]^1 ++ [u mod 256]^1 ++ [n]^4 ++ [t]^4
  -- 6.
  let (A, B) := Nat.dfoldRev 10 (α := fun i _ => Parts radix u v i) (init := (A, B)) fun i _ (A, B) =>
    have := NUM_radix_lt A (k := v) (by bound)
    -- 6i.
    let Q := T ++ [0]^((-t - b - 1) mod 16) ++ [i]^1 ++ [NUM_radix A]^b
    -- 6ii.
    let R := PRF CIPH_K (P ++ Q)
    -- 6iii.
    let S := MSB (8 * d) (R ++ (sequence (ceilDiv d 16 - 1) fun j _ => CIPH_K (R ^^^ [j]^16)).flatten)
    -- 6iv.
    let y := NUM S
    -- 6v.
    let m := if i % 2 = 0 then u else v
    -- 6vi.
    let c := (NUM_radix B - y) mod radix ^ m
    -- 6vii.
    let C := STR radix m c c.isLt
    -- 6viii.
    let B := A
    -- 6ix.
    let A := C
    (A, B)
  -- 7.
  (A ++ B).cast (by bound)

end FF1

namespace FF3

/-- 5.2: `⌊log_radix(x)⌋` for a positive integer `x`. -/
def floorLog (x : Nat) (_h : 0 < x := by bound) : Nat :=
  if h : x < radix then 0 else floorLog (x / radix) (Nat.div_pos (by omega) (Nat.pos_of_neZero _)) + 1
termination_by x
decreasing_by exact Nat.div_lt_self _h Base.ge

/-- 5.2, where `2 ≤ radix` is in `Base`. -/
class Parameters : Prop where
  base : radix ≤ 2 ^ 16
  size : radix ^ minlen ≥ 100
  lengths : 2 ≤ minlen ∧ minlen ≤ maxlen ∧ maxlen ≤ 2 * floorLog radix (2 ^ 96)

theorem pow_floorLog_le (x h) : radix ^ floorLog radix x h ≤ x := by
  fun_induction floorLog radix x h with
  | case1 => simp; omega
  | case2 x _ _ ih => exact Nat.le_trans (Nat.mul_le_mul_right radix ih) (Nat.div_mul_le_self ..)

/-- What step 4ii needs of step 1. -/
theorem step1 (u : Nat) (h : u ≤ floorLog radix (2 ^ 96)) : radix ^ u ≤ 256 ^ 12 :=
  Nat.le_trans (Nat.pow_le_pow_right (Nat.pos_of_neZero _) h) (pow_floorLog_le radix (2 ^ 96) (by omega))

variable [p : Parameters radix minlen maxlen]

/-- Algorithm 9: `FF3.Encrypt(K, T, X)`. -/
def Encrypt (CIPH : Vector Bool (8 * k) → Block 128 → Block 128) (K : Vector Bool (8 * k)) (T : Vector Bool 64)
    (X : Numerals radix n) (h : minlen ≤ n ∧ n ≤ maxlen := by bound) : Numerals radix n :=
  have := p.lengths
  -- 1.
  let u := ceilDiv n 2
  let v := n - u
  have : v ≤ u ∧ u < n := by simp only [u, v, ceilDiv]; omega
  have := step1 radix u (by simp only [u, ceilDiv]; omega)
  -- 2.
  let A : Numerals radix u := X⟦1‥u⟧
  let B : Numerals radix v := X⟦u + 1‥n⟧.cast (by omega)
  -- 3.
  let T_L : Vector Bool 32 := T⟦1‥32⟧
  let T_R : Vector Bool 32 := T⟦33‥64⟧
  -- 4.
  let (A, B) := Nat.dfold 8 (α := fun i _ => Parts radix u v i) (init := (A, B)) fun i _ (A, B) =>
    have := NUM_radix_lt (REV B) (k := u) (by bound)
    -- 4i.
    let m := if i % 2 = 0 then u else v
    let W := if i % 2 = 0 then T_R else T_L
    -- 4ii.
    let P : Block 128 := (W ^^^ [i]^4) ++ [NUM_radix (REV B)]^12
    -- 4iii.
    let S := REVB (CIPH (REVB K) (REVB P))
    -- 4iv.
    let y := NUM S
    -- 4v.
    let c := (NUM_radix (REV A) + y) mod radix ^ m
    -- 4vi.
    let C := REV (STR radix m c c.isLt)
    -- 4vii.
    let A := B
    -- 4viii.
    let B := C.cast (by bound)
    (A, B)
  -- 5.
  (A ++ B).cast (by bound)

/-- Algorithm 10: `FF3.Decrypt(K, T, X)`. -/
def Decrypt (CIPH : Vector Bool (8 * k) → Block 128 → Block 128) (K : Vector Bool (8 * k)) (T : Vector Bool 64)
    (X : Numerals radix n) (h : minlen ≤ n ∧ n ≤ maxlen := by bound) : Numerals radix n :=
  have := p.lengths
  -- 1.
  let u := ceilDiv n 2
  let v := n - u
  have : v ≤ u ∧ u < n := by simp only [u, v, ceilDiv]; omega
  have := step1 radix u (by simp only [u, ceilDiv]; omega)
  -- 2.
  let A : Numerals radix u := X⟦1‥u⟧
  let B : Numerals radix v := X⟦u + 1‥n⟧.cast (by omega)
  -- 3.
  let T_L : Vector Bool 32 := T⟦1‥32⟧
  let T_R : Vector Bool 32 := T⟦33‥64⟧
  -- 4.
  let (A, B) := Nat.dfoldRev 8 (α := fun i _ => Parts radix u v i) (init := (A, B)) fun i _ (A, B) =>
    have := NUM_radix_lt (REV A) (k := u) (by bound)
    -- 4i.
    let m := if i % 2 = 0 then u else v
    let W := if i % 2 = 0 then T_R else T_L
    -- 4ii.
    let P : Block 128 := (W ^^^ [i]^4) ++ [NUM_radix (REV A)]^12
    -- 4iii.
    let S := REVB (CIPH (REVB K) (REVB P))
    -- 4iv.
    let y := NUM S
    -- 4v.
    let c := (NUM_radix (REV B) - y) mod radix ^ m
    -- 4vi.
    let C := REV (STR radix m c c.isLt)
    -- 4vii.
    let B := A
    -- 4viii.
    let A := C
    (A, B)
  -- 5.
  (A ++ B).cast (by bound)

end FF3

/-- 6: the values for the base that an implementation supports, which may be as few as one. -/
def PermittedBases (supported : List Nat) : Prop := supported ≠ [] ∧ ∀ radix ∈ supported, radix ≥ 2

/-- 6: without a common value for the base, two implementations cannot interoperate. -/
def CommonBase (supported supported' : List Nat) : Prop := ∃ radix ∈ supported, radix ∈ supported'

/-- A: the suggested minimum for the number of possible inputs. -/
def SuggestedMinimum (radix minlen : Nat) : Prop := radix ^ minlen ≥ 1000000

/-- A, C: the tweaks of different instances of encryption. -/
def RecommendedTweaks (tweaks : List Bits) : Prop := tweaks.Nodup

/-- A: `maxTlen` of FF1 accommodates the desired tweaks. -/
def RecommendedMaxTlen (maxTlen : Nat) (tweaks : List Bytes) : Prop := ∀ T ∈ tweaks, T.length ≤ maxTlen

/-- C: among pairs of a tweak and a plaintext, a tweak is associated with one plaintext only. -/
def RecommendedAssociation (pairs : List (Bytes × α)) : Prop := ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2

end Standards.Sp80038g
