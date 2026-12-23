import Standards.Sp80038a

/-!
# Addendum to SP 800-38A, Three Variants of Ciphertext Stealing for CBC Mode (October 2010)

The notation is that of SP 800-38A. A name with a prime is the starred name of the text: `Pn'` is `P_n*`,
`Cn₁'` is `C_(n-1)*` and `Z''` is `Z**`. The steps name `C_(n-1)`, which a message of one block does not have.
On such a message every variant is CBC.
-/
namespace Standards.Sp80038aAdd
open Sp80038a

variable {b : Nat} [NeZero b]

/-- 1: the strings of `i`, `j` and `k` bits whose concatenation is `X`. -/
def parts (i j k : Nat) (X : Bits) (h : len(X) = i + j + k) : Vector Bool i × Vector Bool j × Vector Bool k :=
  (MSB i X, MSB j (LSB (j + k) X), LSB k X)

/-- What step 1 says of `n` and `d`, for a string of `l` bits. -/
theorem step1 {l : Nat} (n d : Nat) (h : b ≤ l) (e : n = count l b ∧ d = rest l b := by exact ⟨rfl, rfl⟩) :
    1 ≤ n ∧ 1 ≤ d ∧ d ≤ b ∧ (n = 1 → l = 1 * b ∧ d = b) ∧
      (n ≠ 1 → l = (n - 2) * b + d + b ∧ l = (n - 2 + 1) * b + d) := by
  have := Nat.pos_of_neZero b; have := count_rest b (l := l) (by omega)
  rw [← e.1, ← e.2] at this
  rcases n with _ | _ | n <;> simp [Nat.succ_mul] at * <;> omega

/-! ## 2 Specification of CBC-CS1 -/

/-- CBC-CS1-Encrypt. -/
def CBC_CS1_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  -- 1.
  let n := count len(P) b
  let d := rest len(P) b
  have := step1 n d h
  let P : Blocks b n d := .ofBits b P
  -- 2.
  let PAD := zeros (b - d)
  let Pn : Block b := (P.last ++ PAD).cast (by omega)
  -- 3.
  let C : Vector (Block b) n := CBC_Encryption CIPH_K IV ((P.complete.push Pn).cast (by omega))
  if one : n = 1 then C⟦1⟧.cast (by omega) else
  -- 4.
  let Cn₁' := MSB d C⟦n - 1⟧
  -- 5.
  ((first (n - 2) C.toList).flatten ++ Cn₁' ++ C⟦n⟧).cast (by omega)

/-- CBC-CS1-Decrypt. -/
def CBC_CS1_Decrypt (CIPH_K_inv : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := count len(C) b
  let d := rest len(C) b
  have := step1 n d h
  if one : n = 1 then (CBC_Decryption CIPH_K_inv IV (segments 1 b C)).flatten.cast (by omega) else
  let (head, Cn₁', Cn) := parts ((n - 2) * b) d b C (by omega)
  -- 2.
  let Z' := MSB d (CIPH_K_inv Cn)
  let Z'' := LSB (b - d) (CIPH_K_inv Cn)
  -- 3.
  let Cn₁ : Block b := (Cn₁' ++ Z'').cast (by omega)
  -- 4.
  let P := CBC_Decryption CIPH_K_inv IV ((segments (n - 2) b head).push Cn₁)
  -- 5.
  let Pn' := Cn₁' ^^^ Z'
  -- 6.
  (P.flatten ++ Pn').cast (by omega)

/-! ## 3 Specification of CBC-CS2 -/

/-- CBC-CS2-Encrypt. -/
def CBC_CS2_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  -- 1.
  let n := count len(P) b
  let d := rest len(P) b
  have := step1 n d h
  -- 2.
  let C := CBC_CS1_Encrypt CIPH_K IV P
  -- 3.
  if whole : d = b then C else
  let (head, Cn₁', Cn) := parts ((n - 2) * b) d b C (by bound)
  (head ++ Cn ++ Cn₁').cast (by omega)

/-- CBC-CS2-Decrypt. -/
def CBC_CS2_Decrypt (CIPH_K_inv : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := count len(C) b
  let d := rest len(C) b
  have := step1 n d h
  -- 2.
  if whole : d = b then CBC_CS1_Decrypt CIPH_K_inv IV C else
  let (head, Cn₁, Cn') := parts ((n - 2) * b) b d C (by omega)
  -- 3.
  let C' := head ++ Cn' ++ Cn₁
  -- 4.
  (CBC_CS1_Decrypt CIPH_K_inv IV C').cast (by bound)

/-! ## 4 Specification of CBC-CS3 -/

/-- CBC-CS3-Encrypt. -/
def CBC_CS3_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h : b ≤ len(P) := by bound) :
    Vector Bool len(P) :=
  let n := count len(P) b
  let d := rest len(P) b
  have := step1 n d h
  -- 1.
  let C := CBC_CS1_Encrypt CIPH_K IV P
  if one : n = 1 then C else
  let (head, Cn₁', Cn) := parts ((n - 2) * b) d b C (by bound)
  -- 2.
  (head ++ Cn ++ Cn₁').cast (by omega)

/-- CBC-CS3-Decrypt. -/
def CBC_CS3_Decrypt (CIPH_K_inv : Block b → Block b) (IV : Block b) (C : Bits) (h : b ≤ len(C) := by bound) :
    Vector Bool len(C) :=
  -- 1.
  let n := count len(C) b
  let d := rest len(C) b
  have := step1 n d h
  if one : n = 1 then CBC_CS1_Decrypt CIPH_K_inv IV C else
  let (head, Cn₁, Cn') := parts ((n - 2) * b) b d C (by omega)
  -- 2.
  (CBC_CS1_Decrypt CIPH_K_inv IV (head ++ Cn' ++ Cn₁)).cast (by bound)

end Standards.Sp80038aAdd
