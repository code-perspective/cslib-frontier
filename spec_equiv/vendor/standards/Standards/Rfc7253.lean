import Standards.Modes.Lemmas
import Standards.Rfc5116
import Standards.Sp80038a

/-!
# RFC 7253, The OCB Authenticated-Encryption Algorithm (May 2014)

In the notation of 2, `bitlen(S)` is `len(S)`, `xor` is `^^^`, `S[i]` is `S⟦i⟧` and `||` is `++`. The subscripts
`*` and `$` are written `star` and `dollar`.
-/
namespace Standards.Rfc7253
open Fips197 (Combination CIPHER INVCIPHER KEYEXPANSION)
open Rfc5116 (AEAD)
open Sp80038a

/-- 1: the bit length of a value, for implementations of unknown capabilities. -/
def RecommendedLength (len : Nat) : Prop := 8 ∣ len

/-! ## 2 Notation and basic operations -/

/-- 2. -/
def ntz (n : Nat) (h : 0 < n := by bound) : Nat := if _ : 2 ∣ n then ntz (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- 2: `S[i..j]`, of length `s`, written `S⟦i..j⟧`. -/
def substring (S : Bits) (i j : Nat) {s : Nat} (h : 1 ≤ i ∧ i + s = j + 1 ∧ j ≤ len(S) := by bound) : Vector Bool s :=
  first s (S.drop (i - 1))

@[inherit_doc substring] scoped macro:max S:term noWs "⟦" i:term ".." j:term "⟧" : term => `(substring $S $i $j)

/-- 2. -/
def str2num (S : Bits) : Nat := int S

def num2str (i n : Nat) (h : i < 2 ^ n := by bound) : Vector Bool n := binary i n

def double (S : Block 128) : Block 128 :=
  let shifted : Block 128 := (S⟦2..128⟧ : Vector Bool 127) ++ (#v[0] : Vector Bool 1)
  if S⟦1⟧ = 0 then shifted else shifted ^^^ (zeros 120 ++ (#v[1, 0, 0, 0, 0, 1, 1, 1] : Vector Bool 8))

/-! ## 3 OCB global parameters -/

/-- 3. -/
structure Parameters where
  KEYLEN : Nat
  ENCIPHER : Vector Bool KEYLEN → Block 128 → Block 128
  DECIPHER : Vector Bool KEYLEN → Block 128 → Block 128
  TAGLEN : Nat
  le : TAGLEN ≤ 128

/-- 3: `DECIPHER` is the inverse of `ENCIPHER`. -/
class Parameters.Inverse (G : Parameters) : Prop where
  DECIPHER_ENCIPHER : ∀ K P, G.DECIPHER K (G.ENCIPHER K P) = P
  ENCIPHER_DECIPHER : ∀ K C, G.ENCIPHER K (G.DECIPHER K C) = C

/-- 3, 3.1: AES with keys of `Nk` words. -/
abbrev AES (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (TAGLEN : Nat) (h : TAGLEN ≤ 128 := by bound) : Parameters where
  KEYLEN := 8 * (4 * Nk)
  ENCIPHER K := onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk (bytesOfBitsMsb K)))
  DECIPHER K := onBits (n := 16) (INVCIPHER · Nr (KEYEXPANSION Nk (bytesOfBitsMsb K)))
  TAGLEN := TAGLEN
  le := h

/-! ## 4 OCB algorithms -/

variable (G : Parameters) (K : Vector Bool G.KEYLEN)

/-- 4.1, 4.2, 4.3: `L_*`, `L_$` and `L_i`. -/
def keyDependent : Block 128 × Block 128 × (Nat → Block 128) :=
  let L_star := G.ENCIPHER K (zeros 128)
  let L_dollar := double L_star
  let L_0 := double L_dollar
  let L (i : Nat) := Nat.repeat double i L_0
  (L_star, L_dollar, L)

/-- 4.1. `r` is `bitlen(A_*)`. -/
def HASH (A : Bits) : Block 128 := Id.run do
  let (L_star, _, L) := keyDependent G K
  -- A_1, …, A_m, A_*
  let m := len(A) / 128
  let r := len(A) - m * 128
  let A_star : Vector Bool r := A⟦m * 128 + 1..len(A)⟧
  let A := segments m 128 (A⟦1..m * 128⟧ : Vector Bool (m * 128))
  -- Sum_i, Offset_i
  let mut Sum := zeros 128
  let mut Offset := zeros 128
  for ⟨i, _⟩ in between 1 m do
    Offset := Offset ^^^ L (ntz i)
    Sum := Sum ^^^ G.ENCIPHER K (A⟦i⟧ ^^^ Offset)
  -- Sum
  if _ : r > 0 then
    let Offset_star := Offset ^^^ L_star
    let CipherInput := (A_star ++ (#v[1] : Vector Bool 1) ++ zeros (127 - r)).cast (by omega) ^^^ Offset_star
    return Sum ^^^ G.ENCIPHER K CipherInput
  else
    return Sum

/-- 4.2, 4.3. -/
def Nonce (N : Bits) (h : len(N) ≤ 120 := by bound) : Block 128 :=
  let t := G.TAGLEN mod 128
  first 128 (num2str t 7 t.isLt ++ zeros (120 - len(N)) ++ ([1] : Bits) ++ N)

def bottom (Nonce : Block 128) : Nat := str2num (Nonce⟦123..128⟧ : Vector Bool 6)

def Ktop (Nonce : Block 128) : Block 128 := G.ENCIPHER K ((Nonce⟦1..122⟧ : Vector Bool 122) ++ zeros 6)

def Stretch (Ktop : Block 128) : Vector Bool 192 := Ktop ++ ((Ktop⟦1..64⟧ : Vector Bool 64) ^^^ Ktop⟦9..72⟧)

/-- What `Offset_0` needs of `bottom`. -/
theorem bottom_lt (Nonce : Block 128) : bottom Nonce < 64 := by simpa [bottom, str2num] using int_lt (Nonce⟦123..128⟧ : Vector Bool 6)

/-- 4.2, 4.3. -/
def Offset_0 (N : Bits) (h : len(N) ≤ 120 := by bound) : Block 128 :=
  let Nonce := Nonce G N
  have := bottom_lt Nonce
  let bottom := bottom Nonce
  let Ktop := Ktop G K Nonce
  let Stretch := Stretch Ktop
  Stretch⟦1 + bottom..128 + bottom⟧

/-- 4.2. `r` is `bitlen(P_*)`. Blocks of `C` are zero until the loop sets them. -/
def OCB_ENCRYPT (N A P : Bits) (h : len(N) ≤ 120 := by bound) : Vector Bool (len(P) + G.TAGLEN) := Id.run do
  have := G.le
  let (L_star, L_dollar, L) := keyDependent G K
  -- P_1, …, P_m, P_*
  let m := len(P) / 128
  let r := len(P) - m * 128
  let P_star : Vector Bool r := P⟦m * 128 + 1..len(P)⟧
  let P := segments m 128 (P⟦1..m * 128⟧ : Vector Bool (m * 128))
  -- Offset_0, Checksum_0
  let mut Offset := Offset_0 G K N
  let mut Checksum := zeros 128
  -- Offset_i, C_i, Checksum_i
  let mut C := Vector.replicate m (zeros 128)
  for ⟨i, _⟩ in between 1 m do
    Offset := Offset ^^^ L (ntz i)
    C := assign C i (Offset ^^^ G.ENCIPHER K (P⟦i⟧ ^^^ Offset))
    Checksum := Checksum ^^^ P⟦i⟧
  -- C_*, Tag
  let (C_star, Tag) : Vector Bool r × Block 128 :=
    if _ : r > 0 then
      let Offset_star := Offset ^^^ L_star
      let Pad := G.ENCIPHER K Offset_star
      let C_star : Vector Bool r := P_star ^^^ Pad⟦1..r⟧
      let Checksum_star := Checksum ^^^ (P_star ++ (#v[1] : Vector Bool 1) ++ zeros (127 - r)).cast (by omega)
      (C_star, G.ENCIPHER K (Checksum_star ^^^ Offset_star ^^^ L_dollar) ^^^ HASH G K A)
    else
      (#v[].cast (by omega), G.ENCIPHER K (Checksum ^^^ Offset ^^^ L_dollar) ^^^ HASH G K A)
  -- C
  return (C.flatten ++ C_star ++ (Tag⟦1..G.TAGLEN⟧ : Vector Bool G.TAGLEN)).cast (by omega)

/-- 1, 4.2, 5.1: the nonces of all invocations of OCB-ENCRYPT under a key, by all parties. -/
def PermittedNonces (nonces : List Bits) : Prop := nonces.Nodup

/-- 4.3. `r` is `bitlen(C_*)`. Blocks of `P` are zero until the loop sets them. INVALID is `none`. -/
def OCB_DECRYPT (N A C : Bits) (h : len(N) ≤ 120 ∧ G.TAGLEN ≤ len(C) := by bound) :
    Option (Vector Bool (len(C) - G.TAGLEN)) := Id.run do
  have := G.le
  let (L_star, L_dollar, L) := keyDependent G K
  -- C_1, …, C_m, C_*, T
  let m := (len(C) - G.TAGLEN) / 128
  let r := len(C) - G.TAGLEN - m * 128
  let C_star : Vector Bool r := C⟦m * 128 + 1..len(C) - G.TAGLEN⟧
  let T : Vector Bool G.TAGLEN := C⟦len(C) - G.TAGLEN + 1..len(C)⟧
  let C := segments m 128 (C⟦1..m * 128⟧ : Vector Bool (m * 128))
  -- Offset_0, Checksum_0
  let mut Offset := Offset_0 G K N
  let mut Checksum := zeros 128
  -- Offset_i, P_i, Checksum_i
  let mut P := Vector.replicate m (zeros 128)
  for ⟨i, _⟩ in between 1 m do
    Offset := Offset ^^^ L (ntz i)
    P := assign P i (Offset ^^^ G.DECIPHER K (C⟦i⟧ ^^^ Offset))
    Checksum := Checksum ^^^ P⟦i⟧
  -- P_*, Tag
  let (P_star, Tag) : Vector Bool r × Block 128 :=
    if _ : r > 0 then
      let Offset_star := Offset ^^^ L_star
      let Pad := G.ENCIPHER K Offset_star
      let P_star : Vector Bool r := C_star ^^^ Pad⟦1..r⟧
      let Checksum_star := Checksum ^^^ (P_star ++ (#v[1] : Vector Bool 1) ++ zeros (127 - r)).cast (by omega)
      (P_star, G.ENCIPHER K (Checksum_star ^^^ Offset_star ^^^ L_dollar) ^^^ HASH G K A)
    else
      (#v[].cast (by omega), G.ENCIPHER K (Checksum ^^^ Offset ^^^ L_dollar) ^^^ HASH G K A)
  -- P
  if Tag⟦1..G.TAGLEN⟧ = T then
    return some ((P.flatten ++ P_star).cast (by omega))
  else
    return none

/-! ## 5 Security considerations -/

/-- 5: the number of blocks in the associated data and the plaintexts of the invocations under a key. -/
def totalBlocks (invocations : List (Bits × Bits)) : Nat :=
  (invocations.map fun (A, P) => ceilDiv len(A) 128 + ceilDiv len(P) 128).sum

/-- 5: the number of blocks encrypted under a key, including the associated data. -/
def RecommendedBlocks (total : Nat) : Prop := total ≤ 2 ^ 48

/-- 5: the values of `TAGLEN` in the ciphertexts created and accepted under a key. -/
def RecommendedTagLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-- 1, 5: a ciphertext as the pair of its core and its tag. -/
def pair (C : Bits) (h : G.TAGLEN ≤ len(C) := by bound) : Vector Bool (len(C) - G.TAGLEN) × Vector Bool G.TAGLEN :=
  (C⟦1..len(C) - G.TAGLEN⟧, C⟦len(C) - G.TAGLEN + 1..len(C)⟧)

/-- 5.1: the nonces that each of two parties could use to encrypt under a key that they share. -/
def PermittedSpaces (one other : List Bits) : Prop := ∀ N ∈ one, N ∉ other

/-! ## 3.1 Named OCB parameter sets and RFC 5116 constants, 6 IANA considerations -/

section
variable (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (TAGLEN : Nat) (h : 8 ∣ TAGLEN ∧ TAGLEN ≤ 128)

/-- 3.1: OCB with AES, on bytes. -/
def encrypt (K : Vector Byte (4 * Nk)) (N P A : Bytes) (hN : N.length ≤ 15 := by bound) :
    Vector Byte (P.length + TAGLEN / 8) :=
  let C := OCB_ENCRYPT (AES Nk TAGLEN) (first _ (bitsOfBytesMsb K)) (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb P)
  bytesOfBitsMsb (C.cast (by bound))

def decrypt (K : Vector Byte (4 * Nk)) (N A C : Bytes) (hN : N.length ≤ 15 := by bound) : Option Bytes :=
  if _ : C.length < TAGLEN / 8 then none else do
    let P ← OCB_DECRYPT (AES Nk TAGLEN) (first _ (bitsOfBytesMsb K)) (bitsOfBytesMsb N) (bitsOfBytesMsb A) (bitsOfBytesMsb C)
    return bytesOfBitsMsb (n := C.length - TAGLEN / 8) (P.cast (by bound))
end

variable (P_MAX A_MAX : Nat) [NeZero P_MAX] [NeZero A_MAX]

/-- 3.1: the constants of RFC 5116. -/
abbrev named (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (TAGLEN : Nat) (h : 8 ∣ TAGLEN ∧ TAGLEN ≤ 128 := by decide) :
    AEAD where
  K_LEN := 4 * Nk
  P_MAX := P_MAX
  A_MAX := A_MAX
  N_MIN := 1
  N_MAX := 15
  C_MAX := P_MAX + TAGLEN / 8
  C_LEN p := p + TAGLEN / 8
  encrypt K N P A _ := encrypt Nk TAGLEN h K N P A
  decrypt K N A C _ := decrypt Nk TAGLEN h K N A C
  sizes := by have := Fips197.table3 Nk; have := NeZero.ne P_MAX; have := NeZero.ne A_MAX; omega
  eq_C_MAX := ⟨_, Nat.le_refl _, rfl⟩

/-- 3.1: the table. -/
abbrev AEAD_AES_128_OCB_TAGLEN128 : AEAD := named P_MAX A_MAX 4 128
abbrev AEAD_AES_128_OCB_TAGLEN96 : AEAD := named P_MAX A_MAX 4 96
abbrev AEAD_AES_128_OCB_TAGLEN64 : AEAD := named P_MAX A_MAX 4 64
abbrev AEAD_AES_192_OCB_TAGLEN128 : AEAD := named P_MAX A_MAX 6 128
abbrev AEAD_AES_192_OCB_TAGLEN96 : AEAD := named P_MAX A_MAX 6 96
abbrev AEAD_AES_192_OCB_TAGLEN64 : AEAD := named P_MAX A_MAX 6 64
abbrev AEAD_AES_256_OCB_TAGLEN128 : AEAD := named P_MAX A_MAX 8 128
abbrev AEAD_AES_256_OCB_TAGLEN96 : AEAD := named P_MAX A_MAX 8 96
abbrev AEAD_AES_256_OCB_TAGLEN64 : AEAD := named P_MAX A_MAX 8 64

/-- 6: the entries of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 20 => AEAD_AES_128_OCB_TAGLEN128 P_MAX A_MAX
  | 21 => AEAD_AES_128_OCB_TAGLEN96 P_MAX A_MAX
  | 22 => AEAD_AES_128_OCB_TAGLEN64 P_MAX A_MAX
  | 23 => AEAD_AES_192_OCB_TAGLEN128 P_MAX A_MAX
  | 24 => AEAD_AES_192_OCB_TAGLEN96 P_MAX A_MAX
  | 25 => AEAD_AES_192_OCB_TAGLEN64 P_MAX A_MAX
  | 26 => AEAD_AES_256_OCB_TAGLEN128 P_MAX A_MAX
  | 27 => AEAD_AES_256_OCB_TAGLEN96 P_MAX A_MAX
  | 28 => AEAD_AES_256_OCB_TAGLEN64 P_MAX A_MAX
  | _ => none

/-! ## Appendix A, sample results -/

/-- A: the iterated test, with its key, its string `C` after the loop and its output. -/
def sampleK (h : 8 ≤ G.KEYLEN := by bound) : Vector Bool G.KEYLEN :=
  have := G.le
  (zeros (G.KEYLEN - 8) ++ num2str G.TAGLEN 8).cast (by omega)

def sampleC (h : 8 ≤ G.KEYLEN := by bound) : Bits := Id.run do
  let K := sampleK G
  let mut C : Bits := []
  for ⟨i, _⟩ in between 0 127 do
    let S := zeros (8 * i)
    let N := num2str (3 * i + 1) 96 (by omega)
    C := C ++ OCB_ENCRYPT G K N S S (by simp)
    let N := num2str (3 * i + 2) 96 (by omega)
    C := C ++ OCB_ENCRYPT G K N [] S (by simp)
    let N := num2str (3 * i + 3) 96 (by omega)
    C := C ++ OCB_ENCRYPT G K N S [] (by simp)
  return C

def sampleOutput (h : 8 ≤ G.KEYLEN := by bound) : Vector Bool (0 + G.TAGLEN) :=
  let N := num2str 385 96
  OCB_ENCRYPT G (sampleK G) N (sampleC G) [] (by simp)

end Standards.Rfc7253
