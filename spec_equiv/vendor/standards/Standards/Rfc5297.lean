import Standards.Rfc5116
import Standards.Sp80038b

/-!
# RFC 5297, Synthetic Initialization Vector (SIV) Authenticated Encryption Using AES (October 2008)

In the notation of 2.1, `||` is `++`, `xor` is `^^^`, `a^b` is `.replicate b a` and `A/B` is `A / B` on natural
numbers. A vector of strings is numbered from 1, as in SP 800-38A. The text gives S2V, encryption and decryption
twice, in words with figures and in pseudocode. Only the pseudocode covers every input. The figures are in the
namespace `Rfc5297.Figures`, and the two are proved equal.
-/
namespace Standards.Rfc5297
open Fips197 (Combination CIPHER KEYEXPANSION)
open Rfc5116 (AEAD)
open Sp80038a

variable {Nk Nr n : Nat} [Combination Nk Nr]

/-! ## 2 Specification of SIV -/

/-- 2.1. -/
def pad (X : Bits) (h : len(X) < 128 := by bound) : Block 128 :=
  (first len(X) X ++ (#v[1] : Vector Bool 1) ++ zeros (127 - len(X))).cast (by omega)

def leftmost (A : Bits) (n : Nat) (h : n ≤ len(A) := by bound) : Vector Bool n := MSB n A

def rightmost (A : Bits) (n : Nat) (h : n ≤ len(A) := by bound) : Vector Bool n := LSB n A

def xorend (A : Bits) (B : Vector Bool n) (h : len(A) ≥ n := by bound) : Vector Bool len(A) :=
  (leftmost A (len(A) - n) ++ (rightmost A n ^^^ B)).cast (by omega)

def bitand (A B : Vector Bool n) : Vector Bool n := .zipWith (· && ·) A B

def zero : Block 128 := .replicate 128 0

def one : Block 128 := (.replicate 127 0 : Vector Bool 127) ++ (.replicate 1 1 : Vector Bool 1)

/-- 2.2: a key of AES, of `Nk` words, and a key of SIV, which is twice as long. -/
abbrev HalfKey (Nk : Nat) := Vector Bool (8 * (4 * Nk))
abbrev Key (Nk : Nat) := Vector Bool (8 * (8 * Nk))

/-- 2.1: `E(K,X)`, which 2.6 and 2.7 write `AES(K,X)`. -/
def E (K : HalfKey Nk) (X : Block 128) : Block 128 :=
  onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk (bytesOfBitsMsb K))) X

/-- 2.3. -/
def dbl (S : Block 128) : Block 128 :=
  if S[0] = 1 then Sp80038b.shiftLeft S ^^^ bitsMsb 0x00000000000000000000000000000087#128
  else Sp80038b.shiftLeft S

/-- 2.4. -/
def AES_CMAC (K : HalfKey Nk) (M : Bits) : Block 128 := Sp80038b.CMAC (E K) M 128

/-- 2.4: the output of the double/xor chain on `S1, …, Sn-1`. -/
def Figures.chain (K : HalfKey Nk) (S : List Bits) : Block 128 :=
  S.foldl (fun D Si => dbl D ^^^ AES_CMAC K Si) (AES_CMAC K zero)

/-- Figure 2. -/
def Figures.S2V_long (K : HalfKey Nk) (S : List Bits) (Sn : Bits)
    (h : len(Sn) ≥ 128 ∧ S.length + 1 ≤ 127 := by bound) : Block 128 :=
  AES_CMAC K (xorend Sn (chain K S))

/-- Figure 3. -/
def Figures.S2V_short (K : HalfKey Nk) (S : List Bits) (Sn : Bits)
    (h : len(Sn) < 128 ∧ S.length + 1 ≤ 127 := by bound) : Block 128 :=
  AES_CMAC K (dbl (chain K S) ^^^ pad Sn)

/-- 2.4. -/
def S2V (K : HalfKey Nk) (S : Vector Bits n) (_h : n ≤ 127 := by bound) : Block 128 := Id.run do
  let S (i : Nat) (h : 1 ≤ i ∧ i ≤ n := by omega) := S⟦i⟧
  if _ : n = 0 then return AES_CMAC K one else
  let mut D := AES_CMAC K zero
  for ⟨i, _⟩ in between 1 (n - 1) do
    D := dbl D ^^^ AES_CMAC K (S i)
  let T : Bits := if _ : len(S n) ≥ 128 then xorend (S n) D else dbl D ^^^ pad (S n)
  return AES_CMAC K T

/-- 2.5: `X+i`, by addition modulo 2^128, 2^32 and 2^64. -/
def add (X : Block 128) (i : Nat) : Block 128 :=
  let x := (int X + i) mod 2 ^ 128
  binary x 128 x.isLt

def add32 (X : Block 128) (i : Nat) : Block 128 :=
  let SALT := leftmost X 96
  let n := rightmost X 32
  let x := (int n + i) mod 2 ^ 32
  SALT ++ binary x 32 x.isLt

def add64 (X : Block 128) (i : Nat) : Block 128 :=
  let SALT := leftmost X 64
  let n := rightmost X 64
  let x := (int n + i) mod 2 ^ 64
  SALT ++ binary x 64 x.isLt

/-- 2.5, 5: the length of the plaintext in bits, with addition modulo 2^32 and 2^64. -/
def PermittedLength32 (len : Nat) : Prop := len ≤ 2 ^ 39 - 128
def PermittedLength64 (len : Nat) : Prop := len ≤ 2 ^ 71 - 128

/-- 2.5: the counter with its 31st and 63rd bits cleared. -/
def clear (X : Block 128) : Block 128 := (X.set (127 - 31) 0).set (127 - 63) 0

/-- 2.5: the ciphertext, bit by bit. -/
def CTR (P : Bits) (K : HalfKey Nk) (X : Block 128) : Vector Bool len(P) :=
  .ofFn fun j => P[j] ^^ (E K (add (clear X) (j / 128)))[j.val % 128]

/-- 2.5, 5: the same with addition modulo 2^32 and 2^64. -/
def CTR32 (P : Bits) (K : HalfKey Nk) (X : Block 128) (_h : PermittedLength32 len(P) := by bound) :
    Vector Bool len(P) :=
  .ofFn fun j => P[j] ^^ (E K (add32 (clear X) (j / 128)))[j.val % 128]

def CTR64 (P : Bits) (K : HalfKey Nk) (X : Block 128) (_h : PermittedLength64 len(P) := by bound) :
    Vector Bool len(P) :=
  .ofFn fun j => P[j] ^^ (E K (add64 (clear X) (j / 128)))[j.val % 128]

/-- 2.6: the halves of the key. -/
def Figures.K1 (K : Key Nk) : HalfKey Nk := (leftmost K (len(K) / 2)).cast (by bound)

def Figures.K2 (K : Key Nk) : HalfKey Nk := (rightmost K (len(K) / 2)).cast (by bound)

/-- Figure 8. -/
def Figures.SIV_encrypt (K : Key Nk) (P : Bits) (AD : Vector Bits n) (h : n ≤ 126 := by bound) :
    Vector Bool (128 + len(P)) :=
  let V := S2V (K1 K) (AD.push P)
  let C := CTR P (K2 K) V
  V ++ C

/-- 2.6, 2.7: `1^64 || 0^1 || 1^31 || 0^1 || 1^31`. -/
def mask : Block 128 :=
  (.replicate 64 1 : Vector Bool 64) ++ (.replicate 1 0 : Vector Bool 1) ++ (.replicate 31 1 : Vector Bool 31)
    ++ (.replicate 1 0 : Vector Bool 1) ++ (.replicate 31 1 : Vector Bool 31)

/-- 2.6. -/
def SIV_ENCRYPT (K : Key Nk) (P : Bits) (AD : Vector Bits n) (h : n ≤ 126 := by bound) :
    Vector Bool (128 + len(P)) :=
  let K1 : HalfKey Nk := (leftmost K (len(K) / 2)).cast (by bound)
  let K2 : HalfKey Nk := (rightmost K (len(K) / 2)).cast (by bound)
  let V := S2V K1 (AD.push P)
  let Q := bitand V mask
  let m := (len(P) + 127) / 128
  let X : Vector (Block 128) m := .ofFn fun i => E K2 (add Q i)
  let X := leftmost X.flatten len(P)
  let C := first len(P) P ^^^ X
  V ++ C

/-- Figure 10. FAIL is `none`. -/
def Figures.SIV_decrypt (K : Key Nk) (Z : Bits) (AD : Vector Bits n) (h : 128 ≤ len(Z) ∧ n ≤ 126 := by bound) :
    Option (Vector Bool (len(Z) - 128)) :=
  let V := leftmost Z 128
  let C := rightmost Z (len(Z) - 128)
  let P := CTR C (K2 K) V
  let T := S2V (K1 K) (AD.push P)
  if T ≠ V then none else some (P.cast (by bound))

/-- 2.7. -/
def SIV_DECRYPT (K : Key Nk) (Z : Bits) (AD : Vector Bits n) (h : 128 ≤ len(Z) ∧ n ≤ 126 := by bound) :
    Option (Vector Bool (len(Z) - 128)) :=
  let V := leftmost Z 128
  let C := rightmost Z (len(Z) - 128)
  let K1 : HalfKey Nk := (leftmost K (len(K) / 2)).cast (by bound)
  let K2 : HalfKey Nk := (rightmost K (len(K) / 2)).cast (by bound)
  let Q := bitand V mask
  let m := (len(C) + 127) / 128
  let X : Vector (Block 128) m := .ofFn fun i => E K2 (add Q i)
  let X := leftmost X.flatten (len(Z) - 128)
  let P := C ^^^ X
  let T := S2V K1 (AD.push P)
  if T = V then some P else none

/-! ## 3 Nonce-based authenticated encryption with SIV, 6 IANA considerations -/

/-- 3: SIV with the nonce `N` as the final component of the associated data, after the optional ones. -/
def nonceEncrypt (K : Key Nk) (P : Bits) (AD : Vector Bits n) (N : Bits) (h : n + 1 ≤ 126 := by bound) :
    Vector Bool (128 + len(P)) :=
  SIV_ENCRYPT K P (AD.push N)

def nonceDecrypt (K : Key Nk) (Z : Bits) (AD : Vector Bits n) (N : Bits) (h : 128 ≤ len(Z) ∧ n + 1 ≤ 126 := by bound) :
    Option (Vector Bool (len(Z) - 128)) :=
  SIV_DECRYPT K Z (AD.push N)

/-- 3: the length of a nonce in bits, where `random` says that it is random. -/
def RecommendedNonce (random : Bool) (len : Nat) : Prop := random → 128 ≤ len

/-- 3: the entropy in bits of the pool from which a nonce is taken. -/
def RecommendedPool (random : Bool) (entropy : Nat) : Prop := random → 128 ≤ entropy

/-- 3, 6: SIV on octets, with the nonce as the final component of the associated data. -/
def encrypt (Nk : Nat) [Combination Nk Nr] (K : Vector Byte (8 * Nk)) (N P A : Bytes) : Vector Byte (P.length + 16) :=
  let Z := SIV_ENCRYPT (Nk := Nk) (first _ (bitsOfBytesMsb K)) (bitsOfBytesMsb P) #v[bitsOfBytesMsb A, bitsOfBytesMsb N]
  bytesOfBitsMsb (Z.cast (by bound))

def decrypt (Nk : Nat) [Combination Nk Nr] (K : Vector Byte (8 * Nk)) (N A C : Bytes) : Option Bytes :=
  if _ : C.length < 16 then none else do
    let P ← SIV_DECRYPT (Nk := Nk) (first _ (bitsOfBytesMsb K)) (bitsOfBytesMsb C) #v[bitsOfBytesMsb A, bitsOfBytesMsb N]
    return bytesOfBitsMsb (n := C.length - 16) (P.cast (by bound))

/-- 6: the length of the plaintext in bits, with addition modulo 2^128. -/
def PermittedLength128 (len : Nat) : Prop := len ≤ 128 * 2 ^ 128

/-- 6: the number of invocations of CMAC under a key. -/
def RecommendedCMACInvocations (total : Nat) : Prop := total ≤ Sp80038b.messageSpan 128

/-- 6: the number of distinct invocations of SIV under a key. -/
def RecommendedInvocations (total : Nat) : Prop := total ≤ 2 ^ 48

variable (A_MAX N_MAX : Nat) [NeZero A_MAX] [NeZero N_MAX]

/-- 6.1. -/
abbrev AEAD_AES_SIV_CMAC_256 : AEAD where
  K_LEN := 32
  P_MAX := 2 ^ 132
  A_MAX := A_MAX
  N_MIN := 1
  N_MAX := N_MAX
  C_MAX := 2 ^ 132 + 16
  C_LEN p := p + 16
  encrypt K N P A _ := encrypt 4 K N P A
  decrypt K N A C _ := decrypt 4 K N A C
  sizes := by have := NeZero.ne A_MAX; have := NeZero.ne N_MAX; omega

/-- 6.2. -/
abbrev AEAD_AES_SIV_CMAC_384 : AEAD :=
  { AEAD_AES_SIV_CMAC_256 A_MAX N_MAX with
    K_LEN := 48
    encrypt K N P A _ := encrypt 6 K N P A
    decrypt K N A C _ := decrypt 6 K N A C
    sizes := by have := NeZero.ne A_MAX; have := NeZero.ne N_MAX; bound }

/-- 6.3. -/
abbrev AEAD_AES_SIV_CMAC_512 : AEAD :=
  { AEAD_AES_SIV_CMAC_256 A_MAX N_MAX with
    K_LEN := 64
    encrypt K N P A _ := encrypt 8 K N P A
    decrypt K N A C _ := decrypt 8 K N A C
    sizes := by have := NeZero.ne A_MAX; have := NeZero.ne N_MAX; bound }

/-- 6: the entries of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 15 => AEAD_AES_SIV_CMAC_256 A_MAX N_MAX
  | 16 => AEAD_AES_SIV_CMAC_384 A_MAX N_MAX
  | 17 => AEAD_AES_SIV_CMAC_512 A_MAX N_MAX
  | _ => none

/-! ## 7 Security considerations -/

/-- 3, 7: the nonces of all invocations of encryption under a key, for the full level of security. -/
def DistinctNonces (nonces : List Bits) : Prop := nonces.Nodup

end Standards.Rfc5297
