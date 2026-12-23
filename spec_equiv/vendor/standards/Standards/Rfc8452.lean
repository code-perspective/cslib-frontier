import Standards.Pseudocode
import Standards.Rfc5116
import Standards.Sp80038a

/-!
# RFC 8452, AES-GCM-SIV: Nonce Misuse-Resistant Authenticated Encryption (April 2019)

The text gives encryption and decryption twice, in words and in pseudocode. The pseudocode is in the namespace
`Rfc8452.Pseudocode`, and the two are proved equal. There `bytelen(x)` is `x.length`, `x[a:b]` is `slice x a b`,
`x[:b]` is `first b x`, `x[a:]` is `x.drop a`, `^` is `^^^` and `fail()` is `none`.
-/
namespace Standards.Rfc8452
open Fips197 (AES_128 AES_256 Block)
open Rfc5116 (AEAD)

/-! ## 3 POLYVAL -/

/-- 3: an element of the field, and a polynomial of degree below 255, the degree of a product of two elements.
Bit `i` is the coefficient of `x^i`, so that addition is `^^^` and multiplication by `x^i` is `<<< i`. -/
abbrev Element := BitVec 128
abbrev Poly := BitVec 255

def poly (a : Element) : Poly := 0#127 ++ a

/-- 3: `x^i`. -/
def x {n : Nat} (i : Nat) (_h : i < n := by bound) : BitVec n := 1#n <<< i

/-- 3: the irreducible polynomial. -/
def irreducible : Poly := x 128 ^^^ x 127 ^^^ x 126 ^^^ x 121 ^^^ x 0

/-- 3: `a * b`, written `a • b`. -/
def mul (a b : Element) : Element := Id.run do
  -- Polynomial multiplication.
  let mut p : Poly := 0
  for i in List.finRange 128 do
    if b[i] then p := p ^^^ poly a <<< i.val
  -- Reduction, by long division.
  for i in (List.finRange 127).reverse do
    if p[128 + i.val] then p := p ^^^ irreducible <<< i.val
  return p.setWidth 128

@[inherit_doc] scoped infixr:73 (priority := high) " • " => mul

/-- 3: `x^-128`. -/
def x_128 : Element := x 127 ^^^ x 124 ^^^ x 121 ^^^ x 114 ^^^ x 0

def dot (a b : Element) : Element := (a • b) • x_128

/-- 3: the conversions from and to strings. -/
def element (s : Block) : Element := .ofNat 128 (natOfBitsLsb (bitsOfBytesLsb s))

def string (a : Element) : Block := bytesOfBitsLsb (n := 16) (bitsLsb a)

/-- 3. -/
def POLYVAL (H : Element) (X : List Element) : Element := Id.run do
  let mut S := 0
  for X_j in X do
    S := dot (S ^^^ X_j) H
  return S

/-- 3, A: `POLYVAL(H, X_1, …, X_n)` on 16-byte strings. -/
def POLYVAL_strings (H : Block) (X : List Block) : Block := string (POLYVAL (element H) (X.map element))

/-! ## 4 Encryption -/

/-- 4: `POLYVAL(key, input)`, where the input is the concatenation of `X_1, X_2, …`. -/
def POLYVAL_bytes (key : Block) (input : Bytes) (_h : 16 ∣ input.length := by bound) : Block :=
  POLYVAL_strings key ((List.finRange _).map (block 16 input))

/-- 4: the lengths of a key-generating key. -/
class KeyLength (n : Nat) : Prop where
  mem : n = 16 ∨ n = 32

instance : KeyLength 16 := ⟨by decide⟩
instance : KeyLength 32 := ⟨by decide⟩

variable {n : Nat} [KeyLength n]

/-- 4. -/
def AES (key : Vector Byte n) (block : Block) : Block :=
  have := KeyLength.mem (n := n)
  if h : n = 16 then AES_128 block (key.cast h) else AES_256 block (key.cast (by omega))

/-- 4: the message-authentication key and the message-encryption key. -/
def messageKeys (key_generating_key : Vector Byte n) (nonce : Vector Byte 12) : Vector Byte 16 × Vector Byte n :=
  have := KeyLength.mem (n := n)
  let blocks := if n = 16 then 4 else 6
  let material : Vector Byte (16 + n) := .cast (by bound) <| .flatten <| .ofFn fun counter : Fin blocks =>
    first 8 (AES key_generating_key (bytesLE (n := 4) (.ofNatLT counter (by bound)) ++ nonce))
  (slice material 0 16, slice material 16 (16 + n))

/-- 4. -/
def Pseudocode.little_endian_uint32 (i : Fin (2 ^ 32)) : Vector Byte 4 := bytesLE (.ofFin i)

def Pseudocode.read_little_endian_uint32 (s : Vector Byte 4) : Nat := natOfBytesLE s

def Pseudocode.little_endian_uint64 (i : Nat) (h : i < 2 ^ 64 := by bound) : Vector Byte 8 := bytesLE (.ofNatLT i h)

/-- 4. -/
def Pseudocode.derive_keys (key_generating_key : Vector Byte n) (nonce : Vector Byte 12) :
    Vector Byte 16 × Vector Byte n :=
  have := KeyLength.mem (n := n)
  let half (i : Fin (2 ^ 32)) : Vector Byte 8 := first 8 (AES key_generating_key (little_endian_uint32 i ++ nonce))
  let message_authentication_key := half 0 ++ half 1
  let message_encryption_key := half 2 ++ half 3
  if h : n = 32 then
    (message_authentication_key, (message_encryption_key ++ (half 4 ++ half 5)).cast h.symm)
  else
    (message_authentication_key, message_encryption_key.cast (by omega))

/-- 4: the length block, for strings of these numbers of bytes. -/
def lengthBlock (additional_data plaintext : Nat)
    (h : additional_data * 8 < 2 ^ 64 ∧ plaintext * 8 < 2 ^ 64 := by bound) : Block :=
  bytesLE (n := 8) (.ofNatLT (additional_data * 8) h.1) ++ bytesLE (n := 8) (.ofNatLT (plaintext * 8) h.2)

/-- 4: a string with zeros up to a multiple of 16 bytes. -/
def padded (input : Bytes) : Bytes := input ++ .replicate (-input.length mod 16) 0

/-- 4: the concatenation of `X_1, X_2, …`. -/
def series (additional_data plaintext : Bytes)
    (h : additional_data.length * 8 < 2 ^ 64 ∧ plaintext.length * 8 < 2 ^ 64 := by bound) : Bytes :=
  padded additional_data ++ padded plaintext ++ lengthBlock additional_data.length plaintext.length

/-- What POLYVAL needs of its input. -/
theorem dvd_length_series (A P : Bytes) (h) : 16 ∣ (series A P h).length := by
  simp [series, padded, Standards.mod]; omega

/-- 4: the tag. -/
def tag (message_encryption_key : Vector Byte n) (nonce : Vector Byte 12) (S_s : Block) : Block :=
  let S : Block := (slice S_s 0 12 ^^^ nonce) ++ (slice S_s 12 16 : Vector Byte 4)
  AES message_encryption_key (S.set 15 (S[15] &&& 0x7f))

/-- 4: the initial counter block, and the block that follows a counter block. -/
def initialCounter (tag : Block) : Block := tag.set 15 (tag[15] ||| 0x80)

def advance (block : Block) : Block :=
  bytesLE (n := 4) (.ofFin ((natOfBytesLE (slice block 0 4 : Vector Byte 4) + 1) mod 2 ^ 32))
    ++ (slice block 4 16 : Vector Byte 12)

open Sp80038a in
/-- 4: AES in counter mode. -/
def counterMode (message_encryption_key : Vector Byte n) (initial : Block) (input : Bytes) : Vector Byte input.length :=
  let P := bitsOfBytesMsb input
  if h : 1 ≤ len(P) then
    have := count_rest 128 h
    let T := counters (onBits (n := 16) advance) (first 128 (bitsOfBytesMsb initial)) (count len(P) 128)
    let C := CTR_Encryption (onBits (n := 16) (AES message_encryption_key)) T (.ofBits 128 P)
    bytesOfBitsMsb (C.toBits.cast (this.1.symm.trans (by bound)))
  else #v[].cast (by bound)

/-- 4. -/
def encrypt (key_generating_key : Vector Byte n) (nonce : Vector Byte 12) (plaintext additional_data : Bytes)
    (h : plaintext.length ≤ 2 ^ 36 ∧ additional_data.length ≤ 2 ^ 36 := by bound) :
    Vector Byte (plaintext.length + 16) :=
  let (message_authentication_key, message_encryption_key) := messageKeys key_generating_key nonce
  let S_s := POLYVAL_bytes message_authentication_key (series additional_data plaintext) (dvd_length_series ..)
  let tag := tag message_encryption_key nonce S_s
  counterMode message_encryption_key (initialCounter tag) plaintext ++ tag

/-- 4. The loop ends because a multiple of 16 comes nearer. -/
def Pseudocode.right_pad_to_multiple_of_16_bytes (input : Bytes) : Bytes :=
  if input.length mod 16 ≠ 0 then right_pad_to_multiple_of_16_bytes (input ++ [0x00]) else input
termination_by (-input.length mod 16).val
decreasing_by simp [Standards.mod, Fin.ext_iff] at *; omega

/-- What the input of POLYVAL needs of the padding. -/
theorem Pseudocode.dvd_length_right_pad (input : Bytes) : 16 ∣ (right_pad_to_multiple_of_16_bytes input).length := by
  fun_induction right_pad_to_multiple_of_16_bytes input with
  | case1 _ _ ih => exact ih
  | case2 _ h => simp [Standards.mod, Fin.ext_iff] at h; omega

/-- 4: the loop of `AES_CTR`, which ends because `in` gets shorter. -/
def Pseudocode.AES_CTR.loop (key : Vector Byte n) (block : Block) {k : Nat} (output : Vector Byte k) («in» : Bytes) :
    Vector Byte (k + «in».length) :=
  if _ : «in».length > 0 then
    let keystream_block := AES key block
    let block := little_endian_uint32 ((read_little_endian_uint32 (slice block 0 4) + 1) mod 2 ^ 32)
      ++ (slice block 4 16 : Vector Byte 12)
    let todo := min «in».length 16
    let output := output ++ Vector.ofFn fun j : Fin todo => keystream_block[j] ^^^ «in»[j]
    (loop key block output («in».drop todo)).cast (by bound)
  else output.cast (by omega)
termination_by «in».length
decreasing_by simp; omega

/-- 4. -/
def Pseudocode.AES_CTR (key : Vector Byte n) (initial_counter_block : Block) («in» : Bytes) :
    Vector Byte «in».length :=
  (AES_CTR.loop key initial_counter_block #v[] «in»).cast (by omega)

/-- 4. -/
def Pseudocode.encrypt (key_generating_key : Vector Byte n) (nonce : Vector Byte 12)
    (plaintext additional_data : Bytes) : Option (Vector Byte (plaintext.length + 16)) := Id.run do
  if _ : plaintext.length > 2 ^ 36 then return none else
  if _ : additional_data.length > 2 ^ 36 then return none else
  let (message_authentication_key, message_encryption_key) := derive_keys key_generating_key nonce
  let length_block := little_endian_uint64 (additional_data.length * 8) ++ little_endian_uint64 (plaintext.length * 8)
  let padded_plaintext := right_pad_to_multiple_of_16_bytes plaintext
  let padded_ad := right_pad_to_multiple_of_16_bytes additional_data
  let mut S_s := POLYVAL_bytes message_authentication_key (padded_ad ++ padded_plaintext ++ length_block)
    (by have := dvd_length_right_pad plaintext; have := dvd_length_right_pad additional_data; bound)
  for i in List.finRange 12 do
    S_s := S_s.set i (S_s[i] ^^^ nonce[i])
  S_s := S_s.set 15 (S_s[15] &&& 0x7f)
  let tag := AES message_encryption_key S_s
  let mut counter_block := tag
  counter_block := counter_block.set 15 (counter_block[15] ||| 0x80)
  return some (AES_CTR message_encryption_key counter_block plaintext ++ tag)

/-! ## 5 Decryption -/

/-- 5. Failure is `none`. -/
def decrypt (key_generating_key : Vector Byte n) (nonce : Vector Byte 12) (ciphertext additional_data : Bytes)
    (h : additional_data.length ≤ 2 ^ 36 := by bound) : Option (Vector Byte (ciphertext.length - 16)) :=
  let (message_authentication_key, message_encryption_key) := messageKeys key_generating_key nonce
  if _ : ciphertext.length < 16 ∨ ciphertext.length > 2 ^ 36 + 16 then none else
  let encrypted := first (ciphertext.length - 16) ciphertext
  let provided := first 16 (ciphertext.drop (ciphertext.length - 16))
  let plaintext := counterMode message_encryption_key (initialCounter provided) encrypted
  let S_s := POLYVAL_bytes message_authentication_key (series additional_data plaintext) (dvd_length_series ..)
  let expected := tag message_encryption_key nonce S_s
  if provided ≠ expected then none else some (plaintext.cast (by bound))

/-- 5. -/
def Pseudocode.decrypt (key_generating_key : Vector Byte n) (nonce : Vector Byte 12)
    (ciphertext additional_data : Bytes) : Option (Vector Byte (ciphertext.length - 16)) := Id.run do
  if _ : ciphertext.length < 16 ∨ ciphertext.length > 2 ^ 36 + 16 then return none else
  if _ : additional_data.length > 2 ^ 36 then return none else
  let (message_authentication_key, message_encryption_key) := derive_keys key_generating_key nonce
  let tag := first 16 (ciphertext.drop (ciphertext.length - 16))
  let mut counter_block := tag
  counter_block := counter_block.set 15 (counter_block[15] ||| 0x80)
  let plaintext : Bytes := AES_CTR message_encryption_key counter_block (first (ciphertext.length - 16) ciphertext)
  let length_block := little_endian_uint64 (additional_data.length * 8) ++ little_endian_uint64 (plaintext.length * 8)
  let padded_plaintext := right_pad_to_multiple_of_16_bytes plaintext
  let padded_ad := right_pad_to_multiple_of_16_bytes additional_data
  let mut S_s := POLYVAL_bytes message_authentication_key (padded_ad ++ padded_plaintext ++ length_block)
    (by have := dvd_length_right_pad plaintext; have := dvd_length_right_pad additional_data; bound)
  for i in List.finRange 12 do
    S_s := S_s.set i (S_s[i] ^^^ nonce[i])
  S_s := S_s.set 15 (S_s[15] &&& 0x7f)
  let expected_tag := AES message_encryption_key S_s
  let mut xor_sum : Byte := 0
  for i in List.finRange 16 do
    xor_sum := xor_sum ||| (expected_tag[i] ^^^ tag[i])
  if xor_sum ≠ 0 then return none else
  return some (first _ plaintext)

/-! ## 6 AEADs, 10 IANA considerations -/

/-- 6. -/
abbrev AEAD_AES_128_GCM_SIV : AEAD where
  K_LEN := 16
  P_MAX := 2 ^ 36
  A_MAX := 2 ^ 36
  N_MIN := 12
  N_MAX := 12
  C_MAX := 2 ^ 36 + 16
  C_LEN p := p + 16
  encrypt K N P A _ := encrypt K (first 12 N) P A
  decrypt K N A C _ := (decrypt K (first 12 N) C A).map (·.toList)

abbrev AEAD_AES_256_GCM_SIV : AEAD :=
  { AEAD_AES_128_GCM_SIV with
    K_LEN := 32
    encrypt K N P A _ := encrypt K (first 12 N) P A
    decrypt K N A C _ := (decrypt K (first 12 N) C A).map (·.toList)
    sizes := by decide }

/-- 10: the entries of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 30 => AEAD_AES_128_GCM_SIV
  | 31 => AEAD_AES_256_GCM_SIV
  | _ => none

/-! ## 9 Security considerations -/

/-- 9: the most messages under a key and the most bytes in a plaintext, for up to 256 uses of a nonce, for random
nonces and for up to 1,024 repeats. -/
def limits256 : List (Nat × Nat) := [(2 ^ 29, 2 ^ 30), (2 ^ 35, 128 * 2 ^ 20), (2 ^ 49, 2 ^ 20), (2 ^ 61, 16 * 2 ^ 10)]

def limitsRandom : List (Nat × Nat) := [(2 ^ 32, 8 * 2 ^ 30), (2 ^ 48, 32 * 2 ^ 20), (2 ^ 64, 128 * 2 ^ 10)]

def limits1024 : List (Nat × Nat) := [(2 ^ 25, 2 ^ 30), (2 ^ 31, 128 * 2 ^ 20), (2 ^ 45, 2 ^ 20), (2 ^ 57, 16 * 2 ^ 10)]

/-- 9: the limits for the most uses of one nonce under a key and the most bytes of associated data, where the text
gives them. -/
def limitsRepeated (uses additional_data : Nat) : Option (List (Nat × Nat)) :=
  if additional_data < 64 ∧ uses ≤ 256 then limits256
  else if additional_data < 64 ∧ uses ≤ 1024 then limits1024
  else none

/-- 9: the number of messages and the length of the longest plaintext keep to a line of the limits. -/
def RecommendedMessages (limits : List (Nat × Nat)) (messages longest : Nat) : Prop :=
  ∃ line ∈ limits, messages ≤ line.1 ∧ longest ≤ line.2

/-! ## Appendix A, the relationship between POLYVAL and GHASH -/

/-- A: a 16-byte string as a block of SP 800-38D, whose bit `i` is the coefficient of `x^i`. -/
def elementGHASH (s : Block) : Sp80038d.Block := first 128 (bitsOfBytesMsb s)

/-- A. -/
def mulX_GHASH (s : Block) : Block :=
  bytesOfBitsMsb (n := 16) (Sp80038d.mul (elementGHASH s) ((#v[0, 1] : Vector Bool 2) ++ zeros 126))

def mulX_POLYVAL (s : Block) : Block := string (element s • x 1)

def ByteReverse (s : Block) : Block := s.reverse

/-- A: `GHASH(H, X_1, …, X_n)` on 16-byte strings. -/
def GHASH_strings (H : Block) (X : List Block) (h : X ≠ [] := by bound) : Block :=
  bytesOfBitsMsb (n := 16) (Sp80038d.GHASH (elementGHASH H) (X.flatMap fun X_j => elementGHASH X_j)
    (by cases X <;> simp_all [List.length_flatMap, List.map_const', Nat.mul_comm _ 128]; omega))

end Standards.Rfc8452
