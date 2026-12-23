import Standards.Field
import Standards.Rfc5116

/-!
# RFC 8439, ChaCha20 and Poly1305 for IETF Protocols (June 2018)

In the notation of the text, `^`, `&`, `<<< n` and `|` are `^^^`, `&&&`, `rotateLeft n` and `++`, and `+` on words is
addition modulo 2^32. The text gives each algorithm twice, in words and in pseudocode. The pseudocode is in the
namespace `Rfc8439.Pseudocode`, and the two are proved equal.
-/
namespace Standards.Rfc8439
open Rfc5116 (AEAD)

/-- 1.1. -/
abbrev Word := BitVec 32
abbrev State := Vector Word 16

/-! ## 2 The algorithms -/

/-- 2.1. -/
def quarterRound (a b c d : Word) : Word × Word × Word × Word := Id.run do
  let mut (a, b, c, d) := (a, b, c, d)
  a := a + b
  d := d ^^^ a
  d := d.rotateLeft 16
  c := c + d
  b := b ^^^ c
  b := b.rotateLeft 12
  a := a + b
  d := d ^^^ a
  d := d.rotateLeft 8
  c := c + d
  b := b ^^^ c
  b := b.rotateLeft 7
  return (a, b, c, d)

/-- 2.2: `QUARTERROUND(x, y, z, w)`, which the pseudocode calls `Qround`. -/
def QUARTERROUND (state : State) (x y z w : Fin 16) (_h : [x, y, z, w].Nodup := by decide) : State :=
  let (a, b, c, d) := quarterRound state[x] state[y] state[z] state[w]
  state |>.set x a |>.set y b |>.set z c |>.set w d

/-- 2.3: bytes read in little-endian order, in 4-byte chunks. -/
def words {n : Nat} (x : Vector Byte (4 * n)) : Vector Word n :=
  .ofFn fun i => .ofNat 32 (natOfBytesLE (block 4 x.toList ⟨i, by simp⟩))

/-- 2.3: a partition of the nonces among the senders under a key. Each sender has its first 32 bits and the values
of its 64-bit counter. -/
def Partitioned (senders : List (Vector Byte 4 × List (Vector Byte 8))) : Prop :=
  (senders.map (·.1)).Nodup ∧ ∀ sender ∈ senders, sender.2.Nodup

/-- 2.3: the initial state, word by word. -/
def constants : Vector Word 4 := #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]

def setup (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) : State :=
  let c := constants
  let k := words (n := 8) key
  let n := words (n := 3) nonce
  #v[c[0], c[1], c[2], c[3],
     k[0], k[1], k[2], k[3],
     k[4], k[5], k[6], k[7],
     counter, n[0], n[1], n[2]]

/-- 2.3, 2.6, 4: the nonces of all invocations under a key. -/
def PermittedNonces (nonces : List (Vector Byte 12)) : Prop := nonces.Nodup

/-- 2.3: the two kinds of rounds. -/
def columnRound (state : State) : State :=
  state |> (QUARTERROUND · 0 4 8 12) |> (QUARTERROUND · 1 5 9 13) |> (QUARTERROUND · 2 6 10 14) |> (QUARTERROUND · 3 7 11 15)

def diagonalRound (state : State) : State :=
  state |> (QUARTERROUND · 0 5 10 15) |> (QUARTERROUND · 1 6 11 12) |> (QUARTERROUND · 2 7 8 13) |> (QUARTERROUND · 3 4 9 14)

/-- 2.3: the words one by one, in little-endian order. -/
def serialize (state : State) : Vector Byte 64 := (state.map (bytesLE (n := 4))).flatten

/-- 2.3: the block function. -/
def blockFunction (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) : Vector Byte 64 := Id.run do
  let input := setup key counter nonce
  let mut output := input
  for round in fromTo 1 20 do
    output := if round mod 2 = 1 then columnRound output else diagonalRound output
  return serialize (input + output)

/-- 2.3.1. -/
def Pseudocode.inner_block (state : State) : State := Id.run do
  let mut state := state
  state := QUARTERROUND state 0 4 8 12
  state := QUARTERROUND state 1 5 9 13
  state := QUARTERROUND state 2 6 10 14
  state := QUARTERROUND state 3 7 11 15
  state := QUARTERROUND state 0 5 10 15
  state := QUARTERROUND state 1 6 11 12
  state := QUARTERROUND state 2 7 8 13
  state := QUARTERROUND state 3 4 9 14
  return state

def Pseudocode.chacha20_block (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) :
    Vector Byte 64 := Id.run do
  let mut state : State := constants ++ words (n := 8) key ++ #v[counter] ++ words (n := 3) nonce
  let initial_state := state
  for _ in fromTo 1 10 do
    state := inner_block state
  state := state + initial_state
  return serialize state

/-- 2.4: the block counters for a message of `length` bytes all fit in 32 bits. -/
abbrev Fits (counter : Word) (length : Nat) : Prop := 64 * counter.toNat + length ≤ 64 * 2 ^ 32

/-- 2.4: `n` successive keystream blocks. -/
def keystream (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) (n : Nat)
    (h : counter.toNat + n ≤ 2 ^ 32 := by bound) : Vector Byte (n * 64) :=
  (Vector.ofFn fun j : Fin n => blockFunction key (.ofNatLT (counter.toNat + j) (by omega)) nonce).flatten

/-- 2.4: encryption, and also decryption. -/
def ChaCha20 (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) (plaintext : Bytes)
    (h : Fits counter plaintext.length := by bound) : Vector Byte plaintext.length :=
  let stream := keystream key counter nonce (ceilDiv plaintext.length 64) (by simp only [ceilDiv]; omega)
  first plaintext.length stream (by simpa using le_ceilDiv_mul ..) ^^^ first plaintext.length plaintext

/-- 2.4.1: `x[i..j]`, which includes both ends. -/
def Pseudocode.slice (x : Bytes) (i j : Nat) (h : i ≤ j ∧ j < x.length := by bound) : Vector Byte (j + 1 - i) :=
  first (j + 1 - i) (x.drop i)

/-- 2.4.1. -/
def Pseudocode.chacha20_encrypt (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12) (plaintext : Bytes)
    (h : Fits counter plaintext.length := by bound) : Vector Byte plaintext.length :=
  let encrypted_message := Vector.flatten <| .ofFn fun j : Fin (plaintext.length / 64) =>
    let key_stream := chacha20_block key (.ofNatLT (counter.toNat + j) (by omega)) nonce
    let block := slice plaintext (j * 64) (j * 64 + 63)
    block.cast (by omega) ^^^ key_stream
  if _ : plaintext.length % 64 ≠ 0 then
    let j := plaintext.length / 64
    let key_stream := chacha20_block key (.ofNatLT (counter.toNat + j) (by omega)) nonce
    let block := slice plaintext (j * 64) (plaintext.length - 1)
    (encrypted_message ++ (block.cast (by omega) ^^^ first (plaintext.length % 64) key_stream)).cast (by omega)
  else encrypted_message.cast (by omega)

/-- 2.5: the key of the original article, where `s` is the value of a keyed function `F`, such as AES, at a nonce. -/
def originalKey {α : Type} (r : Vector Byte 16) (F : α → Vector Byte 16) (nonce : α) : Vector Byte 32 := r ++ F nonce

/-- 2.5: `r` with the top four bits of four octets and the bottom two bits of three octets cleared. -/
def clamped (r : Vector Byte 16) : Vector Byte 16 := .ofFn fun i =>
  if i ∈ [3, 7, 11, 15] then r[i] &&& 0x0f else if i ∈ [4, 8, 12] then r[i] &&& 0xfc else r[i]

/-- 2.5. -/
def P : Nat := 2 ^ 130 - 5

instance : NeZero P := ⟨by decide⟩

/-- 2.5: the message in 16-byte blocks, of which the last might be shorter. -/
def blocks (message : Bytes) : List Bytes :=
  (List.finRange (ceilDiv message.length 16)).map fun i =>
    let rest := message.drop (16 * i.val)
    first (min 16 rest.length) rest

/-- 2.5. -/
def Poly1305 (key : Vector Byte 32) (message : Bytes) : Vector Byte 16 := Id.run do
  let r := natOfBytesLE (clamped (block 16 key.toList ⟨0, by simp⟩))
  let s := natOfBytesLE (block 16 key.toList ⟨1, by simp⟩)
  let mut Acc : GF P := 0
  for octets in blocks message do
    let block := natOfBytesLE octets + 2 ^ (8 * octets.length)
    Acc := (Acc + .ofNat P block) * .ofNat P r
  return bytesLE (n := 16) (.ofNat 128 (Acc.val + s))

/-- 2.5: the pairs `(r, s)` of all invocations. -/
def RecommendedKeys (keys : List (Vector Byte 32)) : Prop :=
  (keys.map fun key => (clamped (block 16 key.toList ⟨0, by simp⟩), block 16 key.toList ⟨1, by simp⟩)).Nodup

/-- 2.5.1. -/
def Pseudocode.clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

def Pseudocode.poly1305_mac (msg : Bytes) (key : Vector Byte 32) : Vector Byte 16 := Id.run do
  let r := natOfBytesLE (slice key 0 15)
  let r := clamp r
  let s := natOfBytesLE (slice key 16 31)
  let mut a := 0
  let p := (1 <<< 130) - 5
  for ⟨i, _⟩ in between 1 (ceilDiv msg.length 16) do
    let j := min (i * 16 - 1) (msg.length - 1)
    let n := natOfBytesLE ((slice msg ((i - 1) * 16) j (by simp only [ceilDiv] at *; omega)).toList ++ [0x01])
    a := a + n
    a := (r * a) % p
  a := a + s
  return bytesLE (n := 16) (.ofNat 128 a)

/-- 2.6: the nonce for ChaCha20 if the protocol provides only 64 bits. -/
def extendNonce (constant : Vector Byte 4) (nonce : Vector Byte 8) : Vector Byte 12 := constant ++ nonce

/-- 2.6: the nonce for ChaCha20 from the 96 or 64 bits that the protocol provides. -/
def protocolNonce (constant : Vector Byte 4) (nonce : Bytes) (h : nonce.length = 12 ∨ nonce.length = 8 := by bound) :
    Vector Byte 12 :=
  if _ : nonce.length = 8 then extendNonce constant (first 8 nonce) else first 12 nonce

/-- 2.6: the constants in all invocations by a sender under a key. -/
def RecommendedConstants (constants : List (Vector Byte 4)) : Prop := constants.Pairwise (· = ·)

/-- 2.6: the one-time key. -/
def oneTimeKey (key : Vector Byte 32) (nonce : Vector Byte 12) : Vector Byte 32 :=
  first 32 (blockFunction key 0 nonce)

/-- 2.6.1. -/
def Pseudocode.poly1305_key_gen (key : Vector Byte 32) (nonce : Vector Byte 12) : Vector Byte 32 :=
  let counter := 0
  let block := chacha20_block key counter nonce
  slice block 0 31

/-- 2.8: the parameters. -/
abbrev P_MAX : Nat := 274877906880
abbrev A_MAX : Nat := 2 ^ 64 - 1
abbrev C_MAX : Nat := 274877906896

/-- 2.8: the zero bytes that bring the length so far to a multiple of 16. -/
def padding (length : Nat) : Bytes := .replicate (-length mod 16) 0

/-- 2.8: the message that Poly1305 is called with. -/
def macMessage (AAD ciphertext : Bytes) (h : AAD.length ≤ A_MAX ∧ ciphertext.length ≤ P_MAX := by bound) : Bytes :=
  let padding1 := padding AAD.length
  let padding2 := padding (AAD ++ padding1 ++ ciphertext).length
  AAD ++ padding1 ++ ciphertext ++ padding2 ++
    bytesLE (n := 8) (.ofNatLT AAD.length (by bound)) ++ bytesLE (n := 8) (.ofNatLT ciphertext.length (by bound))

/-- 2.8: encryption. -/
def encrypt (key : Vector Byte 32) (nonce : Vector Byte 12) (plaintext AAD : Bytes)
    (h : plaintext.length ≤ P_MAX ∧ AAD.length ≤ A_MAX := by bound) : Vector Byte (plaintext.length + 16) :=
  let polyKey := oneTimeKey key nonce
  let ciphertext := ChaCha20 key 1 nonce plaintext
  let tag := Poly1305 polyKey (macMessage AAD ciphertext)
  ciphertext ++ tag

/-- 2.8: decryption, where `none` means that the message is not authenticated. -/
def decrypt (key : Vector Byte 32) (nonce : Vector Byte 12) (AAD ciphertext : Bytes) (received : Vector Byte 16)
    (h : AAD.length ≤ A_MAX ∧ ciphertext.length ≤ P_MAX := by bound) : Option (Vector Byte ciphertext.length) :=
  let polyKey := oneTimeKey key nonce
  let plaintext := ChaCha20 key 1 nonce ciphertext
  let tag := Poly1305 polyKey (macMessage AAD ciphertext)
  if tag = received then some plaintext else none

/-- 2.8, note 1: the block function of the original design. -/
def originalBlock (key : Vector Byte 32) (counter : BitVec 64) (nonce : Vector Byte 8) : Vector Byte 64 :=
  blockFunction key (counter.extractLsb' 0 32) (bytesLE (n := 4) (counter.extractLsb' 32 32) ++ nonce)

/-- 2.8: the construction as an algorithm of RFC 5116. -/
abbrev AEAD_CHACHA20_POLY1305 : AEAD where
  K_LEN := 32
  P_MAX := P_MAX
  A_MAX := A_MAX
  N_MIN := 12
  N_MAX := 12
  C_MAX := C_MAX
  C_LEN p := p + 16
  encrypt K N P A _ := encrypt K (first 12 N) P A
  decrypt K N A C _ :=
    if _ : C.length < 16 then none else do
      let P ← decrypt K (first 12 N) A (first (C.length - 16) C) (first 16 (C.drop (C.length - 16)))
      return P
  le_C_MAX := by bound

/-- 2.8: distinct inputs of AAD as a single input. -/
def concatenated (inputs : List Bytes) : Bytes := inputs.flatten

/-- 2.8.1. -/
def Pseudocode.pad16 (x : Bytes) : Bytes :=
  if x.length % 16 = 0 then [] else .replicate (16 - x.length % 16) 0

def Pseudocode.chacha20_aead_encrypt (aad : Bytes) (key : Vector Byte 32) (iv constant plaintext : Bytes)
    (h : constant.length + iv.length = 12 ∧ plaintext.length ≤ P_MAX ∧ aad.length ≤ A_MAX := by bound) :
    Vector Byte plaintext.length × Vector Byte 16 := Id.run do
  let nonce := first 12 (constant ++ iv)
  let otk := poly1305_key_gen key nonce
  let ciphertext := chacha20_encrypt key 1 nonce plaintext
  let mut mac_data := aad ++ pad16 aad
  mac_data := mac_data ++ (ciphertext.toList ++ pad16 ciphertext)
  mac_data := mac_data ++ bytesLE (n := 8) (.ofNatLT aad.length (by bound))
  mac_data := mac_data ++ bytesLE (n := 8) (.ofNatLT ciphertext.size (by bound))
  let tag := poly1305_mac mac_data otk
  return (ciphertext, tag)

/-! ## 4 Security considerations -/

/-- 4: the block size in bits of a cipher that makes nonces by encrypting a counter, and the bits that are kept. -/
def PermittedTruncation (blockSize kept : Nat) : Prop := blockSize ∈ [128, 256] → ¬kept < blockSize

/-! ## 5 IANA considerations -/

/-- 5: the entry of the registry, by numeric identifier. -/
def registry : Nat → Option AEAD
  | 29 => AEAD_CHACHA20_POLY1305
  | _ => none

end Standards.Rfc8439
