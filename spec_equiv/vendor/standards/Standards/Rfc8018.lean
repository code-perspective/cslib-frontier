import Standards.Fips197.Fast
import Standards.Rfc2104
import Standards.Rfc8017
import Standards.Sp80038a

/-!
# RFC 8018, PKCS #5: Password-Based Cryptography Specification Version 2.1 (January 2017)

In the notation of section 2, `||` is `++`, `\xor` is `^^^`, `||M||` is `M.length` and `CEIL (x / y)` is `ceilDiv x y`. An
operation that stops with an error, whatever its name, returns `none`. What a step selects or obtains is an argument.
A clause stands before the first clause that uses it, so most of B precedes A.
-/
namespace Standards.Rfc8018
open X690 Sp80038a
open Fips197 (AES_128 AES_192 AES_256 INVAES_128 INVAES_192 INVAES_256)
open Fips180 hiding Block
open Rfc8017 (Positive AlgorithmIdentifier)

/-! ## 2 Notation -/

/-- 2: `X<i..j>`. -/
def substring (X : Bytes) (i j : Nat) (h : i ≤ j ∧ j < X.length := by bound) : Vector Byte (j + 1 - i) :=
  first (j + 1 - i) (X.drop i)

/-- 2: a pseudorandom function, which takes keys of fewer than `keyMax` and texts of fewer than `textMax` octets. -/
structure PRF where
  hLen : Positive
  (keyMax textMax : Nat)
  apply : (key text : Bytes) → (h : key.length < keyMax ∧ text.length < textMax := by bound) → Vector Byte hLen
  sizes : hLen < textMax

instance : CoeFun PRF fun F =>
  (key text : Bytes) → key.length < F.keyMax ∧ text.length < F.textMax → Vector Byte F.hLen := ⟨@PRF.apply⟩

/-- 2: a key derivation function. -/
abbrev KDF := (P S : Bytes) → (c dkLen : Positive) → Option (Vector Byte dkLen)

/-! ## 3 Overview -/

/-- 3: a set of keys from one application of the function, each given by its first and last position. -/
def keys (KDF : KDF) (P S : Bytes) (c dkLen : Positive) (positions : List (Nat × Nat))
    (h : ∀ x ∈ positions, x.1 ≤ x.2 ∧ x.2 < dkLen := by bound) : Option (List Bytes) := do
  let DK ← KDF P S c dkLen
  return positions.attach.map fun ⟨(i, j), m⟩ => substring DK i j (by simpa using h _ m)

/-- 3: password checking, against the stored output, salt and iteration count. -/
def checkPassword (KDF : KDF) (P : Bytes) {dkLen : Positive} (DK : Vector Byte dkLen) (S : Bytes) (c : Positive) : Bool :=
  KDF P S c dkLen = some DK

/-! ## 4 Salt and iteration count -/

/-- 4.1: the salt in case 1, and its random part in case 2. -/
def RecommendedSalt (random : Bytes) : Prop := random.length ≥ 8

/-- 4.1, case 2, and A.2: the data in the salts, each with its operation and key length. -/
def RecommendedData {Operation : Type} (uses : List (Bytes × Operation × Positive)) : Prop :=
  uses.Pairwise fun a b => a.1 = b.1 → a.2 = b.2

/-- 4.1, note: `S = KDF (P, M)`. -/
def deterministicSalt (KDF : KDF) (P M : Bytes) (c sLen : Positive) : Option (Vector Byte sLen) := KDF P M c sLen

/-- 4.2: the minimum iteration count. -/
def RecommendedCount (c : Nat) : Prop := c ≥ 1000

/-- 4.2: the count that may be appropriate for critical keys, powerful systems, or where performance is not critical. -/
def criticalCount : Nat := 10000000

/-! ## 5 Key derivation functions -/

/-- 5.1: `T_i`. -/
def PBKDF1.T (Hash : Hash) (P S : Bytes) (h : (P ++ S).length < Hash.max) : (i : Nat) → 1 ≤ i → Vector Byte Hash.L
  | 1, _ => Hash (P ++ S)
  | i + 2, _ => Hash (T Hash P S h (i + 1) (by omega)) (by have := Hash.sizes; bound)

/-- 5.1. -/
def PBKDF1 (Hash : Hash) : KDF := fun P S ⟨c, _⟩ ⟨dkLen, _⟩ =>
  -- 1.
  if _ : dkLen > Hash.L then none else
  if h : ¬(P ++ S).length < Hash.max then none else
  -- 2.
  let T := PBKDF1.T Hash P S (by omega) c (by omega)
  let DK := substring T 0 (dkLen - 1)
  -- 3.
  some (DK.cast (by bound))

/-- 5.2: `INT (i)`. -/
def INT (i : Nat) (h : i < 2 ^ 32 := by bound) : Vector Byte 4 := bytesBE (.ofNatLT i h)

/-- 5.2: `U_1, …, U_c`. -/
def U (PRF : PRF) (P S : Bytes) (i : Nat) (h : P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax ∧ i < 2 ^ 32) :
    (c : Nat) → Vector (Vector Byte PRF.hLen) c
  | 0 => #v[]
  | j + 1 =>
    let Us := U PRF P S i h j
    Us.push (if _ : j = 0 then PRF P (S ++ INT i) else PRF P Us[j - 1] (by have := PRF.sizes; bound))

/-- 5.2: `F (P, S, c, i)`. -/
def F (PRF : PRF) (P S : Bytes) (c : Positive) (i : Nat)
    (h : P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax ∧ i < 2 ^ 32 := by bound) : Vector Byte PRF.hLen :=
  (U PRF P S i h c).foldl (· ^^^ ·) (.replicate _ 0)

/-- 5.2. -/
def PBKDF2 (PRF : PRF) : KDF := fun P S c ⟨dkLen, positive⟩ =>
  let hLen := PRF.hLen.val
  -- 1.
  if long : dkLen > (2 ^ 32 - 1) * hLen then none else
  if h : ¬(P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax) then none else
  -- 2.
  let l := ceilDiv dkLen hLen
  let r := dkLen - (l - 1) * hLen
  have : dkLen = (l - 1) * hLen + r ∧ 1 ≤ l ∧ 1 ≤ r ∧ r ≤ hLen := count_rest hLen positive
  have : l ≤ 2 ^ 32 - 1 := ceilDiv_le (Nat.le_of_not_gt long)
  -- 3.
  let T := sequence l fun i _ => F PRF P S c i
  -- 4.
  let DK := (first (l - 1) T.toList).flatten ++ substring T⟦l⟧ 0 (r - 1)
  -- 5.
  some (DK.cast (by bound))

/-! ## 6 Encryption schemes -/

/-- 6.1, B.2.4 and B.2.5: the lengths of a block in octets. -/
class BlockLength (k : Nat) : Prop where
  eq : k = 8 ∨ k = 16

instance : BlockLength 8 := ⟨by decide⟩
instance : BlockLength 16 := ⟨by decide⟩
instance {k : Nat} [BlockLength k] : NeZero (8 * k) := ⟨by have := BlockLength.eq (k := k); omega⟩

variable {keyLen : Nat} (k : Nat) [BlockLength k]

/-- 6.1: a block cipher with keys of `keyLen` octets and blocks of `k` octets. -/
structure BlockCipher (keyLen k : Nat) where
  (encrypt decrypt : (K : Vector Byte keyLen) → Vector Byte k → Vector Byte k)

/-- 6.1: CBC encryption or decryption as `mode`, applied to octets. -/
def inOctets (mode : {n : Nat} → Block (8 * k) → Vector (Block (8 * k)) n → 1 ≤ n → Vector (Block (8 * k)) n)
    (IV : Vector Byte k) (X : Bytes) (h : 0 < X.length ∧ X.length % k = 0) : Vector Byte X.length :=
  let n := X.length / k
  have : 8 * X.length = n * (8 * k) ∧ 1 ≤ n := by rcases BlockLength.eq (k := k) with rfl | rfl <;> omega
  let Y := mode (first (8 * k) (bitsOfBytesMsb IV)) (segments n (8 * k) (bitsOfBytesMsb X)) this.2
  bytesOfBitsMsb (Y.flatten.cast this.1.symm)

variable {k} in
def BlockCipher.encryptCBC (cipher : BlockCipher keyLen k) (K : Vector Byte keyLen) (IV : Vector Byte k) (EM : Bytes)
    (h : 0 < EM.length ∧ EM.length % k = 0 := by bound) : Vector Byte EM.length :=
  inOctets k (CBC_Encryption (onBits (cipher.encrypt K)) · · ·) IV EM h

variable {k} in
def BlockCipher.decryptCBC (cipher : BlockCipher keyLen k) (K : Vector Byte keyLen) (IV : Vector Byte k) (C : Bytes)
    (h : 0 < C.length ∧ C.length % k = 0 := by bound) : Vector Byte C.length :=
  inOctets k (CBC_Decryption (onBits (cipher.decrypt K)) · · ·) IV C h

/-- 6.1.1, step 4, B.2.4 and B.2.5: the padding string. -/
def PS (M : Bytes) : Vector Byte (k - M.length % k) :=
  .replicate _ (.ofNatLT (k - M.length % k) (by have := BlockLength.eq (k := k); omega))

theorem length_PS (M : Bytes) : 0 < (M ++ PS k M).length ∧ (M ++ PS k M).length % k = 0 := by
  rcases BlockLength.eq (k := k) with rfl | rfl <;> simp <;> omega

/-- 6.1.2, step 5: `M` from `EM = M || PS`. -/
def separate (EM : Bytes) : Option Bytes :=
  (between 1 k).findSome? fun ⟨psLen, _⟩ =>
    let PS : Bytes := .replicate psLen (.ofNatLT psLen (by have := BlockLength.eq (k := k); omega))
    if PS <:+ EM then some (first (EM.length - psLen) EM) else none

/-- 6.1.1. -/
def PBES1_Encryption (Hash : Hash) (cipher : BlockCipher 8 8) (P M : Bytes)
    -- 1.
    (S : Vector Byte 8) (c : Positive) : Option Bytes := do
  -- 2.
  let DK ← PBKDF1 Hash P S c ⟨16, by decide⟩
  -- 3.
  let K := substring DK 0 7
  let IV := substring DK 8 15
  -- 4.
  let EM := M ++ PS 8 M
  -- 5.
  let C := cipher.encryptCBC K IV EM (length_PS 8 M)
  -- 6.
  return C

/-- 6.1.2. -/
def PBES1_Decryption (Hash : Hash) (cipher : BlockCipher 8 8) (P C : Bytes)
    -- 1.
    (S : Vector Byte 8) (c : Positive) : Option Bytes := do
  -- 2.
  let DK ← PBKDF1 Hash P S c ⟨16, by decide⟩
  -- 3.
  let K := substring DK 0 7
  let IV := substring DK 8 15
  -- 4.
  if _ : C.length % 8 ≠ 0 ∨ C.length = 0 then none else
  let EM := cipher.decryptCBC K IV C
  -- 5.
  let M ← separate 8 EM
  -- 6.
  return M

/-- 6.2: an underlying encryption scheme, with its key length and its other parameters. -/
structure EncryptionScheme where
  dkLen : Positive
  encrypt : (DK : Vector Byte dkLen) → (M : Bytes) → Bytes
  decrypt : (DK : Vector Byte dkLen) → (C : Bytes) → Option Bytes

/-- 6.2.1. -/
def PBES2_Encryption (KDF : KDF) (scheme : EncryptionScheme) (P M : Bytes)
    -- 1.
    (S : Bytes) (c : Positive) : Option Bytes := do
  -- 2.
  let dkLen := scheme.dkLen
  -- 3.
  let DK ← KDF P S c dkLen
  -- 4.
  let C := scheme.encrypt DK M
  -- 5.
  return C

/-- 6.2.2. -/
def PBES2_Decryption (KDF : KDF) (scheme : EncryptionScheme) (P C : Bytes)
    -- 1., 2.
    (S : Bytes) (c : Positive) : Option Bytes := do
  -- 3.
  let dkLen := scheme.dkLen
  -- 4.
  let DK ← KDF P S c dkLen
  -- 5.
  let M ← scheme.decrypt DK C
  -- 6.
  return M

/-! ## 7 Message authentication schemes -/

/-- 7.1: an underlying message authentication scheme, with its key length and its other parameters. -/
structure MACScheme where
  dkLen : Positive
  generate : (DK : Vector Byte dkLen) → (M : Bytes) → Option Bytes
  verify : (DK : Vector Byte dkLen) → (M T : Bytes) → Bool

/-- 7.1.1. -/
def PBMAC1_Generation (KDF : KDF) (scheme : MACScheme) (P M : Bytes)
    -- 1.
    (S : Bytes) (c : Positive) : Option Bytes := do
  -- 2.
  let dkLen := scheme.dkLen
  -- 3.
  let DK ← KDF P S c dkLen
  -- 4.
  let T ← scheme.generate DK M
  -- 5.
  return T

/-- 7.1.2: "correct" is `some true`. -/
def PBMAC1_Verification (KDF : KDF) (scheme : MACScheme) (P M T : Bytes)
    -- 1.
    (S : Bytes) (c : Positive) : Option Bool := do
  -- 2.
  let dkLen := scheme.dkLen
  -- 3.
  let DK ← KDF P S c dkLen
  -- 4., 5.
  return scheme.verify DK M T

/-! ## 8 Security considerations -/

/-- 8: the keys derived from a password, each with its use. -/
def RecommendedKeys {Use : Type} (keys : List (Bytes × Use)) : Prop :=
  keys.Pairwise fun a b => a.1 = b.1 → a.2 = b.2

/-! ## B Supporting techniques -/

/-- A. -/
def rsadsi : OID := [1, 2, 840, 113549]
def pkcs : OID := rsadsi ++ [1]
def pkcs_5 : OID := pkcs ++ [5]

/-- B. -/
def digestAlgorithm : OID := rsadsi ++ [2]
def encryptionAlgorithm : OID := rsadsi ++ [3]

/-- C. -/
def nistAlgorithms : OID := [2, 16, 840, 1, 101, 3, 4]
def oiw : OID := [1, 3, 14]
def aes : OID := nistAlgorithms ++ [1]

/-- B.1.1 and B.1.2: HMAC as a pseudorandom function. -/
abbrev HMAC.PRF (H : Hash) : PRF where
  hLen := ⟨H.L, H.sizes.1⟩
  keyMax := H.max
  textMax := H.max - H.B
  apply key text _ := Rfc2104.HMAC H key text
  sizes := by have := H.sizes; bound

/-- B.1.1. -/
def id_hmacWithSHA1 : OID := digestAlgorithm ++ [7]

/-- B.1.1, note: the hash of the concatenation of key and text as a pseudorandom function. -/
abbrev concatenation (H : Hash) (keyMax : Nat) (h : keyMax + H.L < H.max := by bound) : PRF where
  hLen := ⟨H.L, H.sizes.1⟩
  keyMax
  textMax := H.max - keyMax
  apply key text _ := H (key ++ text)
  sizes := by bound

/-- B.1.2. -/
def id_hmacWithSHA224 : OID := digestAlgorithm ++ [8]
def id_hmacWithSHA256 : OID := digestAlgorithm ++ [9]
def id_hmacWithSHA384 : OID := digestAlgorithm ++ [10]
def id_hmacWithSHA512 : OID := digestAlgorithm ++ [11]
def id_hmacWithSHA512_224 : OID := digestAlgorithm ++ [12]
def id_hmacWithSHA512_256 : OID := digestAlgorithm ++ [13]

/-- B.1.1 and B.1.2: the hash function under the HMAC that an identifier names. -/
def HMAC.hash (a : AlgorithmIdentifier) : Option Hash :=
  if a.parameters ≠ none ∧ a.parameters ≠ some .null then none else [
    (id_hmacWithSHA1, SHA1.bytes), (id_hmacWithSHA224, SHA224.bytes), (id_hmacWithSHA256, SHA256.bytes),
    (id_hmacWithSHA384, SHA384.bytes), (id_hmacWithSHA512, SHA512.bytes),
    (id_hmacWithSHA512_224, SHA512_224.bytes), (id_hmacWithSHA512_256, SHA512_256.bytes)].lookup a.algorithm

/-- B.2: the functions that the text takes from documents outside this library. -/
structure Legacy where
  (MD2 MD5 : Hash)
  lengths : MD2.L = 16 ∧ MD5.L = 16
  DES : BlockCipher 8 8
  DES_EDE3 : BlockCipher 24 8
  RC2 : (keyLen effectiveKeyBits : Nat) → BlockCipher keyLen 8
  RC5 : (keyLen rounds k : Nat) → BlockCipher keyLen k

/-- B.2: a block cipher in CBC mode with the padding operation. -/
def CBC_Pad (dkLen : Positive) (cipher : BlockCipher dkLen k) (IV : Vector Byte k) : EncryptionScheme where
  dkLen
  encrypt K M := cipher.encryptCBC K IV (M ++ PS k M) (length_PS k M)
  decrypt K C := if _ : C.length % k ≠ 0 ∨ C.length = 0 then none else separate k (cipher.decryptCBC K IV C)

variable (L : Legacy)

/-- B.2.1. -/
def DES_CBC_Pad (IV : Vector Byte 8) : EncryptionScheme := CBC_Pad 8 ⟨8, by decide⟩ L.DES IV
def desCBC : OID := oiw ++ [3, 2, 7]

/-- B.2.2. -/
def DES_EDE3_CBC_Pad (IV : Vector Byte 8) : EncryptionScheme := CBC_Pad 8 ⟨24, by decide⟩ L.DES_EDE3 IV
def des_EDE3_CBC : OID := encryptionAlgorithm ++ [7]

/-- B.2.3. -/
def RC2_CBC_Pad (dkLen : Positive) (effectiveKeyBits : Nat) (IV : Vector Byte 8)
    (_h : dkLen.val ≤ 128 ∧ 1 ≤ effectiveKeyBits ∧ effectiveKeyBits ≤ 1024 := by bound) : EncryptionScheme :=
  CBC_Pad 8 dkLen (L.RC2 dkLen effectiveKeyBits) IV

def rc2CBC : OID := encryptionAlgorithm ++ [2]

structure RC2_CBC_Parameter where
  rc2ParameterVersion : Option Int
  iv : Vector Byte 8

instance RC2_CBC_Parameter.syntax : Syntax RC2_CBC_Parameter where
  value p := .sequence ((p.rc2ParameterVersion.map .integer).toList ++ [value p.iv])
  guess
    | .sequence [.integer version, iv] => do return ⟨version, ← ofValue iv⟩
    | .sequence [iv] => do return ⟨none, ← ofValue iv⟩
    | _ => none

/-- B.2.3: the field `rc2ParameterVersion` for a number of effective key bits. -/
def RC2_CBC_Parameter.encoding : (effectiveKeyBits : Nat) → Option (Option Int)
  | 40 => some (some 160)
  | 64 => some (some 120)
  | 128 => some (some 58)
  | 32 => some none
  | b => if b ≥ 256 then some (some b) else none

def RC2_CBC_Parameter.effectiveKeyBits (p : RC2_CBC_Parameter) : Option Nat :=
  match p.rc2ParameterVersion with
  | none => some 32
  | some 160 => some 40
  | some 120 => some 64
  | some 58 => some 128
  | some b => if b ≥ 256 then some b.toNat else none

/-- B.2: the scheme is none of those for backwards compatibility only. -/
def RecommendedEncryption (id : OID) : Prop := id ∉ [desCBC, des_EDE3_CBC, rc2CBC]

/-- B.2.4. -/
def RC5_CBC_Pad (dkLen : Positive) (rounds : Nat) (IV : Vector Byte k)
    (_h : dkLen.val ≤ 256 ∧ 8 ≤ rounds ∧ rounds ≤ 127 := by bound) : EncryptionScheme :=
  CBC_Pad k dkLen (L.RC5 dkLen rounds k) IV

def rc5_CBC_PAD : OID := encryptionAlgorithm ++ [9]
def v1_0 : Int := 16

structure RC5_CBC_Parameters where
  (rounds blockSizeInBits : Nat)
  iv : Option Bytes
  range : (8 ≤ rounds ∧ rounds ≤ 127) ∧ (blockSizeInBits = 64 ∨ blockSizeInBits = 128)

instance RC5_CBC_Parameters.syntax : Syntax RC5_CBC_Parameters where
  value p := .sequence ([.integer v1_0, .integer p.rounds, .integer p.blockSizeInBits] ++
    (p.iv.map .octetString).toList)
  guess
    | .sequence (_ :: .integer (.ofNat rounds) :: .integer (.ofNat blockSizeInBits) :: rest) =>
      let iv := if let [.octetString iv] := rest then some iv else none
      if h : _ then some ⟨rounds, blockSizeInBits, iv, h⟩ else none
    | _ => none

/-- B.2.4: `iv` has the length of a block. -/
def RC5_CBC_Parameters.PermittedIV (p : RC5_CBC_Parameters) : Prop := ∀ iv ∈ p.iv, 8 * iv.length = p.blockSizeInBits

/-- B.2.4: the initialization vector, if it has `n` octets. -/
def RC5_CBC_Parameters.IV (p : RC5_CBC_Parameters) (n : Nat) : Option (Vector Byte n) :=
  match p.iv with
  | none => some (.replicate n 0x00)
  | some iv => ofValue (.octetString iv)

/-- B.2.5. -/
def AES128_CBC_Pad (IV : Vector Byte 16) : EncryptionScheme :=
  CBC_Pad 16 ⟨16, by decide⟩ ⟨fun K X => AES_128 X K, fun K X => INVAES_128 X K⟩ IV
def AES192_CBC_Pad (IV : Vector Byte 16) : EncryptionScheme :=
  CBC_Pad 16 ⟨24, by decide⟩ ⟨fun K X => AES_192 X K, fun K X => INVAES_192 X K⟩ IV
def AES256_CBC_Pad (IV : Vector Byte 16) : EncryptionScheme :=
  CBC_Pad 16 ⟨32, by decide⟩ ⟨fun K X => AES_256 X K, fun K X => INVAES_256 X K⟩ IV

/-- C. -/
def aes128_CBC_PAD : OID := aes ++ [2]
def aes192_CBC_PAD : OID := aes ++ [22]
def aes256_CBC_PAD : OID := aes ++ [42]

/-- C: whether the identifier is in the set and has parameters of the type that the set gives. -/
def SupportingAlgorithms (a : AlgorithmIdentifier) : Bool :=
  let has (α : Type) [Syntax α] := (a.parameters.bind (ofValue (α := α))).isSome
  if a.algorithm = id_hmacWithSHA1 then (HMAC.hash a).isSome
  else if a.algorithm ∈ [desCBC, des_EDE3_CBC] then has (Vector Byte 8)
  else if a.algorithm = rc2CBC then has RC2_CBC_Parameter
  else if a.algorithm = rc5_CBC_PAD then has RC5_CBC_Parameters
  else a.algorithm ∈ [aes128_CBC_PAD, aes192_CBC_PAD, aes256_CBC_PAD] ∧ has (Vector Byte 16)

/-- B.3.1 and B.3.2: HMAC as a message authentication scheme. -/
def HMAC.MAC (H : Hash) (dkLen : Positive) : MACScheme :=
  let generate (DK : Vector Byte dkLen) (M : Bytes) : Option Bytes :=
    if h : _ then some (Rfc2104.HMAC H DK M h) else none
  { dkLen, generate, verify DK M T := generate DK M = some T }

/-! ## A ASN.1 syntax

An identifier in one of the sets of algorithms is given its meaning by a function, which refuses the others. -/

/-- A.2. -/
def id_PBKDF2 : OID := pkcs_5 ++ [12]
def algid_hmacWithSHA1 : AlgorithmIdentifier := ⟨id_hmacWithSHA1, some .null⟩

inductive Salt
  | specified (S : Bytes)
  | otherSource (a : AlgorithmIdentifier)

instance Salt.syntax : Syntax Salt where
  value
    | .specified S => .octetString S
    | .otherSource a => value a
  guess
    | .octetString S => some (.specified S)
    | a => .otherSource <$> ofValue a

structure PBKDF2_params where
  salt : Salt
  iterationCount : Positive
  keyLength : Option Positive := none
  prf : AlgorithmIdentifier := algid_hmacWithSHA1

instance PBKDF2_params.syntax : Syntax PBKDF2_params where
  value p := .sequence ([value p.salt, value p.iterationCount] ++ (p.keyLength.map value).toList ++
    if p.prf = algid_hmacWithSHA1 then [] else [value p.prf])
  guess
    | .sequence (salt :: iterationCount :: rest) => do
      return ⟨← ofValue salt, ← ofValue iterationCount, rest.head? >>= ofValue,
        (rest.getLast? >>= ofValue).getD algid_hmacWithSHA1⟩
    | _ => none

def PBKDF2_PRFs (a : AlgorithmIdentifier) : Option PRF := HMAC.PRF <$> HMAC.hash a

/-- A.2: what the identifier of a key derivation function conveys. -/
structure KeyDerivation where
  KDF : KDF
  S : Bytes
  c : Positive
  keyLength : Option Positive

/-- A.2: `keyLength`, if present, is the length of the derived key. -/
def KeyDerivation.PermittedLength (d : KeyDerivation) (dkLen : Positive) : Prop := ∀ n ∈ d.keyLength, n = dkLen

/-- A.2: the set, which A.4 and A.5 repeat as `PBES2-KDFs` and `PBMAC1-KDFs`. -/
def PBKDF2Algorithms (a : AlgorithmIdentifier) : Option KeyDerivation := do
  if a.algorithm ≠ id_PBKDF2 then none else
  let p : PBKDF2_params ← ofValue (← a.parameters)
  let .specified S := p.salt | none
  return ⟨PBKDF2 (← PBKDF2_PRFs p.prf), S, p.iterationCount, p.keyLength⟩

/-- A.3. -/
def pbeWithMD2AndDES_CBC : OID := pkcs_5 ++ [1]
def pbeWithMD2AndRC2_CBC : OID := pkcs_5 ++ [4]
def pbeWithMD5AndDES_CBC : OID := pkcs_5 ++ [3]
def pbeWithMD5AndRC2_CBC : OID := pkcs_5 ++ [6]
def pbeWithSHA1AndDES_CBC : OID := pkcs_5 ++ [10]
def pbeWithSHA1AndRC2_CBC : OID := pkcs_5 ++ [11]

structure PBEParameter where
  salt : Vector Byte 8
  iterationCount : Int

instance PBEParameter.syntax : Syntax PBEParameter where
  value p := .sequence [value p.salt, .integer p.iterationCount]
  guess
    | .sequence [salt, .integer iterationCount] => do return ⟨← ofValue salt, iterationCount⟩
    | _ => none

/-- A.3: the hash function, the block cipher, `S` and `c`. Step 5 of 6.1.1 gives the effective key bits of RC2. -/
def PBES1Algorithms (a : AlgorithmIdentifier) : Option (Hash × BlockCipher 8 8 × Vector Byte 8 × Positive) := do
  let RC2 := L.RC2 8 64
  let (Hash, cipher) ← [
    (pbeWithMD2AndDES_CBC, L.MD2, L.DES), (pbeWithMD2AndRC2_CBC, L.MD2, RC2),
    (pbeWithMD5AndDES_CBC, L.MD5, L.DES), (pbeWithMD5AndRC2_CBC, L.MD5, RC2),
    (pbeWithSHA1AndDES_CBC, SHA1.bytes, L.DES), (pbeWithSHA1AndRC2_CBC, SHA1.bytes, RC2)].lookup a.algorithm
  let p : PBEParameter ← ofValue (← a.parameters)
  return (Hash, cipher, p.salt, ← ofValue (.integer p.iterationCount))

/-- A.4. -/
def id_PBES2 : OID := pkcs_5 ++ [13]

/-- 6: the password-based encryption scheme for new applications. -/
def RecommendedPBES (id : OID) : Prop := id = id_PBES2

structure PBES2_params where
  (keyDerivationFunc encryptionScheme : AlgorithmIdentifier)

instance PBES2_params.syntax : Syntax PBES2_params where
  value p := .sequence [value p.keyDerivationFunc, value p.encryptionScheme]
  guess
    | .sequence [kdf, scheme] => do return ⟨← ofValue kdf, ← ofValue scheme⟩
    | _ => none

/-- A.4: the set, if it consists of the examples in B.2. -/
def PBES2_Encs (a : AlgorithmIdentifier) (keyLength : Option Positive) : Option EncryptionScheme := do
  let parameters ← a.parameters
  let scheme ←
    if a.algorithm = desCBC then DES_CBC_Pad L <$> ofValue parameters
    else if a.algorithm = des_EDE3_CBC then DES_EDE3_CBC_Pad L <$> ofValue parameters
    else if a.algorithm = rc2CBC then
      let p : RC2_CBC_Parameter ← ofValue parameters
      let (dkLen, effectiveKeyBits) := (← keyLength, ← p.effectiveKeyBits)
      if h : _ then some (RC2_CBC_Pad L dkLen effectiveKeyBits p.iv h) else none
    else if a.algorithm = rc5_CBC_PAD then
      let p : RC5_CBC_Parameters ← ofValue parameters
      let dkLen ← keyLength
      if _ : dkLen.val > 256 then none
      else if p.blockSizeInBits = 64 then (RC5_CBC_Pad 8 L dkLen p.rounds · ⟨by omega, p.range.1⟩) <$> p.IV 8
      else (RC5_CBC_Pad 16 L dkLen p.rounds · ⟨by omega, p.range.1⟩) <$> p.IV 16
    else if a.algorithm = aes128_CBC_PAD then AES128_CBC_Pad <$> ofValue parameters
    else if a.algorithm = aes192_CBC_PAD then AES192_CBC_Pad <$> ofValue parameters
    else if a.algorithm = aes256_CBC_PAD then AES256_CBC_Pad <$> ofValue parameters
    else none
  if keyLength.all (· = scheme.dkLen) then some scheme else none

/-- A.4 and C: the key derivation and the scheme, for given sets `PBES2-KDFs` and `PBES2-Encs`. -/
def PBES2Algorithms (KDFs : AlgorithmIdentifier → Option KeyDerivation)
    (Encs : AlgorithmIdentifier → Option Positive → Option EncryptionScheme) (a : AlgorithmIdentifier) :
    Option (KeyDerivation × EncryptionScheme) := do
  if a.algorithm ≠ id_PBES2 then none else
  let p : PBES2_params ← ofValue (← a.parameters)
  let derivation ← KDFs p.keyDerivationFunc
  return (derivation, ← Encs p.encryptionScheme derivation.keyLength)

/-- A.5. -/
def id_PBMAC1 : OID := pkcs_5 ++ [14]

structure PBMAC1_params where
  (keyDerivationFunc messageAuthScheme : AlgorithmIdentifier)

instance PBMAC1_params.syntax : Syntax PBMAC1_params where
  value p := .sequence [value p.keyDerivationFunc, value p.messageAuthScheme]
  guess
    | .sequence [kdf, scheme] => do return ⟨← ofValue kdf, ← ofValue scheme⟩
    | _ => none

/-- A.5: the set, if it consists of the examples in B.3. -/
def PBMAC1_MACs (a : AlgorithmIdentifier) (keyLength : Option Positive) : Option MACScheme := do
  return HMAC.MAC (← HMAC.hash a) (← keyLength)

/-- A.5 and C: the key derivation and the scheme, for given sets `PBMAC1-KDFs` and `PBMAC1-MACs`. -/
def PBMAC1Algorithms (KDFs : AlgorithmIdentifier → Option KeyDerivation)
    (MACs : AlgorithmIdentifier → Option Positive → Option MACScheme) (a : AlgorithmIdentifier) :
    Option (KeyDerivation × MACScheme) := do
  if a.algorithm ≠ id_PBMAC1 then none else
  let p : PBMAC1_params ← ofValue (← a.parameters)
  let derivation ← KDFs p.keyDerivationFunc
  return (derivation, ← MACs p.messageAuthScheme derivation.keyLength)

end Standards.Rfc8018
