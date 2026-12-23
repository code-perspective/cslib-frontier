import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Sp800108

/-!
# SP 800-56C Revision 2, Key-Derivation Methods in Key-Establishment Schemes (August 2020)

In the notation of the text, `||` is `++`, the null string is `[]` and `⌈x / n⌉` is `ceilDiv x n`. The error
indicator is `none`. The tables of 4.2 and 5.2 stand before the clauses that use them.
-/
namespace Standards.Sp80056c
open Sp800108
set_option exponentiation.threshold 2040

/-! ## 2 Scope and purpose -/

/-- 2: `Z′`. -/
def hybrid (Z T : Bytes) : Bytes := Z ++ T

/-! ## 3 Definitions -/

/-- 3.1: a byte string as a bit string, with the most significant bit of each byte first. -/
abbrev bits (X : Bytes) : Bits := bitsOfBytesMsb X

/-- 3.1: FIPS 202 and SP 800-185 put the least significant bit of each byte first. This passes from one order to
the other. It reverses each group of eight bits, and a shorter group at the end. -/
def regroup : Bits → Bits
  | a :: b :: c :: d :: e :: f :: g :: h :: X => h :: g :: f :: e :: d :: c :: b :: a :: regroup X
  | X => X.reverse

/-- 3.1. -/
@[simp, grind =] theorem length_regroup (X : Bits) : (regroup X).length = X.length := by
  fun_induction regroup X <;> simp_all

/-- 3.1: a function of FIPS 202 or SP 800-185 on the bit strings of this document. -/
def regrouped {n : Nat} (f : Bits → Vector Bool n) (x : Bits) : Vector Bool n := first n (regroup (f (regroup x)))

/-! ## 4 One-step key derivation -/

/-- Table 1: blocks of `B` bytes, outputs of `L` bytes, and the bound on `max_H_inputBits` if there is one. -/
structure ApprovedHash where
  B : Nat
  L : Nat
  limit : Option Nat
  hash : (x : Bits) → (h : ∀ m ∈ limit, x.length ≤ m := by bound) → Vector Bool (8 * L)
  sizes : 8 * L ∈ [160, 224, 256, 384, 512] ∧ L ≤ B ∧ 64 ≤ B ∧ ∀ m ∈ limit, 2 ^ B - 1 ≤ m := by decide

def SHA_1 : ApprovedHash := {B := 64, L := 20, limit := some (2 ^ 64 - 1), hash x _ := Fips180.SHA1 x}
def SHA_224 : ApprovedHash := {B := 64, L := 28, limit := some (2 ^ 64 - 1), hash x _ := Fips180.SHA224 x}
def SHA_256 : ApprovedHash := {B := 64, L := 32, limit := some (2 ^ 64 - 1), hash x _ := Fips180.SHA256 x}
def SHA_512_224 : ApprovedHash := {B := 128, L := 28, limit := some (2 ^ 128 - 1), hash x _ := Fips180.SHA512_224 x}
def SHA_512_256 : ApprovedHash := {B := 128, L := 32, limit := some (2 ^ 128 - 1), hash x _ := Fips180.SHA512_256 x}
def SHA_384 : ApprovedHash := {B := 128, L := 48, limit := some (2 ^ 128 - 1), hash x _ := Fips180.SHA384 x}
def SHA_512 : ApprovedHash := {B := 128, L := 64, limit := some (2 ^ 128 - 1), hash x _ := Fips180.SHA512 x}
def SHA3_224 : ApprovedHash := {B := 144, L := 28, limit := none, hash x _ := regrouped Fips202.SHA3_224 x}
def SHA3_256 : ApprovedHash := {B := 136, L := 32, limit := none, hash x _ := regrouped Fips202.SHA3_256 x}
def SHA3_384 : ApprovedHash := {B := 104, L := 48, limit := none, hash x _ := regrouped Fips202.SHA3_384 x}
def SHA3_512 : ApprovedHash := {B := 72, L := 64, limit := none, hash x _ := regrouped Fips202.SHA3_512 x}

/-- Table 1: the security strengths supported, as in Tables 2 and 4. -/
def ApprovedHash.supports (hash : ApprovedHash) (s : Nat) : Bool := 112 ≤ s && s ≤ 8 * hash.L

/-- Table 2: what HMAC needs of Table 1. -/
theorem ApprovedHash.room (hash : ApprovedHash) :
    0 < hash.L ∧ hash.L ≤ hash.B ∧ 8 * hash.L < 2 ^ hash.B - 8 * hash.B := by
  obtain ⟨hL, hLB, hB, _⟩ := hash.sizes
  have : 16 * hash.B < 2 ^ hash.B := by generalize hash.B = B at hB; induction hB <;> simp [Nat.pow_succ] at * <;> omega
  simp at hL; omega

/-- Table 2: `HMAC-hash`. -/
abbrev HMAC_hash (hash : ApprovedHash) : Family :=
  HMAC bitsMsb (fun x _ => hash.hash x fun m hm => by have := hash.sizes.2.2.2 m hm; omega) hash.room

/-- Table 3: the suggested maximum byte length of `salt`. -/
def KMAC.RecommendedSalt : Variant → Bytes → Prop
  | .KMAC128, salt => salt.length ≤ 164
  | .KMAC256, salt => salt.length ≤ 132

/-- Table 3: the security strengths supported. -/
def KMAC.supports : Variant → Nat → Bool
  | .KMAC128, s => 112 ≤ s && s ≤ 128
  | .KMAC256, s => 112 ≤ s && s ≤ 256

/-- 4.1: the auxiliary function `H` and its parameters, for keying material of `L` bits. -/
structure Auxiliary (L : Nat) where
  H_outputBits : Nat
  max_H_inputBits : Nat
  H : (x : Bits) → (h : x.length ≤ max_H_inputBits := by bound) → Vector Bool H_outputBits
  allowed : 0 < H_outputBits ∧ (H_outputBits = L ∨ H_outputBits ∈ [160, 224, 256, 384, 512])

variable {L : Nat}

instance (A : Auxiliary L) : NeZero A.H_outputBits := ⟨by have := A.allowed; omega⟩

/-- 4.1: `default_salt` in the absence of an agreed alternative. -/
def HMAC.default_salt (hash : ApprovedHash) : Vector Byte hash.B := .replicate hash.B 0

def KMAC.default_salt : Variant → Bytes
  | .KMAC128 => .replicate 164 0
  | .KMAC256 => .replicate 132 0

/-- 4.1: the value of `salt` when `H` is executed. An omitted salt is given as the null string. -/
def effective (default_salt salt : Bytes) : Bytes := if salt = [] then default_salt else salt

/-- 4.1: the customization string “KDF”. -/
def S : Bits := [0, 1, 0, 0, 1, 0, 1, 1] ++ [0, 1, 0, 0, 0, 1, 0, 0] ++ [0, 1, 0, 0, 0, 1, 1, 0]

/-- 4.1: the options for `H`. -/
def Option1 (hash : ApprovedHash) (max_H_inputBits : Nat)
    (h : ∀ m ∈ hash.limit, max_H_inputBits ≤ m := by bound) : Auxiliary L where
  H_outputBits := 8 * hash.L
  max_H_inputBits := max_H_inputBits
  H x _ := hash.hash x fun m hm => by have := h m hm; omega
  allowed := ⟨by have := hash.room; omega, .inr hash.sizes.1⟩

def Option2 (hash : ApprovedHash) (max_H_inputBits : Nat) (salt : Bytes := [])
    (default_salt : Bytes := HMAC.default_salt hash)
    (h : default_salt ≠ [] ∧ 8 * (effective default_salt salt).length < 2 ^ hash.B ∧
      max_H_inputBits < 2 ^ hash.B - 8 * hash.B := by bound) : Auxiliary L where
  H_outputBits := 8 * hash.L
  max_H_inputBits := max_H_inputBits
  H x _ := (HMAC_hash hash).PRF ⟨bits (effective default_salt salt), by bound⟩ x
  allowed := ⟨by have := hash.room; omega, .inr hash.sizes.1⟩

def Option3 (v : Variant) (H_outputBits max_H_inputBits : Nat) (salt : Bytes := [])
    (default_salt : Bytes := KMAC.default_salt v)
    (h : default_salt ≠ [] ∧ (effective default_salt salt).length ≤ 2 ^ 2037 - 1 ∧ H_outputBits < 2 ^ 2040 := by bound)
    (allowed : 0 < H_outputBits ∧ (H_outputBits = L ∨ H_outputBits ∈ [160, 224, 256, 384, 512]) := by bound) :
    Auxiliary L where
  H_outputBits := H_outputBits
  max_H_inputBits := max_H_inputBits
  H x _ := regrouped (v.KMAC (regroup (bits (effective default_salt salt))) · H_outputBits (regroup S)
    (by simp [S]; omega)) x
  allowed := allowed

/-- 4.1: `counter` and `Result(i)`. -/
def OneStep.for (A : Auxiliary L) (Z : Bytes) (FixedInfo : Bits)
    (h : 32 + 8 * Z.length + FixedInfo.length ≤ A.max_H_inputBits) :
    (i : Nat) → BitVec 32 × Vector Bool (A.H_outputBits * i)
  -- 3., 5.
  | 0 => (0x00000000, #v[])
  | i + 1 =>
    let (counter, Result) := OneStep.for A Z FixedInfo h i
    -- 6.1.
    let counter := counter + 1
    -- 6.2.
    let K := A.H (bits (bytesBE (n := 4) counter) ++ bits Z ++ FixedInfo)
    -- 6.3.
    (counter, Result ++ K)

/-- 4.1. The salt enters with `A`. -/
def OneStep.KDM (A : Auxiliary L) (Z : Bytes) (FixedInfo : Bits) : Option (Vector Bool L) :=
  -- 1.
  if ¬L > 0 then none else
  let reps := ceilDiv L A.H_outputBits
  -- 2.
  if reps > 2 ^ 32 - 1 then none else
  -- 4.
  if _ : 32 + 8 * Z.length + FixedInfo.length > A.max_H_inputBits then none else
  -- 6.
  let (_, Result) := OneStep.for A Z FixedInfo (by omega) reps
  -- 7., 8.
  some (first L Result (by simpa [Nat.mul_comm] using le_ceilDiv_mul L A.H_outputBits))

/-! ## 5 Two-step key derivation -/

/-- 5.1: the auxiliary MAC algorithm, with the PRF that it determines. -/
structure Extraction where
  Salt : Type
  default_salt : Salt
  PRF : Family
  MAC : Salt → (Z : Bytes) → Option PRF.S

/-- Table 4. -/
abbrev Extraction.HMAC (hash : ApprovedHash) : Extraction :=
  have := hash.room
  { Salt := {salt : Bytes // salt ≠ [] ∧ 8 * salt.length < 2 ^ hash.B}
    default_salt := ⟨HMAC.default_salt hash, by rw [← List.length_pos_iff]; simp; omega⟩
    PRF := HMAC_hash hash
    MAC salt Z :=
      if _ : 8 * Z.length < 2 ^ hash.B - 8 * hash.B then
        some ⟨(HMAC_hash hash).PRF ⟨bits salt, by simp [salt.2.2]⟩ (bits Z), by bound⟩
      else none }

/-- Table 5: `AES-N-CMAC` with a key of `n` bytes. The PRF takes fewer than `max` bits. -/
abbrev Extraction.CMAC {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (max : Nat) : Extraction where
  Salt := Vector Byte n
  default_salt := .replicate n 0
  PRF := Sp800108.CMAC (w := 8 * 16) (b := 128) (fun K => onBits (n := 16) (Fips197.AES_128 · (bytesOfBitsMsb K))) max
  MAC salt Z := some (Sp80038b.CMAC (b := 128) (onBits (n := 16) (AES · salt)) (bits Z) 128)

abbrev AES_128_CMAC := Extraction.CMAC Fips197.AES_128
abbrev AES_192_CMAC := Extraction.CMAC Fips197.AES_192
abbrev AES_256_CMAC := Extraction.CMAC Fips197.AES_256

/-- Table 5: the security strengths supported. -/
def CMAC.supports (s : Nat) : Bool := 112 ≤ s && s ≤ 128

/-- 5.1: the mode of the auxiliary KDF. An IV is an input in feedback mode only. -/
inductive Mode
  | counter (c : Counter) | feedback (c : Option Counter) | doublePipeline (c : Option Counter)

abbrev Mode.IV : Mode → Type
  | feedback _ => Bits
  | _ => Unit

/-- 5.1: the inputs of the key-expansion step. -/
structure Expansion (mode : Mode) where
  L : Nat
  IV : mode.IV
  FixedInfo : Fixed
  pos : 0 < L := by bound

/-- 5.1, input 2d: what `FixedInfo` includes, where `encode` is the agreed encoding of `L`. -/
def Expansion.PermittedFixedInfo {mode : Mode} (e : Expansion mode) (o : Order) (encode : Nat → Bits) : Prop :=
  (.Label ∈ o.fields ∨ e.FixedInfo.Label <:+: e.FixedInfo.Context) ∧ .Context ∈ o.fields ∧
  e.FixedInfo.L₂ = encode e.L ∧ (.L₂ ∈ o.fields ∨ e.FixedInfo.L₂ <:+: e.FixedInfo.Context)

/-- 5.1: `KDF(KDK, L, {IV,} FixedInfo)`. An input that is too long for the PRF is an error. -/
def KDF (PRF : Family) (o : Order) (KDK : PRF.S) : {mode : Mode} → (e : Expansion mode) → Option (Vector Bool e.L)
  | .counter c, e => if h : _ then CounterMode.KDF PRF o c KDK e.FixedInfo e.L h else none
  | .feedback c, e => if h : _ then FeedbackMode.KDF PRF o c KDK e.FixedInfo e.IV e.L h else none
  | .doublePipeline c, e => if h : _ then DoublePipelineMode.KDF PRF o c KDK e.FixedInfo e.L h else none

variable (E : Extraction) (o : Order) {mode : Mode}

/-- 5.1. -/
def TwoStep.KDM (Z : Bytes) (e : Expansion mode) (salt : E.Salt := E.default_salt) : Option (Vector Bool e.L) := do
  -- 1.
  let KDK ← E.MAC salt Z
  -- 2.
  KDF E.PRF o KDK e

/-- 5.3: bit strings of `L₁`, …, `Lₘ` bits. -/
abbrev Outputs : List (Expansion mode) → Type
  | [] => Unit
  | e :: es => Vector Bool e.L × Outputs es

/-- 5.3. -/
def Multiple.for (KDK : E.PRF.S) : (es : List (Expansion mode)) → Option (Outputs es)
  | [] => some ()
  | e :: es => do
    -- 2.1.
    let DerivedKeyingMaterial ← KDF E.PRF o KDK e
    let rest ← Multiple.for KDK es
    some (DerivedKeyingMaterial, rest)

/-- 5.3. -/
def Multiple.KDM (Z : Bytes) (es : List (Expansion mode)) (salt : E.Salt := E.default_salt)
    (_h : es.length ≥ 2 ∧ (es.map fun e => o.fixed e.FixedInfo).Nodup := by bound) : Option (Outputs es) := do
  -- 1.
  let KDK ← E.MAC salt Z
  -- 2., 3., 3.1.
  Multiple.for E o KDK es

end Standards.Sp80056c
