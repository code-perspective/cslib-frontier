import Standards.Fips186

/-!
# RFC 9474, RSA Blind Signatures (October 2023)

In the notation of section 3, `len(s)` is `s.length`, `concat` is `++` and `random(n)` is an argument of type
`RBG n`. A function that raises an error, whatever its name, returns `none`.
-/
namespace Standards.Rfc9474
open Fips180 Rfc8017

/-! ## 3 Notation -/

/-- 3. -/
abbrev bytes_to_int := OS2IP
abbrev int_to_bytes := I2OSP

/-- 3: the values of `random_integer_uniform(M, N)`. -/
abbrev random_integer_uniform (M N : Nat) := {R : Nat // M ≤ R ∧ R < N}

abbrev bit_len (n : Positive) : Nat := modBits n

/-- 3, by the algorithm of FIPS 186-5, B.1, which takes moduli above 1. -/
def inverse_mod (x : Nat) (n : Positive) : Option Nat :=
  if n.val = 1 then some 0 else Fips186.inverse (x mod n) n

def is_coprime (x n : Nat) : Bool := Nat.gcd x n = 1

def slice (x : Bytes) (i j : Nat) (h : i ≤ j + 1 ∧ j < x.length := by bound) : Vector Byte (j + 1 - i) :=
  first (j + 1 - i) (x.drop i)

/-! ## 4 Blind signature protocol -/

/-- 4.1. -/
def PrepareIdentity (msg : Bytes) : Bytes := msg

/-- 4.1. -/
def PrepareRandomize (msg : Bytes) (random : RBG 32) : Option (Vector Byte (32 + msg.length)) := do
  -- 1.
  let msg_prefix ← random
  -- 2.
  let input_msg := msg_prefix ++ first msg.length msg
  -- 3.
  return input_msg

/-- 4.2: the parameters. -/
abbrev modulus_len (pk : PublicKey) : Nat := k pk.n

structure Parameters where
  Hash : Hash
  MGF : MGF
  salt_len : Nat
  takes : 8 + Hash.L + salt_len < Hash.max := by decide

section
variable (P : Parameters)

/-- 4.2. -/
def Blind (pk : PublicKey) (msg : Bytes) (salt : RBG P.salt_len) (r : random_integer_uniform 1 pk.n) :
    Option (Vector Byte (modulus_len pk) × Nat) := do
  let n := pk.n
  -- 1., 2.
  let encoded_msg ← EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg (bit_len n - 1) salt P.takes
  -- 3.
  let m := bytes_to_int encoded_msg
  -- 4.
  let c := is_coprime m n
  -- 5.
  if c = false then none else
  -- 6., 7., 8.
  let inv ← inverse_mod r n
  -- 9.
  let x ← RSAVP1 pk r
  -- 10.
  let z := (m * x) mod n
  -- 11.
  let blinded_msg ← int_to_bytes z (modulus_len pk)
  -- 12.
  return (blinded_msg, inv)

/-- 4.2: whether `Blind` stops at step 8, with a "blinding error" error. -/
def blindingError (pk : PublicKey) (msg : Bytes) (salt : RBG P.salt_len) (r : random_integer_uniform 1 pk.n) : Bool :=
  (EMSA_PSS_ENCODE P.Hash P.MGF P.salt_len msg (bit_len pk.n - 1) salt P.takes).any
    (fun encoded_msg => is_coprime (bytes_to_int encoded_msg) pk.n) && (inverse_mod r pk.n).isNone

/-- 4.2: `Blind` from the `i`-th draws on, tried again after each "blinding error" error. -/
def Blind.retried (pk : PublicKey) (msg : Bytes) (salt : Nat → RBG P.salt_len)
    (r : Nat → random_integer_uniform 1 pk.n) (i : Nat := 0) : IfEnds (Option (Vector Byte (modulus_len pk) × Nat)) :=
  if blindingError P pk msg (salt i) (r i) then Blind.retried pk msg salt r (i + 1)
  else some (Blind P pk msg (salt i) (r i))
partial_fixpoint

/-- 4.3. -/
def BlindSign (pk : PublicKey) (sk : PrivateKey) (blinded_msg : Bytes) : Option (Vector Byte (modulus_len pk)) := do
  -- 1.
  let m := bytes_to_int blinded_msg
  -- 2.
  let s ← RSASP1 sk m
  -- 3.
  let m' ← RSAVP1 pk s
  -- 4.
  if m ≠ m' then none else
  -- 5.
  let blind_sig ← int_to_bytes s (modulus_len pk)
  -- 6.
  return blind_sig

/-- 4.4. -/
def Finalize (pk : PublicKey) (msg blind_sig : Bytes) (inv : Nat) : Option (Vector Byte (modulus_len pk)) := do
  -- 1.
  if blind_sig.length ≠ modulus_len pk then none else
  -- 2.
  let z := bytes_to_int blind_sig
  -- 3.
  let s := (z * inv) mod pk.n
  -- 4.
  let sig ← int_to_bytes s (modulus_len pk)
  -- 5.
  let result := RSASSA_PSS_VERIFY P.Hash P.MGF P.salt_len pk msg sig P.takes
  -- 6.
  if result then some sig else none

/-- 4.5. -/
def Verify (pk : PublicKey) (input_msg sig : Bytes) : Bool :=
  RSASSA_PSS_VERIFY P.Hash P.MGF P.salt_len pk input_msg sig P.takes

end

/-- 4.1: the two types of preparation functions. -/
inductive Preparation | identity | randomized
  deriving DecidableEq

namespace Preparation

def Prepare : Preparation → (msg : Bytes) → (random : RBG 32) → Option Bytes
  | identity, msg, _ => PrepareIdentity msg
  | randomized, msg, random => (PrepareRandomize msg random).map (·.toList)

/-- 4.5: the message that applications consume. -/
def applicationMessage : (p : Preparation) → (input_msg : Bytes) →
    (h : p = randomized → 32 ≤ input_msg.length := by bound) → Bytes
  | identity, input_msg, _ => input_msg
  | randomized, input_msg, h => have := h rfl; slice input_msg 32 (input_msg.length - 1)

end Preparation

/-! ## 5 RSABSSA variants -/

/-- 5. -/
structure Variant extends Parameters where
  preparation : Preparation

def RSABSSA_SHA384_PSS_Randomized : Variant :=
  { Hash := SHA384.bytes, MGF := MGF1 SHA384.bytes, salt_len := 48, preparation := .randomized }
def RSABSSA_SHA384_PSSZERO_Randomized : Variant :=
  { Hash := SHA384.bytes, MGF := MGF1 SHA384.bytes, salt_len := 0, preparation := .randomized }
def RSABSSA_SHA384_PSS_Deterministic : Variant :=
  { Hash := SHA384.bytes, MGF := MGF1 SHA384.bytes, salt_len := 48, preparation := .identity }
def RSABSSA_SHA384_PSSZERO_Deterministic : Variant :=
  { Hash := SHA384.bytes, MGF := MGF1 SHA384.bytes, salt_len := 0, preparation := .identity }

/-- 5: the named variants. -/
def variants : List Variant := [RSABSSA_SHA384_PSS_Randomized, RSABSSA_SHA384_PSSZERO_Randomized,
  RSABSSA_SHA384_PSS_Deterministic, RSABSSA_SHA384_PSSZERO_Deterministic]

/-- 5: among the named variants, those with randomized preparation. -/
def RecommendedVariant (V : Variant) : Prop := V.preparation = .randomized

/-- 5: the named variant with deterministic signatures is for input messages of high entropy only. -/
def PermittedVariant (V : Variant) (highEntropy : Bool) : Prop :=
  V.salt_len = 0 ∧ V.preparation = .identity → highEntropy

/-- 4: a run of the protocol, with the output `input_msg` and `sig`. -/
def protocol (V : Variant) (pk : PublicKey) (sk : PrivateKey) (msg : Bytes) (random : RBG 32)
    (salt : RBG V.salt_len) (r : random_integer_uniform 1 pk.n) : Option (Bytes × Vector Byte (modulus_len pk)) := do
  let input_msg ← V.preparation.Prepare msg random
  let (blinded_msg, inv) ← Blind V.toParameters pk input_msg salt r
  let blind_sig ← BlindSign pk sk blinded_msg
  let sig ← Finalize V.toParameters pk input_msg blind_sig inv
  return (input_msg, sig)

/-! ## 6 Implementation and usage considerations -/

/-- 6.2: the keys of a server, one for each encoding option. -/
def PermittedKeys (keys : List PublicKey) : Prop := keys.Nodup

/-- 6.2: the uses of signing keys, each with a name for the protocol and its encoding option. -/
def PermittedUses {α : Type} (uses : List (PublicKey × α)) : Prop := uses.Pairwise fun a b => a.1 = b.1 → a.2 = b.2

/-- 6.2: the algorithm of the key in a certificate. -/
def PermittedAlgorithm (a : AlgorithmIdentifier) : Prop := a.algorithm = id_RSASSA_PSS

/-! ## 7 Security considerations -/

/-- 7.2: the message that the application consumes has the form that it requires. -/
def RecommendedMessage (wellStructured : Bytes → Bool) (p : Preparation) (input_msg : Bytes) : Prop :=
  ∃ h, wellStructured (p.applicationMessage input_msg h)

/-- 7.3: condition (1) or (2), where randomized preparation satisfies (2). -/
def RecommendedUse (V : Variant) (honestKey unguessable : Bool) : Prop :=
  honestKey ∨ unguessable ∨ V.preparation = .randomized

/-- 7.5: the key of a verification is valid, with the prime factors `r`, and one of the expected issuer. -/
def PermittedIssuerKey (expected : List PublicKey) (pk : PublicKey) (r : List Nat) : Prop := pk.Valid r ∧ pk ∈ expected

end Standards.Rfc9474
