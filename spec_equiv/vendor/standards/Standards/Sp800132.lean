import Standards.Fips198
import Standards.Sp80038a
import Standards.Sp80038d.Fast

/-!
# SP 800-132, Recommendation for Password-Based Key Derivation, Part 1: Storage Applications (December 2010)

In the notation of 3.3, `||` is `++`, `⊕` is `^^^`, `⌈a / b⌉` is `ceilDiv a b` and `T<0, 1, …, r-1>` is `first r T`.
-/
namespace Standards.Sp800132
open Fips198 (HashFunction HMAC)
open Sp80038a

variable {B L : Nat}

/-- 3.1: the segment of `n` bits that follows the first `start` bits. -/
def segment (start n : Nat) (X : Bits) (h : start + n ≤ len(X) := by bound) : Vector Bool n := first n (X.drop start)

/-- 3.1: the segments that are used as keys, each by its `start` and `n`. -/
def NonOverlapping (segments : List (Nat × Nat)) : Prop :=
  segments.Pairwise fun (start, n) (start', n') => start + n ≤ start' ∨ start' + n' ≤ start

/-- 3.3: `Int(i)`. -/
def Int (i : Nat) (h : i < 2 ^ 32 := by bound) : Vector Bool 32 := bitsMsb (.ofNatLT i h)

/-- 5: the password is not itself the key. -/
def PermittedKey (P key : Bits) : Prop := key ≠ P

/-- 5.1: a salt of any format, and its randomly generated portion. -/
def PermittedSalt (S rv : Bits) : Prop := rv <:+: S ∧ len(rv) ≥ 128

/-- 5.1 and A.2.1: the salt, from the output of a random bit generator. -/
def salt {n : Nat} (purpose : Bits := []) (rv : RBG n) (_h : 128 ≤ 8 * n := by bound) : Option Bits := do
  return purpose ++ bitsOfBytesMsb (← rv)

/-- 5.2: the minimum iteration count. -/
def RecommendedCount (C : Nat) : Prop := C ≥ 1000

/-- 5.2: the count that may be appropriate for especially critical keys or powerful systems. -/
def highCount : Nat := 10000000

/-- 5.3: HMAC takes the password as its key, and `U_0` and its own outputs as texts. -/
abbrev Takes (B L : Nat) (P S : Bits) : Prop :=
  (L ≤ B ∧ len(P) < 2 ^ B) ∧ len(S) + 32 < 2 ^ B - 8 * B ∧ 8 * L < 2 ^ B - 8 * B

/-- 5.3: `T_i`. -/
def T (H : HashFunction B L) (P S : Bits) (C i : Nat) (h : Takes B L P S ∧ i < 2 ^ 32 := by bound) :
    Vector Bool (8 * L) := Id.run do
  let mut T := zeros (8 * L)
  let mut U : {X : Bits // len(X) < 2 ^ B - 8 * B} := ⟨S ++ Int i, by bound⟩
  for _ in fromTo 1 C do
    let Uj := HMAC bitsMsb (@H) P U h.1.1 ⟨U.2, h.1.2.2⟩
    T := T ^^^ Uj
    U := ⟨Uj, by bound⟩
  return T

/-- 5.3: `PBKDF_(PRF, C)(P, S, kLen)`, where `none` is the error indicator. -/
def PBKDF [NeZero (8 * L)] (H : HashFunction B L) (C : Nat) (P S : Bits) (kLen : Nat)
    (hk : 112 ≤ kLen ∧ 128 ≤ len(S) ∧ 1 ≤ C := by bound) (h : Takes B L P S := by bound) :
    Option (Vector Bool kLen) :=
  let hLen := 8 * L
  if long : kLen > (2 ^ 32 - 1) * hLen then none else
  let len := ceilDiv kLen hLen
  let r := kLen - (len - 1) * hLen
  have : kLen = (len - 1) * hLen + r ∧ 1 ≤ len ∧ 1 ≤ r ∧ r ≤ hLen := count_rest hLen (by omega)
  have : len ≤ 2 ^ 32 - 1 := ceilDiv_le (Nat.le_of_not_gt long)
  let T := sequence len fun i _ => T (@H) P S C i ⟨h, by omega⟩
  let mk := (first (len - 1) T.toList).flatten ++ first r T⟦len⟧.toList
  some (mk.cast (by bound))

variable {kLen m n k : Nat} {α : Type}

/-- 5.4: an approved KDF, with its other inputs. -/
abbrev KDF (m n : Nat) := Vector Bool m → Option (Vector Bool n)

/-- 5.4: a means to protect data under a key of `n` bits, with its other inputs. Protected data has the type `α`. -/
structure Protection (n : Nat) (α : Type) where
  protect : Vector Bool n → Bits → Option α
  recover : Vector Bool n → α → Option Bits

/-- 5.4: the password and the DPK that are used after the DPK is compromised. -/
def PermittedRenewal (P P' DPK DPK' : Bits) : Prop := P' ≠ P ∨ DPK' ≠ DPK

/-- 5.4: the DPK in Option 1. -/
def Option1a (mk : Vector Bool kLen) (start n : Nat) (h : start + n ≤ kLen := by bound) : Vector Bool n :=
  segment start n mk

def Option1b (KDF : KDF kLen n) (mk : Vector Bool kLen) : Option (Vector Bool n) := KDF mk

/-- 5.4: the plaintext with the prefix value, and the check of the decrypted part that contains it. -/
def prepend (value : Vector Bool n) (plaintext : Bits) : Bits := value ++ plaintext

def check (value : Vector Bool n) (part : Bits) (h : n ≤ len(part) := by bound) : Bool := first n part = value

/-- 5.4: after a change of password, the data in Option 1 or the DPK in Option 2 under the new key. -/
def reprotect (means means' : Protection n α) (retiring new : Vector Bool n) (X : α) : Option α := do
  means'.protect new (← means.recover retiring X)

/-- 5.4: the key that protects the DPK in Option 2. -/
def Option2a (mk : Vector Bool kLen) (start n : Nat) (h : start + n ≤ kLen := by bound) : Vector Bool n :=
  segment start n mk

def Option2b (KDF : KDF m k) (mk : Vector Bool kLen) (start start' n : Nat)
    (h : start + m ≤ kLen ∧ start' + n ≤ k := by bound) : Option (Vector Bool n) := do
  let material ← KDF (segment start m mk)
  return segment start' n material

/-- 5.4: a randomly generated DPK in protected form, and its recovery. -/
def protectDPK (means : Protection n α) (key : Vector Bool n) (DPK : RBG k) : Option α := do
  means.protect key (bitsOfBytesMsb (← DPK))

def recoverDPK (means : Protection n α) (key : Vector Bool n) (X : α) (k : Nat) : Option (Vector Bool k) := do
  let DPK ← means.recover key X
  if _ : len(DPK) = k then some (first k DPK) else none

open Sp80038d in
/-- 5.4: the mode of [4] as the means, which gives a ciphertext and a tag. -/
def GCM (CIPH : Vector Bool n → Block 128 → Block 128) (L : Supported) (t : Nat) [TagLength t] (IV A : Bits) :
    Protection n (Bits × Bits) where
  protect K P := if h : _ then let (C, T) := GCM_AE (CIPH K) L t IV P A h; some (C, T) else none
  recover K | (C, T) => (GCM_AD (CIPH K) L t IV C A T).map (·.toList)

end Standards.Sp800132
