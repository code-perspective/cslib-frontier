import Standards.Rfc3526
import Standards.Rfc7919
import Standards.Sec1
import Standards.Sp80056c
import Standards.X690

/-!
# SP 800-56A Revision 3, Key-Establishment Schemes Using Discrete Logarithm Cryptography (April 2018)

In the notation of 3.2, `||` is `++`, `Null` is `[]`, `GF(p)` is `GF p` and `Ø` is the point `none`. ECC domain parameters
are a `Domain`. The error indicator is `none`. A candidate public key is given in numbers, and its validation gives
the element of the group. Steps that destroy values have nothing to compute. Appendices C and D come before
section 5, which uses them.
-/
namespace Standards.Sp80056a
open Sec1 (clog2 Interval)
open Sp80056c (bits)
set_option exponentiation.threshold 2040

variable {K : Fq} {L μ : Nat}

/-! ## 3 Definitions, symbols and abbreviations -/

/-- 3.1: the targeted security strength of an instantiation of a scheme. -/
def PermittedStrength (s : Nat) : Prop := 112 ≤ s ∧ s ≤ 256

/-- 3.2. -/
def len (x : Nat) [NeZero x] : Nat := x.log2 + 1

def T (bitLen : Nat) (X : Bits) : Vector Bool (min bitLen X.length) := first _ X

/-- 3.2: the parties, and the subcategories `C(ie, js)`. -/
inductive Party
  | U | V

inductive Subcategory
  | C2e2s | C2e0s | C1e2s | C1e1s | C0e2s

/-! ## C Data conversions -/

/-- C.1: the bytes `S₁, …, Sᵢ` from `Jᵢ₊₁`. -/
def integerToByteString.for : (i J : Nat) → Vector Byte i
  | 0, _ => #v[]
  | i + 1, J =>
    -- 2.1.
    let J' := J / 256
    -- 2.2.
    let A := J - J' * 256
    -- 2.3.
    (integerToByteString.for i J').push (.ofNatLT A (by omega))

/-- C.1. -/
def integerToByteString (C n : Nat) (_h : 2 ^ (8 * n) > C := by bound) : Vector Byte n :=
  -- 1., 2., 3., 4.
  integerToByteString.for n C

/-- C.1: the length `n` for a field with `q` elements, here and in C.2. -/
def byteLength (q : Nat) : Nat :=
  let t := clog2 q
  ceilDiv t 8

/-- C.2. -/
def fieldElementToByteString : {K : Fq} → K → Vector Byte (byteLength K.q)
  -- 1.
  | Fq.prime p, α => integerToByteString α.val _ (Nat.lt_of_lt_of_le (Fin.isLt α) (Sec1.q_le (.prime p)))
  -- 2.
  | Fq.binary m .., α =>
    let n := byteLength (2 ^ m)
    have : m ≤ 8 * n := by simp only [n, byteLength, Sec1.clog2_two_pow, ceilDiv]; omega
    bytesOfBitsMsb (n := n) ((zeros (8 * n - m) ++ bitsMsb α).cast (by omega))

/-- C.4. -/
def bitStringToInteger {n : Nat} (b : Vector Bool n) : Nat :=
  -- 1., 2., 3.
  ((between 1 n).map fun ⟨i, _⟩ => 2 ^ (n - i) * b[i - 1].toNat).sum

/-- C.3. -/
def fieldElementToInteger : {K : Fq} → K → Nat
  -- 1.
  | Fq.prime _, α => α.val
  -- 2.
  | Fq.binary .., α => bitStringToInteger (bitsMsb α)

/-! ## D Approved ECC curves and FFC safe-prime groups

Each row has the largest security strength that can be supported. The least is 112. -/

/-- Table 24. -/
def table24 : List ((Σ K, Domain K) × Nat) := open Sp800186 in [
  (⟨_, P224⟩, 112), (⟨_, P256⟩, 128), (⟨_, P384⟩, 192), (⟨_, P521⟩, 256),
  (⟨_, K233⟩, 128), (⟨_, K283⟩, 128), (⟨_, K409⟩, 192), (⟨_, K571⟩, 256),
  (⟨_, B233⟩, 128), (⟨_, B283⟩, 128), (⟨_, B409⟩, 192), (⟨_, B571⟩, 256)]

/-- Table 25. -/
def table25 : List (Rfc3526.Group × Nat) := open Rfc3526 in [
  (MODP2048, 112), (MODP3072, 128), (MODP4096, 152), (MODP6144, 176), (MODP8192, 200)]

/-- Table 26. -/
def table26 : List (Rfc7919.Group × Nat) := open Rfc7919 in [
  (ffdhe2048, 112), (ffdhe3072, 128), (ffdhe4096, 152), (ffdhe6144, 176), (ffdhe8192, 200)]

/-- D: the explicit values of `p`. -/
def safePrimes : List (Nat × Nat) :=
  table25.map (fun (G, s) => (G.prime.toNat, s)) ++ table26.map (fun (G, s) => (G.p.toNat, s))

/-- D: whether a row supports the targeted security strength `s`. -/
def supports (maximum s : Nat) : Bool := 112 ≤ s ∧ s ≤ maximum

/-! ## 5.2 Message authentication codes -/

/-- 5.2: a MAC algorithm with keys of `μ` bits, the bound on the length of `MacData` if there is one, and the
security strengths that it supports. -/
structure MACAlgorithm (μ : Nat) where
  MacOutputBits : Nat
  limit : Option Nat
  MAC : Vector Bool μ → (MacData : Bits) → (∀ m ∈ limit, MacData.length ≤ m) → Vector Bool MacOutputBits
  supports : Nat → Bool

/-- 5.2.1: the conditions on `MacTagBits` and `MacData`. -/
abbrev MACAlgorithm.Admits (M : MACAlgorithm μ) (MacTagBits : Nat) (MacData : Bits) : Prop :=
  64 ≤ MacTagBits ∧ MacTagBits ≤ M.MacOutputBits ∧ ∀ m ∈ M.limit, MacData.length ≤ m

/-- 5.2.1. -/
def MacTag (M : MACAlgorithm μ) (MacTagBits : Nat) (MacKey : Vector Bool μ) (MacData : Bits)
    (h : M.Admits MacTagBits MacData := by bound) : Vector Bool MacTagBits :=
  -- 1., 2.
  (T MacTagBits (M.MAC MacKey MacData h.2.2)).cast (by simp [h.2.1])

/-- 5.2.2. -/
def verifyMacTag (M : MACAlgorithm μ) (MacTagBits : Nat) (MacKey : Vector Bool μ) (MacData received : Bits)
    (h : M.Admits MacTagBits MacData := by bound) : Bool :=
  (MacTag M MacTagBits MacKey MacData).toList = received

/-! ## 5.4 Nonces -/

/-- 5.4: whether a party has to supply a nonce, where `recipient` says whether it obtains key confirmation. -/
def Subcategory.requiresNonce : Subcategory → Party → (recipient : Bool) → Bool
  | C0e2s, .U, _ | C1e2s, .V, true | C0e2s, .V, true => true
  | _, _, _ => false

/-- 5.4: a required nonce is a random nonce, which contains the random bit string. -/
def RecommendedRandomNonce (nonce string : Bits) : Prop := string <:+: nonce

/-- 5.4: the security strength that the random bit generator supports and the length of the random bit string in a
nonce, for the targeted security strength `s`. `feasible` says whether the greater length is. -/
def RecommendedNonce (feasible : Bool) (supported length s : Nat) : Prop :=
  supported ≥ s ∧ length ≥ s ∧ (feasible → length ≥ 2 * s)

/-! ## 5.5 Domain parameters -/

/-- 5.5.1.1. -/
structure FFC where
  (p q : Nat)
  [nonzero : NeZero p]
  [positive : NeZero q]
  g : GF p

attribute [instance] FFC.nonzero FFC.positive

/-- Table 1. -/
structure ParameterSizeSet where
  (strength len_p len_q : Nat)

def FB : ParameterSizeSet := ⟨112, 2048, 224⟩
def FC : ParameterSizeSet := ⟨112, 2048, 256⟩

namespace FFC
variable (D : FFC)

/-- 5.5.1.1: the “safe” domain parameters for a choice of `p`. -/
def safe (p : Nat) (h : 3 ≤ p := by decide +kernel) : FFC :=
  have : NeZero p := ⟨by omega⟩
  have : NeZero ((p - 1) / 2) := ⟨by omega⟩
  { p, q := (p - 1) / 2, g := 2 }

/-- 5.5.1.1: the maximum security strength in either class, and `none` outside the class. -/
def safeStrength : Option Nat := if D.q = (D.p - 1) / 2 ∧ D.g = 2 then safePrimes.lookup D.p else none

def fips186Strength : Option Nat := ([FB, FC].find? fun S => len D.p = S.len_p ∧ len D.q = S.len_q).map (·.strength)

def strength : Option Nat := D.safeStrength <|> D.fips186Strength

/-- 5.5.1.1: whether the domain parameters may be selected for the targeted security strength `s`. -/
def selectable (s : Nat) : Bool := D.strength.any (supports · s)

/-- 5.5.1.1: the class of the domain parameters for the targeted security strength `s`. -/
def RecommendedClass (s : Nat) : Prop := s = 112 → D.safeStrength.isSome

end FFC

/-- 5.5.1.2: the field size, and a reduction polynomial of three or five terms. -/
def ECC.PermittedField : Fq → Prop
  | Fq.prime p => IsPrime p ∧ p % 2 = 1
  | Fq.binary m r _ => IsPrime m ∧ (bitsLsb r).count 1 + 1 ∈ [3, 5]

/-- 5.5.1.2: the reduction polynomial as its value at 2, and the parameters `(q, FR, a, b, G, n, h)` as numbers. -/
def FR : Fq → Option Nat
  | Fq.prime _ => none
  | Fq.binary m r _ => some (2 ^ m + r.toNat)

def ECC.parameters (D : Domain K) : Nat × Option Nat × Nat × Nat × (Nat × Nat) × Nat × Nat :=
  (K.q, FR K, Fq.val D.a, Fq.val D.b, (Fq.val D.G.1, Fq.val D.G.2), D.n, D.h)

/-- 5.5.1.2: the maximum security strength, and `none` if the domain parameters are not approved. -/
def ECC.strength (D : Domain K) : Option Nat :=
  (table24.find? fun (A, _) => parameters A.2 = parameters D).map (·.2)

/-- 5.5.1.2: whether the domain parameters may be selected for the targeted security strength `s`. -/
def ECC.selectable (D : Domain K) (s : Nat) : Bool := (strength D).any (supports · s)

/-! ## 5.6 Key-establishment key pairs -/

/-- 5.6.1: a string of `l` bits from an RBG, where `none` is its ERROR indication. -/
abbrev Returned (l : Nat) := Option (Vector Bool l)

/-- 5.6.1: the security strength of that RBG, in a method with the input `s`. -/
def PermittedGenerator (supported s : Nat) : Prop := supported ≥ s

namespace FFC
variable (D : FFC)

/-- 5.6.1.1. -/
structure KeyPair where
  x : Interval D.q
  y : GF D.p

/-- 5.6.1.1.1: the interval of public keys, as in 5.6.1.1.2. -/
def PermittedPublicKey (y : GF D.p) : Prop := 2 ≤ y.val ∧ y.val ≤ D.p - 2

/-- 5.6.1.1.1: the values of `N` and `s`. -/
def safeInputs (N s : Nat) : Bool := D.safeStrength = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q

/-- 5.6.1.1.2. -/
def fips186Inputs (N s : Nat) : Bool := D.fips186Strength.isSome ∧ N = len D.q ∧ s = 112

/-- 5.6.1.1.3: after step 2, `M − 1` is positive. -/
theorem two_le_M {D : FFC} {N s : Nat} (h₁ : ¬D.strength ≠ some s) (h₂ : ¬(N < 2 * s ∨ N > len D.q)) :
    2 ≤ min (2 ^ N) D.q := by
  have : s ≠ 0 := by
    rintro rfl
    have : ∀ r ∈ safePrimes, r.2 ≠ 0 := by simp [safePrimes, table25, table26]
    simp only [strength, safeStrength, fips186Strength, Decidable.not_not, Option.orElse_eq_orElse, Option.orElse_eq_or,
      Option.or_eq_some_iff, Option.ite_none_right_eq_some, List.lookup_eq_some_iff, Option.map_eq_some_iff] at h₁
    obtain ⟨-, _, _, e, -⟩ | ⟨-, S, e, h⟩ := h₁
    · exact this (D.p, 0) (by simp [e]) rfl
    · have := List.mem_of_find?_eq_some e; simp at this; rcases this with rfl | rfl <;> cases h
  have := (Nat.le_log2 (NeZero.ne D.q) (k := 1)).1 (by unfold len at h₂; omega)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ N by omega)
  omega

/-- 5.6.1.1.3. -/
def extraRandomBits (N s : Nat) (returned_bits : Returned (N + 64)) : Option D.KeyPair :=
  -- 1.
  if h₁ : D.strength ≠ some s then none else
  -- 2.
  if h₂ : N < 2 * s ∨ N > len D.q then none else do
  -- 3.
  let returned_bits ← returned_bits
  -- 4.
  let c := bitStringToInteger returned_bits
  -- 5.
  let M := min (2 ^ N) D.q
  have : NeZero (M - 1) := ⟨by have := two_le_M h₁ h₂; omega⟩
  -- 6.
  let x := (c mod (M - 1)).val + 1
  -- 7.
  let y := D.g ^ x
  -- 8.
  return ⟨⟨x, by omega⟩, y⟩

/-- 5.6.1.1.4, entered at step 3 with the `i`-th string. -/
def testingCandidates.loop (N : Nat) (h : 2 ≤ min (2 ^ N) D.q) (returned_bits : Nat → Returned N) (i : Nat) :
    IfEnds (Option D.KeyPair) :=
  -- 3.
  match returned_bits i with
  | none => some none
  | some string =>
    -- 4.
    let c := bitStringToInteger string
    -- 5.
    let M := min (2 ^ N) D.q
    -- 6.
    if _ : c > M - 2 then testingCandidates.loop N h returned_bits (i + 1) else
    -- 7.
    let x := c + 1
    -- 8.
    let y := D.g ^ x
    -- 9.
    some (some ⟨⟨x, by omega⟩, y⟩)
partial_fixpoint

/-- 5.6.1.1.4. -/
def testingCandidates (N s : Nat) (returned_bits : Nat → Returned N) : IfEnds (Option D.KeyPair) :=
  -- 1.
  if h₁ : D.strength ≠ some s then some none else
  -- 2.
  if h₂ : N < 2 * s ∨ N > len D.q then some none else
  testingCandidates.loop D N (two_le_M h₁ h₂) returned_bits 0

end FFC

namespace ECC
variable (D : Domain K)

/-- 5.6.1.2. -/
structure KeyPair where
  d : Interval D.n
  Q : K × K

/-- 5.6.1.2.1: after step 1, `n − 1` is positive. -/
theorem two_le_n {D : Domain K} (h : ¬strength D = none) : 2 ≤ D.n := by
  have a : ∀ r ∈ table24, 2 ≤ r.1.2.n := by decide +kernel
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 h)
  have := List.find?_some hr; have := a r (List.mem_of_find?_eq_some hr)
  simp_all [parameters]

/-- 5.6.1.2.1. -/
def extraRandomBits (s : Nat)
    -- 3.
    (returned_bits : Returned (len D.n + 64)) : Option (KeyPair D) :=
  -- 1.
  if h : strength D = none then none else
  -- 2.
  if strength D ≠ some s then none else do
  -- 4.
  let returned_bits ← returned_bits
  -- 5.
  let c := bitStringToInteger returned_bits
  have : NeZero (D.n - 1) := ⟨by have := two_le_n h; omega⟩
  -- 6.
  let d := (c mod (D.n - 1)).val + 1
  -- 7.
  let Q ← D.mul d D.G
  -- 8.
  return ⟨⟨d, by omega⟩, Q⟩

/-- 5.6.1.2.2, entered at step 4 with the `i`-th string. -/
def testingCandidates.loop (h : 2 ≤ D.n) (returned_bits : Nat → Returned (len D.n)) (i : Nat) :
    IfEnds (Option (KeyPair D)) :=
  -- 4.
  match returned_bits i with
  | none => some none
  | some string =>
    -- 5.
    let c := bitStringToInteger string
    -- 6.
    if _ : c > D.n - 2 then testingCandidates.loop h returned_bits (i + 1) else
    -- 7.
    let d := c + 1
    -- 8., 9.
    some ((D.mul d D.G).map fun Q => ⟨⟨d, by omega⟩, Q⟩)
partial_fixpoint

/-- 5.6.1.2.2. -/
def testingCandidates (s : Nat)
    -- 3.
    (returned_bits : Nat → Returned (len D.n)) : IfEnds (Option (KeyPair D)) :=
  -- 1.
  if h : strength D = none then some none else
  -- 2.
  if strength D ≠ some s then some none else
  testingCandidates.loop D (two_le_n h) returned_bits 0

end ECC

/-- 5.6.2.1.2: whether the private key is in the correct interval. -/
def FFC.fips186PrivateKey (D : FFC) (x : Nat) : Bool := 1 ≤ x ∧ x ≤ D.q - 1

def FFC.safePrivateKey (D : FFC) (N x : Nat) : Bool :=
  let M := min (2 ^ N) D.q
  1 ≤ x ∧ x ≤ M - 1

def ECC.privateKey (D : Domain K) (d : Nat) : Bool := 1 ≤ d ∧ d ≤ D.n - 1

/-- 5.6.2.1.4: the pair-wise consistency tests. -/
def FFC.consistent (D : FFC) (x y : Nat) : Bool := (D.g ^ x).val = y

def ECC.consistent (D : Domain K) (d : Nat) (Q : Option (Nat × Nat)) : Bool := (D.mul d D.G).val = Q

/-- Table 8: the primitives and the schemes. -/
inductive Primitive
  | FFC_DH | ECC_CDH | FFC_MQV | ECC_MQV

inductive Scheme
  | dhHybrid1 | fullUnified | MQV2 | fullMQV | dhEphem | ephemeralUnified | dhHybridOneFlow | onePassUnified | MQV1
  | onePassMQV | dhOneFlow | onePassDH | dhStatic | staticUnified

/-- Table 8: the subcategory and the primitive. -/
def Scheme.classification : Scheme → Subcategory × Primitive
  | dhHybrid1 => (.C2e2s, .FFC_DH)
  | fullUnified => (.C2e2s, .ECC_CDH)
  | MQV2 => (.C2e2s, .FFC_MQV)
  | fullMQV => (.C2e2s, .ECC_MQV)
  | dhEphem => (.C2e0s, .FFC_DH)
  | ephemeralUnified => (.C2e0s, .ECC_CDH)
  | dhHybridOneFlow => (.C1e2s, .FFC_DH)
  | onePassUnified => (.C1e2s, .ECC_CDH)
  | MQV1 => (.C1e2s, .FFC_MQV)
  | onePassMQV => (.C1e2s, .ECC_MQV)
  | dhOneFlow => (.C1e1s, .FFC_DH)
  | onePassDH => (.C1e1s, .ECC_CDH)
  | dhStatic => (.C0e2s, .FFC_DH)
  | staticUnified => (.C0e2s, .ECC_CDH)

/-- 5.6.2.2.3.2: the scheme in which the recipient of a static public key obtains assurance of possession, the party
that it acts as, and whether it is a key-confirmation recipient. -/
def PermittedStaticPossession (S : Scheme) (P : Party) (recipient : Bool) : Prop :=
  S ∈ [.dhHybridOneFlow, .onePassUnified, .MQV1, .onePassMQV, .dhOneFlow, .onePassDH] ∧ P = .U ∧ recipient

/-- 5.6.2.2.4: the same for the recipient of an ephemeral public key, with its own key and the one received. -/
def PermittedEphemeralPossession (S : Scheme) (recipient : Bool) (own received : Bytes) : Prop :=
  S ∈ [.dhHybrid1, .fullUnified] ∧ own ≠ received ∧ recipient

/-- 5.6.2.3.1. -/
def FFC.fullValidation (D : FFC) (y : Nat) : Option (GF D.p) := do
  -- 1.
  guard (2 ≤ y ∧ y ≤ D.p - 2)
  let y := GF.ofNat D.p y
  -- 2.
  guard (1 = y ^ D.q)
  return y

/-- 5.6.2.3.2. -/
def FFC.partialValidation (D : FFC) (y : Nat) (_h : D.safeStrength.isSome := by bound) : Option (GF D.p) := do
  guard (2 ≤ y ∧ y ≤ D.p - 2)
  return .ofNat D.p y

/-- 5.6.2.3.3. -/
def ECC.fullValidation (D : Domain K) (Q : Option (Nat × Nat)) : Option (K × K) := do
  -- 1.
  let (xQ, yQ) ← Q
  -- 2.
  let Q := (← K.ofNat? xQ, ← K.ofNat? yQ)
  -- 3.
  guard (D.OnCurve (some Q))
  -- 4.
  guard (D.mul D.n Q = none)
  return Q

/-- 5.6.2.3.4. -/
def ECC.partialValidation (D : Domain K) (Q : Option (Nat × Nat)) : Option (K × K) := do
  -- 1.
  let (xQ, yQ) ← Q
  -- 2.
  let Q := (← K.ofNat? xQ, ← K.ofNat? yQ)
  -- 3.
  guard (D.OnCurve (some Q))
  return Q

/-- 5.6.2.2.2: the methods for the recipient of an ephemeral public key. -/
inductive FFC.Method (D : FFC)
  | partially (approved : D.safeStrength.isSome)
  | fully

def FFC.Method.validate {D : FFC} : D.Method → Nat → Option (GF D.p)
  | partially _, t => D.partialValidation t
  | fully, t => D.fullValidation t

inductive ECC.Method (D : Domain K)
  | partially (approved : (strength D).isSome)
  | fully

def ECC.Method.validate {D : Domain K} : Method D → Option (Nat × Nat) → Option (K × K)
  | partially _ => partialValidation D
  | fully => fullValidation D

/-- 5.6.2.1: the private key is in the interval for the class of `D`, the public key is valid, and the two are
consistent. -/
def FFC.PermittedKeyPair (D : FFC) (N x y : Nat) : Prop :=
  (if D.safeStrength.isSome then D.safePrivateKey N x else D.fips186PrivateKey x) ∧ (D.fullValidation y).isSome ∧
    D.consistent x y

def ECC.PermittedKeyPair (D : Domain K) (d : Nat) (Q : Option (Nat × Nat)) : Prop :=
  privateKey D d ∧ (fullValidation D Q).isSome ∧ consistent D d Q

/-- 5.6.3.2: the purposes of a key-establishment key pair. `request` is to sign the request for the initial
certificate. -/
inductive Purpose
  | establishment | request | other

def PermittedPurpose (static safePrime : Bool) (p : Purpose) : Prop :=
  p = .establishment ∨ p = .request ∧ static ∧ ¬safePrime

/-- 5.6.3.3: the ephemeral private keys of a party's transactions. -/
def PermittedEphemeralKeys (keys : List Nat) : Prop := keys.Nodup

/-! ## 5.7 DLC primitives -/

/-- 5.7: the schemes that use each primitive. -/
def Primitive.schemes : Primitive → List Scheme
  | FFC_DH => [.dhHybrid1, .dhEphem, .dhHybridOneFlow, .dhOneFlow, .dhStatic]
  | ECC_CDH => [.fullUnified, .ephemeralUnified, .onePassUnified, .onePassDH, .staticUnified]
  | FFC_MQV => [.MQV2, .MQV1]
  | ECC_MQV => [.fullMQV, .onePassMQV]

/-- 5.7.1.1: an element of `GF(p)` as a byte string by C.1. -/
def FFC.byteString (D : FFC) (z : GF D.p) : Vector Byte (byteLength D.p) :=
  integerToByteString z.val _ (Nat.lt_of_lt_of_le (Fin.isLt z) (Sec1.q_le (.prime D.p)))

/-- 5.7.1.1. -/
def FFC.DH (D : FFC) (xA : Interval D.q) (yB : GF D.p) : Option (Vector Byte (byteLength D.p)) :=
  -- 1.
  let z := yB ^ xA.val
  -- 2.
  if z.val ≤ 1 ∨ z.val = D.p - 1 then none else
  -- 3., 4., 5.
  some (D.byteString z)

/-- 5.7.1.2. -/
def ECC.CDH (D : Domain K) (dA : Interval D.n) (QB : K × K) : Option (Vector Byte (byteLength K.q)) := do
  -- 1., 2.
  let (xP, _) ← D.mul (D.h * dA) QB
  -- 3., 4., 5.
  return fieldElementToByteString xP

/-- 5.7.2.1. -/
def FFC.MQV (D : FFC) (xA : Interval D.q) (yB : GF D.p) (rA : Interval D.q) (tA tB : GF D.p) :
    Option (Vector Byte (byteLength D.p)) :=
  -- 1.
  let w := ceilDiv (clog2 D.q) 2
  -- 2.
  let TA := tA.val % 2 ^ w + 2 ^ w
  -- 3.
  let SA := (rA.val + TA * xA.val) mod D.q
  -- 4.
  let TB := tB.val % 2 ^ w + 2 ^ w
  -- 5.
  let z := (tB * yB ^ TB) ^ SA.val
  -- 6.
  if z.val ≤ 1 ∨ z.val = D.p - 1 then none else
  -- 7., 8., 9.
  some (D.byteString z)

/-- 5.7.2.1.1. -/
def FFC.MQV.MQV2 (D : FFC) (xA : Interval D.q) (yB : GF D.p) (ephemeral : D.KeyPair) (tB : GF D.p) :=
  D.MQV xA yB ephemeral.x ephemeral.y tB

/-- 5.7.2.1.2. -/
def FFC.MQV.MQV1U (D : FFC) (xA : Interval D.q) (yB : GF D.p) (ephemeral : D.KeyPair) :=
  D.MQV xA yB ephemeral.x ephemeral.y yB

def FFC.MQV.MQV1V (D : FFC) (static : D.KeyPair) (yB tB : GF D.p) := D.MQV static.x yB static.x static.y tB

/-- 5.7.2.2. -/
def ECC.avf (D : Domain K) (Q : K × K) : Nat :=
  -- 1.
  let xqi := fieldElementToInteger Q.1
  -- 2.
  let f := clog2 D.n
  let xqm := xqi % 2 ^ ceilDiv f 2
  -- 3.
  xqm + 2 ^ ceilDiv f 2

/-- 5.7.2.3. -/
def ECC.MQV (D : Domain K) (dsA : Interval D.n) (QsB : K × K) (deA : Interval D.n) (QeA QeB : K × K) :
    Option (Vector Byte (byteLength K.q)) := do
  -- 1.
  let implicitsigA := (deA.val + avf D QeA * dsA.val) mod D.n
  -- 2., 3.
  let (xP, _) ← D.mul (D.h * implicitsigA) (D.add QeB (D.mul (avf D QeB) QsB))
  -- 4., 5., 6.
  return fieldElementToByteString xP

/-- 5.7.2.3.1. -/
def ECC.MQV.full (D : Domain K) (dsA : Interval D.n) (QsB : K × K) (ephemeral : KeyPair D) (QeB : K × K) :=
  MQV D dsA QsB ephemeral.d ephemeral.Q QeB

/-- 5.7.2.3.2. -/
def ECC.MQV.onePassU (D : Domain K) (dsA : Interval D.n) (QsB : K × K) (ephemeral : KeyPair D) :=
  MQV D dsA QsB ephemeral.d ephemeral.Q QsB

def ECC.MQV.onePassV (D : Domain K) (static : KeyPair D) (QsB QeB : K × K) := MQV D static.d QsB static.d static.Q QeB

/-! ## 5.8 Key-derivation methods -/

/-- 5.8.1: a method together with `OtherInput`, and those of SP 800-56C. -/
abbrev KeyDerivation (L : Nat) := (Z : Bytes) → Option (Vector Bool L)

def oneStep (A : Sp80056c.Auxiliary L) (FixedInfo : Bits) : KeyDerivation L := (Sp80056c.OneStep.KDM A · FixedInfo)

def twoStep (E : Sp80056c.Extraction) (o : Sp800108.Order) {mode} (e : Sp80056c.Expansion mode) (salt : E.Salt) :
    KeyDerivation e.L := (Sp80056c.TwoStep.KDM E o · e salt)

/-- 5.8.2: `FixedInfo` is used. -/
def RecommendedFixedInfo (FixedInfo : Bits) : Prop := FixedInfo ≠ []

/-- 5.8.2: an item `Datalen || Data`, with a counter of `w` bits. -/
structure Counted where
  w : Nat
  Data : Bytes
  fits : Data.length < 2 ^ w := by bound

def Counted.bits (x : Counted) : Bits := binary x.Data.length x.w x.fits ++ Sp80056c.bits x.Data

/-- 5.8.2.1.1: a substring in one of the two formats. -/
inductive Item
  | fixed (x : Bits)
  | counted (x : Counted)

def Item.bits : Item → Bits
  | fixed x => x
  | counted x => x.bits

structure Concatenation where
  (AlgorithmID PartyUInfo PartyVInfo : List Item)
  (SuppPubInfo SuppPrivInfo : List Counted := [])
  required : ∀ x ∈ [AlgorithmID, PartyUInfo, PartyVInfo], x.flatMap Item.bits ≠ [] := by bound

def Concatenation.FixedInfo (c : Concatenation) : Bits :=
  c.AlgorithmID.flatMap Item.bits ++ c.PartyUInfo.flatMap Item.bits ++ c.PartyVInfo.flatMap Item.bits ++
    c.SuppPubInfo.flatMap Counted.bits ++ c.SuppPrivInfo.flatMap Counted.bits

deriving instance DecidableEq for Counted, Item

/-- 5.8.2.1: the items that the subfields on the parties have to include. A nonce that is not required is `none`. -/
def Concatenation.includes (c : Concatenation) (IDU IDV : Item) (NonceU NonceV : Option Item) : Bool :=
  IDU :: NonceU.toList ⊆ c.PartyUInfo ∧ IDV :: NonceV.toList ⊆ c.PartyVInfo

/-- 5.8.2.1.2. -/
def ASN1.FixedInfo (AlgorithmID PartyUInfo PartyVInfo : X690.Value) (SuppPubInfo SuppPrivInfo : Option X690.Value) :
    Option Bits :=
  (X690.Value.sequence ([AlgorithmID, PartyUInfo, PartyVInfo] ++ SuppPubInfo.toList ++ SuppPrivInfo.toList)).encode.map bits

/-! ## 5.9 Key confirmation -/

/-- Table 6: whether a party generates an ephemeral key pair. -/
def Subcategory.ephemeral : Subcategory → Party → Bool
  | C2e2s, _ | C2e0s, _ | C1e2s, .U | C1e1s, .U => true
  | _, _ => false

/-- Table 7: whether a party uses a static key pair. -/
def Subcategory.static : Subcategory → Party → Bool
  | C2e2s, _ | C1e2s, _ | C1e1s, .V | C0e2s, _ => true
  | _, _ => false

/-- 5.9.1: whether `P` can be the provider, and whether the recipient `R` has to contribute a nonce. -/
def Subcategory.unilateral (c : Subcategory) (P : Party) : Bool := c.static P

def Subcategory.nonce (c : Subcategory) (R : Party) : Bool := ¬c.ephemeral R

/-- 5.9.1: each party has an identifier. -/
def PermittedIdentifiers (IDP IDR : Bits) : Prop := IDP ≠ [] ∧ IDR ≠ []

/-- 5.9.1: “KC_1_U” and “KC_1_V”. -/
def KC_1_U : Vector Byte 6 := #v[0x4B, 0x43, 0x5F, 0x31, 0x5F, 0x55]
def KC_1_V : Vector Byte 6 := #v[0x4B, 0x43, 0x5F, 0x31, 0x5F, 0x56]

/-- 5.9.1. -/
def MacData (message_stringP : Vector Byte 6) (IDP IDR EphemDataP EphemDataR : Bits) (TextP : Bytes := []) : Bits :=
  -- 1., 2.
  bits message_stringP ++ IDP ++ IDR ++ EphemDataP ++ EphemDataR ++ bits TextP

/-- 5.9.1: `EphemDataP`, by whether the provider has contributed an ephemeral public key and a nonce. -/
def PermittedEphemData (ephemeral nonce : Bool) (EphemDataP : Bits) : Prop := EphemDataP = [] → ¬ephemeral ∧ ¬nonce

/-- 5.9.1: `EphemPubKey`. -/
def FFC.EphemPubKey (D : FFC) (t : GF D.p) : Bytes := D.byteString t

def ECC.EphemPubKey (Qe : K × K) : Bytes := fieldElementToByteString Qe.1 ++ fieldElementToByteString Qe.2

/-- 5.9.1: `MacKey` and `KeyData`. -/
def parse (DerivedKeyingMaterial : Vector Bool (μ + L)) : Vector Bool μ × Vector Bool L :=
  -- 3.
  (MSB μ DerivedKeyingMaterial, LSB L DerivedKeyingMaterial)

/-- 5.9.1: the provider. -/
def provide (M : MACAlgorithm μ) (MacTagBits : Nat) (DerivedKeyingMaterial : Vector Bool (μ + L)) (MacDataP : Bits)
    (h : M.Admits MacTagBits MacDataP := by bound) : Vector Bool MacTagBits :=
  let (MacKey, _) := parse DerivedKeyingMaterial
  -- 4.
  MacTag M MacTagBits MacKey MacDataP

/-- 5.9.1: the recipient, who keeps `KeyData` unless key confirmation fails. -/
def receive (M : MACAlgorithm μ) (MacTagBits : Nat) (DerivedKeyingMaterial : Vector Bool (μ + L))
    (MacDataP MacTagP : Bits) (h : M.Admits MacTagBits MacDataP := by bound) : Option (Vector Bool L) :=
  let (MacKey, KeyData) := parse DerivedKeyingMaterial
  -- 5.
  if verifyMacTag M MacTagBits MacKey MacDataP MacTagP then some KeyData else none

/-- 5.9.1: the `KeyData` that the provider keeps unless it is notified of a failure. -/
def retain (DerivedKeyingMaterial : Vector Bool (μ + L)) (notified : Bool) : Option (Vector Bool L) :=
  let (_, KeyData) := parse DerivedKeyingMaterial
  if notified then none else some KeyData

/-- 5.9.2: “KC_2_U” and “KC_2_V”. -/
def KC_2_U : Vector Byte 6 := #v[0x4B, 0x43, 0x5F, 0x32, 0x5F, 0x55]
def KC_2_V : Vector Byte 6 := #v[0x4B, 0x43, 0x5F, 0x32, 0x5F, 0x56]

/-- 5.9.2: `message_stringP` for the provider, here and in 5.9.1. -/
def message_string : (bilateral : Bool) → Party → Vector Byte 6
  | false, .U => KC_1_U
  | false, .V => KC_1_V
  | true, .U => KC_2_U
  | true, .V => KC_2_V

/-- 5.9.2: whether both parties can be providers. -/
def Subcategory.bilateral (c : Subcategory) : Bool := c.static .U ∧ c.static .V

/-- 5.9.3: whether the MAC algorithm may be selected for the `targeted` security strength. -/
def MACAlgorithm.selectable (M : MACAlgorithm μ) (targeted : Nat) : Bool := ∃ s ≤ μ, targeted ≤ s ∧ M.supports s

section
open Sp80056c

/-- Table 5. -/
def HMAC (hash : ApprovedHash) (μ : Nat) (h : μ ≤ 512 := by bound) : MACAlgorithm μ :=
  have := hash.room
  { MacOutputBits := 8 * hash.L
    limit := some (2 ^ hash.B - 8 * hash.B - 1)
    MAC MacKey MacData h' := (HMAC_hash hash).PRF
      ⟨MacKey, by have := Nat.pow_le_pow_right (n := 2) (by omega) hash.sizes.2.2.1; simp; omega⟩ MacData
      (by have := h' _ rfl; simp; omega)
    supports s := s ≤ μ ∧ supports 256 s }

def KMAC (v : Sp800108.Variant) (μ MacOutputBits : Nat) (S : Bits)
    (h : μ ≤ 512 ∧ MacOutputBits ≤ 2 ^ 2040 - 1 ∧ S.length < 2 ^ 2040 := by bound) : MACAlgorithm μ where
  MacOutputBits := MacOutputBits
  limit := none
  MAC MacKey MacData _ := regrouped (v.KMAC (regroup MacKey) · MacOutputBits (regroup S) (by simp; omega)) MacData
  supports s := s ≤ μ ∧ supports (match v with | .KMAC128 => 128 | .KMAC256 => 256) s

def CMAC {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) : MACAlgorithm (8 * n) where
  MacOutputBits := 128
  limit := none
  MAC MacKey MacData _ := Sp80038b.CMAC (b := 128) (onBits (n := 16) (AES · (bytesOfBitsMsb MacKey))) MacData 128
  supports := supports (8 * n)

def AES_128_CMAC : MACAlgorithm 128 := CMAC Fips197.AES_128
def AES_192_CMAC : MACAlgorithm 192 := CMAC Fips197.AES_192
def AES_256_CMAC : MACAlgorithm 256 := CMAC Fips197.AES_256
end

/-! ## 6 Key agreement schemes

A party's own ephemeral key pair is an argument, and a value from the other party is `none` if it is not received.
Static public keys have been validated, by the assumptions of the schemes. -/

/-- 6: the identifier of a party, where `wanted` says whether one is desired or required. -/
def Subcategory.PermittedIdentifier (c : Subcategory) (P : Party) (wanted : Bool) (ID : Bits) : Prop :=
  c.static P ∨ wanted → ID ≠ []

section
variable (KDM : KeyDerivation L)

/-- 6.1.1.1. -/
def dhHybrid1 (D : FFC) (method : D.Method) (xU : Interval D.q) (yV : GF D.p) (ephemeral : D.KeyPair)
    (tV : Option Nat) : Option (Vector Bool L) := do
  -- 1.
  let tV ← tV
  -- 2.
  let tV ← method.validate tV
  -- 3.
  let Zs ← FFC.DH D xU yV
  -- 4.
  let Ze ← FFC.DH D ephemeral.x tV
  -- 5.
  let Z := Ze ++ Zs
  -- 6., 7., 8.
  KDM Z

/-- 6.1.1.2. -/
def fullUnified (D : Domain K) (method : ECC.Method D) (dsU : Interval D.n) (QsV : K × K) (ephemeral : ECC.KeyPair D)
    (QeV : Option (Option (Nat × Nat))) : Option (Vector Bool L) := do
  -- 1.
  let QeV ← QeV
  -- 2.
  let QeV ← method.validate QeV
  -- 3.
  let Zs ← ECC.CDH D dsU QsV
  -- 4.
  let Ze ← ECC.CDH D ephemeral.d QeV
  -- 5.
  let Z := Ze ++ Zs
  -- 6., 7., 8.
  KDM Z

/-- 6.1.1.3. -/
def MQV2 (D : FFC) (method : D.Method) (xU : Interval D.q) (yV : GF D.p) (ephemeral : D.KeyPair) (tV : Option Nat) :
    Option (Vector Bool L) := do
  -- 1.
  let tV ← tV
  -- 2.
  let tV ← method.validate tV
  -- 3.
  let Z ← FFC.MQV.MQV2 D xU yV ephemeral tV
  -- 4., 5., 6.
  KDM Z

/-- 6.1.1.4. -/
def fullMQV (D : Domain K) (method : ECC.Method D) (dsU : Interval D.n) (QsV : K × K) (ephemeral : ECC.KeyPair D)
    (QeV : Option (Option (Nat × Nat))) : Option (Vector Bool L) := do
  -- 1.
  let QeV ← QeV
  -- 2.
  let QeV ← method.validate QeV
  -- 3.
  let Z ← ECC.MQV.full D dsU QsV ephemeral QeV
  -- 4., 5., 6.
  KDM Z

/-- 6.1.1.5.1. -/
def C2e2s.unilateralU (IDU IDV : Bits) (EphemPubKeyU EphemPubKeyV : Bytes) (TextU : Bytes := []) : Bits :=
  bits KC_1_U ++ IDU ++ IDV ++ bits EphemPubKeyU ++ bits EphemPubKeyV ++ bits TextU

/-- 6.1.1.5.2. -/
def C2e2s.unilateralV (IDU IDV : Bits) (EphemPubKeyU EphemPubKeyV : Bytes) (TextV : Bytes := []) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ bits EphemPubKeyV ++ bits EphemPubKeyU ++ bits TextV

/-- 6.1.1.5.3. -/
def C2e2s.bilateralV (IDU IDV : Bits) (EphemPubKeyU EphemPubKeyV : Bytes) (TextV : Bytes := []) : Bits :=
  bits KC_2_V ++ IDV ++ IDU ++ bits EphemPubKeyV ++ bits EphemPubKeyU ++ bits TextV

def C2e2s.bilateralU (IDU IDV : Bits) (EphemPubKeyU EphemPubKeyV : Bytes) (TextU : Bytes := []) : Bits :=
  bits KC_2_U ++ IDU ++ IDV ++ bits EphemPubKeyU ++ bits EphemPubKeyV ++ bits TextU

/-- 6.1.2.1. -/
def dhEphem (D : FFC) (method : D.Method) (ephemeral : D.KeyPair) (tV : Option Nat) : Option (Vector Bool L) := do
  -- 1.
  let tV ← tV
  -- 2.
  let tV ← method.validate tV
  -- 3.
  let Z ← FFC.DH D ephemeral.x tV
  -- 4., 5.
  KDM Z

/-- 6.1.2.2. -/
def ephemeralUnified (D : Domain K) (method : ECC.Method D) (ephemeral : ECC.KeyPair D)
    (QeV : Option (Option (Nat × Nat))) : Option (Vector Bool L) := do
  -- 1.
  let QeV ← QeV
  -- 2.
  let QeV ← method.validate QeV
  -- 3.
  let Z ← ECC.CDH D ephemeral.d QeV
  -- 4., 5.
  KDM Z

/-- 6.2.1.1: party U. -/
def dhHybridOneFlow.U (D : FFC) (xU : Interval D.q) (yV : GF D.p) (ephemeral : D.KeyPair) : Option (Vector Bool L) := do
  -- 1., 2.
  let Zs ← FFC.DH D xU yV
  -- 3.
  let Ze ← FFC.DH D ephemeral.x yV
  -- 4.
  let Z := Ze ++ Zs
  -- 5., 6., 7.
  KDM Z

/-- 6.2.1.1: party V. -/
def dhHybridOneFlow.V (D : FFC) (method : D.Method) (xV : Interval D.q) (yU : GF D.p) (tU : Option Nat) :
    Option (Vector Bool L) := do
  -- 1.
  let tU ← tU
  -- 2.
  let tU ← method.validate tU
  -- 3.
  let Zs ← FFC.DH D xV yU
  -- 4.
  let Ze ← FFC.DH D xV tU
  -- 5.
  let Z := Ze ++ Zs
  -- 6., 7.
  KDM Z

/-- 6.2.1.2: party U. -/
def onePassUnified.U (D : Domain K) (dsU : Interval D.n) (QsV : K × K) (ephemeral : ECC.KeyPair D) :
    Option (Vector Bool L) := do
  -- 1., 2.
  let Zs ← ECC.CDH D dsU QsV
  -- 3.
  let Ze ← ECC.CDH D ephemeral.d QsV
  -- 4.
  let Z := Ze ++ Zs
  -- 5., 6., 7.
  KDM Z

/-- 6.2.1.2: party V. -/
def onePassUnified.V (D : Domain K) (method : ECC.Method D) (dsV : Interval D.n) (QsU : K × K)
    (QeU : Option (Option (Nat × Nat))) : Option (Vector Bool L) := do
  -- 1.
  let QeU ← QeU
  -- 2.
  let QeU ← method.validate QeU
  -- 3.
  let Zs ← ECC.CDH D dsV QsU
  -- 4.
  let Ze ← ECC.CDH D dsV QeU
  -- 5.
  let Z := Ze ++ Zs
  -- 6., 7.
  KDM Z

/-- 6.2.1.3: party U. -/
def MQV1.U (D : FFC) (xU : Interval D.q) (yV : GF D.p) (ephemeral : D.KeyPair) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← FFC.MQV.MQV1U D xU yV ephemeral
  -- 3., 4., 5.
  KDM Z

/-- 6.2.1.3: party V. -/
def MQV1.V (D : FFC) (method : D.Method) (static : D.KeyPair) (yU : GF D.p) (tU : Option Nat) :
    Option (Vector Bool L) := do
  -- 1.
  let tU ← tU
  -- 2.
  let tU ← method.validate tU
  -- 3.
  let Z ← FFC.MQV.MQV1V D static yU tU
  -- 4., 5.
  KDM Z

/-- 6.2.1.4: party U. -/
def onePassMQV.U (D : Domain K) (dsU : Interval D.n) (QsV : K × K) (ephemeral : ECC.KeyPair D) :
    Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← ECC.MQV.onePassU D dsU QsV ephemeral
  -- 3., 4., 5.
  KDM Z

/-- 6.2.1.4: party V. -/
def onePassMQV.V (D : Domain K) (method : ECC.Method D) (static : ECC.KeyPair D) (QsU : K × K)
    (QeU : Option (Option (Nat × Nat))) : Option (Vector Bool L) := do
  -- 1.
  let QeU ← QeU
  -- 2.
  let QeU ← method.validate QeU
  -- 3.
  let Z ← ECC.MQV.onePassV D static QsU QeU
  -- 4., 5.
  KDM Z

/-- 6.2.1.5.1. -/
def C1e2s.unilateralU (IDU IDV : Bits) (EphemPubKeyU : Bytes) (NonceV : Bits) (TextU : Bytes := []) : Bits :=
  bits KC_1_U ++ IDU ++ IDV ++ bits EphemPubKeyU ++ NonceV ++ bits TextU

/-- 6.2.1.5.2. -/
def C1e2s.unilateralV (IDU IDV : Bits) (EphemPubKeyU : Bytes) (TextV : Bytes := []) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ [] ++ bits EphemPubKeyU ++ bits TextV

/-- 6.2.1.5.3. -/
def C1e2s.bilateralV (IDU IDV : Bits) (EphemPubKeyU : Bytes) (NonceV : Bits) (TextV : Bytes := []) : Bits :=
  bits KC_2_V ++ IDV ++ IDU ++ NonceV ++ bits EphemPubKeyU ++ bits TextV

def C1e2s.bilateralU (IDU IDV : Bits) (EphemPubKeyU : Bytes) (NonceV : Bits) (TextU : Bytes := []) : Bits :=
  bits KC_2_U ++ IDU ++ IDV ++ bits EphemPubKeyU ++ NonceV ++ bits TextU

/-- 6.2.2.1: party U. -/
def dhOneFlow.U (D : FFC) (yV : GF D.p) (ephemeral : D.KeyPair) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← FFC.DH D ephemeral.x yV
  -- 3., 4., 5.
  KDM Z

/-- 6.2.2.1: party V. -/
def dhOneFlow.V (D : FFC) (method : D.Method) (xV : Interval D.q) (tU : Option Nat) : Option (Vector Bool L) := do
  -- 1.
  let tU ← tU
  -- 2.
  let tU ← method.validate tU
  -- 3.
  let Z ← FFC.DH D xV tU
  -- 4., 5.
  KDM Z

/-- 6.2.2.2: party U. -/
def onePassDH.U (D : Domain K) (QsV : K × K) (ephemeral : ECC.KeyPair D) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← ECC.CDH D ephemeral.d QsV
  -- 3., 4., 5.
  KDM Z

/-- 6.2.2.2: party V. -/
def onePassDH.V (D : Domain K) (method : ECC.Method D) (dsV : Interval D.n) (QeU : Option (Option (Nat × Nat))) :
    Option (Vector Bool L) := do
  -- 1.
  let QeU ← QeU
  -- 2.
  let QeU ← method.validate QeU
  -- 3.
  let Z ← ECC.CDH D dsV QeU
  -- 4., 6.
  KDM Z

/-- 6.2.2.3.1. -/
def C1e1s.unilateralV (IDU IDV : Bits) (EphemPubKeyU : Bytes) (TextV : Bytes := []) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ [] ++ bits EphemPubKeyU ++ bits TextV
end

section
variable (KDM : (NonceU : Bits) → KeyDerivation L)

/-- 6.3.1: party U. -/
def dhStatic.U (D : FFC) (xU : Interval D.q) (yV : GF D.p) (NonceU : Bits) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← FFC.DH D xU yV
  -- 3., 4.
  KDM NonceU Z

/-- 6.3.1: party V. -/
def dhStatic.V (D : FFC) (xV : Interval D.q) (yU : GF D.p) (NonceU : Option Bits) : Option (Vector Bool L) := do
  -- 1.
  let NonceU ← NonceU
  -- 2.
  let Z ← FFC.DH D xV yU
  -- 3., 4.
  KDM NonceU Z

/-- 6.3.2: party U. -/
def staticUnified.U (D : Domain K) (dsU : Interval D.n) (QsV : K × K) (NonceU : Bits) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← ECC.CDH D dsU QsV
  -- 3., 4., 5.
  KDM NonceU Z

/-- 6.3.2: party V. -/
def staticUnified.V (D : Domain K) (dsV : Interval D.n) (QsU : K × K) (NonceU : Option Bits) :
    Option (Vector Bool L) := do
  -- 1.
  let NonceU ← NonceU
  -- 2.
  let Z ← ECC.CDH D dsV QsU
  -- 3., 4.
  KDM NonceU Z
end

/-- 6.3.3.1. -/
def C0e2s.unilateralU (IDU IDV : Bits) (NonceU NonceV : Bits) (TextU : Bytes := []) : Bits :=
  bits KC_1_U ++ IDU ++ IDV ++ NonceU ++ NonceV ++ bits TextU

/-- 6.3.3.2. -/
def C0e2s.unilateralV (IDU IDV : Bits) (NonceU : Bits) (TextV : Bytes := []) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ [] ++ NonceU ++ bits TextV

/-- 6.3.3.3. -/
def C0e2s.bilateralV (IDU IDV : Bits) (NonceU NonceV : Bits) (TextV : Bytes := []) : Bits :=
  bits KC_2_V ++ IDV ++ IDU ++ NonceV ++ NonceU ++ bits TextV

def C0e2s.bilateralU (IDU IDV : Bits) (NonceU NonceV : Bits) (TextU : Bytes := []) : Bits :=
  bits KC_2_U ++ IDU ++ IDV ++ NonceU ++ NonceV ++ bits TextU

/-! ## 7.6 Summary of assurances -/

/-- Table 23: whether a party can obtain an assurance. `MQV` is the condition * and `nonce` the condition **. -/
inductive Assurance
  | IKA | KF | FS | K_CI | KC

def Subcategory.obtains (MQV nonce : Bool) : Subcategory → Assurance → Party → Bool
  | C2e2s, .K_CI, _ => MQV
  | C2e2s, _, _ => true
  | C2e0s, .KF, _ | C2e0s, .FS, _ => true
  | C1e2s, .KF, .V => nonce
  | C1e2s, .IKA, _ | C1e2s, .KF, .U | C1e2s, .K_CI, .U | C1e2s, .KC, _ => true
  | C1e1s, .IKA, .U | C1e1s, .KF, .U | C1e1s, .KC, .U => true
  | C0e2s, .KF, .V | C0e2s, .KC, .V => nonce
  | C0e2s, .IKA, _ | C0e2s, .KF, .U | C0e2s, .KC, .U => true
  | _, _, _ => false

/-! ## B Identifiers in the input of key derivation -/

/-- B: the identifiers of both parties are among the data input to the key-derivation method. -/
def RecommendedInput (IDU IDV input : Bits) : Prop := IDU <:+: input ∧ IDV <:+: input

end Standards.Sp80056a
