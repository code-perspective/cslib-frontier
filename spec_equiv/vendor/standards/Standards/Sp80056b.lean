import Standards.Fips186
import Standards.Sp80056a
import Standards.Sp80090b

/-!
# SP 800-56B Revision 2, Key Establishment Using Integer Factorization Cryptography (March 2019)

In the notation of 3.2, `||` is `++`, `⊕` is `^^^`, `Null` is `[]`, `GCD` and `LCM` are `gcd` and `lcm`, and
`x^k mod n` is `powMod x k n`. An indication of an error is `none`, and the status of a key pair is `true` if it is
valid. Real numbers are a type `R`, as in SP 800-90B. What section 5 shares with SP 800-56A is defined there. Steps
that destroy values have nothing to compute. Appendices B, C and D, and the lists of schemes in 8 and 9.2, come before
the sections that use them.
-/
namespace Standards.Sp80056b
open Fips186 (Test)
open Rfc8017 (Congruent Positive PublicKey octets)
open Sp80056a (Concatenation Item KC_1_U KC_1_V KC_2_U KC_2_V KeyDerivation Party)
open Sp80056c (bits)

/-! ## 3 Definitions, symbols and abbreviations -/

/-- 3.2. -/
def len (x : Nat) : Nat := x.log2 + 1

def nLen (n : Nat) : Nat := ceilDiv (len n) 8

/-- 3.2: `x⁻¹ mod n`, and `none` if it is not defined. -/
def inv (x n : Nat) : Option Nat := Fips186.inverse (x % n) n

/-- 3.2: keys, outputs and tags of a MAC are byte strings. -/
def PermittedLengths (MacKeyBits MacOutputBits MacTagBits : Nat) : Prop :=
  8 ∣ MacKeyBits ∧ 8 ∣ MacOutputBits ∧ 8 ∣ MacTagBits

theorem nLen_pos (n : Nat) : 0 < nLen n := by unfold nLen len ceilDiv; omega

theorem lt_nLen {n : Nat} (x : Fin n) : 2 ^ (8 * nLen n) > x.val := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.mul_comm .. ▸ le_ceilDiv_mul (len n) 8)
  have : n < 2 ^ len n := Nat.lt_log2_self
  unfold nLen; omega

theorem two_le_of_inv {e p q d : Nat} (h : inv e ((p - 1).lcm (q - 1)) = some d) : 2 ≤ p ∧ 2 ≤ q := by
  have : (p - 1).lcm (q - 1) ≠ 0 := fun z => by simp [inv, Fips186.inverse, z] at h
  simp at this; omega

/-! ## 4.1 Key-establishment preparations -/

/-- 4.1: the identifier of a party without a key pair, where `wanted` says whether one is desired or required. -/
def PermittedIdentifier (wanted : Bool) (ID : Bits) : Prop := wanted → ID ≠ []

/-! ## B Data conversions -/

/-- B.1. -/
def I2BS (X n : Nat) (h : 2 ^ (8 * n) > X := by bound) : Vector Byte n :=
  -- 1., 2.1., 2.2., 2.3., 3., 4.
  Sp80056a.integerToByteString X n h

/-- B.2. -/
def BS2I (S : Bytes) (_h : S ≠ [] := by bound) : Nat := Id.run do
  -- 1., 2.
  let mut X := 0
  for Sᵢ in S do
    -- 3.1.
    let Xᵢ := natOfBitsMsb (bitsMsb Sᵢ)
    -- 3.2.
    X := X * 256 + Xᵢ
  -- 4.
  return X

/-! ## C Prime-factor recovery -/

/-- C.1: the assumptions, for the prime factors `p` and `q`. -/
def probabilistic.PermittedInput (n e d : Positive) (p q : Nat) : Prop :=
  (n = p * q ∧ IsPrime p ∧ IsPrime q) ∧ Congruent (d.val * e.val) 1 ((p - 1).lcm (q - 1))

/-- C.1: the value `y` with which an iteration of step 3 goes to step 5, if it does. -/
def probabilistic.iteration (n : Positive) (t r g : Nat) : Option Nat := Id.run do
  -- 3b.
  let mut y := powMod g r n
  -- 3c.
  if y = 1 ∨ y = n - 1 then return none
  for _ in between 1 (t - 1) do
    -- 3di.
    let x := y ^ 2 % n
    -- 3dii.
    if x = 1 then return some y
    -- 3diii.
    if x = n - 1 then return none
    -- 3div.
    y := x
  -- 3e.
  let x := y ^ 2 % n
  -- 3f., 3g.
  return if x = 1 then some y else none

/-- C.1. -/
def probabilistic (n e d : Positive) (g : Nat → Fin n) : Option (Nat × Nat) := Id.run do
  -- 1.
  let m := d.val * e.val - 1
  if m % 2 = 1 then return none
  -- 2.
  let (r, t) := Sp800186.factorTwos m
  for i in between 1 100 do
    -- 3a.
    if let some y := probabilistic.iteration n t r (g i) then
      -- 5.
      let p := (y - 1).gcd n
      let q := n / p
      -- 6.
      return some (p, q)
  -- 4.
  return none

/-- C.2: assumptions 1, 4 and 5. -/
def deterministic.PermittedInput (n e d : Positive) (p q : Nat) : Prop :=
  (n = p * q ∧ IsPrime p ∧ IsPrime q ∧ p > q) ∧ d < (p - 1).lcm (q - 1) ∧
  Congruent (d.val * e.val) 1 ((p - 1).lcm (q - 1))

/-- C.2: assumptions 2 and 3. -/
def deterministic.PermittedSizes (n e p q : Nat) : Prop :=
  (p ^ 2 < 2 ^ len n ∧ q ^ 2 < 2 ^ len n ∧ len n ≥ 2048) ∧ (e % 2 = 1 ∧ 2 ^ 16 < e ∧ e < 2 ^ 256)

/-- C.2: the more general assumption that can replace 2 and 3. -/
def deterministic.PermittedExponent (n e p q : Nat) : Prop := e % 2 = 1 ∧ 1 < e ^ 2 ∧ e ^ 2 * (p + q - 1) ≤ n

/-- C.2. -/
def deterministic (n e d : Positive) : Option (Nat × Nat) :=
  -- 1.
  let a := (d.val * e.val - 1) * (n.val - 1).gcd (d.val * e.val - 1)
  -- 2.
  let m := a / n
  let r := a - m * n
  -- 3.
  let b := (n - r) / (m + 1) + 1
  if ¬m + 1 ∣ n - r ∨ b ^ 2 ≤ 4 * n then none else
  -- 4.
  let Υ := (b ^ 2 - 4 * n).sqrt
  if Υ ^ 2 ≠ b ^ 2 - 4 * n then none else
  -- 5.
  let p := (b + Υ) / 2
  let q := (b - Υ) / 2
  -- 6.
  some (p, q)

/-- C: the two methods. -/
inductive Method (n : Positive)
  | probabilistic (g : Nat → Fin n)
  | deterministic

def RecoverPrimeFactors (n e d : Positive) : Method n → Option (Nat × Nat)
  | .probabilistic g => probabilistic n e d g
  | .deterministic => deterministic n e d

/-! ## D Maximum security strength estimates -/

variable (R : Type) [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R]

section
open Sp80090b Functions
attribute [local instance] numeral

/-- D: `∛x` for positive `x`. -/
def cbrt {R : Type} [Div R] [NatCast R] [Functions R] (x : R) : R := exp2 (log2 x / 3)

/-- D. -/
def E (nBits : Nat) : R :=
  (1923 / 1000 * cbrt (nBits * ln (2 : R)) * cbrt (ln (nBits * ln (2 : R)) ^ 2) - 469 / 100) / ln (2 : R)

/-- D: the nearest multiple of 8 to `E`. -/
def estimate (nBits : Nat) : Int := 8 * ceil (E R nBits / 8 - 1 / 2)

end

/-- D: the lengths of moduli that may be used. -/
def approved (nBits : Nat) : Bool := nBits % 2 = 0 ∧ nBits ≥ 2048

/-! ## 8 and 9.2 Lists of schemes -/

/-- 8: the families and their schemes, with those of 9.2. -/
inductive Family
  | KAS1 | KAS2 | KTS_OAEP

inductive Scheme
  | KAS1_basic | KAS1_Party_V_confirmation
  | KAS2_basic | KAS2_Party_V_confirmation | KAS2_Party_U_confirmation | KAS2_bilateral_confirmation
  | KTS_OAEP_basic | KTS_OAEP_Party_V_confirmation

def Scheme.family : Scheme → Family
  | KAS1_basic | KAS1_Party_V_confirmation => .KAS1
  | KAS2_basic | KAS2_Party_V_confirmation | KAS2_Party_U_confirmation | KAS2_bilateral_confirmation => .KAS2
  | KTS_OAEP_basic | KTS_OAEP_Party_V_confirmation => .KTS_OAEP

/-- 8: the identifiers that the parties of a key-agreement scheme have. -/
def Family.PermittedIdentifiers (IDU IDV : Bits) : Family → Prop
  | KAS1 => IDV ≠ []
  | KAS2 => IDU ≠ [] ∧ IDV ≠ []
  | KTS_OAEP => True

/-- 8.2: whether the key pair of a party is used, with 8.3 and 9.2. -/
def Family.keyPair : Family → Party → Bool
  | KAS1, .V | KAS2, _ | KTS_OAEP, .V => true
  | _, _ => false

/-- 8.2: whether a party provides key confirmation, with 8.3 and 9.2. -/
def Scheme.provider : Scheme → Party → Bool
  | KAS1_Party_V_confirmation, .V | KAS2_Party_V_confirmation, .V | KAS2_Party_U_confirmation, .U
  | KAS2_bilateral_confirmation, _ | KTS_OAEP_Party_V_confirmation, .V => true
  | _, _ => false

/-! ## 5.5 Key-derivation methods -/

/-- 5.5.2.1: the nonces that party U provides. -/
def RecommendedPartyUInfo (c : Concatenation) (nonces : List Item) : Prop := nonces ⊆ c.PartyUInfo

/-! ## 5.6 Key confirmation -/

/-- 5.6.1: the values of `MacKey` in different executions of schemes. -/
def PermittedMacKeys (MacKeys : List Bits) : Prop := MacKeys.Nodup

/-- 5.6.1: whether `P` can be the provider. -/
def Family.unilateral (f : Family) (P : Party) : Bool := f.keyPair P

/-- 5.6.1. -/
def MacData (message_stringP : Vector Byte 6) (IDP IDR : Bits) (EphemDataP EphemDataR : Bytes) (TextP : Bits := [])
    (_h : IDP ≠ [] := by bound) : Bits :=
  -- 1.
  bits message_stringP ++ IDP ++ IDR ++ bits EphemDataP ++ bits EphemDataR ++ TextP

/-- 5.6.1: `IDR`, by whether the recipient owns a key pair of the scheme, whether the basic scheme has labelled it, and
whether an identifier is desired or required for key confirmation. -/
def PermittedRecipient (owner labelled wanted : Bool) (IDR : Bits) : Prop := IDR = [] → ¬owner ∧ ¬labelled ∧ ¬wanted

/-- 5.6.1: the provider and the recipient. -/
abbrev provide :=
  -- 2., 3.
  @Sp80056a.provide

abbrev receive :=
  -- 4.
  @Sp80056a.receive

/-- 5.6.2: whether both parties can be providers. -/
def Family.bilateral (f : Family) : Bool := f.keyPair .U ∧ f.keyPair .V

/-- 5.6.2, item 4: the pairs `(IDP, IDR)` in `MacDataU` and in `MacDataV`. -/
def PermittedLabels (U V : Bits × Bits) : Prop := V = U.swap

/-! ## 6.2 Criteria for RSA key pairs -/

/-- 6.2.1. -/
def inRange (e : Nat) : Bool :=
  -- 2.
  e % 2 = 1 ∧ 65537 ≤ e ∧ e < 2 ^ 256

/-- 6.2.1: `|p - q| > 2^(nBits/2 - 100)`. -/
def apart (nBits p q : Nat) : Bool := (p - q : Int).natAbs * 2 ^ 100 > 2 ^ (nBits / 2)

/-- 6.2.1: the criteria on numbers. -/
def criteria (nBits e d p q : Nat) : Bool :=
  inRange e ∧
  -- 3a.
  (2 ^ (nBits - 1) < p ^ 2 ∧ p < 2 ^ (nBits / 2)) ∧
  -- 3b.
  (2 ^ (nBits - 1) < q ^ 2 ∧ q < 2 ^ (nBits / 2)) ∧
  -- 3c.
  apart nBits p q ∧
  -- 3d.
  e.gcd ((p - 1).lcm (q - 1)) = 1 ∧
  -- 4a.
  (2 ^ (nBits / 2) < d ∧ d < (p - 1).lcm (q - 1)) ∧
  -- 4b.
  inv e ((p - 1).lcm (q - 1)) = some d

/-- 6.2.1. -/
def Valid (n e d p q : Nat) : Prop :=
  -- 1.
  (n = p * q ∧ p ≠ q ∧ (IsPrime p ∧ p % 2 = 1) ∧ (IsPrime q ∧ q % 2 = 1) ∧ len n % 2 = 0) ∧
  criteria (len n) e d p q

/-- 6.2.2. -/
structure Basic where
  -- 1.
  (n d : Positive)

structure PrimeFactor where
  -- 2.
  (p q d : Positive)

structure CRT where
  -- 3.
  (n e d p q : Positive)
  (dP dQ qInv : Nat)

inductive PrivateKey
  | basic (K : Basic)
  | primeFactor (K : PrimeFactor)
  | crt (K : CRT)

/-- 6.2.2: the product of two positive integers, and the modulus in each format. -/
def product (p q : Positive) : Positive := ⟨p * q, Nat.mul_pos p.2 q.2⟩

@[reducible] def PrivateKey.n : PrivateKey → Positive
  | basic K => K.n
  | primeFactor K => product K.p K.q
  | crt K => K.n

/-- 6.2.2: a valid key pair in each format, with the prime factors `p` and `q`. -/
def KeyPair (P : PublicKey) (p q : Nat) : PrivateKey → Prop
  | .basic K => K.n = P.n ∧ Valid P.n P.e K.d p q
  | .primeFactor K => K.p = p ∧ K.q = q ∧ Valid P.n P.e K.d p q
  | .crt K => K.n = P.n ∧ K.e = P.e ∧ K.p = p ∧ K.q = q ∧ Valid P.n P.e K.d p q ∧
    K.dP = K.d % (p - 1) ∧ K.dQ = K.d % (q - 1) ∧ inv q p = some K.qInv

/-! ## 6.3 RSA key-pair generators -/

/-- Table 2. -/
def table2 : List (Nat × Int) := [(2048, 112), (3072, 128), (4096, 152), (6144, 176), (8192, 200)]

/-- 6.3. -/
def ES (nBits : Nat) : Int :=
  match table2.lookup nBits with
  | some strength => strength
  | none => estimate R nBits

/-- 6.3: the results of successive generations of `p` and `q` as in FIPS 186. -/
abbrev Primes := Nat → IfEnds (Option (Nat × Nat))

/-- 6.4.1.1: the pair-wise consistency test, and a choice of `m` for it. -/
def consistent (P : PublicKey) (d m : Nat) (_h : 1 < m ∧ m < P.n - 1 := by bound) : Bool :=
  m = powMod (powMod m P.e P.n) d P.n

abbrev Choice := (n : Nat) → 4 ≤ n → {m : Nat // 1 < m ∧ m < n - 1}

/-- 6.3.1.1. -/
def adequate (s nBits : Nat) : Bool :=
  -- 1a.
  if ¬(112 ≤ s ∧ s ≤ 256) then false else
  -- 1b.
  if s > ES R nBits then false else true

/-- 6.3.1.1: the values after step 3. -/
structure Values where
  (e d p q : Positive)
  two_le : 2 ≤ p.val ∧ 2 ≤ q.val

/-- 6.3.1.1, entered at step 2 for the `j`-th time. -/
def rsakpg1.repeat (nBits : Nat) (e : Positive) (primes : Primes) (j : Nat) : IfEnds (Option Values) := do
  -- 2.
  let some (p, q) ← primes j | return none
  -- 3.
  match h : inv e ((p - 1).lcm (q - 1)) with
  | none => return none
  | some d =>
    have := two_le_of_inv h
    if _ : d ≤ 2 ^ (nBits / 2) then rsakpg1.repeat nBits e primes (j + 1)
    else return some ⟨e, ⟨d, by grind⟩, ⟨p, by omega⟩, ⟨q, by omega⟩, this⟩
partial_fixpoint

/-- 6.3.1.1: steps 1 to 3. -/
def rsakpg1 (s nBits e : Nat) (primes : Primes) : IfEnds (Option Values) :=
  if ¬adequate R s nBits then some none else
  -- 1c.
  if h : ¬inRange e then some none else
  rsakpg1.repeat nBits ⟨e, by simp [inRange] at h; omega⟩ primes 0

namespace Values
variable (v : Values) (m : Choice)

/-- 6.3.1.1. -/
def publicKey : PublicKey :=
  -- 4.
  ⟨product v.p v.q, v.e⟩

def passes : Bool :=
  -- 5.
  let ⟨m, _⟩ := m v.publicKey.n (Nat.mul_le_mul v.two_le.1 v.two_le.2)
  consistent v.publicKey v.d m

def basic : Option (PublicKey × Basic) :=
  if ¬v.passes m then none else
  -- 6.
  some (v.publicKey, ⟨v.publicKey.n, v.d⟩)

/-- 6.3.1.2. -/
def primeFactor : Option (PublicKey × PrimeFactor) :=
  if ¬v.passes m then none else
  -- 6.
  some (v.publicKey, ⟨v.p, v.q, v.d⟩)

/-- 6.3.1.3. -/
def crt : Option (PublicKey × CRT) := do
  -- 5a.
  let dP := v.d.val % (v.p - 1)
  -- 5b.
  let dQ := v.d.val % (v.q - 1)
  -- 5c.
  let qInv ← inv v.q v.p
  -- 6.
  if ¬v.passes m then none else
  -- 7.
  return (v.publicKey, ⟨v.publicKey.n, v.e, v.d, v.p, v.q, dP, dQ, qInv⟩)

end Values

section
variable (s nBits e : Nat) (primes : Primes) (m : Choice)

/-- 6.3.1.1. -/
def rsakpg1_basic (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × Basic)) :=
  (· >>= (·.basic m)) <$> rsakpg1 R s nBits e primes

/-- 6.3.1.2. -/
def rsakpg1_prime_factor (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × PrimeFactor)) :=
  (· >>= (·.primeFactor m)) <$> rsakpg1 R s nBits e primes

/-- 6.3.1.3. -/
def rsakpg1_crt (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × CRT)) :=
  (· >>= (·.crt m)) <$> rsakpg1 R s nBits e primes

end

/-- 6.3.2.1: the exponents that step 2 generates, where `none` is a failure of the RBG. -/
abbrev Exponents (eBits : Nat) := Nat → Option {e : Nat // e % 2 = 1 ∧ 2 ^ (eBits - 1) + 1 ≤ e ∧ e ≤ 2 ^ eBits - 1}

/-- 6.3.2.1, entered at step 2 for the `j`-th time. -/
def rsakpg2.repeat (nBits : Nat) {eBits : Nat} (RBG : Exponents eBits) (primes : (e : Nat) → Primes) (j : Nat) :
    IfEnds (Option Values) := do
  -- 2.
  let some ⟨e, _⟩ := RBG j | return none
  -- 3.
  let some (p, q) ← primes e j | return none
  -- 4.
  match h : inv e ((p - 1).lcm (q - 1)) with
  | none => rsakpg2.repeat nBits RBG primes (j + 1)
  | some d =>
    have := two_le_of_inv h
    if _ : d ≤ 2 ^ (nBits / 2) then rsakpg2.repeat nBits RBG primes (j + 1)
    else return some ⟨⟨e, by omega⟩, ⟨d, by grind⟩, ⟨p, by omega⟩, ⟨q, by omega⟩, this⟩
partial_fixpoint

/-- 6.3.2.1: steps 1 to 4. -/
def rsakpg2 (s nBits eBits : Nat) (RBG : Exponents eBits) (primes : (e : Nat) → Primes) : IfEnds (Option Values) :=
  -- 1a., 1b.
  if ¬adequate R s nBits then some none else
  -- 1c.
  if ¬(17 ≤ eBits ∧ eBits ≤ 256) then some none else
  rsakpg2.repeat nBits RBG primes 0

section
variable (s nBits eBits : Nat) (RBG : Exponents eBits) (primes : (e : Nat) → Primes) (m : Choice)

/-- 6.3.2.1. -/
def rsakpg2_basic (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × Basic)) :=
  -- 5., 6., 7.
  (· >>= (·.basic m)) <$> rsakpg2 R s nBits eBits RBG primes

/-- 6.3.2.2. -/
def rsakpg2_prime_factor (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × PrimeFactor)) :=
  -- 7.
  (· >>= (·.primeFactor m)) <$> rsakpg2 R s nBits eBits RBG primes

/-- 6.3.2.3. -/
def rsakpg2_crt (_even : nBits % 2 = 0 := by bound) : IfEnds (Option (PublicKey × CRT)) :=
  -- 6a., 6b., 6c., 7., 8.
  (· >>= (·.crt m)) <$> rsakpg2 R s nBits eBits RBG primes

end

/-! ## 6.4.1 Key-pair validation

The methods differ in steps 1c and 2 by family, and in steps 3, 4 and 7 by format. -/

/-- 6.4.1.1: revalidation by the owner, where `status` is that of a method of 6.4.1.2, 6.4.1.3 or 6.4.1.4. -/
def revalidate (P : PublicKey) (d m : Nat) (status : IfEnds Bool) (h : 1 < m ∧ m < P.n - 1 := by bound) :
    IfEnds Bool := do
  -- 1.
  if ¬consistent P d m then return false
  -- 2.
  status

/-- 6.4.1.2.1: the probability that the test in step 5 classifies `p` or `q` as prime incorrectly. -/
def PermittedError (nBits : Nat) (probability : Rat) : Prop := probability ≤ 2 ^ (-ES R nBits)

section
variable (test : Test)

/-- 6.4.1.2.1. -/
def checkLength (nBits n : Nat) : Bool :=
  -- 3b.
  if len n ≠ nBits then false else
  -- 3c.
  if ¬(0 < nBits ∧ nBits % 2 = 0) then false else true

def checkFactors (nBits e d p q : Nat) : IfEnds Bool := do
  -- 5a.
  if p ^ 2 < 2 * (2 ^ (nBits / 2 - 1)) ^ 2 ∨ p > 2 ^ (nBits / 2) - 1 then return false
  -- 5b.
  if q ^ 2 < 2 * (2 ^ (nBits / 2 - 1)) ^ 2 ∨ q > 2 ^ (nBits / 2) - 1 then return false
  -- 5c.
  if ¬apart nBits p q then return false
  -- 5d.
  if (p - 1).gcd e ≠ 1 then return false
  -- 5e.
  if (q - 1).gcd e ≠ 1 then return false
  -- 5f.
  if ¬(← test p) then return false
  -- 5g.
  if ¬(← test q) then return false
  -- 6a., 6b.
  return (2 ^ (nBits / 2) < d ∧ d < (p - 1).lcm (q - 1)) ∧ 1 = d * e % (p - 1).lcm (q - 1)

/-- 6.4.1.2.1: steps 3 to 7. -/
def Basic.check (nBits : Nat) (P : PublicKey) (K : Basic) (method : Method P.n) : IfEnds Bool := do
  -- 3a.
  if P.n ≠ K.n then return false
  if ¬checkLength nBits P.n then return false
  -- 4a., 4b.
  let some (p, q) := RecoverPrimeFactors P.n P.e K.d method | return false
  -- 4c.
  if P.n ≠ p * q then return false
  -- 7.
  checkFactors test nBits P.e K.d p q

/-- 6.4.1.2.2: steps 3 to 7. -/
def PrimeFactor.check (nBits : Nat) (P : PublicKey) (K : PrimeFactor) : IfEnds Bool := do
  -- 3a.
  if P.n.val ≠ K.p * K.q then return false
  -- 3b., 3c.
  if ¬checkLength nBits P.n then return false
  checkFactors test nBits P.e K.d K.p K.q

/-- 6.4.1.2.3: steps 3 to 8, with the exponent `e` in step 7. -/
def CRT.check (nBits e : Nat) (P : PublicKey) (K : CRT) : IfEnds Bool := do
  -- 3a.
  if P.n.val ≠ K.p * K.q ∨ P.n ≠ K.n then return false
  -- 3b., 3c.
  if ¬checkLength nBits P.n then return false
  if ¬(← checkFactors test nBits P.e K.d K.p K.q) then return false
  -- 7a., 7b., 7c.
  return (1 < K.dP ∧ K.dP < K.p - 1) ∧ (1 < K.dQ ∧ K.dQ < K.q - 1) ∧ (1 < K.qInv ∧ K.qInv < K.p) ∧
    -- 7d., 7e., 7f., 8.
    1 = K.dP * e % (K.p - 1) ∧ 1 = K.dQ * e % (K.q - 1) ∧ 1 = K.qInv * K.q % K.p

/-- 6.4.1.2.1. -/
def rsakpv1_basic (s nBits e_fixed : Nat) (P : PublicKey) (K : Basic) (method : Method P.n) : IfEnds Bool := do
  -- 1a., 1b.
  if ¬adequate R s nBits then return false
  -- 1c.
  if ¬inRange e_fixed then return false
  -- 2.
  if P.e ≠ e_fixed then return false
  K.check test nBits P method

/-- 6.4.1.2.2. -/
def rsakpv1_prime_factor (s nBits e_fixed : Nat) (P : PublicKey) (K : PrimeFactor) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  if ¬inRange e_fixed then return false
  if P.e ≠ e_fixed then return false
  K.check test nBits P

/-- 6.4.1.2.3. -/
def rsakpv1_crt (s nBits e_fixed : Nat) (P : PublicKey) (K : CRT) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  if ¬inRange e_fixed then return false
  -- 2.
  if P.e ≠ e_fixed ∨ P.e ≠ K.e then return false
  K.check test nBits e_fixed P

/-- 6.4.1.3.1. -/
def rsakpv2_basic (s nBits eBits : Nat) (P : PublicKey) (K : Basic) (method : Method P.n) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if eBits < 17 ∨ eBits > 256 then return false
  -- 2.
  if P.e.val % 2 ≠ 1 ∨ len P.e ≠ eBits then return false
  K.check test nBits P method

/-- 6.4.1.3.2. -/
def rsakpv2_prime_factor (s nBits eBits : Nat) (P : PublicKey) (K : PrimeFactor) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if eBits < 17 ∨ eBits > 256 then return false
  -- 2.
  if P.e.val % 2 ≠ 1 ∨ len P.e ≠ eBits then return false
  -- 3a., 3b., 3c.
  K.check test nBits P

/-- 6.4.1.3.3. -/
def rsakpv2_crt (s nBits eBits : Nat) (P : PublicKey) (K : CRT) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if eBits < 17 ∨ eBits > 256 then return false
  -- 2.
  if P.e ≠ K.e ∨ P.e.val % 2 ≠ 1 ∨ len P.e ≠ eBits then return false
  -- 3a., 3b., 3c., 7a., 7b., 7c., 7d., 7e., 7f., 8.
  K.check test nBits P.e P

/-- 6.4.1.4.1. -/
def basic_pkv (s nBits : Nat) (P : PublicKey) (K : Basic) (method : Method P.n) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if ¬inRange P.e then return false
  K.check test nBits P method

/-- 6.4.1.4.2. -/
def prime_factor_pkv (s nBits : Nat) (P : PublicKey) (K : PrimeFactor) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if ¬inRange P.e then return false
  -- 3a., 3b., 3c.
  K.check test nBits P

/-- 6.4.1.4.3. -/
def crt_pkv (s nBits : Nat) (P : PublicKey) (K : CRT) : IfEnds Bool := do
  if ¬adequate R s nBits then return false
  -- 1c.
  if ¬inRange P.e then return false
  -- 3a., 3b., 3c., 7a., 7b., 7c., 7d., 7e., 7f., 8.
  K.check test nBits P.e P

end

/-- 6.4.1.5, item 2: whether the owner, acting as this party, renews its assurance of possession. -/
def Scheme.renews : Scheme → (owner : Party) → Bool
  | KAS2_Party_V_confirmation, .U | KAS2_Party_U_confirmation, .V | KAS2_bilateral_confirmation, _ => true
  | _, _ => false

/-! ## 6.4.2 Assurances required by a public-key recipient -/

/-- 6.4.2.2: the length of the modulus. -/
def PermittedModulus (n : Nat) : Prop := approved (len n)

/-- 6.4.2.3.2: whether the other party obtains assurance that this party possesses its private key. -/
def Scheme.assures : Scheme → (owner : Party) → Bool
  | KAS1_Party_V_confirmation, .V | KAS2_Party_V_confirmation, .V | KAS2_Party_U_confirmation, .U
  | KAS2_bilateral_confirmation, _ | KTS_OAEP_Party_V_confirmation, .V => true
  | _, _ => false

/-! ## 7.1 Encryption and decryption primitives -/

/-- 7.1.1. -/
def RSAEP (P : PublicKey) (m : Nat) : Option (Fin P.n) :=
  -- 1.
  if ¬(1 < m ∧ m < P.n - 1) then none else
  -- 2., 3.
  some ⟨powMod m P.e P.n, Fin.isLt _⟩

/-- 7.1.2.1. -/
def Basic.RSADP (K : Basic) (c : Nat) : Option (Fin K.n) :=
  -- 1.
  if ¬(1 < c ∧ c < K.n - 1) then none else
  -- 2., 3.
  some ⟨powMod c K.d K.n, Fin.isLt _⟩

/-- 7.1.2.2. -/
def PrimeFactor.RSADP (K : PrimeFactor) (c : Nat) : Option (Fin (product K.p K.q)) :=
  -- 2.
  let n := product K.p K.q
  -- 1.
  if ¬(1 < c ∧ c < n - 1) then none else
  -- 3., 4.
  some ⟨powMod c K.d n, Fin.isLt _⟩

/-- 7.1.2.3. -/
def CRT.RSADP (K : CRT) (c : Nat) : Option (Fin K.n) :=
  -- 1.
  if ¬(1 < c ∧ c < K.n - 1) then none else
  -- 2.
  let mp := powMod c K.dP K.p
  -- 3.
  let mq := powMod c K.dQ K.q
  -- 4.
  let h := ((mp - mq) * K.qInv) mod K.p
  -- 5.
  let m := (mq + K.q.val * h.val) mod K.n
  -- 6.
  some m

/-- 7.1.2. -/
def RSADP : (K : PrivateKey) → Nat → Option (Fin K.n)
  | .basic K => K.RSADP
  | .primeFactor K => K.RSADP
  | .crt K => K.RSADP

/-! ## 7.2 Encryption and decryption operations -/

/-- 7.2.1.2, entered at step 2a with the `i`-th string. -/
def RSASVE.GENERATE.loop (n : Nat) (random : Nat → RBG (nLen n)) (i : Nat) : IfEnds (RBG (nLen n)) :=
  -- 2a.
  match random i with
  | none => some none
  | some Z =>
    have := nLen_pos n
    -- 2b.
    let z := BS2I Z
    -- 2c.
    if ¬(1 < z ∧ z < n - 1) then loop n random (i + 1) else some (some Z)
partial_fixpoint

/-- 7.2.1.2: `Z` and `C`. -/
def RSASVE.GENERATE (P : PublicKey)
    -- 1.
    (random : Nat → RBG (nLen P.n)) : IfEnds (Option (Vector Byte (nLen P.n) × Vector Byte (nLen P.n))) := do
  have := nLen_pos P.n
  let some Z ← GENERATE.loop P.n random 0 | return none
  -- 3a.
  let some c := RSAEP P (BS2I Z) | return none
  -- 3b.
  let C := I2BS c _ (lt_nLen c)
  -- 4.
  return some (Z, C)

/-- 7.2.1.3. -/
def RSASVE.RECOVER (K : PrivateKey) (C : Bytes) : Option (Vector Byte (nLen K.n)) := do
  -- 1.
  have := nLen_pos K.n
  -- 2.
  if h : C.length ≠ nLen K.n then none else
  -- 3a.
  let c := BS2I C
  -- 3b., 3c.
  let z ← RSADP K c
  -- 3d., 4.
  return I2BS z _ (lt_nLen z)

/-- 7.2.2.2: `T` after `k` passes of step 4. -/
def MGF.T (hash : Hash) (mgfSeed : Bytes) : (k : Nat) → (_ : k ≤ 2 ^ 32 := by bound) → Option (Vector Byte (hash.L * k))
  -- 3.
  | 0, _ => some #v[]
  | counter + 1, _ => do
    let T ← T hash mgfSeed counter
    -- 4a.
    let D := I2BS counter 4
    -- 4b.
    if h : ¬(mgfSeed ++ D.toList).length < hash.max then none else
    return T ++ hash (mgfSeed ++ D) (by bound)

/-- 7.2.2.2. -/
def MGF (hash : Hash) (mgfSeed : Bytes) (maskLen : Nat) : Option (Vector Byte maskLen) := do
  have : NeZero hash.L := ⟨by have := hash.sizes; omega⟩
  let max_hash_inputLen := hash.max - 1
  -- 1.
  if h : maskLen > 2 ^ 32 * hash.L then none else
  -- 2.
  if mgfSeed.length > max_hash_inputLen then none else
  let T ← MGF.T hash mgfSeed (ceilDiv maskLen hash.L) (ceilDiv_le (by omega))
  -- 5.
  return first maskLen T (by simpa [Nat.mul_comm] using le_ceilDiv_mul maskLen hash.L)

/-- 7.2.2.2: the seeds with which a party invokes the MGF during a transaction. -/
def MGF.PermittedSeeds (seeds : List Bytes) : Prop := seeds.Nodup

section
variable (H hash : Hash)

/-- 7.2.2.3. -/
def RSA_OAEP.ENCRYPT (P : PublicKey) (K A : Bytes) (mgfSeed : RBG H.L) (h : A.length < H.max := by bound) :
    Option (Vector Byte (nLen P.n)) := do
  let HLen := H.L
  -- 1.
  let nLen := nLen P.n
  -- 2a.
  let KLen := K.length
  -- 2b.
  if hK : (KLen : Int) > nLen - 2 * HLen - 2 then none else
  -- 3a.
  let HA := H A h
  -- 3b.
  let PS : Bytes := .replicate (nLen - KLen - 2 * HLen - 2) 0x00
  -- 3c.
  let DB := octets (nLen - HLen - 1) (HA.toList ++ PS ++ [0x01] ++ K)
  -- 3d.
  let mgfSeed ← mgfSeed
  -- 3e.
  let dbMask ← MGF hash mgfSeed (nLen - HLen - 1)
  -- 3f.
  let maskedDB := DB ^^^ dbMask
  -- 3g.
  let mgfSeedMask ← MGF hash maskedDB HLen
  -- 3h.
  let maskedMGFSeed := mgfSeed ^^^ mgfSeedMask
  -- 3i.
  let EM := octets nLen ([0x00] ++ maskedMGFSeed.toList ++ maskedDB.toList)
  -- 4a.
  let em := BS2I EM
  -- 4b.
  let c ← RSAEP P em
  -- 4c., 5.
  return I2BS c _ (lt_nLen c)

/-- 7.2.2.4: the conditions on the lengths. -/
abbrev RSA_OAEP.Admits (K : PrivateKey) (A : Bytes) : Prop :=
  nLen K.n ≥ 256 ∧ 2 * H.L < nLen K.n ∧ A.length < H.max

/-- 7.2.2.4. -/
def RSA_OAEP.DECRYPT (PrivKey : PrivateKey) (C A : Bytes) (h : Admits H PrivKey A := by bound) : Option Bytes := do
  let HLen := H.L
  -- 1a.
  let nLen := nLen PrivKey.n
  -- 2a.
  if hC : C.length ≠ nLen then none else
  -- 2b.
  let c := BS2I C
  -- 2c.
  if ¬(1 < c ∧ c < PrivKey.n - 1) then none else
  -- 3a.
  let em ← RSADP PrivKey c
  -- 3b.
  let EM := I2BS em nLen (lt_nLen em)
  -- 4a.
  let HA := H A h.2.2
  -- 4b.
  let Y := EM[0]
  let maskedMGFSeed' := first HLen (EM.toList.drop 1)
  let maskedDB' := octets (nLen - HLen - 1) (EM.toList.drop (1 + HLen))
  -- 4c.
  let mgfSeedMask' ← MGF hash maskedDB' HLen
  -- 4d.
  let mgfSeed' := maskedMGFSeed' ^^^ mgfSeedMask'
  -- 4e.
  let dbMask' ← MGF hash mgfSeed' (nLen - HLen - 1)
  -- 4f.
  let DB' := maskedDB' ^^^ dbMask'
  -- 4g.
  let HA' := first HLen DB'.toList
  let X := octets (nLen - 2 * HLen - 1) (DB'.toList.drop HLen)
  -- 1b., 5a.
  let mut DecryptErrorFlag := false
  -- 5b.
  if Y ≠ 0x00 then DecryptErrorFlag := true
  -- 5c.
  if HA' ≠ HA then DecryptErrorFlag := true
  -- 5d.
  let K : Option Bytes := if let 0x01 :: K := X.toList.dropWhile (· = 0x00) then some K else none
  if K.isNone then DecryptErrorFlag := true
  -- 6a.
  if DecryptErrorFlag then none else
  -- 6b.
  K

end

/-! ## 8 Key-agreement schemes

A party's result has the ciphertext that it sends, if any, and the keying material. A value from the other party is
`none` if it is not available. -/

variable {L : Nat}

section
variable (KDM : (C NV : Bytes) → KeyDerivation L)

/-- 8.2.2: party U. -/
def KAS1.U (PubKeyV : PublicKey) (random : Nat → RBG (nLen PubKeyV.n)) (NV : Option Bytes) :
    IfEnds (Option (Vector Byte (nLen PubKeyV.n) × Vector Bool L)) := do
  -- 1., 2.
  let some (Z, C) ← RSASVE.GENERATE PubKeyV random | return none
  return do
    -- 3.
    let NV ← NV
    -- 4., 5., 6.
    return (C, ← KDM C NV Z)

/-- 8.2.2: party V. -/
def KAS1.V (PrivKeyV : PrivateKey) (C NV : Bytes) : Option (Vector Bool L) := do
  -- 1., 2.
  let Z ← RSASVE.RECOVER PrivKeyV C
  -- 3., 4., 5., 6.
  KDM C NV Z

end

/-- 8.2.3.2. -/
def KAS1.MacDataV (IDU IDV : Bits) (NV C : Bytes) (TextV : Bits := []) (_h : IDV ≠ [] := by bound) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ bits NV ++ bits C ++ TextV

section
variable (KDM : (CU CV : Bytes) → KeyDerivation L)

/-- 8.3.2: party U. -/
def KAS2.U (PrivKeyU : PrivateKey) (PubKeyV : PublicKey) (random : Nat → RBG (nLen PubKeyV.n)) (CV : Option Bytes) :
    IfEnds (Option (Vector Byte (nLen PubKeyV.n) × Vector Bool L)) := do
  -- 1., 2.
  let some (ZU, CU) ← RSASVE.GENERATE PubKeyV random | return none
  return do
    -- 3.
    let CV ← CV
    -- 4.
    let ZV ← RSASVE.RECOVER PrivKeyU CV
    -- 5.
    let Z := ZU ++ ZV
    -- 6., 7., 8.
    return (CU, ← KDM CU CV Z)

/-- 8.3.2: party V. -/
def KAS2.V (PrivKeyV : PrivateKey) (PubKeyU : PublicKey) (random : Nat → RBG (nLen PubKeyU.n)) (CU : Bytes) :
    IfEnds (Option (Vector Byte (nLen PubKeyU.n) × Vector Bool L)) := do
  -- 1., 2.
  let some ZU := RSASVE.RECOVER PrivKeyV CU | return none
  -- 3., 4.
  let some (ZV, CV) ← RSASVE.GENERATE PubKeyU random | return none
  -- 5.
  let Z := ZU ++ ZV
  -- 6., 7., 8.
  return (CV, ·) <$> KDM CU CV Z

end

/-- 8.3.3.2. -/
def KAS2.unilateralV (IDU IDV : Bits) (CU CV : Bytes) (TextV : Bits := [])
    (_h : IDU ≠ [] ∧ IDV ≠ [] := by bound) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ bits CV ++ bits CU ++ TextV

/-- 8.3.3.3. -/
def KAS2.unilateralU (IDU IDV : Bits) (CU CV : Bytes) (TextU : Bits := [])
    (_h : IDU ≠ [] ∧ IDV ≠ [] := by bound) : Bits :=
  bits KC_1_U ++ IDU ++ IDV ++ bits CU ++ bits CV ++ TextU

/-- 8.3.3.4. -/
def KAS2.bilateralV (IDU IDV : Bits) (CU CV : Bytes) (TextV : Bits := [])
    (_h : IDU ≠ [] ∧ IDV ≠ [] := by bound) : Bits :=
  bits KC_2_V ++ IDV ++ IDU ++ bits CV ++ bits CU ++ TextV

def KAS2.bilateralU (IDU IDV : Bits) (CU CV : Bytes) (TextU : Bits := [])
    (_h : IDU ≠ [] ∧ IDV ≠ [] := by bound) : Bits :=
  bits KC_2_U ++ IDU ++ IDV ++ bits CU ++ bits CV ++ TextU

/-! ## 9 Key-transport schemes -/

section
variable (H hash : Hash)

/-- 9.2.3: party U. -/
def KTS_OAEP.U (PubKeyV : PublicKey) (K A : Bytes) (mgfSeed : RBG H.L) (h : A.length < H.max := by bound) :
    Option (Vector Byte (nLen PubKeyV.n)) :=
  -- 1., 2., 3.
  RSA_OAEP.ENCRYPT H hash PubKeyV K A mgfSeed

/-- 9.2.3: party V. -/
def KTS_OAEP.V (PrivKeyV : PrivateKey) (C A : Bytes) (h : RSA_OAEP.Admits H PrivKeyV A := by bound) : Option Bytes :=
  -- 1., 2., 3.
  RSA_OAEP.DECRYPT H hash PrivKeyV C A

end

/-- 9.2.4.1: the transported keying material, as key confirmation parses it. -/
def KTS_OAEP.keyingMaterial (MacKeyLen : Nat) (K : Bytes) (h : MacKeyLen ≤ K.length := by bound) :
    Vector Bool (8 * MacKeyLen + 8 * (K.length - MacKeyLen)) :=
  first _ (bits K)

/-- 9.2.4.2. -/
def KTS_OAEP.MacDataV (IDU IDV : Bits) (C : Bytes) (TextV : Bits := []) (_h : IDV ≠ [] := by bound) : Bits :=
  bits KC_1_V ++ IDV ++ IDU ++ [] ++ bits C ++ TextV

/-! ## 10.4 Summary of assurances -/

/-- 10.4. -/
inductive Assurance
  | IKA | KF | KC | K_CI | FS

/-- Table 3, and the text after it for K-CI and FS: the parties that can obtain an assurance. -/
def table3 : Family → Assurance → List Party
  | .KAS1, .IKA => [.U] | .KAS1, .KF => [.U, .V] | .KAS1, .KC => [.U]
  | .KAS2, .IKA => [.U, .V] | .KAS2, .KF => [.U, .V] | .KAS2, .KC => [.U, .V]
  | .KTS_OAEP, .IKA => [.U] | .KTS_OAEP, .KF => [.U] | .KTS_OAEP, .KC => [.U]
  | .KAS2, .K_CI => [.U, .V] | _, .K_CI => []
  | _, .FS => []

end Standards.Sp80056b
