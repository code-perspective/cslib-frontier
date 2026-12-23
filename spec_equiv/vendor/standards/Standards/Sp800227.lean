import Standards.Fips203.Fast
import Standards.Sp800133
import Standards.Sp80038d.Fast
import Standards.Sp80056b

/-!
# SP 800-227, Recommendations for Key-Encapsulation Mechanisms (September 2025)

The letter Π is written `π`, and `‖` is `++`. The randomness of an algorithm is its last argument, as in Equations 4
and 5. A protocol is a function for each turn of a party, from what the party holds and receives to what it sends
and keeps, and a function `run` for the whole exchange over a channel that changes nothing. 3.3 and Appendix C.1
stand before the clauses that use them, and the key agreement of 2.2 after Figure 4, which it uses.
-/
namespace Standards.Sp800227
open Sp80056c Sp800108
set_option exponentiation.threshold 2040

/-- 3.3: the result of an algorithm that can fail or abort, which is `failure`, or never end. -/
abbrev Result := OptionT IfEnds

/-- 3.3: the result of an algorithm that always ends and gives `none` if it fails. -/
def Result.ofOption {α : Type} (x : Option α) : Result α := OptionT.mk (some x)

/-! ## 2 Overview of key-encapsulation mechanisms -/

/-- Definition 1: with the types of `ek`, `dk`, `c` and `K`, and of the randomness `r` and `s`. -/
structure KEM where
  -- 1.
  ParamSets : Type
  (EK DK CT K R S : ParamSets → Type)
  -- 2.
  KeyGen : (p : ParamSets) → R p → Result (EK p × DK p)
  -- 3.
  Encaps : (p : ParamSets) → EK p → S p → Result (K p × CT p)
  -- 4.
  Decaps : (p : ParamSets) → DK p → CT p → Result (K p)

/-- Definition 2: the experiment, which gives `K` and `K′`. -/
def correctness (π : KEM) (p : π.ParamSets) (r : π.R p) (s : π.S p) : Result (π.K p × π.K p) := do
  -- 1.
  let (ek, dk) ← π.KeyGen p r
  -- 2.
  let (K, c) ← π.Encaps p ek s
  -- 3.
  let K' ← π.Decaps p dk c
  return (K, K')

/-- Example 1. -/
@[reducible] def DoNotUse : KEM where
  ParamSets := Unit
  EK _ := Bits
  DK _ := Bits
  CT _ := Bits
  K _ := Bits
  R _ := Bits
  S _ := Bits
  KeyGen _ r := return (r, r)
  Encaps _ _ s := return (s, s)
  Decaps _ _ c := return c

/-- Example 2: a PKE scheme, with plaintexts of type `M`. -/
structure PKE where
  ParamSets : Type
  (EK DK M CT R S : ParamSets → Type)
  KeyGen : (p : ParamSets) → R p → Result (EK p × DK p)
  Encrypt : (p : ParamSets) → EK p → M p → S p → Result (CT p)
  Decrypt : (p : ParamSets) → DK p → CT p → Result (M p)

/-- Example 2: `s'` is the randomness of encryption. -/
@[reducible] def KEMfromPKE (PKE : PKE) : KEM where
  ParamSets := PKE.ParamSets
  EK := PKE.EK
  DK := PKE.DK
  CT := PKE.CT
  K := PKE.M
  R := PKE.R
  S p := PKE.M p × PKE.S p
  KeyGen := PKE.KeyGen
  Encaps p ek := fun (s, s') => do return (s, ← PKE.Encrypt p ek s s')
  Decaps p dk c := PKE.Decrypt p dk c

section
variable (π : KEM) (p : π.ParamSets)

/-- Figure 2: whether the adversary `A` wins. -/
def IND_CPA (A : π.EK p → π.CT p → π.K p → Result Bool) (r : π.R p) (s : π.S p) (K₁ : π.K p) (b : Bool) :
    Result Bool := do
  let (ek, _) ← π.KeyGen p r
  let (K₀, c) ← π.Encaps p ek s
  let b' ← A ek c (if b then K₁ else K₀)
  return b = b'

/-- Figure 3: the oracle refuses the ciphertext `c`. -/
def IND_CCA [DecidableEq (π.CT p)] (A : π.EK p → π.CT p → π.K p → (π.CT p → Result (π.K p)) → Result Bool)
    (r : π.R p) (s : π.S p) (K₁ : π.K p) (b : Bool) : Result Bool := do
  let (ek, dk) ← π.KeyGen p r
  let (K₀, c) ← π.Encaps p ek s
  let b' ← A ek c (if b then K₁ else K₀) fun c' => if c' = c then failure else π.Decaps p dk c'
  return b = b'

/-! ## 3 Requirements for secure KEM implementations -/

/-- 3.1: the security strengths of the cryptographic elements, and the one required for the parameter set. -/
def PermittedElements (elements : List Nat) (required : Nat) : Prop := ∀ s ∈ elements, required ≤ s

/-- 3.1: the security strengths of the selected parameter set and of the application. -/
def RecommendedParameterSet (selected desired : Nat) : Prop := desired ≤ selected

/-! ## 4 Using KEMs securely in applications -/

/-- Figure 4. -/
def Figure4.run
    -- 1.
    (r : π.R p) (s : π.S p) : Result (π.K p × π.K p) := do
  -- 2.
  let (ekA, dkA) ← π.KeyGen p r
  -- 3.
  let (KB, cB) ← π.Encaps p ekA s
  -- 4.
  let KA ← π.Decaps p dkA cB
  -- 5.
  return (KA, KB)

/-- 2.2: key agreement from any KEM. Each party generates a key pair and encapsulates to that of the other. The
results are those of Alice and of Bob. -/
def KeyAgreement.run {Key : Type} (KDM : π.K p → π.K p → Result Key) (rA rB : π.R p) (sA sB : π.S p) :
    Result (Key × Key) := do
  let (KA, KB) ← Figure4.run π p rA sB
  let (KB', KA') ← Figure4.run π p rB sA
  return (← KDM KA KA', ← KDM KB KB')

end

/-- 4.2: the encapsulation keys of the ephemeral key pairs, one for each execution of key establishment. -/
def PermittedEphemeral (ek : List Bits) : Prop := ek.Nodup

/-- 4.3: `K` truncated to `ℓ` bits. -/
def truncate (K : Bits) (ℓ : Nat) (h : ℓ ≤ K.length := by bound) : Vector Bool ℓ := first ℓ K

/-- 4.3: `K` parsed into segments of the given lengths. -/
def parse (K : Bits) : (lengths : List Nat) → (h : lengths.sum ≤ K.length := by bound) → List Bits
  | [], _ => []
  | ℓ :: lengths, _ => truncate K ℓ :: parse (K.drop ℓ) lengths

/-- 4.3: the security strength of a key of `ℓ` bits that is derived from a key of strength `s`. -/
def strength (s ℓ : Nat) : (KDM : Option Nat) → Nat
  | none => min s ℓ
  | some KDM => min (min s ℓ) KDM

/-- Table 1: a MAC algorithm with keys of `μ` bits, and the security strengths `s` that it supports with them. It
fails on data of a length that it does not take. -/
structure MACAlgorithm (μ : Nat) where
  MacOutputBits : Nat
  supports : (s : Nat) → Bool
  MAC : (KC_Key : Vector Bool μ) → (MAC_Data : Bits) → Result (Vector Bool MacOutputBits)

section
variable {μ ℓ : Nat}

/-- Table 1: the hash functions of the rows for HMAC. -/
def HMAC.hashes : List ApprovedHash := [SHA_256, SHA_512_256, SHA_384, SHA_512, SHA3_256, SHA3_384, SHA3_512]

/-- Table 1. -/
def HMAC (hash : ApprovedHash) (h : hash ∈ HMAC.hashes ∧ μ ≤ 512 := by bound) : MACAlgorithm μ where
  MacOutputBits := 8 * hash.L
  supports s := s ≤ μ && 128 ≤ s && s ≤ 256
  MAC KC_Key MAC_Data :=
    have : μ < 2 ^ hash.B := (by have : ∀ H ∈ HMAC.hashes, 512 < 2 ^ H.B := by decide
                                 have := this hash h.1; omega)
    if _ : MAC_Data.length < (HMAC_hash hash).max then return (HMAC_hash hash).PRF ⟨KC_Key, by bound⟩ MAC_Data
    else failure

/-- Table 1: with the customization string `S`. -/
def KMAC (v : Variant) (MacOutputBits : Nat) (S : Bits)
    (h : MacOutputBits ≤ 2 ^ 2040 - 1 ∧ μ ≤ 512 ∧ S.length < 2 ^ 2040 := by bound) : MACAlgorithm μ where
  MacOutputBits := MacOutputBits
  supports s := s ≤ μ && match v with | .KMAC128 => s = 128 | .KMAC256 => 128 ≤ s && s ≤ 256
  MAC KC_Key MAC_Data :=
    return regrouped (v.KMAC (regroup KC_Key) · MacOutputBits (regroup S) (by simp; omega)) MAC_Data

/-- Table 1: AES with a key of `n` bytes, on blocks of bits. -/
def CIPH {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (K : Vector Bool (8 * n)) :
    Vector Bool 128 → Vector Bool 128 :=
  onBits (n := 16) (AES · (bytesOfBitsMsb K))

/-- Table 1. -/
def CMAC {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) : MACAlgorithm (8 * n) where
  MacOutputBits := 128
  supports s := 128 ≤ s && s ≤ 8 * n
  MAC KC_Key MAC_Data := return Sp80038b.CMAC (CIPH AES KC_Key) MAC_Data 128

def AES_128_CMAC := CMAC Fips197.AES_128
def AES_192_CMAC := CMAC Fips197.AES_192
def AES_256_CMAC := CMAC Fips197.AES_256

/-- Table 1: with the lengths `L` that the implementation supports and the initialization vector `IV`. -/
def GMAC {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) (L : Sp80038d.Supported) (IV : Bits) :
    MACAlgorithm (8 * n) where
  MacOutputBits := 128
  supports s := 128 ≤ s && s ≤ 8 * n
  MAC KC_Key MAC_Data :=
    have : Sp80038d.TagLength 128 := ⟨by decide⟩
    if h : _ then return Sp80038d.GMAC (CIPH AES KC_Key) L 128 IV MAC_Data h else failure

def AES_128_GMAC := GMAC Fips197.AES_128
def AES_192_GMAC := GMAC Fips197.AES_192
def AES_256_GMAC := GMAC Fips197.AES_256

/-- C.1: the agreed MAC algorithm and length of a tag. -/
structure Tagging (μ : Nat) extends MACAlgorithm μ where
  MacTagBits : Nat
  range : 64 ≤ MacTagBits ∧ MacTagBits ≤ MacOutputBits

/-- C.1. -/
def Tagging.MacTag (A : Tagging μ) (KC_Key : Vector Bool μ) (MAC_Data : Bits) : Result (Vector Bool A.MacTagBits) := do
  have := A.range
  -- 1.
  let MacOutput ← A.MAC KC_Key MAC_Data
  -- 2.
  return first A.MacTagBits MacOutput

/-- C.1: verification of a received tag. -/
def Tagging.Ver (A : Tagging μ) (KC_Key : Vector Bool μ) (MAC_Data MacTag : Bits) : Result Bool := do
  let MacTag' ← A.MacTag KC_Key MAC_Data
  return MacTag'.toList = MacTag

/-- 4.4.1. -/
inductive KC_Step_Label
  | KC_1_E | KC_2_E | KC_1_D | KC_2_D

def KC_Step_Label.string : KC_Step_Label → Vector Byte 6
  | KC_1_E => #v[0x4B, 0x43, 0x5F, 0x31, 0x5F, 0x45]
  | KC_2_E => #v[0x4B, 0x43, 0x5F, 0x32, 0x5F, 0x45]
  | KC_1_D => #v[0x4B, 0x43, 0x5F, 0x31, 0x5F, 0x44]
  | KC_2_D => #v[0x4B, 0x43, 0x5F, 0x32, 0x5F, 0x44]

/-- 4.4: the label of the message that follows in bilateral key confirmation, where the parties swap roles. -/
def KC_Step_Label.next : KC_Step_Label → Option KC_Step_Label
  | KC_1_E => some KC_2_D
  | KC_1_D => some KC_2_E
  | KC_2_E | KC_2_D => none

/-- 4.4.1. -/
def MAC_Data (label : KC_Step_Label) (ID_P ID_R Eph_P Eph_R Extra_P Extra_R : Bits) : Bits :=
  bits label.string ++ ID_P ++ ID_R ++ Eph_P ++ Eph_R ++ Extra_P ++ Extra_R

/-- 4.4.1: the ephemeral data of the decapsulator. A nonce is given if `ek` is static, and `s` is the targeted
security strength. -/
def Eph_D (s : Nat) (ek : Bits) : (nonce : Option {nonce : Bits // s ≤ nonce.length}) → Bits
  | none => ek
  | some nonce => nonce

/-- 4.4.1: `MAC_Data` from the data of the encapsulator, whose ephemeral data is the ciphertext `c`, and of the
decapsulator. The label names the provider. -/
def MAC_Data.byRole (label : KC_Step_Label) (ID_E ID_D c Eph_D Extra_E Extra_D : Bits) : Bits :=
  match label with
  | .KC_1_E | .KC_2_E => MAC_Data label ID_E ID_D c Eph_D Extra_E Extra_D
  | .KC_1_D | .KC_2_D => MAC_Data label ID_D ID_E Eph_D c Extra_D Extra_E

/-- 4.4.1: the MAC algorithm and a `KC_Key` of strength `key` (4.3) reach the desired security strength. -/
def PermittedMAC (A : MACAlgorithm μ) (key desired : Nat) : Prop :=
  (∃ s ≤ μ, desired ≤ s ∧ A.supports s) ∧ desired ≤ key

/-- 4.4.2: `KC_Key` and `Data_Key`, from the derived keying material or the shared secret key. -/
def split (X : Vector Bool (μ + ℓ)) : Vector Bool μ × Vector Bool ℓ := (first μ X, first ℓ (X.toList.drop μ))

/-- 4.4.2: `others` holds the keys that are used for other purposes than key confirmation. -/
def PermittedKC_Key (KC_Key : Bits) (others : List Bits) : Prop := KC_Key ∉ others

end

/-- 4.4.3: the bit string that stands for a key or ciphertext where the text concatenates it. -/
class BitString (α : Type) where
  str : α → Bits

export BitString (str)

instance : BitString Bits := ⟨id⟩
instance : BitString Bytes := ⟨bits⟩
instance {n : Nat} : BitString (Vector Bool n) := ⟨Vector.toList⟩
instance {n : Nat} : BitString (Vector Byte n) := ⟨fun x => bits x⟩

namespace Figure5
variable (π : KEM) (p : π.ParamSets) [BitString (π.EK p)] [BitString (π.CT p)] {μ ℓ : Nat}
  (KDF : π.K p → Result (Vector Bool (μ + ℓ))) (A : Tagging μ)

/-- Figure 5: Bob sends `c` and `t` and keeps `KB1`. -/
def Bob (IDB ExtraB : Bits) (ek : π.EK p) (IDA ExtraA : Bits) (s : π.S p) :
    Result (π.CT p × Vector Bool A.MacTagBits × Vector Bool ℓ) := do
  -- 2.
  let (KB0, c) ← π.Encaps p ek s
  let (KBkc, KB1) := split (← KDF KB0)
  -- 3.
  let t ← A.MacTag KBkc (MAC_Data .KC_1_E IDB IDA (str c) (str ek) ExtraB ExtraA)
  return (c, t, KB1)

/-- Figure 5. -/
def Alice (ek : π.EK p) (dk : π.DK p) (IDA ExtraA : Bits) (c : π.CT p) (t IDB ExtraB : Bits) :
    Result (Vector Bool ℓ) := do
  -- 4.
  let KA0 ← π.Decaps p dk c
  let (KAkc, KA1) := split (← KDF KA0)
  -- 5.
  if !(← A.Ver KAkc (MAC_Data .KC_1_E IDB IDA (str c) (str ek) ExtraB ExtraA) t) then failure
  return KA1

/-- Figure 5. -/
def run (IDA ExtraA IDB ExtraB : Bits) (r : π.R p) (s : π.S p) : Result (Vector Bool ℓ × Vector Bool ℓ) := do
  -- 1.
  let (ek, dk) ← π.KeyGen p r
  let (c, t, KB1) ← Bob π p KDF A IDB ExtraB ek IDA ExtraA s
  let KA1 ← Alice π p KDF A ek dk IDA ExtraA c t IDB ExtraB
  -- 6.
  return (KA1, KB1)

/-- 4.4.3: `MAC_Data` of the additional round, in which Alice is the provider. -/
def MAC_Data₂ (ek : π.EK p) (c : π.CT p) (IDA ExtraA IDB ExtraB : Bits) : Bits :=
  MAC_Data .KC_2_D IDA IDB (str ek) (str c) ExtraA ExtraB

end Figure5

/-- 4.5: a symmetric encryption scheme with keys of type `K`, also called Ξ (5.2.1). -/
structure Sym (K : Type) where
  (M CT S : Type)
  Enc : K → M → S → Result CT
  Dec : K → CT → Result M

namespace Figure6
variable (π : KEM) (p : π.ParamSets) (Sym : Sym (π.K p)) {ID Digest : Type} [DecidableEq Digest]
  (H : Sym.M → Result Digest) (CertGen : π.EK p → ID → Result Sym.M)

/-- Figure 6: the CA sends `c` and `ccert`, and keeps `cert` and `HB`. -/
def Bob₁ (ek : π.EK p) (IDAlice : ID) (s : π.S p) (s' : Sym.S) : Result ((π.CT p × Sym.CT) × Sym.M × Digest) := do
  -- 2.
  let (K, c) ← π.Encaps p ek s
  let cert ← CertGen ek IDAlice
  let HB ← H cert
  let ccert ← Sym.Enc K cert s'
  return ((c, ccert), cert, HB)

/-- Figure 6. -/
def Alice (dk : π.DK p) (c : π.CT p) (ccert : Sym.CT) : Result Digest := do
  -- 3.
  let KA ← π.Decaps p dk c
  let cert' ← Sym.Dec KA ccert
  H cert'

/-- Figure 6: the certificate that the CA publishes. -/
def Bob₂ {Cert : Type} (cert : Cert) (HB HA : Digest) : Result Cert := do
  if HA ≠ HB then failure
  -- 4.
  return cert

/-- Figure 6. -/
def run
    -- 1.
    (ek : π.EK p) (dk : π.DK p) (IDAlice : ID) (s : π.S p) (s' : Sym.S) : Result Sym.M := do
  let ((c, ccert), cert, HB) ← Bob₁ π p Sym H CertGen ek IDAlice s s'
  let HA ← Alice π p Sym H dk c ccert
  Bob₂ cert HB HA

end Figure6

/-- 4.6.1: a composite key or ciphertext is a pair, and its bit string is the concatenation. -/
instance {α β : Type} [BitString α] [BitString β] : BitString (α × β) := ⟨fun (x, y) => str x ++ str y⟩

namespace Composite
variable (π₁ π₂ : KEM)

/-- 4.6.1: the choices. -/
structure Choice where
  -- 1.
  chosen : π₁.ParamSets × π₂.ParamSets → Prop
  -- 2.
  K : Subtype chosen → Type
  KeyCombine : (p : Subtype chosen) → π₁.K p.1.1 → π₂.K p.1.2 → π₁.CT p.1.1 → π₂.CT p.1.2 →
    π₁.EK p.1.1 → π₂.EK p.1.2 → Result (K p)

variable {π₁ π₂} (C : Choice π₁ π₂) (p : Subtype C.chosen)

/-- 4.6.1. -/
abbrev EK := π₁.EK p.1.1 × π₂.EK p.1.2
abbrev DK := π₁.DK p.1.1 × π₂.DK p.1.2
abbrev CT := π₁.CT p.1.1 × π₂.CT p.1.2

/-- 4.6.1. -/
def KeyGen (r : π₁.R p.1.1 × π₂.R p.1.2) : Result (EK C p × DK C p) := do
  -- 3.1.
  let (ek₁, dk₁) ← π₁.KeyGen p.1.1 r.1
  -- 3.2.
  let (ek₂, dk₂) ← π₂.KeyGen p.1.2 r.2
  -- 3.3., 3.4.
  return ((ek₁, ek₂), (dk₁, dk₂))

/-- 4.6.1. -/
def Encaps (ek : EK C p) (s : π₁.S p.1.1 × π₂.S p.1.2) : Result (C.K p × CT C p) := do
  let (ek₁, ek₂) := ek
  -- 4.1.
  let (K₁, c₁) ← π₁.Encaps p.1.1 ek₁ s.1
  -- 4.2.
  let (K₂, c₂) ← π₂.Encaps p.1.2 ek₂ s.2
  -- 4.3.
  let K ← C.KeyCombine p K₁ K₂ c₁ c₂ ek₁ ek₂
  -- 4.4.
  return (K, (c₁, c₂))

/-- 4.6.1: `ek` is the copy that the decapsulating party retains. -/
def Decaps (dk : DK C p) (c : CT C p) (ek : EK C p) : Result (C.K p) := do
  let ((dk₁, dk₂), (c₁, c₂), (ek₁, ek₂)) := (dk, c, ek)
  -- 5.1.
  let K₁' ← π₁.Decaps p.1.1 dk₁ c₁
  -- 5.2.
  let K₂' ← π₂.Decaps p.1.2 dk₂ c₂
  -- 5.3.
  C.KeyCombine p K₁' K₂' c₁ c₂ ek₁ ek₂

/-- 4.6.1: `C[Π₁, Π₂]` as a KEM, whose decapsulation key holds that copy. -/
@[reducible] def kem : KEM where
  ParamSets := Subtype C.chosen
  EK := EK C
  DK p := DK C p × EK C p
  CT := CT C
  K := C.K
  R p := π₁.R p.1.1 × π₂.R p.1.2
  S p := π₁.S p.1.1 × π₂.S p.1.2
  KeyGen p r := do let (ek, dk) ← KeyGen C p r; return (ek, (dk, ek))
  Encaps := Encaps C
  Decaps p := fun (dk, ek) c => Decaps C p dk c ek

end Composite

/-- Equation 14: `KDM` holds `OtherInput`, and `encode` is the interpretation of a list of inputs. -/
def combine {K : Type} (KDM : (Z : Bytes) → Option K) (encode : List Bytes → Bytes) (S : List Bytes)
    (_h : S.length > 1 := by bound) : Option K :=
  KDM (encode S)

/-- Equation 15: it fails if `H` does not take the encoded input. -/
def KeyCombine (H : ApprovedHash) (encode : List Bits → Bits) (K₁ K₂ c₁ c₂ ek₁ ek₂ domain_sep : Bits) :
    Result (Vector Bool (8 * H.L)) :=
  let x := encode [K₁, K₂, c₁, c₂, ek₁, ek₂, domain_sep]
  if h : ∀ m ∈ H.limit, x.length ≤ m then return H.hash x h else failure

namespace Composite.Choice
variable {π₁ π₂ : KEM} (chosen : π₁.ParamSets × π₂.ParamSets → Prop)

/-- Equation 15: the choices of 4.6.1 with this key combiner. -/
@[reducible] def hashed [∀ p, BitString (π₁.K p)] [∀ p, BitString (π₁.CT p)] [∀ p, BitString (π₁.EK p)]
    [∀ p, BitString (π₂.K p)] [∀ p, BitString (π₂.CT p)] [∀ p, BitString (π₂.EK p)]
    (H : ApprovedHash) (encode : List Bits → Bits) (domain_sep : Subtype chosen → Bits) : Choice π₁ π₂ where
  chosen := chosen
  K _ := Vector Bool (8 * H.L)
  KeyCombine p K₁ K₂ c₁ c₂ ek₁ ek₂ :=
    Sp800227.KeyCombine H encode (str K₁) (str K₂) (str c₁) (str c₂) (str ek₁) (str ek₂) (domain_sep p)

/-- Equation 16. -/
@[reducible] def keysOnly {K : Type} (KDF : (p : Subtype chosen) → π₁.K p.1.1 → π₂.K p.1.2 → Result K) :
    Choice π₁ π₂ where
  chosen := chosen
  K _ := K
  KeyCombine p K₁ K₂ _ _ _ _ := KDF p K₁ K₂

end Composite.Choice

/-- 4.6.2: the concatenation of SP 800-133, 6.3, passed through a KDF before use, as the text recommends. -/
def concatenated {K : Type} (KDF : Bits → Option K) (keys : List Bits) (h : keys.length ≥ 2 := by bound) : Option K :=
  KDF (Sp800133.concatenation keys _ ⟨h, rfl⟩)

/-- 4.6.3: the values of `domain_sep`, one for each composite scheme. -/
def RecommendedSeparators (domain_sep : List Bits) : Prop := domain_sep.Nodup

/-! ## 5 Examples -/

section
open Sp80056a (ECC.KeyPair ECC.Method KeyDerivation Returned len table24 onePassDH.U onePassDH.V)

/-- 5.1.1: the form of the randomness chooses one of the two methods in 5.6.1.2 of SP 800-56A. -/
abbrev ECDH.Random {K : Fq} (D : Domain K) := Returned (len D.n + 64) ⊕ (Nat → Returned (len D.n))

def ECDH.generate {K : Fq} (D : Domain K) (s : Nat) : Random D → Result (ECC.KeyPair D)
  | .inl r => .ofOption (Sp80056a.ECC.extraRandomBits D s r)
  | .inr r => OptionT.mk (Sp80056a.ECC.testingCandidates D s r)

/-- 5.1.1: with the agreed key-derivation method, whose other input may contain `Q_e,U`, and the method by which
party V validates `Q_e,U`. -/
@[reducible] def ECDH_KEM {L : Nat} (KDM : (QeU : Option (Nat × Nat)) → KeyDerivation L)
    (method : (p : {row // row ∈ table24}) → ECC.Method p.1.1.2) : KEM where
  ParamSets := {row // row ∈ table24}
  EK _ := Option (Nat × Nat)
  DK p := Sec1.Interval p.1.1.2.n
  CT _ := Option (Nat × Nat)
  K _ := Vector Bool L
  R p := ECDH.Random p.1.1.2
  S p := ECDH.Random p.1.1.2
  KeyGen p r := do
    let static ← ECDH.generate p.1.1.2 p.1.2 r
    return (Point.val (some static.Q), static.d)
  Encaps p QsV s := do
    let ephemeral ← ECDH.generate p.1.1.2 p.1.2 s
    let QeU := Point.val (some ephemeral.Q)
    let QsV ← .ofOption (Sp80056a.ECC.fullValidation p.1.1.2 QsV)
    return (← .ofOption (onePassDH.U (KDM QeU) p.1.1.2 QsV ephemeral), QeU)
  Decaps p dsV QeU := .ofOption (onePassDH.V (KDM QeU) p.1.1.2 (method p) dsV (some QeU))

end

section
open Sp80056b
variable (R : Type) [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R] (s : Nat)

/-- 5.1.2: the format of the private key chooses one of the three generators in 6.3.1 of SP 800-56B. -/
inductive RSASVE.Format
  | basic | primeFactor | crt

def RSASVE.generate (nBits e : Nat) (primes : Primes) (m : Choice) (even : nBits % 2 = 0) :
    Format → Result (Rfc8017.PublicKey × PrivateKey)
  | .basic => Prod.map id .basic <$> OptionT.mk (rsakpg1_basic R s nBits e primes m)
  | .primeFactor => Prod.map id .primeFactor <$> OptionT.mk (rsakpg1_prime_factor R s nBits e primes m)
  | .crt => Prod.map id .crt <$> OptionT.mk (rsakpg1_crt R s nBits e primes m)

/-- 5.1.2: with the agreed key-derivation method, whose other input may contain `C`. A parameter set is a row of
Table 2 of SP 800-56B with `e`. -/
@[reducible] def RSASVE_KEM (format : RSASVE.Format) {L : Nat} (KDM : (C : Bytes) → Sp80056a.KeyDerivation L) :
    KEM where
  -- 1.
  ParamSets := {row // row ∈ table2} × Nat
  EK _ := Rfc8017.PublicKey
  DK _ := PrivateKey
  CT _ := Bytes
  K _ := Vector Bool L
  R _ := Primes × Choice
  S _ := (nLen : Nat) → Nat → RBG nLen
  -- 2.
  KeyGen := fun (⟨(nBits, _), h⟩, e) (primes, m) =>
    RSASVE.generate R s nBits e primes m (by simp [table2] at h; omega) format
  -- 3.
  Encaps _ ek random := do
    let (Z, C) ← OptionT.mk (RSASVE.GENERATE ek (random _))
    return (← .ofOption (KDM C Z), C)
  -- 4.
  Decaps _ dk C := do
    let Z ← .ofOption (RSASVE.RECOVER dk C)
    .ofOption (KDM C Z)

end

open Fips203 in
/-- 5.1.3. -/
@[reducible] def ML_KEM : KEM where
  ParamSets := {P : ParameterSet // P ∈ [ML_KEM_512, ML_KEM_768, ML_KEM_1024]}
  EK p := 𝔹 (384 * p.1.k + 32)
  DK p := 𝔹 (768 * p.1.k + 96)
  CT p := 𝔹 (32 * (p.1.du * p.1.k + p.1.dv))
  K _ := 𝔹 32
  R _ := RBG 32 × RBG 32
  S _ := RBG 32
  KeyGen p := fun (d, z) => OptionT.mk (ML_KEM.KeyGen (P := p) d z)
  Encaps p ek m := if h : _ then OptionT.mk (ML_KEM.Encaps (P := p) ek m h) else failure
  Decaps p dk c := if h : _ then OptionT.lift (ML_KEM.Decaps (P := p) dk c h) else failure

/-- 5.2.1. -/
@[reducible] def KD_PKE (π : KEM) (Ξ : (p : π.ParamSets) → Sym (π.K p)) : PKE where
  ParamSets := π.ParamSets
  EK := π.EK
  DK := π.DK
  M p := (Ξ p).M
  CT p := π.CT p × (Ξ p).CT
  R := π.R
  S p := π.S p × (Ξ p).S
  KeyGen := π.KeyGen
  Encrypt p ek m := fun (s, s') => do
    -- 1.
    let (K, cπ) ← π.Encaps p ek s
    -- 2.
    let cΞ ← (Ξ p).Enc K m s'
    -- 3.
    return (cπ, cΞ)
  Decrypt p dk := fun (cπ, cΞ) => do
    -- 1.
    let K' ← π.Decaps p dk cπ
    -- 2.
    (Ξ p).Dec K' cΞ

/-- Figure 7: the message that Alice obtains. -/
def Figure7.run (π : KEM) (p : π.ParamSets) (Ξ : Sym (π.K p)) (m : Ξ.M) (r : π.R p) (s : π.S p) (s' : Ξ.S) :
    Result Ξ.M := do
  let (ek, dk) ← π.KeyGen p r
  let (K, cπ) ← π.Encaps p ek s
  let cΞ ← Ξ.Enc K m s'
  let K' ← π.Decaps p dk cπ
  Ξ.Dec K' cΞ

/-- 5.2.2: certificates for public keys of type `Key`. -/
structure Certificates (Key : Type) where
  Cert : Type
  valid : Cert → Bool
  key : Cert → Key

namespace Figure8
variable (π : KEM) (p : π.ParamSets) (C : Certificates (π.EK p)) {Tag : Type}
  (MAC : π.K p → π.CT p → Result Tag) (Ver : π.K p → π.CT p → Tag → Result Bool)

/-- Figure 8: Bob keeps `KB` and sends `c`. -/
def Bob₁ (cert : C.Cert) (s : π.S p) : Result (π.K p × π.CT p) := do
  -- 2.
  if !C.valid cert then failure
  π.Encaps p (C.key cert) s

/-- Figure 8: Alice keeps `KA` and sends `t`. -/
def Alice (dk : π.DK p) (c : π.CT p) : Result (π.K p × Tag) := do
  -- 3.
  let KA ← π.Decaps p dk c
  -- 4.
  let t ← MAC KA c
  return (KA, t)

/-- Figure 8. -/
def Bob₂ (KB : π.K p) (c : π.CT p) (t : Tag) : Result (π.K p) := do
  if !(← Ver KB c t) then failure
  return KB

/-- Figure 8. -/
def run
    -- 1.
    (dk : π.DK p) (cert : C.Cert) (s : π.S p) : Result (π.K p × π.K p) := do
  let (KB, c) ← Bob₁ π p C cert s
  let (KA, t) ← Alice π p MAC dk c
  -- 5.
  return (KA, ← Bob₂ π p Ver KB c t)

end Figure8

/-- 5.2.3: a digital signature scheme Σ with verification keys of type `VK`, for messages of type `M`. -/
structure Signatures (VK M : Type) where
  (SK Signature S : Type)
  Sign : SK → M → S → Result Signature
  Ver : VK → Signature → M → Result Bool

namespace Figure9
variable (π : KEM) (p : π.ParamSets) {VK K' K'' : Type} (C : Certificates VK)

/-- 5.2.3: `ekA`, `p`, `vkB`, `cB` and the certificate. -/
abbrev Transcript := π.EK p × π.ParamSets × VK × π.CT p × C.Cert

variable (Sig : Signatures VK (Transcript π p C)) (KDF : π.K p → Result (K' × K''))

/-- Figure 9: Bob sends `σ` and `cB` with his certificate, and keeps two keys. -/
def Bob (vkB : VK) (skB : Sig.SK) (cert : C.Cert) (ekA : π.EK p) (s : π.S p) (s' : Sig.S) :
    Result ((Sig.Signature × π.CT p) × K' × K'') := do
  -- 3.
  let (KB, cB) ← π.Encaps p ekA s
  let σ ← Sig.Sign skB (ekA, p, vkB, cB, cert) s'
  return ((σ, cB), ← KDF KB)

/-- Figure 9. -/
def Alice (ekA : π.EK p) (dkA : π.DK p) (cert : C.Cert) (σ : Sig.Signature) (cB : π.CT p) : Result (K' × K'') := do
  -- 4.
  if !C.valid cert then failure
  let vkB := C.key cert
  if !(← Sig.Ver vkB σ (ekA, p, vkB, cB, cert)) then failure
  let KA ← π.Decaps p dkA cB
  KDF KA

/-- Figure 9. -/
def run
    -- 1.
    (vkB : VK) (skB : Sig.SK) (cert : C.Cert) (r : π.R p) (s : π.S p) (s' : Sig.S) :
    Result ((K' × K'') × (K' × K'')) := do
  -- 2.
  let (ekA, dkA) ← π.KeyGen p r
  let ((σ, cB), KB) ← Bob π p C Sig KDF vkB skB cert ekA s s'
  let KA ← Alice π p C Sig KDF ekA dkA cert σ cB
  -- 5.
  return (KA, KB)

end Figure9

namespace Figure10
variable (π : KEM) (p : π.ParamSets) (C : Certificates (π.EK p)) {Key : Type} (H : π.K p → π.K p → Result Key)

/-- Figure 10: Alice sends `ek` and `cB`, and keeps `dk` and `KB`. -/
def Alice₁ (cert : C.Cert) (r : π.R p) (sB : π.S p) : Result ((π.EK p × π.CT p) × π.DK p × π.K p) := do
  -- 2.
  if !C.valid cert then failure
  let (ek, dk) ← π.KeyGen p r
  let (KB, cB) ← π.Encaps p (C.key cert) sB
  return ((ek, cB), dk, KB)

/-- Figure 10: Bob sends `c`, and keeps `K` and `K′B`. -/
def Bob (dkB : π.DK p) (ek : π.EK p) (cB : π.CT p) (s : π.S p) : Result (π.CT p × π.K p × π.K p) := do
  -- 3.
  let (K, c) ← π.Encaps p ek s
  let KB' ← π.Decaps p dkB cB
  return (c, K, KB')

/-- Figure 10. -/
def Alice₂ (dk : π.DK p) (c : π.CT p) : Result (π.K p) :=
  -- 4.
  π.Decaps p dk c

/-- Figure 10: the results of Alice and of Bob. -/
def run
    -- 1.
    (dkB : π.DK p) (cert : C.Cert) (r : π.R p) (sB s : π.S p) : Result (Key × Key) := do
  let ((ek, cB), dk, KB) ← Alice₁ π p C cert r sB
  let (c, K, KB') ← Bob π p dkB ek cB s
  let K' ← Alice₂ π p dk c
  -- 5.
  return (← H K' KB, ← H K KB')

end Figure10

namespace Figure11
variable (π πA πB : KEM) (p : π.ParamSets) (pA : πA.ParamSets) (pB : πB.ParamSets)
  (CA : Certificates (πA.EK pA)) (CB : Certificates (πB.EK pB)) {Key : Type}
  (H : π.K p → πA.K pA → πB.K pB → Result Key)

/-- Figure 11: Bob keeps `ekA`. -/
def Bob₁ (certA : CA.Cert) : Result (πA.EK pA) := do
  -- 2.
  if !CA.valid certA then failure
  return CA.key certA

/-- Figure 11: Alice sends `ek` and `cB`, and keeps `dk` and `KB`. -/
def Alice₁ (certB : CB.Cert) (r : π.R p) (sB : πB.S pB) : Result ((π.EK p × πB.CT pB) × π.DK p × πB.K pB) := do
  -- 2.
  if !CB.valid certB then failure
  let (ek, dk) ← π.KeyGen p r
  let (KB, cB) ← πB.Encaps pB (CB.key certB) sB
  return ((ek, cB), dk, KB)

/-- Figure 11: Bob sends `c` and `cA`, and keeps `K`, `KA` and `K′B`. -/
def Bob₂ (dkB : πB.DK pB) (ekA : πA.EK pA) (ek : π.EK p) (cB : πB.CT pB) (s : π.S p) (sA : πA.S pA) :
    Result ((π.CT p × πA.CT pA) × π.K p × πA.K pA × πB.K pB) := do
  -- 3.
  let (K, c) ← π.Encaps p ek s
  let (KA, cA) ← πA.Encaps pA ekA sA
  let KB' ← πB.Decaps pB dkB cB
  return ((c, cA), K, KA, KB')

/-- Figure 11: Alice keeps `K′` and `K′A`. -/
def Alice₂ (dkA : πA.DK pA) (dk : π.DK p) (c : π.CT p) (cA : πA.CT pA) : Result (π.K p × πA.K pA) := do
  -- 4.
  let K' ← π.Decaps p dk c
  let KA' ← πA.Decaps pA dkA cA
  return (K', KA')

/-- Figure 11: the results of Alice and of Bob. -/
def run
    -- 1.
    (dkA : πA.DK pA) (certA : CA.Cert) (dkB : πB.DK pB) (certB : CB.Cert)
    (r : π.R p) (sB : πB.S pB) (s : π.S p) (sA : πA.S pA) : Result (Key × Key) := do
  let ekA ← Bob₁ πA pA CA certA
  let ((ek, cB), dk, KB) ← Alice₁ π πB p pB CB certB r sB
  let ((c, cA), K, KA, KB') ← Bob₂ π πA πB p pA pB dkB ekA ek cB s sA
  let (K', KA') ← Alice₂ π πA p pA dkA dk c cA
  -- 5.
  return (← H K' KA' KB, ← H K KA KB')

end Figure11

/-! ## C Cryptographic components -/

/-- C.2: the strength of the generator and the length of the random bit string in a nonce, for the targeted
strength `s`, and the length where it is feasible. -/
def RecommendedNonce (s generator length : Nat) : Prop := s ≤ generator ∧ s ≤ length
def RecommendedNonce.feasible (s length : Nat) : Prop := 2 * s ≤ length

end Standards.Sp800227
