import Standards.Rfc6979
import Standards.Rfc9380
import Standards.Sec1

/-!
# RFC 9381, Verifiable Random Functions (August 2023)

`||` is `++`, `hLen` is `Hash.L`, and `s[i]...s[j]` is `first (j + 1 - i) (s.drop i)`. "INVALID" is `none`, and so is
the failure of a primitive. ("VALID", beta_string) is `some beta_string`. A clause stands before the first clause that
uses it, so 5.4 precedes 5.1, and VRF_hash of section 2 follows the functions that it composes.
-/
namespace Standards.Rfc9381
open Fips180
open Rfc8017 (PublicKey PrivateKey I2OSP OS2IP RSASP1 RSAVP1 MGF1 octets)
open Rfc8032 (ascii)

/-! ## 3 VRF security properties -/

section
variable {Proof Output : Type} (VRF_verify : (alpha : Bytes) → Proof → Option Output)

/-- 3.1: what an adversary cannot find. `VRF_verify` is given the public key. -/
def BreaksUniqueness (alpha : Bytes) (pi1 pi2 : Proof) : Prop :=
  ∃ beta1 ∈ VRF_verify alpha pi1, ∃ beta2 ∈ VRF_verify alpha pi2, beta1 ≠ beta2

/-- 3.2: likewise. -/
def BreaksCollisionResistance (alpha1 alpha2 : Bytes) (pi1 pi2 : Proof) : Prop :=
  alpha1 ≠ alpha2 ∧ ∃ beta1 ∈ VRF_verify alpha1 pi1, ∃ beta2 ∈ VRF_verify alpha2 pi2, beta1 = beta2

end

/-! ## 4 RSA full domain hash VRF -/

section
open Rfc8017 (k)

/-- 4: the fixed options. `MGF_salt n input` is the salt for the modulus `n` and the optional input. -/
structure RSAFDHVRF where
  Hash : Hash
  suite_string : Bytes
  MGF_salt : (n : Nat) → (input : Bytes) → Option Bytes
  sizes : suite_string.length + 2 ^ 32 < Hash.max

variable (S : RSAFDHVRF)

/-- 4.1. -/
def RSAFDHVRF_prove (K : PrivateKey) (alpha_string : Bytes) (MGF_salt : Bytes := [])
    (_h : k K.n < 2 ^ 32 := by bound) : Option (Vector Byte (k K.n)) := do
  let k := k K.n
  let MGF_salt ← S.MGF_salt K.n MGF_salt
  -- 1.
  let mgf_domain_separator := [0x01]
  -- 2.
  let EM ← MGF1 S.Hash (S.suite_string ++ mgf_domain_separator ++ MGF_salt ++ alpha_string) (k - 1)
  -- 3.
  let m := OS2IP EM
  -- 4.
  let s ← RSASP1 K m
  -- 5.
  let pi_string ← I2OSP s k
  -- 6.
  return pi_string

/-- 4.2. -/
def RSAFDHVRF_proof_to_hash {k : Nat} (pi_string : Vector Byte k) (h : k < 2 ^ 32 := by bound) :
    Vector Byte S.Hash.L :=
  -- 1.
  let proof_to_hash_domain_separator := [0x02]
  -- 2.
  let beta_string := S.Hash (S.suite_string ++ proof_to_hash_domain_separator ++ pi_string.toList)
    (by have := S.sizes; bound)
  -- 3.
  beta_string

/-- 4.3. -/
def RSAFDHVRF_verify (P : PublicKey) (alpha_string : Bytes) (pi_string : Vector Byte (k P.n))
    (MGF_salt : Bytes := []) (h : k P.n < 2 ^ 32 := by bound) : Option (Vector Byte S.Hash.L) := do
  let k := k P.n
  let MGF_salt ← S.MGF_salt P.n MGF_salt
  -- 1.
  let s := OS2IP pi_string
  -- 2.
  let m ← RSAVP1 P s
  -- 3.
  let mgf_domain_separator := [0x01]
  -- 4.
  let EM' ← MGF1 S.Hash (S.suite_string ++ mgf_domain_separator ++ MGF_salt ++ alpha_string) (k - 1)
  -- 5.
  let m' := OS2IP EM'
  -- 6.
  if m = m' then RSAFDHVRF_proof_to_hash S pi_string else none

/-- 2. -/
def RSAFDHVRF_hash (K : PrivateKey) (alpha_string : Bytes) (MGF_salt : Bytes := [])
    (h : k K.n < 2 ^ 32 := by bound) : Option (Vector Byte S.Hash.L) :=
  (RSAFDHVRF_prove S K alpha_string MGF_salt).map (RSAFDHVRF_proof_to_hash S ·)

/-- 4.4: the salt of the three ciphersuites. -/
def MGF_salt (n : Nat) (_ : Bytes) : Option Bytes := do
  return (← I2OSP (k n) 4).toList ++ (← I2OSP n (k n)).toList

def RSA_FDH_VRF_SHA256 : RSAFDHVRF := { suite_string := [0x01], Hash := SHA256.bytes, MGF_salt, sizes := by decide }
def RSA_FDH_VRF_SHA384 : RSAFDHVRF := { suite_string := [0x02], Hash := SHA384.bytes, MGF_salt, sizes := by decide }
def RSA_FDH_VRF_SHA512 : RSAFDHVRF := { suite_string := [0x03], Hash := SHA512.bytes, MGF_salt, sizes := by decide }

end

/-! ## 5 Elliptic curve VRF -/

/-- 5: the fixed options on which the auxiliary functions rest, and the type conversions. The curve `E` is given by a
type that holds its points and by its operations. -/
structure Options where
  Point : Type
  [equality : DecidableEq Point]
  identity : Point
  add : Point → Point → Point
  neg : Point → Point
  mul : Nat → Point → Point
  (fLen ptLen q cLen cofactor : Nat)
  [nonzero : NeZero q]
  B : Point
  Hash : Hash
  suite_string : Bytes
  int_to_string : (a len : Nat) → Option (Vector Byte len)
  string_to_int : Bytes → Nat
  point_to_string : Point → Bytes
  string_to_point : Bytes → Option Point
  sizes : cLen ≤ Hash.L ∧ suite_string.length + 5 * ptLen + 2 < Hash.max
  too_large : ∀ a len, 256 ^ len ≤ a → int_to_string a len = none
  short : ∀ P, (point_to_string P).length ≤ ptLen

attribute [instance] Options.equality Options.nonzero

/-- 5. -/
def Options.qLen (S : Options) : Nat := Rfc6979.rolen S.q

/-- 5: the notation. -/
instance (S : Options) : Sub S.Point := ⟨fun P Q => S.add P (S.neg Q)⟩
instance (S : Options) : HMul Nat S.Point S.Point := ⟨S.mul⟩

/-- 5: the remaining options, and the parameters. `encode_to_curve_salt PK_string input` is the salt for a public key
and the optional input. -/
structure ECVRF extends Options where
  ECVRF_encode_to_curve : (encode_to_curve_salt alpha_string : Bytes) → Option Point
  SK : Type
  ECVRF_nonce_generation : SK → (h_string : Bytes) → h_string.length ≤ ptLen → IfEnds (Fin q)
  x : SK → Nat
  encode_to_curve_salt : (PK_string input : Bytes) → Bytes

def ECVRF.Y (S : ECVRF) (SK : S.SK) : S.Point := S.x SK * S.B
def ECVRF.PK_string (S : ECVRF) (SK : S.SK) : Bytes := S.point_to_string (S.Y SK)

section
variable (S : Options)

/-- 5.4.1.1, entered at step 5. -/
def ECVRF_encode_to_curve_try_and_increment.while
    (interpret_hash_value_as_a_point : Vector Byte S.Hash.L → Option S.Point)
    (encode_to_curve_salt alpha_string : Bytes) (ctr : Nat) (H : Option S.Point) : Option S.Point :=
  -- 2.
  let encode_to_curve_domain_separator_front := [0x01]
  -- 3.
  let encode_to_curve_domain_separator_back := [0x00]
  -- 5.
  if H = none ∨ H = some S.identity then
    -- 5a.
    match _e : S.int_to_string ctr 1 with
    | none => none
    | some ctr_string =>
      -- 5b.
      let input := S.suite_string ++ encode_to_curve_domain_separator_front ++ encode_to_curve_salt ++
        alpha_string ++ ctr_string.toList ++ encode_to_curve_domain_separator_back
      if h : ¬input.length < S.Hash.max then none else
      let hash_string := S.Hash input (by omega)
      -- 5c.
      let H := interpret_hash_value_as_a_point hash_string
      -- 5d.
      let H := H.map fun H : S.Point => if S.cofactor > 1 then S.cofactor * H else H
      -- 5e.
      «while» interpret_hash_value_as_a_point encode_to_curve_salt alpha_string (ctr + 1) H
  -- 6.
  else H
termination_by 256 - ctr
decreasing_by have := S.too_large ctr 1; grind

/-- 5.4.1.1. -/
def ECVRF_encode_to_curve_try_and_increment
    (interpret_hash_value_as_a_point : Vector Byte S.Hash.L → Option S.Point)
    (encode_to_curve_salt alpha_string : Bytes) (_h : S.fLen ≤ S.Hash.L := by bound) : Option S.Point :=
  -- 1.
  let ctr := 0
  -- 4.
  let H := none
  ECVRF_encode_to_curve_try_and_increment.while S interpret_hash_value_as_a_point
    encode_to_curve_salt alpha_string ctr H

/-- 5.4.1.2. -/
def DST (h2c_suite_ID_string : Bytes) : Bytes := ascii "ECVRF_" ++ h2c_suite_ID_string ++ S.suite_string

/-- 5.4.1.2: `h2c_suite_ID_string` is `suite.ID`. -/
def ECVRF_encode_to_curve_h2c_suite {F : Type} {p m : Nat} [NeZero p] [Rfc9380.Basis F p m]
    (suite : Rfc9380.Suite F S.Point) (encode_to_curve_salt alpha_string : Bytes) : Option S.Point :=
  let encode := suite.encode (DST S suite.ID)
  -- 1.
  let string_to_be_hashed := encode_to_curve_salt ++ alpha_string
  -- 2.
  let H := encode string_to_be_hashed
  -- 3.
  H

/-- 5.4.2.1: the secret key enters through the secret scalar `x` alone. -/
def ECVRF_nonce_generation_RFC6979 (x : Rfc6979.Range S.q) (h_string : Bytes)
    (h : h_string.length < S.Hash.max ∧ S.Hash.B + S.Hash.L + 1 + 2 * S.qLen < S.Hash.max := by bound) :
    IfEnds (Rfc6979.Range S.q) :=
  let m := h_string
  let h1 := bitsOfBytesMsb (S.Hash m h.1)
  Rfc6979.kOfHash S.Hash (suitable := fun _ => true) x h1 h.2

/-- 5.4.2.2. -/
def ECVRF_nonce_generation_RFC8032 (SK h_string : Bytes)
    (h : 64 ≤ S.Hash.L ∧ SK.length < S.Hash.max ∧ 32 + h_string.length < S.Hash.max := by bound) : Fin S.q :=
  -- 1.
  let hashed_sk_string := S.Hash SK h.2.1
  -- 2.
  let truncated_hashed_sk_string := first 32 (hashed_sk_string.toList.drop 32)
  -- 3.
  let k_string := S.Hash (truncated_hashed_sk_string.toList ++ h_string) (by bound)
  -- 4.
  S.string_to_int k_string mod S.q

/-- 5.4.3. -/
def ECVRF_challenge_generation (P1 P2 P3 P4 P5 : S.Point) : Nat :=
  have := S.sizes
  -- 1.
  let challenge_generation_domain_separator_front := [0x02]
  -- 2.
  let str := S.suite_string ++ challenge_generation_domain_separator_front
  -- 3.
  let str := [P1, P2, P3, P4, P5].foldl (fun str PJ => str ++ S.point_to_string PJ) str
  -- 4.
  let challenge_generation_domain_separator_back := [0x00]
  -- 5.
  let str := str ++ challenge_generation_domain_separator_back
  -- 6.
  let c_string := S.Hash str (by
    have := S.short P1; have := S.short P2; have := S.short P3; have := S.short P4; have := S.short P5; bound)
  -- 7.
  let truncated_c_string := first S.cLen c_string.toList
  -- 8.
  let c := S.string_to_int truncated_c_string
  -- 9.
  c

/-- 5.4.4. -/
def ECVRF_decode_proof (pi_string : Vector Byte (S.ptLen + S.cLen + S.qLen)) : Option (S.Point × Nat × Nat) := do
  -- 1.
  let gamma_string := first S.ptLen pi_string.toList
  -- 2.
  let c_string := first S.cLen (pi_string.toList.drop S.ptLen)
  -- 3.
  let s_string := first S.qLen (pi_string.toList.drop (S.ptLen + S.cLen))
  -- 4., 5.
  let Gamma ← S.string_to_point gamma_string
  -- 6.
  let c := S.string_to_int c_string
  -- 7.
  let s := S.string_to_int s_string
  -- 8.
  if s ≥ S.q then none else
  -- 9.
  return (Gamma, c, s)

/-- 5.4.5: "VALID" is `true`. -/
def ECVRF_validate_key (Y : S.Point) : Bool :=
  -- 1.
  let Y' := S.cofactor * Y
  -- 2.
  if Y' = S.identity then false else
  -- 3.
  true

end

section
variable (S : ECVRF)

/-- 5.1. -/
def ECVRF_prove (SK : S.SK) (alpha_string : Bytes) (encode_to_curve_salt : Bytes := []) :
    IfEnds (Option (Vector Byte (S.ptLen + S.cLen + S.qLen))) := do
  -- 1.
  let x := S.x SK
  let Y := S.Y SK
  let encode_to_curve_salt := S.encode_to_curve_salt (S.PK_string SK) encode_to_curve_salt
  -- 2.
  let some H := S.ECVRF_encode_to_curve encode_to_curve_salt alpha_string | return none
  -- 3.
  let h_string := S.point_to_string H
  -- 4.
  let Gamma := x * H
  -- 5.
  let k ← S.ECVRF_nonce_generation SK h_string (S.short H)
  -- 6.
  let c := ECVRF_challenge_generation S.toOptions Y H Gamma (k.val * S.B) (k.val * H)
  -- 7.
  let s := (k + c * x) mod S.q
  -- 8.
  let (some c_string, some s_string) := (S.int_to_string c S.cLen, S.int_to_string s S.qLen) | return none
  let pi_string := S.point_to_string Gamma ++ c_string.toList ++ s_string.toList
  if h : pi_string.length ≠ S.ptLen + S.cLen + S.qLen then return none else
  -- 9.
  return some (octets _ pi_string)

/-- 5.2. -/
def ECVRF_proof_to_hash (pi_string : Vector Byte (S.ptLen + S.cLen + S.qLen)) : Option (Vector Byte S.Hash.L) := do
  -- 1., 2., 3.
  let (Gamma, _c, _s) ← ECVRF_decode_proof S.toOptions pi_string
  -- 4.
  let proof_to_hash_domain_separator_front := [0x03]
  -- 5.
  let proof_to_hash_domain_separator_back := [0x00]
  -- 6.
  let beta_string := S.Hash (S.suite_string ++ proof_to_hash_domain_separator_front ++
    S.point_to_string (S.cofactor * Gamma) ++ proof_to_hash_domain_separator_back)
    (by have := S.sizes; have := S.short (S.cofactor * Gamma); bound)
  -- 7.
  return beta_string

/-- 5.3. -/
def ECVRF_verify (PK_string alpha_string : Bytes) (pi_string : Vector Byte (S.ptLen + S.cLen + S.qLen))
    (validate_key : Bool) (encode_to_curve_salt : Bytes := []) : Option (Vector Byte S.Hash.L) := do
  let encode_to_curve_salt := S.encode_to_curve_salt PK_string encode_to_curve_salt
  -- 1., 2.
  let Y ← S.string_to_point PK_string
  -- 3.
  if validate_key ∧ ¬ECVRF_validate_key S.toOptions Y then none else
  -- 4., 5., 6.
  let (Gamma, c, s) ← ECVRF_decode_proof S.toOptions pi_string
  -- 7.
  let H ← S.ECVRF_encode_to_curve encode_to_curve_salt alpha_string
  -- 8.
  let U := s * S.B - c * Y
  -- 9.
  let V := s * H - c * Gamma
  -- 10.
  let c' := ECVRF_challenge_generation S.toOptions Y H Gamma U V
  -- 11.
  if c = c' then ECVRF_proof_to_hash S pi_string else none

/-- 2. -/
def ECVRF_hash (SK : S.SK) (alpha_string : Bytes) (encode_to_curve_salt : Bytes := []) :
    IfEnds (Option (Vector Byte S.Hash.L)) :=
  (ECVRF_prove S SK alpha_string encode_to_curve_salt).map (·.bind (ECVRF_proof_to_hash S))

end

open Sp800186 in
/-- 5.5: the options of the two ciphersuites on P-256, with the `suite_string` of the first. -/
def P256_SHA256 : Options where
  suite_string := [0x01]
  Point := Point (.prime P256.p)
  identity := none
  add := P256.add
  neg := Curve.neg
  mul := P256.mul
  B := P256.G
  q := P256.n
  fLen := 32
  cofactor := 1
  cLen := 16
  int_to_string := I2OSP
  string_to_int := OS2IP
  point_to_string := Sec1.pointToOctets (compress := true)
  ptLen := 33
  string_to_point := Sec1.octetsToPoint P256.toCurve
  Hash := SHA256.bytes
  sizes := by decide
  too_large := by simp +contextual [I2OSP]
  short := by
    have : Sec1.mlen (.prime P256.p) = 32 := by decide +kernel
    rintro (_ | _) <;> simp [Sec1.pointToOctets, this]

def P256_SHA256.interpret_hash_value_as_a_point (s : Vector Byte 32) : Option P256_SHA256.Point :=
  P256_SHA256.string_to_point (0x02 :: s)

/-- 5.5. -/
def ECVRF_P256_SHA256_TAI : ECVRF :=
  let S := P256_SHA256
  { S with
    SK := Sec1.Interval S.q
    x SK := SK
    encode_to_curve_salt PK_string _ := PK_string
    ECVRF_nonce_generation SK h_string h :=
      (ECVRF_nonce_generation_RFC6979 S SK h_string ⟨Nat.lt_of_le_of_lt h (by decide), by decide +kernel⟩).map
        fun k => ⟨k.val, by have := k.2; omega⟩
    ECVRF_encode_to_curve := (ECVRF_encode_to_curve_try_and_increment S
      P256_SHA256.interpret_hash_value_as_a_point · · (by decide)) }

/-- 5.5. -/
def ECVRF_P256_SHA256_SSWU : ECVRF :=
  let S := { ECVRF_P256_SHA256_TAI with suite_string := [0x02] }
  { S with ECVRF_encode_to_curve := ECVRF_encode_to_curve_h2c_suite S.toOptions Rfc9380.P256_XMD_SHA256_SSWU_NU }

open Rfc8032.Ed25519 Rfc7748 in
/-- 5.5: the options of the two ciphersuites on edwards25519, with the `suite_string` of the first. -/
def EDWARDS25519_SHA512 : Options where
  suite_string := [0x03]
  Point := F × F
  identity := (0, 1)
  add := edwards25519.add
  neg := Edwards.neg
  mul := mul
  B := B
  q := L
  fLen := 32
  cofactor := 8
  cLen := 16
  int_to_string a len := (I2OSP a len).map Vector.reverse
  string_to_int := natOfBytesLE
  point_to_string P := encode P
  ptLen := 32
  string_to_point s := if h : s.length = 32 then decode (octets 32 s) else none
  Hash := SHA512
  sizes := by decide
  too_large := by simp +contextual [I2OSP]
  short := by simp

def EDWARDS25519_SHA512.interpret_hash_value_as_a_point (s : Vector Byte 64) : Option EDWARDS25519_SHA512.Point :=
  EDWARDS25519_SHA512.string_to_point (first 32 s.toList)

/-- 5.5. -/
def ECVRF_EDWARDS25519_SHA512_TAI : ECVRF :=
  let S := EDWARDS25519_SHA512
  { S with
    SK := Vector Byte 32
    x := Rfc8032.Ed25519.secretScalar
    encode_to_curve_salt PK_string _ := PK_string
    ECVRF_nonce_generation SK h_string h :=
      ECVRF_nonce_generation_RFC8032 S SK h_string
        ⟨by decide, by rw [SK.length_toList]; decide, Nat.lt_of_le_of_lt (Nat.add_le_add_left h _) (by decide)⟩
    ECVRF_encode_to_curve := (ECVRF_encode_to_curve_try_and_increment S
      EDWARDS25519_SHA512.interpret_hash_value_as_a_point · · (by decide)) }

/-- 5.5. -/
def ECVRF_EDWARDS25519_SHA512_ELL2 : ECVRF :=
  let S := { ECVRF_EDWARDS25519_SHA512_TAI with suite_string := [0x04] }
  { S with
    ECVRF_encode_to_curve := ECVRF_encode_to_curve_h2c_suite S.toOptions Rfc9380.edwards25519_XMD_SHA512_ELL2_NU }

namespace edwards25519
open Rfc8032.Ed25519

/-- 5.4.5: the second algorithm, from step 2 on. -/
def validate_string (y_string : Vector Byte 32) : Bool :=
  let int_to_string := EDWARDS25519_SHA512.int_to_string
  -- 2.
  let oneTwentySeven_string : Byte := 0x7F
  -- 3.
  let y_string := y_string.set 31 (y_string[31] &&& oneTwentySeven_string)
  -- 6.
  let bad_y2 := 2707385501144840649318225287225658788936804267575313519463743609750303402022
  let bad_pk := [
    -- 4., 5.
    int_to_string 0 32, int_to_string 1 32,
    -- 7., 8., 9.
    int_to_string bad_y2 32, int_to_string (p - bad_y2) 32, int_to_string (p - 1) 32,
    -- 10., 11.
    int_to_string p 32, int_to_string (p + 1) 32]
  -- 12.
  if some y_string ∈ bad_pk then false else
  -- 13.
  true

/-- 5.4.5: the second algorithm. -/
def ECVRF_validate_key (Y : F × F) : Bool :=
  -- 1.
  let PK_string := encode Y
  validate_string PK_string

end edwards25519

/-! ## 7 Security considerations -/

/-- 7.2: the approximate level in bits for trusted collision resistance, with a modulus of `k` octets. -/
def RSAFDHVRF.collisionLevel (S : RSAFDHVRF) (k : Nat) : Nat := min (8 * k / 2) (8 * S.Hash.L / 2)

/-- 7.2: the approximate levels for uniqueness and collision resistance, and the most for selective
pseudorandomness. -/
def Options.uniquenessLevel (S : Options) : Nat := 8 * min S.qLen S.cLen
def Options.collisionLevel (S : Options) : Nat := min (8 * S.qLen / 2) (8 * S.Hash.L / 2)
def Options.selectiveBound (S : Options) : Nat := 8 * S.qLen / 2

/-- 7.3: the approximate provable level for full pseudorandomness. -/
def fullLevel (selective proofs : Nat) (_h : 0 < proofs := by bound) : Int := selective - proofs.log2

/-- 7.10: the values of `suite_string` in all variants of a construction. -/
def RecommendedSuiteStrings (suite_strings : List Bytes) : Prop := suite_strings.Nodup

/-- 7.10: the `suite_string` of a further ciphersuite, beside the single octets `used` in 4.4 or in 5.5. -/
def RecommendedSuiteString (used : List Byte) (suite_string : Bytes) : Prop := ∀ s ∈ used, ¬[s] <+: suite_string

end Standards.Rfc9381
