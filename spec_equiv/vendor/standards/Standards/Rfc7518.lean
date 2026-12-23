import Standards.Fips186
import Standards.Rfc5116
import Standards.Rfc7516
import Standards.Rfc8018.Fast
import Standards.Sp80056a

/-!
# RFC 7518, JSON Web Algorithms (JWA) (May 2015)

The notation, JSON values and headers are those of `Standards.Rfc7515`. The text cites earlier editions of RFC 8017,
RFC 8018, FIPS 186-5 and SP 800-56A, and the algorithms are taken from the current ones. A failure is `none` or
`false`. A clause stands before the first clause that uses it, so section 6 precedes section 3, 5.3 precedes 4.7,
and each table of values follows its algorithms.
-/
namespace Standards.Rfc7518
open Rfc7515 Rfc7516 Fips180 Rfc8017
open Sec1 (Interval integerToOctets octetsToInteger elementToOctets octetsToElement mlen clog2)
open Sp80056a (KeyDerivation)
open Sp80038d (GCM_AE GCM_AD)
open Rfc5116 (lengthsGCM)

/-! ## 2 Terminology -/

/-- 2: the minimum number of octets, which is one for zero. -/
def minimum (x : Nat) : Nat := x.log2 / 8 + 1

theorem lt_minimum (x : Nat) : x < 2 ^ (8 * minimum x) :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold minimum; omega))

/-- 2. -/
def Base64urlUInt (x : Nat) : String := BASE64URL (integerToOctets x (minimum x) (lt_minimum x))

def Base64urlUInt.decode (s : String) : Option Nat := do
  let X ← BASE64URL.decode s
  guard (X.length = minimum (octetsToInteger X))
  return octetsToInteger X

/-! ## 6 Cryptographic algorithms for keys -/

/-- 6.1. -/
def kty (jwk : Object) : Option String := jwk.required "kty" Json.string?

/-- 6.1: the implementation requirements. -/
def kty.requirements : List (String × String) := [("EC", "Recommended+"), ("RSA", "Required"), ("oct", "Required")]

/-- 6.2.1.1. -/
inductive Crv | P256 | P384 | P521
  deriving DecidableEq

namespace Crv

def name : Crv → String
  | P256 => "P-256"
  | P384 => "P-384"
  | P521 => "P-521"

def ofJWK (jwk : Object) : Option Crv := do
  let crv ← jwk.required "crv" Json.string?
  [P256, P384, P521].find? (·.name = crv)

@[reducible] def p : Crv → Nat
  | P256 => Sp800186.P256.p
  | P384 => Sp800186.P384.p
  | P521 => Sp800186.P521.p

instance (crv : Crv) : NeZero crv.p := ⟨by cases crv <;> decide +kernel⟩

abbrev K (crv : Crv) : Fq := .prime crv.p

def D : (crv : Crv) → Domain crv.K
  | P256 => Sp800186.P256
  | P384 => Sp800186.P384
  | P521 => Sp800186.P521

variable (crv : Crv)

/-- 6.2.1.2 and 6.2.1.3: a coordinate. -/
def writeCoordinate (a : crv.K) : Json := .string (BASE64URL (elementToOctets a))

def readCoordinate (v : Json) : Option crv.K := v.octets? >>= sized (mlen crv.K) >>= octetsToElement crv.K

/-- 6.2.1: the members of a public key on this curve. -/
def writePoint (Q : crv.K × crv.K) : Object :=
  [("kty", .string "EC"), ("crv", .string crv.name), ("x", crv.writeCoordinate Q.1), ("y", crv.writeCoordinate Q.2)]

def readPoint (jwk : Object) : Option (crv.K × crv.K) := do
  guard ((← kty jwk) = "EC" ∧ (← ofJWK jwk) = crv)
  let Q := (← jwk.required "x" crv.readCoordinate, ← jwk.required "y" crv.readCoordinate)
  guard (crv.D.OnCurve (some Q))
  return Q

/-- 6.2.2.1. -/
def privateLength : Nat := ceilDiv (clog2 crv.D.n) 8

theorem lt_privateLength (d : Interval crv.D.n) : d.val < 2 ^ (8 * crv.privateLength) :=
  Nat.lt_of_lt_of_le (show d.val < crv.D.n by have := d.2; omega) (Sec1.q_le (.prime crv.D.n))

def writePrivate (d : Interval crv.D.n) : Json :=
  .string (BASE64URL (integerToOctets d crv.privateLength (crv.lt_privateLength d)))

def readPrivate (v : Json) : Option (Interval crv.D.n) := do
  let d := octetsToInteger (← v.octets? >>= sized crv.privateLength)
  if h : 1 ≤ d ∧ d ≤ crv.D.n - 1 then some ⟨d, h⟩ else none

end Crv

/-- 6.3: a Base64urlUInt-encoded value, which is positive in an RSA key. -/
def writeUInt (x : Positive) : Json := .string (Base64urlUInt x)

def readUInt (v : Json) : Option Positive := do
  let x ← v.string? >>= Base64urlUInt.decode
  if h : 0 < x then some ⟨x, h⟩ else none

/-- 6.3.1. -/
def RSA.writePublic (P : PublicKey) : Object := [("kty", .string "RSA"), ("n", writeUInt P.n), ("e", writeUInt P.e)]

def RSA.readPublic (jwk : Object) : Option PublicKey := do
  guard ((← kty jwk) = "RSA")
  let (n, e) := (← jwk.required "n" readUInt, ← jwk.required "e" readUInt)
  guard (3 ≤ e.val ∧ e.val ≤ n - 1)
  return ⟨n, e⟩

/-- 6.3.2.7: an element of the array. -/
def RSA.writeTriplet (T : Triplet) : Json := .object [("r", writeUInt T.r), ("d", writeUInt T.d), ("t", writeUInt T.t)]

def RSA.readTriplet (v : Json) : Option Triplet := do
  let o ← v.object?
  return ⟨← o.required "r" readUInt, ← o.required "d" readUInt, ← o.required "t" readUInt⟩

/-- 6.3.2.7: the parameter in a key with this number of primes, and the use of a key by a consumer. -/
def RSA.PermittedOth (primes : Nat) (jwk : Object) : Prop :=
  (primes = 2 → "oth" ∉ jwk.names) ∧
    (primes ≥ 3 → "p" ∈ jwk.names ∨ "oth" ∈ jwk.names →
      ∃ oth ∈ jwk.required "oth" (Json.array? readTriplet), oth.length + 2 = primes)

def RSA.PermittedUse (supportsMore : Bool) (jwk : Object) : Prop := supportsMore ∨ "oth" ∉ jwk.names

/-- 6.3.2: the other private key parameters. -/
def RSA.writeOthers (K : SecondForm) : Object :=
  [("p", writeUInt K.p), ("q", writeUInt K.q), ("dp", writeUInt K.dP), ("dq", writeUInt K.dQ), ("qi", writeUInt K.qInv)] ++
    member "oth" (if K.triplets = [] then none else some (.array (K.triplets.map writeTriplet)))

def RSA.readOthers (jwk : Object) : Option (Option SecondForm) := do
  if ∀ name ∈ ["p", "q", "dp", "dq", "qi", "oth"], name ∉ jwk.names then return none
  let oth ← jwk.withDefault "oth" (Json.array? readTriplet) []
  guard ("oth" ∈ jwk.names → oth ≠ [])
  return some ⟨← jwk.required "p" readUInt, ← jwk.required "q" readUInt, ← jwk.required "dp" readUInt,
    ← jwk.required "dq" readUInt, ← jwk.required "qi" readUInt, oth⟩

/-- 6.3.2: the producer includes the other parameters that every key has. -/
def RSA.RecommendedOthers (jwk : Object) : Prop := ["p", "q", "dp", "dq", "qi"] ⊆ jwk.names

/-- 6.4. -/
def oct.write (k : Bytes) : Object := [("kty", .string "oct"), ("k", .string (BASE64URL k))]

def oct.read (jwk : Object) : Option Bytes := do
  guard ((← kty jwk) = "oct")
  jwk.required "k" Json.octets?

/-- 6.4: "alg" is present, unless the application has another means to determine the algorithm. -/
def oct.RecommendedAlg (otherMeans : Bool) (jwk : Object) : Prop := otherMeans ∨ "alg" ∈ jwk.names

/-- 6.1: a key that validates or encrypts. -/
inductive Public
  | EC (crv : Crv) (Q : crv.K × crv.K)
  | RSA (P : PublicKey)
  | oct (k : Bytes)

def Public.toJWK : Public → Object
  | EC crv Q => crv.writePoint Q
  | RSA P => RSA.writePublic P
  | oct k => oct.write k

def Public.ofJWK (jwk : Object) : Option Public :=
  (do let crv ← Crv.ofJWK jwk; EC crv <$> crv.readPoint jwk) <|> RSA <$> RSA.readPublic jwk <|> oct <$> oct.read jwk

/-- 6.1: a key that signs or decrypts. -/
inductive Private
  | EC (crv : Crv) (Q : crv.K × crv.K) (d : Interval crv.D.n)
  | RSA (P : PublicKey) (d : Positive) (others : Option SecondForm)
  | oct (k : Bytes)

def Private.public : Private → Public
  | EC crv Q _ => .EC crv Q
  | RSA P _ _ => .RSA P
  | oct k => .oct k

def Private.toJWK : Private → Object
  | EC crv Q d => crv.writePoint Q ++ [("d", crv.writePrivate d)]
  | RSA P d others => RSA.writePublic P ++ [("d", writeUInt d)] ++ others.toList.flatMap RSA.writeOthers
  | oct k => oct.write k

def Private.ofJWK (jwk : Object) : Option Private := do
  match ← Public.ofJWK jwk with
  | .EC crv Q => EC crv Q <$> jwk.required "d" crv.readPrivate
  | .RSA P => return RSA P (← jwk.required "d" readUInt) (← RSA.readOthers jwk)
  | .oct k => oct k

/-! ## 3 Cryptographic algorithms for digital signatures and MACs -/

/-- 3.2. -/
def HMAC.sign (H : Hash) (key JWS_Signing_Input : Bytes) : Option (Vector Byte H.L) :=
  if key.length < H.L then none
  else if h : key.length < H.max ∧ H.B + JWS_Signing_Input.length < H.max then Rfc2104.HMAC H key JWS_Signing_Input h
  else none

def HMAC.validate (H : Hash) (key JWS_Signing_Input JWS_Signature : Bytes) : Bool :=
  (sign H key JWS_Signing_Input).any (·.toList = JWS_Signature)

/-- 3.2: the alternative comparison. -/
def HMAC.validateEncoded (H : Hash) (key JWS_Signing_Input : Bytes) (encoded : String) : Bool :=
  (sign H key JWS_Signing_Input).any (BASE64URL · = encoded)

/-- 3.3, 3.5, 4.2 and 4.3: the size of the key. -/
def RSA.large (n : Nat) : Bool := modBits n ≥ 2048

/-- 3.3. -/
def RSASSA_PKCS1_v1_5.sign (H : Hash) (id : X690.OID) (K : PrivateKey) (JWS_Signing_Input : Bytes) : Option Bytes := do
  guard (RSA.large K.n)
  return ← RSASSA_PKCS1_V1_5_SIGN H id K JWS_Signing_Input

def RSASSA_PKCS1_v1_5.validate (H : Hash) (id : X690.OID) (P : PublicKey) (JWS_Signing_Input JWS_Signature : Bytes) :
    Bool :=
  RSA.large P.n ∧ RSASSA_PKCS1_V1_5_VERIFY H id P JWS_Signing_Input JWS_Signature = some true

/-- 3.4: the number of octets for each of R and S. -/
def Crv.octets : Crv → Nat
  | P256 => 32
  | P384 => 48
  | P521 => 66

/-- 3.4: generation. -/
def ECDSA.sign (crv : Crv) (H : Fips186.HashFunction) (d : Interval crv.D.n) (k : Nat → Interval crv.D.n)
    (JWS_Signing_Input : Bytes) : IfEnds (Option (Vector Byte (crv.octets + crv.octets))) := do
  let M := bitsOfBytesMsb JWS_Signing_Input
  if h : M.length < 2 ^ H.B then
    -- 1.
    let some (R, S) ← Fips186.ECDSA.sign crv.D H M d k h | return none
    if h : R < 2 ^ (8 * crv.octets) ∧ S < 2 ^ (8 * crv.octets) then
      -- 2., 3., 4.
      return some (integerToOctets R crv.octets h.1 ++ integerToOctets S crv.octets h.2)
  return none

/-- 3.4: validation. -/
def ECDSA.validate (crv : Crv) (H : Fips186.HashFunction) (Q : crv.K × crv.K) (JWS_Signing_Input JWS_Signature : Bytes) :
    Bool :=
  let M := bitsOfBytesMsb JWS_Signing_Input
  -- 1.
  if _ : JWS_Signature.length ≠ crv.octets + crv.octets then false else
  -- 2.
  let R := octetsToInteger (Sec1.leftmost crv.octets JWS_Signature)
  let S := octetsToInteger (Sec1.rightmost crv.octets JWS_Signature)
  -- 3.
  if h : M.length < 2 ^ H.B then Fips186.ECDSA.verify crv.D H M R S Q h else false

/-- 3.5. -/
def RSASSA_PSS.sign (H : Hash) (K : PrivateKey) (salt : RBG H.L) (JWS_Signing_Input : Bytes)
    (h : 8 + H.L + H.L < H.max := by bound) : Option Bytes := do
  guard (RSA.large K.n)
  return ← RSASSA_PSS_SIGN H (MGF1 H) H.L K JWS_Signing_Input salt

def RSASSA_PSS.validate (H : Hash) (P : PublicKey) (JWS_Signing_Input JWS_Signature : Bytes)
    (h : 8 + H.L + H.L < H.max := by bound) : Bool :=
  RSA.large P.n ∧ RSASSA_PSS_VERIFY H (MGF1 H) H.L P JWS_Signing_Input JWS_Signature

/-- 3.6. -/
def Unsecured.sign : Bytes := []

def Unsecured.validate (acceptUnsecured : Bool) (JWS_Signature : Bytes) : Bool := acceptUnsecured ∧ JWS_Signature = []

/-- 3.1. -/
inductive JWS.Algorithm
  | HMAC (H : Hash)
  | RSASSA_PKCS1_v1_5 (H : Hash) (id : X690.OID)
  | ECDSA (crv : Crv) (H : Fips186.HashFunction)
  | RSASSA_PSS (H : Hash) (h : 8 + H.L + H.L < H.max := by decide)
  | unsecured

def JWS.algorithms : List (String × JWS.Algorithm) := [
  ("HS256", .HMAC SHA256.bytes),
  ("HS384", .HMAC SHA384.bytes),
  ("HS512", .HMAC SHA512.bytes),
  ("RS256", .RSASSA_PKCS1_v1_5 SHA256.bytes id_sha256),
  ("RS384", .RSASSA_PKCS1_v1_5 SHA384.bytes id_sha384),
  ("RS512", .RSASSA_PKCS1_v1_5 SHA512.bytes id_sha512),
  ("ES256", .ECDSA .P256 Fips186.SHA256),
  ("ES384", .ECDSA .P384 Fips186.SHA384),
  ("ES512", .ECDSA .P521 Fips186.SHA512),
  ("PS256", .RSASSA_PSS SHA256.bytes),
  ("PS384", .RSASSA_PSS SHA384.bytes),
  ("PS512", .RSASSA_PSS SHA512.bytes),
  ("none", .unsecured)]

/-- 3.1: the implementation requirements. -/
def JWS.requirements : List (String × String) := [
  ("HS256", "Required"), ("HS384", "Optional"), ("HS512", "Optional"), ("RS256", "Recommended"),
  ("RS384", "Optional"), ("RS512", "Optional"), ("ES256", "Recommended+"), ("ES384", "Optional"),
  ("ES512", "Optional"), ("PS256", "Optional"), ("PS384", "Optional"), ("PS512", "Optional"), ("none", "Optional")]

/-- 3.1: the JWS Signature, with the random values of RSASSA-PSS and ECDSA. The key has to be one for the algorithm. -/
def sign (key : Option Private) (salt : (n : Nat) → RBG n) (k : (crv : Crv) → Nat → Interval crv.D.n) (alg : String)
    (JWS_Signing_Input : Bytes) : IfEnds (Option Bytes) :=
  match JWS.algorithms.lookup alg, key with
  | some (.HMAC H), some (.oct key) => pure (Vector.toList <$> HMAC.sign H key JWS_Signing_Input)
  | some (.RSASSA_PKCS1_v1_5 H id), some (.RSA P d _) =>
    pure (RSASSA_PKCS1_v1_5.sign H id (.first P.n d) JWS_Signing_Input)
  | some (.ECDSA crv H), some (.EC crv' _ d) =>
    if crv = crv' then (Vector.toList <$> ·) <$> ECDSA.sign crv' H d (k crv') JWS_Signing_Input else pure none
  | some (.RSASSA_PSS H h), some (.RSA P d _) =>
    pure (RSASSA_PSS.sign H (.first P.n d) (salt H.L) JWS_Signing_Input h)
  | some .unsecured, _ => pure (some Unsecured.sign)
  | _, _ => pure none

/-- 3.1: the validation. -/
def validate (key : Option Public) (acceptUnsecured : Bool) (alg : String) (JWS_Signing_Input JWS_Signature : Bytes) :
    Bool :=
  match JWS.algorithms.lookup alg, key with
  | some (.HMAC H), some (.oct key) => HMAC.validate H key JWS_Signing_Input JWS_Signature
  | some (.RSASSA_PKCS1_v1_5 H id), some (.RSA P) => RSASSA_PKCS1_v1_5.validate H id P JWS_Signing_Input JWS_Signature
  | some (.ECDSA crv H), some (.EC crv' Q) => crv = crv' ∧ ECDSA.validate crv' H Q JWS_Signing_Input JWS_Signature
  | some (.RSASSA_PSS H h), some (.RSA P) => RSASSA_PSS.validate H P JWS_Signing_Input JWS_Signature h
  | some .unsecured, _ => Unsecured.validate acceptUnsecured JWS_Signature
  | _, _ => false

/-! ## 4 Cryptographic algorithms for key management -/

/-- 4: encryption of the CEK or decryption of the JWE Encrypted Key. An algorithm gives none if the key or the
Header Parameters are not fit for it. -/
abbrev Cipher := Bytes → Option Bytes

/-- 4.2: a padding string of nonzero octets. -/
abbrev RSA1_5.Padding (n : Nat) := {PS : RBG n // ∀ X ∈ PS, 0x00 ∉ X}

def RSA1_5.encrypt (P : PublicKey) (PS : (n : Nat) → Padding n) : Option Cipher := do
  guard (RSA.large P.n)
  return fun CEK => Vector.toList <$> RSAES_PKCS1_V1_5_ENCRYPT P CEK (PS _).1 (PS _).2

def RSA1_5.decrypt (K : PrivateKey) : Option Cipher := do
  guard (RSA.large K.n)
  return RSAES_PKCS1_V1_5_DECRYPT K

/-- 4.3. -/
def RSA_OAEP.encrypt (H : Hash) (P : PublicKey) (seed : RBG H.L) : Option Cipher := do
  guard (RSA.large P.n)
  return fun CEK => Vector.toList <$> RSAES_OAEP_ENCRYPT H (MGF1 H) P CEK [] seed

def RSA_OAEP.decrypt (H : Hash) (K : PrivateKey) : Option Cipher := do
  guard (RSA.large K.n)
  return (RSAES_OAEP_DECRYPT H (MGF1 H) K · [])

/-- 4.4: the key sizes of AES, with the parameters of FIPS 197. -/
inductive AES | A128 | A192 | A256

@[reducible] def AES.Nk : AES → Nat
  | A128 => 4
  | A192 => 6
  | A256 => 8

def AES.Nr : AES → Nat
  | A128 => 10
  | A192 => 12
  | A256 => 14

instance (a : AES) : Fips197.Combination a.Nk a.Nr := by cases a <;> exact ⟨by decide⟩

abbrev AES.Key (a : AES) := Vector Byte (4 * a.Nk)

/-- 4.4: the algorithm of RFC 3394 with the default initial value, on octets. -/
def AES_KW.wrap (a : AES) (KEK : a.Key) (CEK : Bytes) : Option Bytes := (Sec1.AES_KW a.Nk (Nr := a.Nr)).wrap KEK CEK

def AES_KW.unwrap (a : AES) (KEK : a.Key) (JWE_Encrypted_Key : Bytes) : Option Bytes :=
  (Sec1.AES_KW a.Nk (Nr := a.Nr)).unwrap KEK JWE_Encrypted_Key

namespace ECDH_ES

/-- 4.6: one party's side of the key agreement. It establishes `Z` and applies the key derivation to it. -/
abbrev Agreement := (epk : Object) → {L : Nat} → KeyDerivation L → Option (Vector Bool L)

/-- 4.6: the ephemeral public keys of all key agreement operations. -/
def PermittedEphemeral {Key : Type} (keys : List Key) : Prop := keys.Nodup

/-- 4.6.1.1. -/
def epk (header : Object) : Option Object := do
  let epk ← header.required "epk" Json.object?
  guard ("d" ∉ epk.names)
  return epk

/-- 4.6.1.1: only the parameters that are necessary to represent the key. -/
def RecommendedEpk (epk : Object) : Prop := epk.names ⊆ ["kty", "crv", "x", "y"]

/-- 4.6.1.2. -/
def apu (header : Object) : Option (Option Bytes) := header.optional "apu" Json.octets?

/-- 4.6.1.3. -/
def apv (header : Object) : Option (Option Bytes) := header.optional "apv" Json.octets?

/-- 4.6.2: the scheme of SP 800-56A, 6.2.2.2. The producer has the ephemeral private key of "epk". -/
def producer (crv : Crv) (Q : crv.K × crv.K) (ephemeral : Interval crv.D.n) : Agreement := fun epk _ KDF => do
  let Qe ← crv.readPoint epk
  guard (crv.D.mul ephemeral crv.D.G = some Qe)
  Sp80056a.onePassDH.U KDF crv.D Q ⟨ephemeral, Qe⟩

def recipient (crv : Crv) (d : Interval crv.D.n) : Agreement := fun epk _ KDF => do
  let Qe ← crv.readPoint epk
  Sp80056a.onePassDH.V KDF crv.D .fully d (some (Point.val (some Qe)))

/-- 4.6.2: `Datalen || Data`. -/
def counted (Data : Bytes) : Option Bits :=
  if h : Data.length < 2 ^ 32 then (Sp80056a.Counted.mk 32 Data h).bits else none

/-- 4.6.2: the parameters from AlgorithmID to SuppPrivInfo, where `id` is the value of "enc" or "alg". -/
def OtherInfo (header : Object) (id : String) (keydatalen : Nat) : Option Bits := do
  let (apu, apv) := (← apu header, ← apv header)
  guard (apu.isSome → apu ≠ apv)
  let AlgorithmID ← counted (ASCII id)
  let PartyUInfo ← counted (apu.elim [] (·))
  let PartyVInfo ← counted (apv.elim [] (·))
  let SuppPubInfo ← if h : keydatalen < 2 ^ 32 then some (binary keydatalen 32 h).toList else none
  let SuppPrivInfo := []
  return AlgorithmID ++ PartyUInfo ++ PartyVInfo ++ SuppPubInfo ++ SuppPrivInfo

/-- 4.6.2. -/
def ConcatKDF (keydatalen : Nat) (OtherInfo : Bits) : KeyDerivation keydatalen :=
  Sp80056a.oneStep (Sp80056c.Option1 Sp80056c.SHA_256 (2 ^ 64 - 1) (by simp [Sp80056c.SHA_256])) OtherInfo

/-- 4.6.2: the agreed-upon key of `n` octets. -/
def agreedKey (agreement : Agreement) (header : Object) (id : String) (n : Nat) : Option (Vector Byte n) := do
  let keydatalen := 8 * n
  bytesOfBitsMsb <$> agreement (← epk header) (ConcatKDF keydatalen (← OtherInfo header id keydatalen))

/-- 4.6.2: the parameters for key derivation in the manner of RFC 2631. -/
def RecommendedParties (header : Object) : Prop :=
  (∃ value ∈ apu header, ∀ X ∈ value, 8 * X.length = 512) ∧ "apv" ∉ header.names

/-- 4.6: the two ways to use the result. `cipher` wraps or unwraps. -/
def mode (agreement : Agreement) (cipher : (a : AES) → a.Key → Cipher) (header : Object) (alg : String)
    (n : Nat) : Option AES → KeyManagementMode n
  -- 1.
  | none => .directKeyAgreement do agreedKey agreement header (← enc header) n
  -- 2.
  | some a => .keyAgreementWithKeyWrapping (agreedKey agreement header alg (4 * a.Nk)) (cipher a)

end ECDH_ES

/-- 5.3: AES GCM with an IV of 96 bits and an Authentication Tag of 128 bits, here and in 4.7. -/
def AES_GCM.encrypt (a : AES) (key : a.Key) (IV : Vector Byte 12) (A P : Bytes) :
    Option (Vector Byte P.length × Vector Byte 16) :=
  if _ : P.length ≤ 2 ^ 36 - 32 ∧ A.length ≤ 2 ^ 61 - 1 then
    let (C, T) := GCM_AE (Rfc3394.AES (Nr := a.Nr) key) lengthsGCM 128 (bitsOfBytesMsb IV) (bitsOfBytesMsb P)
      (bitsOfBytesMsb A) (by simp [lengthsGCM]; omega)
    some (bytesOfBitsMsb (C.cast (by simp)), bytesOfBitsMsb (n := 16) T)
  else none

def AES_GCM.decrypt (a : AES) (key : a.Key) (IV : Vector Byte 12) (A C T : Bytes) : Option (Vector Byte C.length) := do
  let P ← GCM_AD (Rfc3394.AES (Nr := a.Nr) key) lengthsGCM 128 (bitsOfBytesMsb IV) (bitsOfBytesMsb C)
    (bitsOfBytesMsb A) (bitsOfBytesMsb T)
  return bytesOfBitsMsb (P.cast (by simp))

/-- 4.7.1.1. -/
def iv (header : Object) : Option (Vector Byte 12) := header.required "iv" Json.octets? >>= sized 12

/-- 4.7.1.2. -/
def tag (header : Object) : Option (Vector Byte 16) := header.required "tag" Json.octets? >>= sized 16

/-- 4.7. -/
def AES_GCM_KW.encrypt (a : AES) (KEK : a.Key) (header : Object) : Option Cipher := do
  let (iv, tag) := (← iv header, ← tag header)
  return fun CEK => do
    let (C, T) ← AES_GCM.encrypt a KEK iv [] CEK
    guard (T = tag)
    return C

def AES_GCM_KW.decrypt (a : AES) (KEK : a.Key) (header : Object) : Option Cipher := do
  let (iv, tag) := (← iv header, ← tag header)
  return fun JWE_Encrypted_Key => Vector.toList <$> AES_GCM.decrypt a KEK iv [] JWE_Encrypted_Key tag

/-- 4.8.1.1: the salt value. -/
def PBES2.salt (header : Object) (Alg : String) : Option Bytes := do
  let Salt_Input ← header.required "p2s" Json.octets?
  guard (Salt_Input.length ≥ 8)
  return UTF8 Alg ++ [0x00] ++ Salt_Input

/-- 4.8.1.1: the values of all encryption operations. -/
def PBES2.PermittedSalts (Salt_Inputs : List Bytes) : Prop := Salt_Inputs.Nodup

/-- 4.8.1.2. -/
def PBES2.count (header : Object) : Option Positive :=
  header.required "p2c" fun
    | .integer c => if h : 0 < c.toNat then some ⟨c.toNat, h⟩ else none
    | _ => none

def PBES2.RecommendedCount (c : Nat) : Prop := c ≥ 1000

/-- 4.8: a password that is a text string. -/
def PBES2.password (text : String) : Bytes := UTF8 text

/-- 4.8: the key encryption key. -/
def PBES2.derive (H : Hash) (a : AES) (password : Bytes) (header : Object) (Alg : String) : Option a.Key := do
  Rfc8018.PBKDF2 (Rfc8018.HMAC.PRF H) password (← salt header Alg) (← count header) ⟨4 * a.Nk, by cases a <;> decide⟩

def PBES2.encrypt (H : Hash) (a : AES) (password : Bytes) (header : Object) (Alg : String) : Option Cipher :=
  AES_KW.wrap a <$> derive H a password header Alg

def PBES2.decrypt (H : Hash) (a : AES) (password : Bytes) (header : Object) (Alg : String) : Option Cipher :=
  AES_KW.unwrap a <$> derive H a password header Alg

/-- 4.1. -/
inductive JWE.Algorithm
  | RSA1_5
  | RSA_OAEP (H : Hash)
  | AES_KW (a : AES)
  | dir
  | ECDH_ES (wrapping : Option AES)
  | AES_GCM_KW (a : AES)
  | PBES2 (H : Hash) (a : AES)

def JWE.algorithms : List (String × JWE.Algorithm) := [
  ("RSA1_5", .RSA1_5),
  ("RSA-OAEP", .RSA_OAEP SHA1.bytes),
  ("RSA-OAEP-256", .RSA_OAEP SHA256.bytes),
  ("A128KW", .AES_KW .A128),
  ("A192KW", .AES_KW .A192),
  ("A256KW", .AES_KW .A256),
  ("dir", .dir),
  ("ECDH-ES", .ECDH_ES none),
  ("ECDH-ES+A128KW", .ECDH_ES (some .A128)),
  ("ECDH-ES+A192KW", .ECDH_ES (some .A192)),
  ("ECDH-ES+A256KW", .ECDH_ES (some .A256)),
  ("A128GCMKW", .AES_GCM_KW .A128),
  ("A192GCMKW", .AES_GCM_KW .A192),
  ("A256GCMKW", .AES_GCM_KW .A256),
  ("PBES2-HS256+A128KW", .PBES2 SHA256.bytes .A128),
  ("PBES2-HS384+A192KW", .PBES2 SHA384.bytes .A192),
  ("PBES2-HS512+A256KW", .PBES2 SHA512.bytes .A256)]

/-- 4.1: the additional Header Parameters and the implementation requirements. -/
def JWE.Algorithm.parameters : JWE.Algorithm → List String
  | ECDH_ES _ => ["epk", "apu", "apv"]
  | AES_GCM_KW _ => ["iv", "tag"]
  | PBES2 _ _ => ["p2s", "p2c"]
  | _ => []

def JWE.requirements : List (String × String) := [
  ("RSA1_5", "Recommended-"), ("RSA-OAEP", "Recommended+"), ("RSA-OAEP-256", "Optional"), ("A128KW", "Recommended"),
  ("A192KW", "Optional"), ("A256KW", "Recommended"), ("dir", "Recommended"), ("ECDH-ES", "Recommended+"),
  ("ECDH-ES+A128KW", "Recommended"), ("ECDH-ES+A192KW", "Optional"), ("ECDH-ES+A256KW", "Recommended"),
  ("A128GCMKW", "Optional"), ("A192GCMKW", "Optional"), ("A256GCMKW", "Optional"), ("PBES2-HS256+A128KW", "Optional"),
  ("PBES2-HS384+A192KW", "Optional"), ("PBES2-HS512+A256KW", "Optional")]

/-- 4.1: the producer's side, with the random values of the algorithms. The key has to be one for the algorithm, and
a password is a key of the type "oct". -/
def encryptKey (key : Public) (PS : (n : Nat) → RSA1_5.Padding n) (seed : (n : Nat) → RBG n)
    (ephemeral : (crv : Crv) → Interval crv.D.n) : KeyManagement := fun header alg n => do
  match ← JWE.algorithms.lookup alg, key with
  | .RSA1_5, .RSA P => .keyEncryption <$> RSA1_5.encrypt P PS
  | .RSA_OAEP H, .RSA P => .keyEncryption <$> RSA_OAEP.encrypt H P (seed H.L)
  | .AES_KW a, .oct k => return .keyWrapping (AES_KW.wrap a (← sized _ k))
  | .dir, .oct k => return .directEncryption (← sized n k)
  | .ECDH_ES wrapping, .EC crv Q =>
    return ECDH_ES.mode (ECDH_ES.producer crv Q (ephemeral crv)) AES_KW.wrap header alg n wrapping
  | .AES_GCM_KW a, .oct k => .keyWrapping <$> AES_GCM_KW.encrypt a (← sized _ k) header
  | .PBES2 H a, .oct password => .keyWrapping <$> PBES2.encrypt H a password header alg
  | _, _ => none

/-- 4.1: the recipient's side. -/
def decryptKey (key : Private) : KeyManagement := fun header alg n => do
  match ← JWE.algorithms.lookup alg, key with
  | .RSA1_5, .RSA P d _ => .keyEncryption <$> RSA1_5.decrypt (.first P.n d)
  | .RSA_OAEP H, .RSA P d _ => .keyEncryption <$> RSA_OAEP.decrypt H (.first P.n d)
  | .AES_KW a, .oct k => return .keyWrapping (AES_KW.unwrap a (← sized _ k))
  | .dir, .oct k => return .directEncryption (← sized n k)
  | .ECDH_ES wrapping, .EC crv _ d =>
    return ECDH_ES.mode (ECDH_ES.recipient crv d) AES_KW.unwrap header alg n wrapping
  | .AES_GCM_KW a, .oct k => .keyWrapping <$> AES_GCM_KW.decrypt a (← sized _ k) header
  | .PBES2 H a, .oct password => .keyWrapping <$> PBES2.decrypt H a password header alg
  | _, _ => none

/-! ## 5 Cryptographic algorithms for content encryption -/

/-- 5.2.2: the parameters. `CBC_PKCS7` is AES-CBC with PKCS #7 padding for a given IV. -/
structure AES_CBC_HMAC_SHA2 where
  (ENC_KEY_LEN MAC_KEY_LEN T_LEN : Nat)
  H : Hash
  CBC_PKCS7 : (IV : Vector Byte 16) → Rfc8018.EncryptionScheme
  sizes : (∀ IV, ENC_KEY_LEN = (CBC_PKCS7 IV).dkLen) ∧ T_LEN ≤ H.L ∧ MAC_KEY_LEN ≤ H.L := by
    exact ⟨fun _ => rfl, by decide⟩

namespace AES_CBC_HMAC_SHA2
variable (X : AES_CBC_HMAC_SHA2)

abbrev Key := Vector Byte (X.MAC_KEY_LEN + X.ENC_KEY_LEN)

/-- 5.2.2.1: the secondary keys. -/
def keys (K : X.Key) : Vector Byte X.MAC_KEY_LEN × Vector Byte X.ENC_KEY_LEN :=
  -- 1.
  (Sec1.leftmost X.MAC_KEY_LEN K, Sec1.rightmost X.ENC_KEY_LEN K)

/-- 5.2.2.1. -/
def AL (A : Bytes) (h : 8 * A.length < 2 ^ 64 := by bound) : Vector Byte 8 :=
  -- 4.
  integerToOctets (8 * A.length) 8

/-- 5.2.2.1: the output of the MAC. -/
def M (MAC_KEY : Vector Byte X.MAC_KEY_LEN) (A : Bytes) (IV : Vector Byte 16) (E : Bytes) : Option (Vector Byte X.H.L) :=
  if h : 8 * A.length < 2 ^ 64 ∧ X.H.B + (A.length + 16 + E.length + 8) < X.H.max then
    -- 5.
    Rfc2104.HMAC X.H MAC_KEY (A ++ IV ++ E ++ AL A) (by have := X.sizes; have := X.H.sizes; bound)
  else none

/-- 5.2.2.1. -/
def encrypt (K : X.Key)
    -- 2.
    (IV : Vector Byte 16) (A P : Bytes) : Option (Bytes × Vector Byte X.T_LEN) := do
  let (MAC_KEY, ENC_KEY) := X.keys K
  -- 3.
  let E := (X.CBC_PKCS7 IV).encrypt (ENC_KEY.cast (X.sizes.1 IV)) P
  -- 5.
  let M ← X.M MAC_KEY A IV E
  let T := first X.T_LEN M.toList (by have := X.sizes; bound)
  -- 6.
  return (E, T)

/-- 5.2.2.2. -/
def decrypt (K : X.Key) (IV : Vector Byte 16) (A E T : Bytes) : Option Bytes := do
  -- 1.
  let (MAC_KEY, ENC_KEY) := X.keys K
  -- 2.
  let M ← X.M MAC_KEY A IV E
  guard (T = first X.MAC_KEY_LEN M.toList (by have := X.sizes; bound))
  -- 3., 4.
  (X.CBC_PKCS7 IV).decrypt (ENC_KEY.cast (X.sizes.1 IV)) E

/-- 5.2.6. -/
def contentEncryption : ContentEncryption where
  keyLength := X.MAC_KEY_LEN + X.ENC_KEY_LEN
  ivLength := 16
  encrypt CEK IV AAD M := (X.encrypt CEK IV AAD M).map fun (E, T) => (E, T)
  decrypt := X.decrypt

end AES_CBC_HMAC_SHA2

/-- 5.2.3. -/
def AES_128_CBC_HMAC_SHA_256 : AES_CBC_HMAC_SHA2 where
  ENC_KEY_LEN := 16
  MAC_KEY_LEN := 16
  H := SHA256.bytes
  T_LEN := 16
  CBC_PKCS7 := Rfc8018.AES128_CBC_Pad

/-- 5.2.4. -/
def AES_192_CBC_HMAC_SHA_384 : AES_CBC_HMAC_SHA2 where
  ENC_KEY_LEN := 24
  MAC_KEY_LEN := 24
  H := SHA384.bytes
  T_LEN := 24
  CBC_PKCS7 := Rfc8018.AES192_CBC_Pad

/-- 5.2.5. -/
def AES_256_CBC_HMAC_SHA_512 : AES_CBC_HMAC_SHA2 where
  ENC_KEY_LEN := 32
  MAC_KEY_LEN := 32
  H := SHA512.bytes
  T_LEN := 32
  CBC_PKCS7 := Rfc8018.AES256_CBC_Pad

/-- 5.3. -/
def AES_GCM.contentEncryption (a : AES) : ContentEncryption where
  keyLength := 4 * a.Nk
  ivLength := 12
  encrypt CEK IV AAD M := (encrypt a CEK IV AAD M).map fun (C, T) => (C, T)
  decrypt CEK IV AAD C T := Vector.toList <$> decrypt a CEK IV AAD C T

/-- 5.1. -/
def encryptions : List (String × ContentEncryption) := [
  ("A128CBC-HS256", AES_128_CBC_HMAC_SHA_256.contentEncryption),
  ("A192CBC-HS384", AES_192_CBC_HMAC_SHA_384.contentEncryption),
  ("A256CBC-HS512", AES_256_CBC_HMAC_SHA_512.contentEncryption),
  ("A128GCM", AES_GCM.contentEncryption .A128),
  ("A192GCM", AES_GCM.contentEncryption .A192),
  ("A256GCM", AES_GCM.contentEncryption .A256)]

/-- 5.1: the implementation requirements. -/
def encryptions.requirements : List (String × String) := [
  ("A128CBC-HS256", "Required"), ("A192CBC-HS384", "Optional"), ("A256CBC-HS512", "Required"),
  ("A128GCM", "Recommended"), ("A192GCM", "Optional"), ("A256GCM", "Recommended")]

/-! ## 7 IANA considerations -/

/-- 7.1: a registry of names with their usage locations. -/
def PermittedRegistry (registry : List (String × List String)) : Prop :=
  registry.Pairwise fun a b => a.1 = b.1 → ∀ location ∈ a.2, location ∉ b.2

/-- 7.1.1: the name, the usage locations and the implementation requirements in a registration. An algorithm is
`used` with JWS or JWE, other locations can be `approved`, and an algorithm can be `unsuitable` for direct use. -/
def PermittedName (name : String) : Prop := ∀ c ∈ name.toList, c.toNat < 128

def PermittedLocations (used : Bool) (approved locations : List String) : Prop :=
  locations ≠ [] ∧ locations ⊆ (if used then ["alg", "enc"] else ["JWK"]) ++ approved

def PermittedLevel (unsuitable : Bool) (level : String) : Prop :=
  (∃ word ∈ ["Required", "Recommended", "Optional", "Deprecated", "Prohibited"], ∃ sign ∈ ["", "+", "-"],
    level = word ++ sign) ∧ (unsuitable → level = "Prohibited")

/-- 7.5.1: the parameter names of each key type, by their information class. -/
def publicParameters : List (String × List String) := [("EC", ["crv", "x", "y"]), ("RSA", ["n", "e"])]

def privateParameters : List (String × List String) :=
  [("EC", ["d"]), ("RSA", ["d", "p", "q", "dp", "dq", "qi", "oth"]), ("oct", ["k"])]

/-- 7.6.2: the implementation requirements. -/
def Crv.requirements : List (String × String) :=
  [("P-256", "Recommended+"), ("P-384", "Optional"), ("P-521", "Optional")]

/-! ## 8 Security considerations -/

/-- 8.4: the IVs of all uses of one key. -/
def AES_GCM.PermittedIVs (IVs : List (Vector Byte 12)) : Prop :=
  Sp80038d.PermittedInvocations false IVs.length ∧ IVs.Nodup

/-- 8.5: the validation with a list of the algorithms that are acceptable to the application. -/
def validateAmong (key : Option Public) (acceptable : List String) (alg : String)
    (JWS_Signing_Input JWS_Signature : Bytes) : Bool :=
  alg ∈ acceptable ∧ validate key ("none" ∈ acceptable) alg JWS_Signing_Input JWS_Signature

/-- 8.7: the entire sets of key material of all encryptions of JWK or JWK Set objects. -/
def RecommendedKeyMaterial (sets : List (List Bytes)) : Prop := sets.Nodup

/-- 8.7: the suggestion of at least one new piece for each encryption. -/
def RecommendedNewPiece (earlier : List (List Bytes)) (set : List Bytes) : Prop :=
  ∃ piece ∈ set, ∀ old ∈ earlier, piece ∉ old

/-- 8.8: the number of octets in an ideal password. -/
def PBES2.IdealPassword (a : AES) (length : Nat) : Prop := length ≥ 4 * a.Nk

/-- 8.8: the number of octets in a password. -/
def PBES2.RecommendedPassword (alg : String) (length : Nat) : Prop :=
  (alg = "PBES2-HS256+A128KW" → 16 ≤ length ∧ length ≤ 128) ∧ (alg = "PBES2-HS512+A256KW" → 32 ≤ length ∧ length ≤ 128)

/-! ## A Algorithm identifier cross-reference -/

/-- A.1. -/
def JWS.identifiers : List (String × X690.OID) := [
  ("HS256", [1, 2, 840, 113549, 2, 9]),
  ("HS384", [1, 2, 840, 113549, 2, 10]),
  ("HS512", [1, 2, 840, 113549, 2, 11]),
  ("RS256", [1, 2, 840, 113549, 1, 1, 11]),
  ("RS384", [1, 2, 840, 113549, 1, 1, 12]),
  ("RS512", [1, 2, 840, 113549, 1, 1, 13]),
  ("ES256", [1, 2, 840, 10045, 4, 3, 2]),
  ("ES384", [1, 2, 840, 10045, 4, 3, 3]),
  ("ES512", [1, 2, 840, 10045, 4, 3, 4]),
  ("PS256", [1, 2, 840, 113549, 1, 1, 10]),
  ("PS384", [1, 2, 840, 113549, 1, 1, 10]),
  ("PS512", [1, 2, 840, 113549, 1, 1, 10])]

/-- A.2. -/
def JWE.identifiers : List (String × X690.OID) := [
  ("RSA1_5", [1, 2, 840, 113549, 1, 1, 1]),
  ("RSA-OAEP", [1, 2, 840, 113549, 1, 1, 7]),
  ("RSA-OAEP-256", [1, 2, 840, 113549, 1, 1, 7]),
  ("ECDH-ES", [1, 3, 132, 1, 12]),
  ("A128KW", [2, 16, 840, 1, 101, 3, 4, 1, 5]),
  ("A192KW", [2, 16, 840, 1, 101, 3, 4, 1, 25]),
  ("A256KW", [2, 16, 840, 1, 101, 3, 4, 1, 45])]

/-- A.3. -/
def encryptions.identifiers : List (String × X690.OID) := [
  ("A128CBC-HS256", [2, 16, 840, 1, 101, 3, 4, 1, 2]),
  ("A192CBC-HS384", [2, 16, 840, 1, 101, 3, 4, 1, 22]),
  ("A256CBC-HS512", [2, 16, 840, 1, 101, 3, 4, 1, 42]),
  ("A128GCM", [2, 16, 840, 1, 101, 3, 4, 1, 6]),
  ("A192GCM", [2, 16, 840, 1, 101, 3, 4, 1, 26]),
  ("A256GCM", [2, 16, 840, 1, 101, 3, 4, 1, 46])]

end Standards.Rfc7518
