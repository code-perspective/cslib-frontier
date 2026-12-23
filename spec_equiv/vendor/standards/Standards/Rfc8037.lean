import Standards.Rfc7518

/-!
# RFC 8037, CFRG Elliptic Curve Diffie-Hellman (ECDH) and Signatures in JSON Object Signing and Encryption (JOSE)
(January 2017)

The notation, JSON values and headers are those of `Standards.Rfc7515`. A failure is `none` or `false`.
-/
namespace Standards.Rfc8037
open Rfc7515 Rfc7516 Rfc7518 Rfc8032

/-! ## 2 Key type "OKP" -/

/-- 2: the subtypes of 3.1 and 3.2, and the lengths that RFC 8032 and RFC 7748 give their keys. -/
inductive Crv | Ed25519 | Ed448 | X25519 | X448
  deriving DecidableEq

def Crv.name : Crv → String
  | Ed25519 => "Ed25519"
  | Ed448 => "Ed448"
  | X25519 => "X25519"
  | X448 => "X448"

abbrev Crv.size : Crv → Nat
  | Ed25519 | X25519 => 32
  | Ed448 => 57
  | X448 => 56

abbrev Crv.Octets (crv : Crv) := Vector Byte crv.size

/-- 2. -/
structure Public where
  crv : Crv
  x : crv.Octets
  deriving DecidableEq

structure Private extends Public where
  d : crv.Octets

def Public.toJWK (key : Public) : Object :=
  [("kty", .string "OKP"), ("crv", .string key.crv.name), ("x", .string (BASE64URL key.x))]

def Private.toJWK (key : Private) : Object := key.toPublic.toJWK ++ [("d", .string (BASE64URL key.d))]

/-- 2: the parameters that public and private keys share. -/
def readPublic (jwk : Object) : Option Public := do
  guard ((← kty jwk) = "OKP")
  let name ← jwk.required "crv" Json.string?
  let crv ← [Crv.Ed25519, .Ed448, .X25519, .X448].find? (·.name = name)
  return ⟨crv, ← jwk.required "x" Json.octets? >>= sized _⟩

def Public.ofJWK (jwk : Object) : Option Public := do
  guard ("d" ∉ jwk.names)
  readPublic jwk

def Private.ofJWK (jwk : Object) : Option Private := do
  return ⟨← readPublic jwk, ← jwk.required "d" Json.octets? >>= sized _⟩

/-- 2: the hash input of the JWK Thumbprint (RFC 7638, section 3), and the thumbprint. -/
def Public.canonical (key : Public) : String :=
  "{\"crv\":\"" ++ key.crv.name ++ "\",\"kty\":\"OKP\",\"x\":\"" ++ BASE64URL key.x ++ "\"}"

def Public.thumbprint (key : Public) (H : Hash) (h : (UTF8 key.canonical).length < H.max := by bound) :
    Vector Byte H.L :=
  H (UTF8 key.canonical) h

/-! ## 3 Algorithms -/

/-- 3.1.1: Ed448 has the empty context. -/
def noContext : Context := ⟨[], by decide⟩

/-- 3.1.1. -/
def sign (key : Private) (alg : String) (JWS_Signing_Input : Bytes) : Option Bytes := do
  guard (alg = "EdDSA")
  match key with
  | ⟨⟨.Ed25519, x⟩, d⟩ =>
    guard (x = Ed25519.publicKey d)
    if _ : Ed25519.Short JWS_Signing_Input then return Ed25519.sign .Ed25519 d JWS_Signing_Input else none
  | ⟨⟨.Ed448, x⟩, d⟩ =>
    guard (x = Ed448.publicKey d)
    return Ed448.sign (.Ed448 noContext) d JWS_Signing_Input
  | _ => none

/-- 3.1.2, with either equation of RFC 8032. -/
def validate (e : Equation) (key : Public) (alg : String) (JWS_Signing_Input JWS_Signature : Bytes) : Bool :=
  alg = "EdDSA" && match key with
  | ⟨.Ed25519, x⟩ => (sized 64 JWS_Signature).any fun signature =>
    if _ : Ed25519.Short JWS_Signing_Input then Ed25519.verify e .Ed25519 x JWS_Signing_Input signature else false
  | ⟨.Ed448, x⟩ => (sized 114 JWS_Signature).any (Ed448.verify e (.Ed448 noContext) x JWS_Signing_Input)
  | _ => false

/-- 3.2: the ECDH function applied, and the standard base point. -/
def ECDH : (crv : Crv) → (scalar u : crv.Octets) → Option crv.Octets
  | .X25519, scalar, u => Rfc7748.X25519 scalar u
  | .X448, scalar, u => Rfc7748.X448 scalar u
  | _, _, _ => none

def base : (crv : Crv) → Option crv.Octets
  | .X25519 => Rfc7748.base25519
  | .X448 => Rfc7748.base448
  | _ => none

/-- 3.2.1: the ephemeral public key. -/
def ephemeralPublic (crv : Crv) (ephemeral : crv.Octets) : Option Public := do
  return ⟨crv, ← ECDH crv ephemeral (← base crv)⟩

/-- 3.2.1: only the parameters that are necessary to represent the key (RFC 7518, 4.6.1.1). -/
def RecommendedEpk (epk : Object) : Prop := epk.names ⊆ ["kty", "crv", "x"]

variable (checks : Bool)

/-- 3.2.1 and 4: the Z value. A party that `checks` refuses the all-zero value (RFC 7748, sections 6 and 7). -/
def Z (crv : Crv) (scalar u : crv.Octets) : Option crv.Octets :=
  (ECDH crv scalar u).filter fun Z => checks → ¬Rfc7748.isAllZero Z

/-- 3.2.1: the two sides of the key agreement. -/
def producer (key : Public) (ephemeral : key.crv.Octets) : ECDH_ES.Agreement := fun epk _ KDF => do
  guard ((← Public.ofJWK epk) = (← ephemeralPublic key.crv ephemeral))
  KDF (← Z checks key.crv ephemeral key.x)

def recipient (key : Private) : ECDH_ES.Agreement := fun epk _ KDF => do
  let epk ← Public.ofJWK epk
  if h : epk.crv = key.crv then KDF (← Z checks key.crv key.d (h ▸ epk.x)) else none

/-- 3.2: the ECDH-ES algorithms of RFC 7518 with these keys. -/
def encryptKey (key : Public) (ephemeral : key.crv.Octets) : KeyManagement := fun header alg n => do
  let .ECDH_ES wrapping ← JWE.algorithms.lookup alg | none
  return ECDH_ES.mode (producer checks key ephemeral) AES_KW.wrap header alg n wrapping

def decryptKey (key : Private) : KeyManagement := fun header alg n => do
  let .ECDH_ES wrapping ← JWE.algorithms.lookup alg | none
  return ECDH_ES.mode (recipient checks key) AES_KW.unwrap header alg n wrapping

/-! ## 4 Security considerations -/

/-- 4: the nominal security strength in bits. -/
def Crv.strength : Crv → Option Nat
  | X25519 => some 126
  | X448 => some 223
  | _ => none

/-- 4: the number of bits in the keys of symmetric encryption. -/
def RecommendedKeyLength (crv : Crv) (bits : Nat) : Prop := crv = .X448 → bits = 256

/-! ## 5 IANA considerations -/

/-- 5: the parameter names by their information class, and the implementation requirements. -/
def publicParameters : List (String × List String) := [("OKP", ["crv", "x"])]

def privateParameters : List (String × List String) := [("OKP", ["d"])]

def requirements : List (String × String) :=
  ["OKP", "EdDSA", "Ed25519", "Ed448", "X25519", "X448"].map (·, "Optional")

end Standards.Rfc8037
