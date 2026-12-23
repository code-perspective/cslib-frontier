import Standards.Fips180.Fast
import Standards.Rfc4648
import Standards.Rfc8032

/-!
# RFC 7515, JSON Web Signature (JWS) (May 2015)

`A || B` is `A ++ B`. A JSON value is a `Json`, and reading JSON text is an argument. A JWS Protected Header is its
JSON text, which is `none` if the header is not present. An unprotected header is the list of its members, which is
empty if the header is not present. A step that fails gives `none`. Both parties refuse a value that they read if it
breaks a requirement, unless the text gives the recipient a choice. A clause stands before the first clause that
uses it, so Appendix C is in section 2, and section 7 precedes section 5.
-/
namespace Standards.Rfc7515
open Rfc4648 (base64 base64url)

variable {α : Type}

/-! ## 1.1 Notational conventions, 2 terminology -/

/-- 1.1: `UTF8(STRING)`, and the string that an octet sequence represents. -/
def UTF8 (s : String) : Bytes := s.toByteArray.data.toList.map (·.toBitVec)

def UTF8.decode (X : Bytes) : Option String := String.fromUTF8? ⟨(X.map .ofBitVec).toArray⟩

/-- 1.1. -/
abbrev ASCII := Rfc8032.ascii

/-- 2: base64url encoding. -/
def BASE64URL (X : Bytes) : String := .ofList ((base64url.encode X).toList.takeWhile (· ≠ '='))

/-- C: the padding that is added to a string of this length. -/
def padding (length : Nat) : Option String :=
  match length % 4 with
  | 0 => ""
  | 2 => "=="
  | 3 => "="
  | _ => none

/-- 2, C: base64url decoding. -/
def BASE64URL.decode (s : String) : Option Bytes := do
  guard ('=' ∉ s.toList)
  base64url.decode true (s ++ (← padding s.length))

/-- 2, where `IsURI` is the syntax of RFC 3986. -/
def StringOrURI (IsURI : String → Prop) (s : String) : Prop := ':' ∈ s.toList → IsURI s

/-- 2: an octet sequence that has to have `n` octets. -/
def sized (n : Nat) (X : Bytes) : Option (Vector Byte n) := if _ : X.length = n then some (first n X) else none

/-- 3: a JSON value. A number without a fraction or an exponent is an `integer`. -/
inductive Json
  | null
  | bool (b : Bool)
  | integer (n : Int)
  | number (text : String)
  | string (s : String)
  | array (elements : List Json)
  | object (members : List (String × Json))

/-- 3: the members of a JSON object. -/
abbrev Object := List (String × Json)

def Object.names (o : Object) : List String := o.map (·.1)

/-- 3: a value of the expected type. The names in an object are unique. -/
def Json.string? : Json → Option String
  | string s => s
  | _ => none

def Json.array? (read : Json → Option α) : Json → Option (List α)
  | array elements => elements.mapM read
  | _ => none

def Json.object? : Json → Option Object
  | object members => if (Object.names members).Nodup then members else none
  | _ => none

def Json.octets? (v : Json) : Option Bytes := v.string? >>= BASE64URL.decode

def Json.ascii? (v : Json) : Option String := v.string?.filter (∀ c ∈ ·.toList, c.toNat < 128)

/-- 7.2.1: the value of a member that has to be absent if the value is empty. -/
def Json.nonEmptyObject? (v : Json) : Option Object := v.object?.filter (¬·.isEmpty)

/-- 5.3: the value of a member that has to be present, of one that can be absent, and of one with a value that
stands for its absence. -/
def Object.required (o : Object) (name : String) (read : Json → Option α) : Option α := o.lookup name >>= read

def Object.optional (o : Object) (name : String) (read : Json → Option α) : Option (Option α) :=
  (o.lookup name).mapM read

def Object.withDefault (o : Object) (name : String) (read : Json → Option α) (absent : α) : Option α :=
  (o.lookup name).elim absent read

/-- 5.1, step 4: the encoded header value. -/
def encodedHeader : (Protected_Header : Option String) → String
  | some header => BASE64URL (UTF8 header)
  | none => ""

/-- 2. -/
def JWS_Signing_Input (JWS_Protected_Header : Option String) (JWS_Payload : Bytes) : Bytes :=
  ASCII (encodedHeader JWS_Protected_Header ++ "." ++ BASE64URL JWS_Payload)

/-! ## 4 JOSE Header -/

/-- 4: what an implementation brings. It reads JSON text, and it understands some extension Header Parameters with
the values that a JOSE Header gives them. It is `strict` if it uses the option of 4.1.11. -/
structure Implementation where
  parse : String → Option Json
  understands : (name : String) → (header : Object) → Bool
  strict : Bool

/-- 4 and 7.2.1: the members of a JSON object that is given as text. There are none only if it is not present. -/
def Implementation.members (I : Implementation) : (text : Option String) → Option Object
  | some text => I.parse text >>= Json.nonEmptyObject?
  | none => some []

/-- 4: the union of the members, without duplicate names. -/
def JOSE_Header (Protected_Header unprotected : Object) : Option Object :=
  (Json.object (Protected_Header ++ unprotected)).object?

/-- 4: the Header Parameters that are designated as "MUST be understood". -/
def mustUnderstand : List String := ["alg", "crit"]

/-- 4.1. -/
def registered : List String := ["alg", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"]

/-- 4.1.1. -/
def alg (header : Object) : Option String := header.required "alg" Json.ascii?

def PermittedAlg (IsURI : String → Prop) (header : Object) : Prop := ∃ value ∈ alg header, StringOrURI IsURI value

/-- 4.1.1 and 4.2: a value or a name is registered, or it contains a Collision-Resistant Name. -/
def RecommendedName (registry : List String) (IsPublic : String → Prop) (name : String) : Prop :=
  name ∈ registry ∨ IsPublic name

/-- 4.1.2. -/
def jku (header : Object) : Option (Option String) := header.optional "jku" Json.string?

/-- 4.1.3. -/
def jwk (header : Object) : Option (Option Object) := header.optional "jwk" Json.object?

/-- 4.1.4. -/
def kid (header : Object) : Option (Option String) := header.optional "kid" Json.string?

/-- 4.1.4: the match with the "kid" parameter of a JWK. -/
def kid.agrees (header jwk : Object) : Bool := (kid header).join.any fun value => (kid jwk).join = value

/-- 4.1.5. -/
def x5u (header : Object) : Option (Option String) := header.optional "x5u" Json.string?

/-- 4.1.6: the value for a chain of certificates in DER, and the chain in a value. -/
def x5c (chain : List Bytes) (_h : chain ≠ [] := by bound) : Json :=
  .array (chain.map fun DER => .string (base64.encode DER))

def x5c.chain (v : Json) : Option (List Bytes) :=
  (v.array? fun v => v.string? >>= base64.decode true).filter (· ≠ [])

def x5c.read (header : Object) : Option (Option (List Bytes)) := header.optional "x5c" chain

/-- 4.1.7. -/
def x5t (DER : Bytes) (h : DER.length < 2 ^ 61 := by bound) : Json := .string (BASE64URL (Fips180.SHA1.bytes DER h))

def x5t.read (header : Object) : Option (Option (Vector Byte 20)) := header.optional "x5t" (·.octets? >>= sized 20)

/-- 4.1.8. -/
def x5t_S256 (DER : Bytes) (h : DER.length < 2 ^ 61 := by bound) : Json :=
  .string (BASE64URL (Fips180.SHA256.bytes DER h))

def x5t_S256.read (header : Object) : Option (Option (Vector Byte 32)) :=
  header.optional "x5t#S256" (·.octets? >>= sized 32)

/-- 4.1.9. -/
def typ (header : Object) : Option (Option String) := header.optional "typ" Json.string?

/-- 4.1.9: the recommended value for a media type, and the media type that a value stands for. -/
def shorten (mediaType : String) : String :=
  let application := "application/".toList
  let rest := mediaType.toList.drop application.length
  if application <+: mediaType.toList ∧ '/' ∉ rest then .ofList rest else mediaType

def mediaType (value : String) : String := if '/' ∉ value.toList then "application/" ++ value else value

/-- 4.1.10. -/
def cty (header : Object) : Option (Option String) := header.optional "cty" Json.string?

/-- 4.1: the optional parameters from 4.1.2 to 4.1.10 have values of their types. -/
def PermittedTypes (header : Object) : Prop :=
  (jku header).isSome ∧ (jwk header).isSome ∧ (kid header).isSome ∧ (x5u header).isSome ∧ (x5c.read header).isSome ∧
    (x5t.read header).isSome ∧ (x5t_S256.read header).isSome ∧ (typ header).isSome ∧ (cty header).isSome

/-- 4.1.11: the list, if the parameter is used. -/
def crit (header : Object) : Option (Option (List String)) := header.optional "crit" (Json.array? Json.string?)

/-- 4.1.11: the constraints on its use, where `defined` has the names that the specifications define. -/
def crit.allowed (defined : List String) (header unprotected : Object) (names : List String) : Bool :=
  (∀ name ∈ names, name ∉ defined ∧ name ∈ header.names) ∧ names.Nodup ∧ names ≠ [] ∧ "crit" ∉ unprotected.names

/-- 4.1.11: the rules for producers and for recipients. -/
def crit.produce (defined : List String) (header unprotected : Object) : Option Unit := do
  guard ((← crit header).all (allowed defined header unprotected))

def crit.process (I : Implementation) (defined : List String) (header unprotected : Object) : Option Unit := do
  guard ((← crit header).all fun names =>
    (∀ name ∈ names, name ∈ defined ∨ I.understands name header) ∧
    (I.strict → allowed defined header unprotected names))

/-- 4.3. -/
def PrivateName (registry : List String) (IsPublic : String → Prop) (name : String) : Prop :=
  ¬(name ∈ registry ∨ IsPublic name)

/-! ## 7 Serializations -/

/-- 7: the serialized values for the components of a JWS. -/
structure Signature where
  «protected» : Option String
  header : Object
  signature : String

structure JWS where
  payload : String
  signatures : List Signature

/-- 7.1: the parts between the periods. -/
def parts (s : String) : List String := (s.toList.splitOn '.').map .ofList

/-- 7.1. -/
def JWS.compact : JWS → Option String
  | ⟨payload, [⟨some «protected», [], signature⟩]⟩ => «protected» ++ "." ++ payload ++ "." ++ signature
  | _ => none

def JWS.ofCompact (s : String) : Option JWS :=
  match parts s with
  | [«protected», payload, signature] => some ⟨payload, [⟨«protected», [], signature⟩]⟩
  | _ => none

/-- 7.2.1: a member that is present if its value is. -/
def member (name : String) (value : Option Json) : Object := value.toList.map (name, ·)

def nonEmptyObject (o : Object) : Option Json := if o.isEmpty then none else some (.object o)

/-- 7.2.1: the members of an element of the "signatures" array. -/
def Signature.members (s : Signature) : Object :=
  member "protected" (s.protected.map .string) ++ member "header" (nonEmptyObject s.header) ++
    [("signature", .string s.signature)]

def Signature.ofMembers (o : Object) : Option Signature := do
  return ⟨← o.optional "protected" Json.string?, ← o.withDefault "header" Json.nonEmptyObject? [],
    ← o.required "signature" Json.string?⟩

/-- 7.2.1 and 3.2: one or both of the headers are present. -/
def Signature.PermittedHeaders (s : Signature) : Prop := s.protected.isSome ∨ ¬s.header.isEmpty

/-- 7.2.1. -/
def JWS.general (jws : JWS) : Object :=
  [("payload", .string jws.payload), ("signatures", .array (jws.signatures.map fun s => .object s.members))]

def JWS.ofGeneral (o : Object) : Option JWS := do
  return ⟨← o.required "payload" Json.string?,
    ← o.required "signatures" (Json.array? fun v => v.object? >>= Signature.ofMembers)⟩

/-- 7.2.2. -/
def JWS.flattened : JWS → Option Object
  | ⟨payload, [s]⟩ => ("payload", .string payload) :: s.members
  | _ => none

def JWS.ofFlattened (o : Object) : Option JWS := do
  guard ("signatures" ∉ o.names)
  return ⟨← o.required "payload" Json.string?, [← Signature.ofMembers o]⟩

/-- 7: the serialization that an application uses. -/
inductive Serialization | compact | general | flattened

/-! ## 5 Producing and consuming JWSs -/

/-- 5.1: a digital signature or MAC operation with its headers. `sign` has the key and the random values. -/
structure Operation where
  JWS_Protected_Header : Option String
  JWS_Unprotected_Header : Object
  sign : (alg : String) → (JWS_Signing_Input : Bytes) → IfEnds (Option Bytes)

/-- 5.1: the steps that are repeated for each operation. -/
def computeSignature (I : Implementation) (JWS_Payload : Bytes) (op : Operation) : IfEnds (Option Signature) := do
  -- 3.
  let some alg := (do
    let members ← I.members op.JWS_Protected_Header
    let header ← JOSE_Header members op.JWS_Unprotected_Header
    crit.produce registered header op.JWS_Unprotected_Header
    alg header) | return none
  -- 4.
  let «protected» := op.JWS_Protected_Header.map fun header => encodedHeader (some header)
  -- 5.
  let some JWS_Signature ← op.sign alg (JWS_Signing_Input op.JWS_Protected_Header JWS_Payload) | return none
  -- 6.
  return some ⟨«protected», op.JWS_Unprotected_Header, BASE64URL JWS_Signature⟩

/-- 5.1. -/
def create (I : Implementation)
    -- 1.
    (JWS_Payload : Bytes) (operations : List Operation) : IfEnds (Option JWS) := do
  -- 2.
  let payload := BASE64URL JWS_Payload
  -- 7.
  let signatures ← operations.mapM (computeSignature I JWS_Payload)
  -- 8.
  return (signatures.mapM id).map (⟨payload, ·⟩)

/-- 5.2: the validation in the manner defined for the algorithm, with the key that the header or the application
identifies. -/
abbrev Validator := (header : Object) → (alg : String) → (JWS_Signing_Input JWS_Signature : Bytes) → Bool

variable (I : Implementation) (V : Validator)

/-- 5.2: the steps for each digital signature or MAC value, and whether the validation succeeded. A failure in a
header makes the JWS invalid (4, 4.1.11 and 10.12). -/
def validateSignature (JWS_Payload : Bytes) (s : Signature) : Option Bool := do
  -- 2.
  let octets ← s.protected.mapM BASE64URL.decode
  -- 3.
  let JWS_Protected_Header ← octets.mapM UTF8.decode
  let members ← I.members JWS_Protected_Header
  -- 4.
  let header ← JOSE_Header members s.header
  -- 5.
  crit.process I registered header s.header
  -- 7.
  return (BASE64URL.decode s.signature).any fun JWS_Signature =>
    -- 8.
    (alg header).any fun alg => V header alg (JWS_Signing_Input JWS_Protected_Header JWS_Payload) JWS_Signature

/-- 5.2: the JWS Payload, and which of the validations succeeded. -/
def JWS.validate (jws : JWS) : Option (Bytes × List Bool) := do
  -- 6.
  let JWS_Payload ← BASE64URL.decode jws.payload
  -- 9.
  let succeeded ← jws.signatures.mapM (validateSignature I V JWS_Payload)
  -- 10.
  guard (true ∈ succeeded)
  return (JWS_Payload, succeeded)

/-- 5.2. -/
def validate (serialization : Serialization) (representation : String) : Option (Bytes × List Bool) := do
  -- 1.
  let jws ← match serialization with
    | .compact => JWS.ofCompact representation
    | .general => I.members representation >>= JWS.ofGeneral
    | .flattened => I.members representation >>= JWS.ofFlattened
  jws.validate I V

/-- 5.2: the application decision, where `required` has the positions of the values that have to validate. -/
def PermittedAcceptance (required : List Nat) (succeeded : List Bool) : Prop :=
  (∀ i ∈ required, succeeded[i]? = some true) ∧ true ∈ succeeded

/-! ## 6 Key identification -/

/-- 6: the Header Parameters that can identify the key. -/
def identifying : List String := ["jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256"]

/-- 6: the Header Parameters whose information is `used` in a trust decision, which may rest on a key only. -/
def PermittedTrust (keyOnly : Bool) (used : List String) (unprotected : Object) : Prop :=
  keyOnly ∨ ∀ name ∈ used, name ∉ unprotected.names

/-- 6: the header identifies the key, unless the application has another means to determine it. -/
def RecommendedIdentification (otherMeans : Bool) (header : Object) : Prop :=
  otherMeans ∨ ∃ name ∈ identifying, name ∈ header.names

/-! ## 9 IANA considerations -/

/-- 9.1.1: the name and the usage locations in a registration. The Designated Experts can allow an `exception`. -/
def RecommendedShort (name : String) : Prop := name.length ≤ 8

def PermittedCase (exception : Bool) (registry : List String) (name : String) : Prop :=
  exception ∨ ∀ other ∈ registry, other ≠ name → other.toList.map Char.toLower ≠ name.toList.map Char.toLower

def RecommendedLocations (locations : List String) : Prop := locations ≠ [] ∧ locations ⊆ ["JWS", "JWE"]

/-- 9.2.1. -/
def Serialization.mediaType : Serialization → String
  | compact => "application/jose"
  | general | flattened => "application/jose+json"

/-! ## 10 Security considerations -/

/-- 10.1: the bits of entropy for a key. -/
def RecommendedEntropy (bits : Nat) : Prop := bits ≥ 128

/-- 10.7: two of the ways to mitigate a substitution. `field` is the value in the application payload. -/
def AlgProtected (Protected_Header : Object) : Prop := "alg" ∈ Protected_Header.names

def AlgMatched (header : Object) (field : String) : Prop := alg header = field

/-! ## F Detached content -/

/-- F: the deletion and the re-insertion of the payload representation. -/
def detachCompact (jws : JWS) : Option String := { jws with payload := "" }.compact

def reinsertCompact (s : String) (JWS_Payload : Bytes) : Option JWS := do
  return { ← JWS.ofCompact s with payload := BASE64URL JWS_Payload }

def detachJSON (o : Object) : Object := o.filter (·.1 ≠ "payload")

def reinsertJSON (o : Object) (JWS_Payload : Bytes) : Object := ("payload", .string (BASE64URL JWS_Payload)) :: o

end Standards.Rfc7515
