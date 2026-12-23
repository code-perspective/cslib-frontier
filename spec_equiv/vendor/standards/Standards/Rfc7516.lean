import Standards.Rfc7515

/-!
# RFC 7516, JSON Web Encryption (JWE) (May 2015)

The notation, JSON values and headers are those of `Standards.Rfc7515`. The algorithms are arguments. A step that fails
gives `none`. A clause stands before the first clause that uses it, so section 7 precedes section 5.
-/
namespace Standards.Rfc7516
open Rfc7515

/-! ## 2 Terminology -/

/-- 2 and 4.1.2: an AEAD algorithm with a specified key length. Encryption gives the ciphertext and the
Authentication Tag. -/
structure ContentEncryption where
  (keyLength ivLength : Nat)
  encrypt : (CEK : Vector Byte keyLength) → (IV : Vector Byte ivLength) → (AAD M : Bytes) → Option (Bytes × Bytes)
  decrypt : (CEK : Vector Byte keyLength) → (IV : Vector Byte ivLength) → (AAD C T : Bytes) → Option Bytes

/-- 2: a Key Management Mode for a CEK of `n` octets, with the keys of one party. `cipher` encrypts the CEK for the
producer, and decrypts the JWE Encrypted Key for the recipient. -/
inductive KeyManagementMode (n : Nat)
  | keyEncryption (cipher : Bytes → Option Bytes)
  | keyWrapping (cipher : Bytes → Option Bytes)
  | directKeyAgreement (agreed : Option (Vector Byte n))
  | keyAgreementWithKeyWrapping {k : Nat} (agreed : Option (Vector Byte k))
      (cipher : Vector Byte k → Bytes → Option Bytes)
  | directEncryption (shared : Vector Byte n)

/-! ## 4 JOSE Header -/

/-- 4: the Header Parameters that are designated as "MUST be understood". -/
def mustUnderstand : List String := ["alg", "enc", "zip", "crit"]

/-- 4.1, and the names that RFC 7518 defines for use with JWE. -/
def registered : List String :=
  ["alg", "enc", "zip", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"] ++
  ["epk", "apu", "apv", "iv", "tag", "p2s", "p2c"]

/-- 4.1.1: the algorithm that "alg" identifies, with the key that the header or the application identifies. -/
abbrev KeyManagement := (header : Object) → (alg : String) → (n : Nat) → Option (KeyManagementMode n)

/-- 4.1.2. -/
def enc (header : Object) : Option String := header.required "enc" Json.ascii?

def PermittedEnc (IsURI : String → Prop) (header : Object) : Prop := ∃ value ∈ enc header, StringOrURI IsURI value

/-- 4.1.3: a compression algorithm. -/
structure Compression where
  compress : Bytes → Bytes
  uncompress : Bytes → Option Bytes

/-- 4.1.2 and 4.1.3: the algorithms that an implementation supports. `otherZip` has those other than DEFLATE. -/
structure Algorithms where
  enc : String → Option ContentEncryption
  DEFLATE : Compression
  otherZip : String → Option Compression

/-- 4.1.3: the compression algorithm, if any. -/
def zip (A : Algorithms) (header unprotected : Object) : Option (Option Compression) := do
  guard ("zip" ∉ unprotected.names)
  header.optional "zip" fun v => do
    match ← v.string? with
    | "DEF" => A.DEFLATE
    | other => A.otherZip other

/-! ## 7 Serializations -/

/-- 7: the serialized values for the components of a JWE. -/
structure Recipient where
  header : Object
  encrypted_key : String

structure JWE where
  «protected» : Option String
  unprotected : Object
  recipients : List Recipient
  aad : Option String
  (iv ciphertext tag : String)

/-- 7.1. -/
def JWE.compact : JWE → Option String
  | ⟨some «protected», [], [⟨[], encrypted_key⟩], none, iv, ciphertext, tag⟩ =>
    «protected» ++ "." ++ encrypted_key ++ "." ++ iv ++ "." ++ ciphertext ++ "." ++ tag
  | _ => none

def JWE.ofCompact (s : String) : Option JWE :=
  match parts s with
  | [«protected», encrypted_key, iv, ciphertext, tag] =>
    some ⟨«protected», [], [⟨[], encrypted_key⟩], none, iv, ciphertext, tag⟩
  | _ => none

/-- 7.2.1: a value that is present if it is non-empty, and the value of such a member. -/
def nonEmptyString (s : String) : Option Json := if s = "" then none else some (.string s)

def nonEmptyString? (v : Json) : Option String := v.string?.filter (· ≠ "")

/-- 7.2.1: the members of an element of the "recipients" array. -/
def Recipient.members (r : Recipient) : Object :=
  member "header" (nonEmptyObject r.header) ++ member "encrypted_key" (nonEmptyString r.encrypted_key)

def Recipient.ofMembers (o : Object) : Option Recipient := do
  return ⟨← o.withDefault "header" Json.nonEmptyObject? [], ← o.withDefault "encrypted_key" nonEmptyString? ""⟩

/-- 7.2.1: the top-level object with these members for the recipients, and the JWE in such an object. -/
def JWE.members (jwe : JWE) (recipients : Object) : Object :=
  member "protected" (jwe.protected.map .string) ++ member "unprotected" (nonEmptyObject jwe.unprotected) ++
    recipients ++ member "aad" (jwe.aad.map .string) ++ member "iv" (nonEmptyString jwe.iv) ++
    [("ciphertext", .string jwe.ciphertext)] ++ member "tag" (nonEmptyString jwe.tag)

def JWE.ofMembers (o : Object) (recipients : List Recipient) : Option JWE := do
  return ⟨← o.optional "protected" Json.string?, ← o.withDefault "unprotected" Json.nonEmptyObject? [], recipients,
    ← o.optional "aad" nonEmptyString?, ← o.withDefault "iv" nonEmptyString? "",
    ← o.required "ciphertext" Json.string?, ← o.withDefault "tag" nonEmptyString? ""⟩

/-- 7.2.1. -/
def JWE.general (jwe : JWE) : Object :=
  jwe.members [("recipients", .array (jwe.recipients.map fun r => .object r.members))]

def JWE.ofGeneral (o : Object) : Option JWE := do
  ofMembers o (← o.required "recipients" (Json.array? fun v => v.object? >>= Recipient.ofMembers))

/-- 7.2.2. -/
def JWE.flattened (jwe : JWE) : Option Object :=
  match jwe.recipients with
  | [r] => jwe.members r.members
  | _ => none

def JWE.ofFlattened (o : Object) : Option JWE := do
  guard ("recipients" ∉ o.names)
  ofMembers o [← Recipient.ofMembers o]

/-! ## 5 Producing and consuming JWEs -/

/-- 5.1: the Additional Authenticated Data encryption parameter, here and in 5.2. -/
def AAD (JWE_Protected_Header : Option String) (JWE_AAD : Option Bytes) : Bytes :=
  -- 13.
  let Encoded_Protected_Header := encodedHeader JWE_Protected_Header
  -- 14.
  match JWE_AAD with
  | none => ASCII Encoded_Protected_Header
  | some JWE_AAD => ASCII (Encoded_Protected_Header ++ "." ++ BASE64URL JWE_AAD)

/-- 5.1: the CEK and the JWE Encrypted Key. -/
def encryptKey {n : Nat} (random : RBG n) : KeyManagementMode n → Option (Vector Byte n × Bytes)
  | .keyEncryption encrypt | .keyWrapping encrypt => do
    -- 2.
    let CEK ← random
    -- 4.
    return (CEK, ← encrypt CEK)
  | .keyAgreementWithKeyWrapping agreed wrap => do
    -- 2.
    let CEK ← random
    -- 3., 4.
    return (CEK, ← wrap (← agreed) CEK)
  -- 3., 5.
  | .directKeyAgreement agreed => do return (← agreed, [])
  -- 5., 6.
  | .directEncryption shared => some (shared, [])

/-- 5.1 and 7.2.1: the value that all recipients share. -/
def shared {α : Type} [DecidableEq α] : List α → Option α
  | x :: rest => if ∀ y ∈ rest, y = x then x else none
  | [] => none

variable (I : Implementation) (A : Algorithms)

/-- 5.1. A recipient is given by its JWE Per-Recipient Unprotected Header and its key. The lengths of the random
values depend on "enc". -/
def encrypt (JWE_Protected_Header : Option String) (unprotected : Object) (recipients : List (Object × KeyManagement))
    (JWE_AAD plaintext : Bytes) (randomCEK randomIV : (n : Nat) → RBG n) : Option JWE := do
  -- 12.
  let members ← I.members JWE_Protected_Header
  let headers ← recipients.mapM fun (own, K) => do
    let header ← JOSE_Header members (unprotected ++ own)
    crit.produce registered header (unprotected ++ own)
    return (own, header, K)
  let E ← A.enc (← shared (← headers.mapM fun (_, header, _) => enc header))
  -- 8.
  let keys ← headers.mapM fun (own, header, K) => do
    -- 1.
    let mode ← K header (← alg header) E.keyLength
    let (CEK, JWE_Encrypted_Key) ← encryptKey (randomCEK _) mode
    -- 7.
    return (CEK, Recipient.mk own (BASE64URL JWE_Encrypted_Key))
  let CEK ← shared (keys.map (·.1))
  -- 9.
  let IV ← (if E.ivLength > 0 then randomIV E.ivLength else sized _ [])
  -- 11.
  let M := (← zip A members (unprotected ++ recipients.flatMap (·.1))).elim plaintext (·.compress plaintext)
  let JWE_AAD := if JWE_AAD = [] then none else some JWE_AAD
  -- 15.
  let (JWE_Ciphertext, JWE_Authentication_Tag) ← E.encrypt CEK IV (AAD JWE_Protected_Header JWE_AAD) M
  -- 19.
  return {
    «protected» := JWE_Protected_Header.map fun header => encodedHeader (some header)
    unprotected
    recipients := keys.map (·.2)
    -- 10.
    iv := BASE64URL IV
    -- 16.
    ciphertext := BASE64URL JWE_Ciphertext
    -- 17.
    tag := BASE64URL JWE_Authentication_Tag
    -- 18.
    aad := JWE_AAD.map BASE64URL }

/-- 5.2: the CEK. `substitute` is the randomly generated CEK of 11.5, and `none` for a recipient that does not
substitute one. -/
def decryptKey {n : Nat} (substitute : RBG n) (JWE_Encrypted_Key : Bytes) : KeyManagementMode n → Option (Vector Byte n)
  -- 9.
  | .keyEncryption decrypt | .keyWrapping decrypt => (decrypt JWE_Encrypted_Key >>= sized n) <|> substitute
  | .keyAgreementWithKeyWrapping agreed unwrap => do
    -- 8.
    let key ← agreed
    -- 9.
    (unwrap key JWE_Encrypted_Key >>= sized n) <|> substitute
  | .directKeyAgreement agreed => do
    -- 8.
    let CEK ← agreed
    -- 10.
    guard (JWE_Encrypted_Key = [])
    return CEK
  | .directEncryption shared => do
    -- 10.
    guard (JWE_Encrypted_Key = [])
    -- 11.
    return shared

variable (K : KeyManagement) (substitute : (n : Nat) → (recipient : Nat) → RBG n)

/-- 5.2: the plaintext, and for which of the recipients the decryption succeeded. A failure in a header makes the JWE
invalid (4, 4.1.13 and 7.2.1). -/
def JWE.decrypt (jwe : JWE) : Option (Bytes × List Bool) := do
  -- 2.
  let octets ← jwe.protected.mapM BASE64URL.decode
  let recipients ← jwe.recipients.mapM fun r => do return (r.header, ← BASE64URL.decode r.encrypted_key)
  let IV ← BASE64URL.decode jwe.iv
  let JWE_Ciphertext ← BASE64URL.decode jwe.ciphertext
  let JWE_Authentication_Tag ← BASE64URL.decode jwe.tag
  let JWE_AAD ← jwe.aad.mapM BASE64URL.decode
  -- 3.
  let JWE_Protected_Header ← octets.mapM UTF8.decode
  let members ← I.members JWE_Protected_Header
  -- 13.
  let headers ← recipients.mapM fun (own, JWE_Encrypted_Key) => do
    -- 4.
    let header ← JOSE_Header members (jwe.unprotected ++ own)
    -- 5.
    crit.process I registered header (jwe.unprotected ++ own)
    return (header, JWE_Encrypted_Key)
  let E ← A.enc (← shared (← headers.mapM fun (header, _) => enc header))
  let compression ← zip A members (jwe.unprotected ++ recipients.flatMap (·.1))
  let plaintexts := headers.mapIdx fun i (header, JWE_Encrypted_Key) => do
    -- 6., 7.
    let mode ← K header (← alg header) E.keyLength
    -- 12.
    let CEK ← decryptKey (substitute _ i) JWE_Encrypted_Key mode
    -- 14., 15., 16.
    let M ← E.decrypt CEK (← sized _ IV) (AAD JWE_Protected_Header JWE_AAD) JWE_Ciphertext JWE_Authentication_Tag
    -- 17.
    compression.elim M (·.uncompress M)
  -- 18.
  return (← plaintexts.findSome? id, plaintexts.map (·.isSome))

/-- 5.2. -/
def decrypt (serialization : Serialization) (representation : String) : Option (Bytes × List Bool) := do
  -- 1.
  let jwe ← match serialization with
    | .compact => JWE.ofCompact representation
    | .general => I.members representation >>= JWE.ofGeneral
    | .flattened => I.members representation >>= JWE.ofFlattened
  jwe.decrypt I A K substitute

/-! ## 9 Distinguishing between JWS and JWE objects -/

/-- 9: the four methods. -/
inductive Kind | JWS | JWE
  deriving DecidableEq

def Kind.ofSegments (s : String) : Option Kind :=
  match (parts s).length with
  | 3 => JWS
  | 5 => JWE
  | _ => none

def Kind.ofMembers (o : Object) : Option Kind :=
  if "payload" ∈ o.names ∧ "ciphertext" ∉ o.names then JWS
  else if "ciphertext" ∈ o.names ∧ "payload" ∉ o.names then JWE
  else none

def Kind.ofAlg (forJWS forJWE : List String) (header : Object) : Option Kind := do
  let alg ← alg header
  if alg ∈ forJWS ∨ alg = "none" then JWS else if alg ∈ forJWE then JWE else none

def Kind.ofEnc (header : Object) : Kind := if "enc" ∈ header.names then JWE else JWS

/-! ## 11 Security considerations -/

/-- 11.3: the same key size for AES Key Wrap and AES GCM. -/
def RecommendedSizes (alg enc : String) : Prop :=
  ∀ wrap ∈ ["128", "192", "256"], ∀ content ∈ ["128", "192", "256"],
    ("A" ++ wrap ++ "KW").toList <:+ alg.toList → enc = "A" ++ content ++ "GCM" → wrap = content

/-- 11.3: from the strengths of the key encryption and content encryption algorithms. -/
def effectiveSecurity (key content : Nat) : Nat := min key content

end Standards.Rfc7516
