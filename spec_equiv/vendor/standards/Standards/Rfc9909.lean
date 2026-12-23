import Standards.Fips205.Fast
import Standards.Pkix

/-!
# RFC 9909, Algorithm Identifiers for the Stateless Hash-Based Digital Signature Algorithm (SLH-DSA) (December 2025)

The types that the text repeats from RFC 5912 and RFC 5958 are in `Standards.Pkix`, and so are the functions that read
and write keys in a `KeyFormat`. Section 4 stands last. A hyphen in a name is written as an underscore, and a rejection
or an error is `none` or `false`.
-/
namespace Standards.Rfc9909
open X690 Pkix
open Fips205 hiding PublicKey

/-- 3. -/
def nistAlgorithms : OID := [2, 16, 840, 1, 101, 3, 4]
def sigAlgs : OID := nistAlgorithms ++ [3]

def id_slh_dsa_sha2_128s : OID := sigAlgs ++ [20]
def id_slh_dsa_sha2_128f : OID := sigAlgs ++ [21]
def id_slh_dsa_sha2_192s : OID := sigAlgs ++ [22]
def id_slh_dsa_sha2_192f : OID := sigAlgs ++ [23]
def id_slh_dsa_sha2_256s : OID := sigAlgs ++ [24]
def id_slh_dsa_sha2_256f : OID := sigAlgs ++ [25]
def id_slh_dsa_shake_128s : OID := sigAlgs ++ [26]
def id_slh_dsa_shake_128f : OID := sigAlgs ++ [27]
def id_slh_dsa_shake_192s : OID := sigAlgs ++ [28]
def id_slh_dsa_shake_192f : OID := sigAlgs ++ [29]
def id_slh_dsa_shake_256s : OID := sigAlgs ++ [30]
def id_slh_dsa_shake_256f : OID := sigAlgs ++ [31]

def id_hash_slh_dsa_sha2_128s_with_sha256 : OID := sigAlgs ++ [35]
def id_hash_slh_dsa_sha2_128f_with_sha256 : OID := sigAlgs ++ [36]
def id_hash_slh_dsa_sha2_192s_with_sha512 : OID := sigAlgs ++ [37]
def id_hash_slh_dsa_sha2_192f_with_sha512 : OID := sigAlgs ++ [38]
def id_hash_slh_dsa_sha2_256s_with_sha512 : OID := sigAlgs ++ [39]
def id_hash_slh_dsa_sha2_256f_with_sha512 : OID := sigAlgs ++ [40]
def id_hash_slh_dsa_shake_128s_with_shake128 : OID := sigAlgs ++ [41]
def id_hash_slh_dsa_shake_128f_with_shake128 : OID := sigAlgs ++ [42]
def id_hash_slh_dsa_shake_192s_with_shake256 : OID := sigAlgs ++ [43]
def id_hash_slh_dsa_shake_192f_with_shake256 : OID := sigAlgs ++ [44]
def id_hash_slh_dsa_shake_256s_with_shake256 : OID := sigAlgs ++ [45]
def id_hash_slh_dsa_shake_256f_with_shake256 : OID := sigAlgs ++ [46]

/-- 1.1: the values of `*`. -/
inductive Combination
  | sha2_128s | sha2_128f | sha2_192s | sha2_192f | sha2_256s | sha2_256f
  | shake_128s | shake_128f | shake_192s | shake_192f | shake_256s | shake_256f

def Combination.all : List Combination := [
  sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
  shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f]

/-- 1: Pure SLH-DSA and HashSLH-DSA. -/
inductive Algorithm
  | pure (c : Combination)
  | hash (c : Combination)

/-- 3. -/
def Algorithm.id : Algorithm → OID
  | pure .sha2_128s => id_slh_dsa_sha2_128s
  | pure .sha2_128f => id_slh_dsa_sha2_128f
  | pure .sha2_192s => id_slh_dsa_sha2_192s
  | pure .sha2_192f => id_slh_dsa_sha2_192f
  | pure .sha2_256s => id_slh_dsa_sha2_256s
  | pure .sha2_256f => id_slh_dsa_sha2_256f
  | pure .shake_128s => id_slh_dsa_shake_128s
  | pure .shake_128f => id_slh_dsa_shake_128f
  | pure .shake_192s => id_slh_dsa_shake_192s
  | pure .shake_192f => id_slh_dsa_shake_192f
  | pure .shake_256s => id_slh_dsa_shake_256s
  | pure .shake_256f => id_slh_dsa_shake_256f
  | hash .sha2_128s => id_hash_slh_dsa_sha2_128s_with_sha256
  | hash .sha2_128f => id_hash_slh_dsa_sha2_128f_with_sha256
  | hash .sha2_192s => id_hash_slh_dsa_sha2_192s_with_sha512
  | hash .sha2_192f => id_hash_slh_dsa_sha2_192f_with_sha512
  | hash .sha2_256s => id_hash_slh_dsa_sha2_256s_with_sha512
  | hash .sha2_256f => id_hash_slh_dsa_sha2_256f_with_sha512
  | hash .shake_128s => id_hash_slh_dsa_shake_128s_with_shake128
  | hash .shake_128f => id_hash_slh_dsa_shake_128f_with_shake128
  | hash .shake_192s => id_hash_slh_dsa_shake_192s_with_shake256
  | hash .shake_192f => id_hash_slh_dsa_shake_192f_with_shake256
  | hash .shake_256s => id_hash_slh_dsa_shake_256s_with_shake256
  | hash .shake_256f => id_hash_slh_dsa_shake_256f_with_shake256

/-- 1: the parameter set of FIPS 205. -/
@[reducible] def Algorithm.parameters : Algorithm → ParameterSet
  | pure c | hash c => match c with
    | .sha2_128s => SLH_DSA_SHA2_128s
    | .sha2_128f => SLH_DSA_SHA2_128f
    | .sha2_192s => SLH_DSA_SHA2_192s
    | .sha2_192f => SLH_DSA_SHA2_192f
    | .sha2_256s => SLH_DSA_SHA2_256s
    | .sha2_256f => SLH_DSA_SHA2_256f
    | .shake_128s => SLH_DSA_SHAKE_128s
    | .shake_128f => SLH_DSA_SHAKE_128f
    | .shake_192s => SLH_DSA_SHAKE_192s
    | .shake_192f => SLH_DSA_SHAKE_192f
    | .shake_256s => SLH_DSA_SHAKE_256s
    | .shake_256f => SLH_DSA_SHAKE_256f

/-- 4: the function that follows "-with-" in the name. -/
def Combination.preHash : Combination → PreHash
  | sha2_128s | sha2_128f => .SHA_256
  | sha2_192s | sha2_192f | sha2_256s | sha2_256f => .SHA_512
  | shake_128s | shake_128f => .SHAKE128
  | shake_192s | shake_192f | shake_256s | shake_256f => .SHAKE256

/-- 5: the objects pk-slh-dsa-* and pk-hash-slh-dsa-*. -/
def Algorithm.pk (a : Algorithm) : PUBLIC_KEY := ⟨a.id, [digitalSignature, nonRepudiation, keyCertSign, cRLSign]⟩

abbrev SLH_DSA_PublicKey := Bytes
abbrev SLH_DSA_PrivateKey := Bytes

/-- 6. -/
def keyUsage (cA : Bool) (u : KeyUsage) : Bool :=
  u.hasSome [digitalSignature, nonRepudiation, keyCertSign, cRLSign] ∧
  u.hasNone [keyEncipherment, dataEncipherment, keyAgreement, encipherOnly, decipherOnly] ∧
  u.conforms cA

/-- 7: the four elements of a private key. -/
def privateKey [ParameterSet] (X : SLH_DSA_PrivateKey) : Option PrivateKey :=
  if e : X.length = 4 * n then
    let X := first (4 * n) X
    some ⟨slice X 0 n, slice X n (2 * n), slice X (2 * n) (3 * n), slice X (3 * n) (4 * n)⟩
  else none

/-- 5 and 7. -/
instance keyFormat : KeyFormat Algorithm where
  set := Combination.all.map .pure ++ Combination.all.map .hash
  pk := Algorithm.pk
  size a := let _ := a.parameters; 2 * n
  PrivateKey a := let _ := a.parameters; PrivateKey
  write {a} SK := let _ := a.parameters; some SK.bytes
  read a := @privateKey a.parameters

/-- 7: the key passes the check of FIPS 205, 3.1, and the field `publicKey` agrees with it. -/
def consistent (K : KeyPackage Algorithm) : Bool :=
  let _ := K.algorithm.parameters
  (PrivateKeyCheck K.privateKey.bytes).any fun SK => K.publicKey.all (· = SK.PK.bytes)

/-- 8: the limit cannot be passed at this rate of signing before the certificate expires. -/
def RecommendedValidity (rate period : Nat) : Bool := rate * period ≤ 2 ^ 64

/-- 9: the number of signing operations under a key. -/
def PermittedSignatures (total : Nat) : Bool := total ≤ 2 ^ 64

/-- A: the objects sa-slh-dsa-* and sa-hash-slh-dsa-*. -/
def Algorithm.sa (a : Algorithm) : SIGNATURE_ALGORITHM := ⟨a.id, [a.pk]⟩

def SignatureAlgorithms : List SIGNATURE_ALGORITHM := KeyFormat.set.map Algorithm.sa

/-- 4: whether a message is short enough for the pre-hash function. -/
instance decidableTakes (PH : PreHash) (ℓ : Nat) : Decidable (PH.takes ℓ) := by
  cases PH <;> unfold PreHash.takes <;> infer_instance

section
variable [ParameterSet]

/-- 4: the raw signature value, by Algorithm 22 or 23 of FIPS 205, and its check, by Algorithm 24 or 25. -/
def Algorithm.sign (M : Bytes) (SK : PrivateKey) (variant : Variant n) : Algorithm → Option Signature
  | pure _ => if h : _ then slh_sign M [] SK variant h else none
  | hash c => if h : _ then if h' : _ then hash_slh_sign M [] c.preHash SK variant h h' else none else none

def Algorithm.verify (M SIG : Bytes) (PK : Fips205.PublicKey) : Algorithm → Bool
  | pure _ => if h : _ then slh_verify M SIG [] PK h else false
  | hash c => if h : _ then if h' : _ then hash_slh_verify M SIG [] c.preHash PK h h' else false else false

end

/-- 4: the signature on the encoding of a value. -/
def sign (K : KeyPackage Algorithm) (toBeSigned : Value) (variant : Variant K.algorithm.parameters.n) :
    Option SIGNED := do
  let _ := K.algorithm.parameters
  let SIG ← K.algorithm.sign (← toBeSigned.encode) K.privateKey variant
  return ⟨toBeSigned, K.identifier, bitsOfBytesMsb SIG⟩

/-- 4 and 8: the check of such a signature. -/
def verify (P : PublicKey Algorithm) (S : SIGNED) : Bool := Id.run do
  let _ := P.algorithm.parameters
  if ¬takes SignatureAlgorithms S.algorithmIdentifier P.subjectPublicKeyInfo.algorithm then return false
  let some M := S.toBeSigned.encode | return false
  let some SIG := octets (S.signature.length / 8) S.signature | return false
  let some PK := PublicKeyCheck P.key | return false
  return P.algorithm.verify M SIG PK

end Standards.Rfc9909
