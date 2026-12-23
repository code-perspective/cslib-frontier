import Standards.Rfc8017

/-! # RFC 8017: requirements that no algorithm states -/
namespace Standards.Rfc8017
open X690

/-- 6: the schemes of 7 and 8. -/
inductive Scheme | RSAES_OAEP | RSAES_PKCS1_v1_5 | RSASSA_PSS | RSASSA_PKCS1_v1_5
  deriving DecidableEq

/-- 6: the schemes in which one key pair is used. -/
def RecommendedSchemes (uses : List Scheme) : Prop := uses.Pairwise (· = ·)

/-- 7: the encryption schemes that a new application supports. -/
def PermittedEncryptionSchemes (supported : List Scheme) : Prop := .RSAES_OAEP ∈ supported

/-- 7.1 and 9.1: the object identifiers of the hash function, of the mask generation function and of its parameter. -/
def choice (hash mask : AlgorithmIdentifier) : OID × OID × Option OID :=
  (hash.algorithm, mask.algorithm, (mask.parameters.bind ofValue : Option AlgorithmIdentifier).map (·.algorithm))

/-- 7.1: the parameters with which one RSA key is used. -/
def RSAES_OAEP_params.RecommendedUses (uses : List RSAES_OAEP_params) : Prop :=
  uses.Pairwise fun p q => choice p.hashAlgorithm p.maskGenAlgorithm = choice q.hashAlgorithm q.maskGenAlgorithm

/-- 8: the signature scheme of a new application. -/
def PermittedSignatureScheme (s : Scheme) : Prop := s = .RSASSA_PSS

/-- 9.1, and A.2.3: the parameters with which one RSA key is used. The salt length can vary. -/
def RSASSA_PSS_params.RecommendedUses (uses : List RSASSA_PSS_params) : Prop :=
  uses.Pairwise fun p q =>
    choice p.hashAlgorithm p.maskGenAlgorithm = choice q.hashAlgorithm q.maskGenAlgorithm ∧
      p.trailerField = q.trailerField

/-- 9.1, note 4. -/
def typicalSaltLengths (Hash : Hash) : List Nat := [Hash.L, 0]

/-- A.2.3, and 8.1 and 9.1: MGF1 is based on the hash function that `hashAlgorithm` identifies. -/
def RSASSA_PSS_params.RecommendedMGF (p : RSASSA_PSS_params) : Prop :=
  p.maskGenAlgorithm.algorithm = id_mgf1 →
    ∃ a ∈ (p.maskGenAlgorithm.parameters.bind ofValue : Option AlgorithmIdentifier),
      a.algorithm = p.hashAlgorithm.algorithm

/-- A.2.4, and the exception in B.1: the identifier in the value that 9.2 encodes. -/
def DigestInfo.PermittedAlgorithm (D : DigestInfo) : Prop :=
  DigestAlgorithm D.digestAlgorithm ∧ D.digestAlgorithm.parameters = some .null

/-- A.2.4: `Hash` and its object identifier, for 8.2 and 9.2, as the identifier of the scheme selects them. -/
def RSASSA_PKCS1_v1_5.options (MD2 MD5 : Hash) (a : AlgorithmIdentifier) : Option (Hash × OID) := do
  if a.parameters ≠ some .null then none else
  let (id, _) ← PKCS1_v1_5DigestAlgorithms.find? (·.2 = a.algorithm)
  return (← ((id_md2, MD2) :: (id_md5, MD5) :: OAEP_PSSDigestAlgorithms).lookup id, id)

/-- B.1: the hash functions for new applications. -/
def RecommendedDigest (id : OID) : Prop :=
  id ∈ [id_sha224, id_sha256, id_sha384, id_sha512, id_sha512_224, id_sha512_256]

/-- B.1, and C: the identifier of a SHA function has no parameters. -/
def RecommendedParameters (a : AlgorithmIdentifier) : Prop :=
  a.algorithm ∈ OAEP_PSSDigestAlgorithms.map (·.1) → a.parameters = none

/-- B.1: the length of the hash output, for a security level of `B` bits. -/
def RecommendedHashLength (Hash : Hash) (B : Nat) : Prop := 8 * Hash.L ≥ 2 * B

end Standards.Rfc8017
