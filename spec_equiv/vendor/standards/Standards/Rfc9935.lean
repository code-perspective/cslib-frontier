import Standards.Fips203.Fast
import Standards.Pkix

/-!
# RFC 9935, Algorithm Identifiers for the Module-Lattice-Based Key-Encapsulation Mechanism (ML-KEM) (March 2026)

The types that the text repeats from RFC 5912 and RFC 5958 are in `Standards.Pkix`, and so are the functions that read
and write keys in a `KeyFormat`. A hyphen in a name is written as an underscore, and a rejection is `none` or `false`.
-/
namespace Standards.Rfc9935
open X690 Pkix Fips203

/-- 3. -/
def nistAlgorithms : OID := [2, 16, 840, 1, 101, 3, 4]
def kems : OID := nistAlgorithms ++ [4]
def id_alg_ml_kem_512 : OID := kems ++ [1]
def id_alg_ml_kem_768 : OID := kems ++ [2]
def id_alg_ml_kem_1024 : OID := kems ++ [3]

/-- 5: the values of `*`. -/
inductive Algorithm | ml_kem_512 | ml_kem_768 | ml_kem_1024

@[reducible] def Algorithm.parameters : Algorithm → ParameterSet
  | ml_kem_512 => ML_KEM_512
  | ml_kem_768 => ML_KEM_768
  | ml_kem_1024 => ML_KEM_1024

/-- 4. -/
def pk_ml_kem_512 : PUBLIC_KEY := ⟨id_alg_ml_kem_512, [keyEncipherment]⟩
def pk_ml_kem_768 : PUBLIC_KEY := ⟨id_alg_ml_kem_768, [keyEncipherment]⟩
def pk_ml_kem_1024 : PUBLIC_KEY := ⟨id_alg_ml_kem_1024, [keyEncipherment]⟩

abbrev ML_KEM_512_PublicKey := Vector Byte 800
abbrev ML_KEM_768_PublicKey := Vector Byte 1184
abbrev ML_KEM_1024_PublicKey := Vector Byte 1568

/-- 5. -/
def keyUsage (u : KeyUsage) : Bool := u.has keyEncipherment ∧ u.hasOnly [keyEncipherment]

/-- 6. -/
abbrev ML_KEM_512_PrivateKey := SeedOrExpanded 64 1632
abbrev ML_KEM_768_PrivateKey := SeedOrExpanded 64 2400
abbrev ML_KEM_1024_PrivateKey := SeedOrExpanded 64 3168

/-- 6: the same type for any parameter set, with the size in FIPS 203. -/
abbrev ML_KEM_PrivateKey [ParameterSet] := SeedOrExpanded 64 (768 * k + 96)

/-- 4 and 6. -/
instance keyFormat : KeyFormat Algorithm where
  set := [.ml_kem_512, .ml_kem_768, .ml_kem_1024]
  pk | .ml_kem_512 => pk_ml_kem_512 | .ml_kem_768 => pk_ml_kem_768 | .ml_kem_1024 => pk_ml_kem_1024
  size a := let _ := a.parameters; 384 * k + 32
  PrivateKey a := @ML_KEM_PrivateKey a.parameters
  write := encode
  read _ := decode

section
variable [ParameterSet]

/-- 6: the public key and the expanded key of a seed. -/
def fromSeed (seed : 𝔹 64) : IfEnds (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96)) :=
  ML_KEM.KeyGen_internal (slice seed 0 32) (slice seed 32 64)

/-- 6: a key pair, of which the seed is the private key. -/
def generate (seed : RBG 64) : IfEnds (Option (𝔹 64 × 𝔹 (384 * k + 32))) := do
  let some seed := seed | return none
  return some (seed, (← fromSeed seed).1)

/-- 6: the public key in an expanded key. -/
def extract (dk : 𝔹 (768 * k + 96)) : 𝔹 (384 * k + 32) := slice dk (384 * k) (768 * k + 32)

/-- 7: Algorithm 19b. -/
def KeyGen19b
    -- 1., 2.
    (d z : RBG 32) : IfEnds (Option (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96) × 𝔹 32 × 𝔹 32)) := do
  -- 3., 4., 5.
  let (some d, some z) := (d, z) | return none
  -- 6.
  let (ek, dk) ← ML_KEM.KeyGen_internal d z
  -- 7.
  return some (ek, dk, d, z)

/-- 8: the expanded key, after the hash check and the seed consistency check. -/
def expand : ML_KEM_PrivateKey → IfEnds (Option (𝔹 (768 * k + 96)))
  | .seed seed => do return some (← fromSeed seed).2
  | .expandedKey dk => some (DecapsulationKeyCheck dk)
  | .both seed dk => do return if (← fromSeed seed).2 = dk then DecapsulationKeyCheck dk else none

end

/-- 6: the key passes the checks of section 8, and the field `publicKey` agrees with it. -/
def consistent (K : KeyPackage Algorithm) : IfEnds Bool := do
  let _ := K.algorithm.parameters
  let some dk ← expand K.privateKey | return false
  return K.publicKey.all (· = extract dk)

/-- 10. -/
def id_mod_x509_ml_kem_2025 : OID := [1, 3, 6, 1, 5, 5, 7, 0, 121]

end Standards.Rfc9935
