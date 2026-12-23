import Standards.Fips205

/-! # FIPS 205: requirements that no algorithm states -/
namespace Standards.Fips205

/-- 5, 5.1, 5.2, 5.3: the type of the address that Algorithms 5 to 8 are given. -/
def PermittedWOTSAddress (ADRS : Address) : Prop := toInt ADRS[16 ∶ 20] = WOTS_HASH

/-- 8.1, 8.2, 8.3, 8.4: the layer address and the type of the address that Algorithms 14 to 17 are given. -/
def PermittedFORSAddress (ADRS : Address) : Prop := toInt ADRS[0 ∶ 4] = 0 ∧ toInt ADRS[16 ∶ 20] = FORS_TREE

/-- 9.1: the variants of the signatures for which a key pair is used. -/
def RecommendedVariants {n : Nat} (used : List (Variant n)) : Prop :=
  (∀ v ∈ used, v matches .hedged _) ∨ ∀ v ∈ used, v matches .deterministic

/-- 9.2: the variant on a platform where side-channel attacks are a concern. -/
def RecommendedVariant {n : Nat} (sideChannels : Bool) (v : Variant n) : Prop := sideChannels → v matches .hedged _

/-- 10.2: the versions of signing. -/
inductive Version
  | pure | preHash

/-- 10.2: the versions of the signatures for which a key pair is used. -/
def RecommendedVersions (used : List Version) : Prop := ∀ x ∈ used, ∀ y ∈ used, x = y

variable [Parameters]

/-- 4.2, 7: the layer address and the tree address are those of an XMSS tree. -/
def PermittedTree (ADRS : Address) : Prop :=
  let layer := toInt ADRS[0 ∶ 4]
  layer < d ∧ toInt ADRS[4 ∶ 16] < 2 ^ ((d - 1 - layer) * h')

/-- 4.2, Figures 3 to 9: the type and the words that depend on it. -/
def PermittedWords (ADRS : Address) : Prop :=
  let (layer, type) := (toInt ADRS[0 ∶ 4], toInt ADRS[16 ∶ 20])
  let (x, y, z) := (toInt ADRS[20 ∶ 24], toInt ADRS[24 ∶ 28], toInt ADRS[28 ∶ 32])
  type = WOTS_HASH ∧ x < 2 ^ h' ∨
  type = WOTS_PK ∧ x < 2 ^ h' ∧ y = 0 ∧ z = 0 ∨
  type = TREE ∧ x = 0 ∧ y ≤ h' ∧ z < 2 ^ (h' - y) ∨
  type = FORS_TREE ∧ layer = 0 ∧ x < 2 ^ h' ∧ y ≤ a ∧ z < k * 2 ^ (a - y) ∨
  type = FORS_ROOTS ∧ layer = 0 ∧ x < 2 ^ h' ∧ y = 0 ∧ z = 0 ∨
  type = WOTS_PRF ∧ x < 2 ^ h' ∧ z = 0 ∨
  type = FORS_PRF ∧ layer = 0 ∧ x < 2 ^ h' ∧ y = 0 ∧ z < k * 2 ^ a

/-- 6: the numbers of messages signed under a WOTS+ key and under an XMSS key. -/
def PermittedWOTSMessages (total : Nat) : Prop := total ≤ 1
def PermittedXMSSMessages (total : Nat) : Prop := total ≤ 2 ^ h'

/-- 8.1: the index of a secret value. -/
def PermittedFORSIndex (idx : Nat) : Prop := idx < k * t

/-- 10.2, footnote 18: the length of the digest that is signed. -/
def PermittedDigest (digest : Bytes) : Prop := 2 * n ≤ digest.length

/-- 10.2.2: the pre-hash functions that are appropriate for the parameter set. -/
def PreHash.Appropriate : PreHash → Prop
  | .SHA_256 | .SHAKE128 => category = 1
  | _ => True

/-- 11, footnote 20: the number of messages signed under a key pair. -/
def PermittedSignatures (total : Nat) : Prop := total ≤ 2 ^ 64

end Standards.Fips205
