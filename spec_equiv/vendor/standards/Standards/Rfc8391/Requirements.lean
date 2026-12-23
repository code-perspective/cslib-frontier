import Standards.Rfc8391

/-! # RFC 8391: requirements that no algorithm states -/
namespace Standards.Rfc8391

/-- 2.5: the three types of address. -/
def Address.IsOTS (ADRS : Address) : Prop := ADRS.word[3] = 0 ∧ ADRS.word[7] ≤ 1
def Address.IsLTree (ADRS : Address) : Prop := ADRS.word[3] = 1 ∧ ADRS.word[7] ≤ 2
def Address.IsHashTree (ADRS : Address) : Prop := ADRS.word[3] = 2 ∧ ADRS.word[4] = 0 ∧ ADRS.word[7] ≤ 2

/-- 2.5: the layer address and the tree address in a single-tree application. -/
def Address.IsSingleTree (ADRS : Address) : Prop := ADRS.word[0] = 0 ∧ ADRS.word[1] = 0 ∧ ADRS.word[2] = 0

/-- 3.1, 3.1.3: a WOTS+ private key signs at most one message. -/
def WOTS.PermittedMessages [WOTS] (signed : List (𝔹 n)) : Prop := ∀ M ∈ signed, ∀ M' ∈ signed, M = M'

/-- 3.1.7, 4.1.11: the seed `S` of a private key differs from `SEED`. -/
def PermittedSeed [WOTS] (S SEED : 𝔹 n) : Prop := S ≠ SEED

/-- 4.1.12, 4.2.7: among the pairs `(idx, M)` signed under a key, an index has a single message. -/
def PermittedIndices (signed : List (Nat × Bytes)) : Prop :=
  ∀ x ∈ signed, ∀ y ∈ signed, x.1 = y.1 → x.2 = y.2

/-- 5: the REQUIRED parameter sets of Table 1, Table 2 and Table 4. -/
def WOTS.required : List WOTS := [WOTSP_SHA2_256]
def XMSS.required : List XMSS := [XMSS_SHA2_10_256, XMSS_SHA2_16_256, XMSS_SHA2_20_256]
def XMSSMT.required : List XMSSMT := [
  XMSSMT_SHA2_20_2_256, XMSSMT_SHA2_20_4_256, XMSSMT_SHA2_40_2_256, XMSSMT_SHA2_40_4_256,
  XMSSMT_SHA2_40_8_256, XMSSMT_SHA2_60_3_256, XMSSMT_SHA2_60_6_256, XMSSMT_SHA2_60_12_256]

/-- 5: the identifiers of the parameter sets for which an implementation supports verification. -/
def XMSS.PermittedSupport (supported : List (BitVec 32)) : Prop := ∀ P ∈ XMSS.required, P.OID ∈ supported
def XMSSMT.PermittedSupport (supported : List (BitVec 32)) : Prop := ∀ P ∈ XMSSMT.required, P.OID ∈ supported

/-- 5.3.1, 5.4.1: the parameter sets that are recommended as the default. -/
@[reducible] def XMSS.recommendedDefault : XMSS := XMSS_SHA2_20_256
@[reducible] def XMSSMT.recommendedDefault : XMSSMT := XMSSMT_SHA2_60_3_256

/-- 6: the suggested value of the Winternitz parameter. -/
def RecommendedWinternitz (w : Nat) : Prop := w = 16

/-- 8: the numbers that are reserved for private use. -/
def PrivateUse (number : BitVec 32) : Prop := 0xDDDDDDDD ≤ number

/-- 8: the numbers that may be assigned to a parameter set in a registry. -/
def PermittedIdentifier (number : BitVec 32) : Prop := 0 < number ∧ ¬PrivateUse number

/-- 8: a new entry in a registry gets the smallest available positive number. -/
def RecommendedIdentifier (assigned : List (BitVec 32)) (number : BitVec 32) : Prop :=
  PermittedIdentifier number ∧ number ∉ assigned ∧ ∀ x < number.toNat, 0 < x → .ofNat 32 x ∈ assigned

/-- 9.3: for post-quantum security, `n` is twice the size that classical security requires. -/
def PermittedPostQuantum (n classical : Nat) : Prop := 2 * classical ≤ n

/-- A.2, A.3: a signature or public key of the type `type`, which selects the case of the union from `registry`. -/
def WOTS.parse (registry : List (BitVec 32 × WOTS)) (type : BitVec 32) (X : Bytes) :
    Option ((P : WOTS) × @WOTS.Array P) := do
  let P ← registry.lookup type
  if _ : X.length ≠ len * n then none else
  return ⟨P, array (first _ X)⟩

/-- B.3: the parameter set that the identifier in a key selects from `registry`. -/
def XMSS.select (registry : List XMSS) (PK : Bytes) : Option XMSS :=
  if _ : PK.length < 4 then none else registry.find? (·.OID = getOID PK)

/-- B.2, B.3: verification of strings, for the messages that fit the selected parameter set. -/
def XMSS.verifySelected (registry : List XMSS) (Sig M PK : Bytes)
    (hM : ∀ P ∈ XMSS.select registry PK, P.fits M.length := by bound) : Bool :=
  match hP : XMSS.select registry PK with
  | none => false
  | some P =>
    if _ : Sig.length ≠ 4 + n + (len + P.h) * n ∨ PK.length ≠ 4 + n + n then false else
    XMSS_verify (first _ Sig) M (first _ PK) (hM P hP)

/-- C.3: the same for XMSS^MT. -/
def XMSSMT.select (registry : List XMSSMT) (PK_MT : Bytes) : Option XMSSMT :=
  if _ : PK_MT.length < 4 then none else registry.find? (·.OID = getOID PK_MT)

/-- C.2, C.3: the same for XMSS^MT. -/
def XMSSMT.verifySelected (registry : List XMSSMT) (Sig_MT M PK_MT : Bytes)
    (hM : ∀ P ∈ XMSSMT.select registry PK_MT, P.fits M.length := by bound) : Bool :=
  match hP : XMSSMT.select registry PK_MT with
  | none => false
  | some P =>
    if _ : Sig_MT.length ≠ ceilDiv P.h 8 + n + (P.h + P.d * len) * n ∨ PK_MT.length ≠ 4 + n + n then false else
    XMSSMT_verify (first _ Sig_MT) M (first _ PK_MT) (hM P hP)

end Standards.Rfc8391
