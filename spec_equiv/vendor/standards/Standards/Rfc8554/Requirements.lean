import Standards.Rfc8554

/-! # RFC 8554: requirements that no algorithm states -/
namespace Standards.Rfc8554

/-- 2, 4, 4.2, 9.2: the identifiers `(I, q)` of the one-time keys of an LMS or HSS key that have signed, one pair for
each signature. -/
def LMOTS.PermittedUses (used : List (Vector Byte 16 × Fin (2 ^ 32))) : Prop := used.Nodup

/-- 4: the value of `q` outside an N-time signature system. -/
def LMOTS.PermittedStandalone (q : Fin (2 ^ 32)) : Prop := q = 0

/-- 5: the number of the `j`-th node at level `i`. -/
def LMS.node_num (i : Nat) (j : Fin (2 ^ i)) : Nat := 2 ^ i + j

/-- 5.1: the hash functions of LMS and LM-OTS are the same. -/
def LMS.RecommendedHash (P : LMS.ParameterSet) (Q : LMOTS.ParameterSet) : Prop := P.hash = Q.hash

/-- 5.2: the length of a secret value from which a private key is generated. -/
def LMS.PermittedSecret [LMS.ParameterSet] (secret : Bytes) : Prop := LMS.m ≤ secret.length

/-- 6, 6.2: the identifiers of the LMS trees of a hierarchy, one for each tree that has been generated. -/
def HSS.DistinctIdentifiers (I : List (Vector Byte 16)) : Prop := I.Nodup

/-- 6: the typecodes of each level are the same in two values of a private key. -/
def HSS.PermittedLevels {L : Nat} (P Q : Vector HSS.Level L) : Prop :=
  ∀ i : Fin L, P[i].lms.type = Q[i].lms.type ∧ P[i].ots.type = Q[i].ots.type

/-- 8: the numbers that are reserved for private use. -/
def PrivateUse (number : Typecode) : Prop := 0xDDDDDDDD ≤ number

/-- 8: the numbers that may be assigned to a parameter set in a registry. -/
def PermittedIdentifier (number : Typecode) : Prop := 0 < number ∧ ¬PrivateUse number

/-- Table 4. -/
def LMOTS.Unassigned (number : Typecode) : Prop := 0x00000005 ≤ number ∧ number ≤ 0xDDDDDDDC

/-- Table 5. -/
def LMS.Unassigned (number : Typecode) : Prop := 0x0000000A ≤ number ∧ number ≤ 0xDDDDDDDC

/-- Table 5: the numbers up to 4 are reserved in the registry for LMS. -/
def LMS.PermittedIdentifier (number : Typecode) : Prop := 0x4 < number ∧ ¬PrivateUse number

end Standards.Rfc8554
