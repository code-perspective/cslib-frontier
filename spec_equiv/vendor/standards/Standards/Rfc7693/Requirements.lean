import Standards.Rfc7693

/-! # RFC 7693: requirements that no algorithm states -/
namespace Standards.Rfc7693

/-- 3.3: the blocks agree with the lengths. There are `dd` of them, and the bytes that follow the key in its block
and those that follow the data are zero. -/
def PermittedBlocks [Flavor] {n : Nat} (d : Vector (Vector Byte bb) n) (ll kk : Nat) : Prop :=
  let start := ceilDiv kk bb * bb
  n = dd kk ll ∧ ∀ i : Fin (n * bb), (kk ≤ i ∧ i < start) ∨ start + ll ≤ i → d.flatten[i] = 0

/-- 4: an identifier in an ASN.1 format lies in the tree at `x`, which is `hashAlgs`. -/
def RecommendedIdentifier (oid : List Nat) : Prop := hashAlgs <+: oid

end Standards.Rfc7693
