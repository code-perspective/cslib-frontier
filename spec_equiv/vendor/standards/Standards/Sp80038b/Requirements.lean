import Standards.Sp80038b

/-! # SP 800-38B: requirements that no algorithm states -/
namespace Standards.Sp80038b

/-- 5.5: the values of `Tlen` in all invocations under a key. -/
def PermittedMacLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-- A.2: the lengths that should be used, where `restricted` says that the number of times that verification can
return INVALID is sufficiently restricted. -/
def RecommendedLength (restricted : Bool) (Tlen : Nat) : Prop := Tlen < 64 → restricted

/-- A.1, A.2: the number of times that verification returns INVALID under a key. -/
def RecommendedInvalids (MaxInvalids invalids : Nat) : Prop := invalids ≤ MaxInvalids

/-- B: the number of messages under a key. -/
def RecommendedMessages (b : Nat) [BlockSize b] (total : Nat) : Prop := total ≤ messageSpan b

/-- B: the bit lengths of the messages under a key, where the span is measured in message blocks. -/
def RecommendedBlocks (b : Nat) [BlockSize b] (lengths : List Nat) : Prop :=
  (lengths.map fun Mlen => if Mlen = 0 then 1 else ceilDiv Mlen b).sum ≤ messageSpan b

end Standards.Sp80038b
