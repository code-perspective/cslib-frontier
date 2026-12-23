import Standards.Sp80038a

/-! # SP 800-38A: requirements that no algorithm states -/
namespace Standards.Sp80038a

variable {b m : Nat}

/-- 5.3, 6.4, B.2, C: the IVs of OFB, the message nonces of CTR or the nonces for IVs, in all executions under a key. -/
def PermittedNonces (nonces : List (Vector Bool m)) : Prop := nonces.Nodup

/-- 6.5, B: the counter blocks of each message under a key. -/
def PermittedCounters (messages : List (List (Block b))) : Prop := messages.flatten.Nodup

/-- A: the removal of the padding, from a string that has a one. -/
def unpad (X : Bits) (_h : 1 ∈ X := by bound) : Bits := (X.reverse.dropWhile (· = 0)).tail.reverse

/-- B.1: an incrementing function on strings of `m` bits, with its allowable initial strings. -/
def PermittedIncrementing (inc : Vector Bool m → Vector Bool m) (allowable : List (Vector Bool m)) (n : Nat)
    (h : 1 ≤ n := by bound) : Prop :=
  ∀ X ∈ allowable, (counters inc X n).toList.Nodup

/-- B.2, first approach: the parts that are incremented in all messages under a key. -/
def SameParts (parts : List (Part b)) : Prop := parts.Pairwise (·.mask = ·.mask)

/-- C: the IVs of OFB in all executions under a key, none of which is the cipher of another. -/
def RecommendedIVs (CIPH_K : Block b → Block b) (IVs : List (Block b)) : Prop :=
  IVs.Pairwise fun X Y => X ≠ CIPH_K Y ∧ Y ≠ CIPH_K X

/-- E: TDEA, from DES under the first and third keys and its inverse under the second. -/
def TDEA (DES_K₁ DES_K₂_inv DES_K₃ : Block 64 → Block 64) (X : Block 64) : Block 64 := DES_K₃ (DES_K₂_inv (DES_K₁ X))

/-- E: the segment sizes for which CFB with TDEA is TCFB. -/
def SegmentSizeTCFB (s : Nat) : Prop := s ∈ [1, 8, 64]

end Standards.Sp80038a
