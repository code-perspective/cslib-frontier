import Standards.Sp80038a

/-!
# SP 800-38E, the XTS-AES Mode for Confidentiality on Storage Devices (January 2010)

The document approves XTS-AES as IEEE Std 1619-2007 specifies it, and adds one requirement. What it says itself
concerns the lengths of data units and keys, in bits, and the order of the last two blocks.
-/
namespace Standards.Sp80038e
open Sp80038a

/-- 3: one or more complete blocks, and possibly a partial block. -/
def PossibleLength (len : Nat) : Prop := 128 ≤ len

/-- 4: the lengths of all data units that a key protects. -/
def PermittedUnitLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-- 4: whether an instance implements XTS-AES-Enc and XTS-AES-Dec. -/
def PossibleProcedures (enc dec : Bool) : Prop := enc ∨ dec

/-- 4: the requirement on the length of a data unit. -/
def PermittedLength (len : Nat) : Prop := len ≤ 2 ^ 20 * 128

/-- 4: the lengths of data units in all instances that an implementation supports. -/
def PermittedSupport (lengths : List Nat) : Prop := ∀ len ∈ lengths, PermittedLength len

/-- 4: the key sizes of XTS-AES-128 and XTS-AES-256. -/
def KeySize (len : Nat) : Prop := len = 256 ∨ len = 512

/-- 4: the number in the name of each variant, with its key size. -/
def variants : List (Nat × Nat) := [(128, 256), (256, 512)]

/-- 5: the alternative ordering, in which `C_(m-1)` and `C_m` are swapped. `C` holds the complete blocks
`C_0, …, C_(m-1)` and the partial block `C_m`, of `u` bits. The ordering of IEEE Std 1619-2007 is `C.toBits`. -/
def alternative {m u : Nat} (C : Blocks 128 (m + 1) u) (h : 1 ≤ m ∧ u < 128 := by bound) : Vector Bool (m * 128 + u) :=
  ((first (m - 1) C.complete.toList).flatten ++ C.last ++ C.complete[m - 1]).cast (by omega)

/-- 5: the swap at the interface, from the alternative ordering to that of IEEE Std 1619-2007. -/
def retrieve (m u : Nat) (X : Vector Bool (m * 128 + u)) (h : 1 ≤ m ∧ 1 ≤ u ∧ u < 128 := by bound) :
    Vector Bool (m * 128 + u) :=
  (MSB ((m - 1) * 128) X ++ LSB 128 X ++ MSB u (LSB (u + 128) X)).cast (by omega)

end Standards.Sp80038e
