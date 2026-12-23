import Standards.Basic.Binary
import Standards.Field

/-!
# Binary fields

`GF2 m r` is the ring of polynomials over GF(2) modulo `f(z) = z^m + r(z)`, in the polynomial basis. Bit `i` of a
value is the coefficient of `z^i`, so `2 ^ 74 + 1` is `z^74 + 1`. That it is a field when `f` is irreducible, with
the operations below, is proved in `Theorems.BinaryField`.
-/
namespace Standards

def GF2 (m : Nat) (_r : BitVec m) := BitVec m

namespace GF2
variable {m : Nat} {r : BitVec m}

/-- The coefficients as the bits of a number. -/
def val (a : GF2 m r) : Nat := BitVec.toNat a

/-- The element whose coefficients are the bits of `n`, if its degree is less than `m`. -/
def ofNat? (r : BitVec m) (n : Nat) : Option (GF2 m r) := if h : n < 2 ^ m then some (BitVec.ofNatLT n h) else none

/-- The remainder modulo `f` of the polynomial whose coefficients are the bits of `n`. -/
def reduce (r : BitVec m) (n : Nat) : GF2 m r := multiple r 1 n (n.log2 + 1)

/-- All elements, in the order of `val`. -/
def elements (r : BitVec m) : List (GF2 m r) := (List.finRange (2 ^ m)).map BitVec.ofFin

instance : DecidableEq (GF2 m r) := inferInstanceAs (DecidableEq (BitVec m))
instance : OfNat (GF2 m r) 0 := ⟨0#m⟩
instance : OfNat (GF2 m r) 1 := ⟨1#m⟩
instance : Add (GF2 m r) := ⟨BitVec.xor⟩
instance : Neg (GF2 m r) := ⟨id⟩
instance : Sub (GF2 m r) := ⟨fun a b => a + -b⟩
instance : Mul (GF2 m r) := ⟨fun a b => multiple r a b.val m⟩
instance : Pow (GF2 m r) Nat := ⟨iterate (· * ·) 1⟩

/-- Cancelling the leading term of `u` makes it smaller. -/
theorem xor_shiftLeft_lt {u v : Nat} (hv : v ≠ 0) (h : v ≤ u) : u ^^^ v <<< (u.log2 - v.log2) < u := by
  have hu : u ≠ 0 := by omega
  have le : v.log2 ≤ u.log2 := (Nat.le_log2 hu).2 (Nat.le_trans (Nat.log2_self_le hv) h)
  refine Nat.lt_of_lt_of_le (Nat.lt_pow_two_of_testBit _ fun i hi => ?_) (Nat.log2_self_le hu)
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · simp [Nat.sub_sub_self le, Nat.testBit_log2 hu, Nat.testBit_log2 hv]
  · have (x j : Nat) (h : x.log2 < j) : x.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) h))
    rw [this u i hi, this v _ (by omega)]; simp

/-- The extended Euclidean algorithm on polynomials held as numbers. If `u ≡ g a` and `v ≡ h a`, then the greatest
common divisor of `u` and `v` is congruent to the product of the result and `a`. -/
def euclid (u v g h : Nat) : Nat :=
  if v = 0 then g
  else if u < v then euclid v u h g
  else euclid (u ^^^ v <<< (u.log2 - v.log2)) v (g ^^^ h <<< (u.log2 - v.log2)) h
termination_by 2 * (u + v) + if u < v then 1 else 0
decreasing_by
  · split <;> omega
  · have := xor_shiftLeft_lt ‹v ≠ 0› (Nat.le_of_not_lt ‹_›); split <;> omega

/-- For an irreducible `f` this is the inverse of every `a` but `0`, and `0⁻¹ = 0`. -/
instance : Inv (GF2 m r) := ⟨fun a => reduce r (euclid (2 ^ m + r.toNat) a.val 0 1)⟩
instance : Div (GF2 m r) := ⟨fun a b => a * b⁻¹⟩

end GF2
end Standards
