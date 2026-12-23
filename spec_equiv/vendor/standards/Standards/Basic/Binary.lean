import Standards.Basic.Lemmas

/-! Products in a binary field, in a form that the kernel and compiled code evaluate quickly. Bit `i` of a value
is the coefficient of `x^i`, and the modulus is `x^n + r`. -/
namespace Standards
variable {n : Nat}

/-- The product of `b` and `x`. -/
def double (r b : BitVec n) : BitVec n := if b.msb then b <<< 1 ^^^ r else b <<< 1

/-- The sum of the products of `b` and `x^i` over the bits `i < k` that are set in `c`. -/
def multiple (r b : BitVec n) (c : Nat) : (k : Nat) → BitVec n
  | 0 => 0
  | k + 1 => (if c % 2 = 1 then b else 0) ^^^ multiple r (double r b) (c / 2) k

/-- A term is in the sum of two values if it is in exactly one of them. -/
theorem ite_xor (p q t : BitVec n) (x y : Bool) : (if x ^^ y then p ^^^ q ^^^ t else p ^^^ q) =
    (if x then p ^^^ t else p) ^^^ if y then q ^^^ t else q := by
  cases x <;> cases y <;> ext i <;> simp <;> cases p[i] <;> cases q[i] <;> cases t[i] <;> rfl

theorem double_xor (r a b : BitVec n) : double r (a ^^^ b) = double r a ^^^ double r b := by
  simp only [double, BitVec.msb_xor, BitVec.shiftLeft_xor_distrib, ite_xor]

theorem multiple_xor (r a b : BitVec n) (c k : Nat) :
    multiple r (a ^^^ b) c k = multiple r a c k ^^^ multiple r b c k := by
  induction k generalizing a b c with
  | zero => simp [multiple]
  | succ k ih =>
    simp only [multiple, double_xor, ih]
    split
    · ac_rfl
    · simp

end Standards
