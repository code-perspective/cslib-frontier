import Standards.Field

/-! Lemmas on `Standards.Field`, without Mathlib. -/
namespace Standards

/-- What holds of `e` for 0 and of `x` for 1, and adds up under `op`, holds of the iterate for `k`. -/
theorem iterate_induction {α : Type} {op : α → α → α} {e x : α} (R : Nat → α → Prop) (h0 : R 0 e) (h1 : R 1 x)
    (hop : ∀ m n a b, R m a → R n b → R (m + n) (op a b)) (k : Nat) : R k (iterate op e x k) := by
  fun_induction iterate op e x k with
  | case1 => exact h0
  | case2 k _ y _ ih => have := hop _ _ _ _ ih ih; rwa [show k / 2 + k / 2 = k by omega] at this
  | case3 k _ y _ ih =>
    have := hop _ _ _ _ (hop _ _ _ _ ih ih) h1; rwa [show k / 2 + k / 2 + 1 = k by omega] at this

namespace GF
variable {p : Nat}

theorem val_lt (x : GF p) : x.val < p := Fin.isLt x
theorem ext {x y : GF p} (h : x.val = y.val) : x = y := Fin.ext h

theorem ofNat?_eq_some {n : Nat} {x : GF p} : ofNat? p n = some x ↔ n = x.val := by
  have := x.val_lt
  unfold ofNat?; split
  · exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
  · simp; omega

theorem mem_elements (x : GF p) : x ∈ elements p := List.mem_finRange x

theorem val_add (x y : GF p) : (x + y).val = (x.val + y.val) % p := Fin.val_add x y
theorem val_sub (x y : GF p) : (x - y).val = (p - y.val + x.val) % p := Fin.val_sub x y
theorem val_mul (x y : GF p) : (x * y).val = x.val * y.val % p := Fin.val_mul x y

variable [NeZero p]

theorem val_ofNat (n : Nat) : (ofNat p n).val = n % p := rfl
theorem ofNat_val (x : GF p) : ofNat p x.val = x := ext (Nat.mod_eq_of_lt x.val_lt)
theorem val_neg (x : GF p) : (-x).val = (p - x.val) % p := by
  rw [show -x = ofNat p 0 - x from rfl, val_sub, val_ofNat]; simp

theorem val_pow (x : GF p) (k : Nat) : (x ^ k).val = x.val ^ k % p :=
  iterate_induction (fun k y => GF.val y = x.val ^ k % p) rfl (by simp [Nat.mod_eq_of_lt x.val_lt])
    (fun m n a b ha hb => by rw [val_mul, ha, hb, Nat.pow_add, ← Nat.mul_mod]) k

end GF

theorem powMod_eq (x k n : Nat) [NeZero n] : powMod x k n = x ^ k % n := by
  rw [powMod, GF.val_pow, GF.val_ofNat, ← Nat.pow_mod]

end Standards
