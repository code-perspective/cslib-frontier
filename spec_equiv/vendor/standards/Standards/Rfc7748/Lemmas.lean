import Standards.Rfc7748
import Standards.Basic.Lemmas
import Standards.Field.Lemmas

/-! Lemmas on the loops of RFC 7748, without Mathlib. -/
namespace Standards.Rfc7748
variable {p : Nat} [NeZero p]

theorem cswapWords_zero {n : Nat} (x y : BitVec n) : cswapWords 0 x y = (x, y) := by
  simp [cswapWords, mask]

theorem cswapWords_one {n : Nat} (x y : BitVec n) : cswapWords 1 x y = (y, x) := by
  have : mask n 1 = .allOnes n := by simp [mask, BitVec.neg_one_eq_allOnes]
  simp [cswapWords, this, ← BitVec.xor_assoc, BitVec.xor_comm y]
  simp [BitVec.xor_assoc]

theorem cswap_eq {bits swap : Nat} (hp : p ≤ 2 ^ bits) (hs : swap ≤ 1) (x y : GF p) :
    cswap bits swap x y = if swap = 0 then (x, y) else (y, x) := by
  have e (x : GF p) : GF.ofNat p (BitVec.ofNat bits x.val).toNat = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.val_lt hp), GF.ofNat_val]
  obtain rfl | rfl : swap = 0 ∨ swap = 1 := by omega
  · simp only [cswap, cswapWords_zero, e, ite_true]
  · simp [cswap, cswapWords_one, -BitVec.toNat_ofNat, e]

/-- The new `(x_2, z_2)` of a step of the ladder. -/
def double (a24 : GF p) : GF p × GF p → GF p × GF p
  | (x, z) => ((x + z) ^ 2 * (x - z) ^ 2, ((x + z) ^ 2 - (x - z) ^ 2) * ((x + z) ^ 2 + a24 * ((x + z) ^ 2 - (x - z) ^ 2)))

/-- The new `(x_3, z_3)` of a step of the ladder. -/
def sum (u : GF p) : GF p × GF p → GF p × GF p → GF p × GF p
  | (x₂, z₂), (x₃, z₃) => (((x₃ - z₃) * (x₂ + z₂) + (x₃ + z₃) * (x₂ - z₂)) ^ 2,
      u * ((x₃ - z₃) * (x₂ + z₂) - (x₃ + z₃) * (x₂ - z₂)) ^ 2)

/-- The ladder reads the bits of `k` from the top and keeps a pair for the number `m` read so far. -/
theorem ladder_induction {bits : Nat} (hp : p ≤ 2 ^ bits) (a24 u : GF p) (k : Nat)
    (I : Nat → GF p × GF p → GF p × GF p → Prop) (start : I 0 (1, 0) (u, 1))
    (even : ∀ m a b, I m a b → I (2 * m) (double a24 a) (sum u a b))
    (odd : ∀ m a b, I m a b → I (2 * m + 1) (sum u b a) (double a24 b)) :
    ∃ a b, I (k % 2 ^ bits) a b ∧ ladder bits a24 k u = a.1 / a.2 := by
  simp only [ladder, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  generalize hf : (fun (b : GF p × GF p × GF p × GF p × Nat) (a : Fin bits) => _) = f
  let J (m : Nat) : GF p × GF p × GF p × GF p × Nat → Prop := fun (x₂, z₂, x₃, z₃, swap) =>
    swap = 0 ∧ I m (x₂, z₂) (x₃, z₃) ∨ swap = 1 ∧ I m (x₃, z₃) (x₂, z₂)
  have step (m) (t : Fin bits) (s) (h : J m s) : J (2 * m + k / 2 ^ t.val % 2) (f s t) := by
    subst hf
    obtain ⟨x₂, z₂, x₃, z₃, swap⟩ := s
    simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t.val) with e | e <;> rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [J, e, Nat.xor_self, Nat.xor_zero, Nat.zero_xor, cswap_eq hp, Nat.le_refl, Nat.zero_le, ite_true,
        ite_false, Nat.one_ne_zero, Nat.zero_ne_one, true_and, false_and, or_false, false_or]
    iterate 2 exact (even _ _ _ h :)
    iterate 2 exact (odd _ _ _ h :)
  have loop (n) (L : List (Fin bits)) (hL : L.map Fin.val = (List.range n).reverse) (m s) (h : J m s) :
      J (m * 2 ^ n + k % 2 ^ n) (L.foldl f s) := by
    induction n generalizing L m s with
    | zero => simpa [Nat.mod_one, List.map_eq_nil_iff.1 hL] using h
    | succ n ih =>
      rw [List.range_succ, List.reverse_append] at hL
      obtain ⟨t, L, rfl, rfl, hL⟩ := List.map_eq_cons_iff.1 hL
      have := ih L hL _ _ (step m t s h)
      rw [Nat.mod_pow_succ]
      rwa [show (2 * m + k / 2 ^ t.val % 2) * 2 ^ t.val + k % 2 ^ t.val =
        m * 2 ^ (t.val + 1) + (k % 2 ^ t.val + 2 ^ t.val * (k / 2 ^ t.val % 2)) by grind] at this
  have := loop bits (List.finRange bits).reverse (by simp [List.ext_getElem_iff]) 0 (1, 0, u, 1, 0) (.inl ⟨rfl, start⟩)
  generalize List.foldl f _ _ = s at this ⊢
  obtain ⟨x₂, z₂, x₃, z₃, swap⟩ := s
  rw [Nat.zero_mul, Nat.zero_add] at this
  rcases this with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact ⟨_, _, h, by simp [cswap_eq hp]; rfl⟩

end Standards.Rfc7748
