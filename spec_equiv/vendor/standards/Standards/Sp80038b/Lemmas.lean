import Standards.Basic.Binary
import Standards.Sp80038a.Lemmas
import Standards.Sp80038b

/-! The subkeys as numbers, and the two cases of CMAC, without Mathlib. -/
namespace Standards.Sp80038b
open Sp80038a
variable {n : Nat}

theorem getElem_shiftLeft (X : Vector Bool n) (i : Nat) (hi : i < n) :
    (shiftLeft X)[i] = if h : i + 1 < n then X[i + 1] else 0 := by
  simp [shiftLeft, List.getElem_append, Nat.add_comm 1]

theorem MSB_eq {m : Nat} {X : Bits} {A : Vector Bool n} {B : Vector Bool m} (e : X = A.toList ++ B.toList) (h) :
    MSB n X h = A := by subst e; ext i hi; simp [hi]

theorem LSB_eq {m : Nat} {X : Bits} {A : Vector Bool n} {B : Vector Bool m} (e : X = A.toList ++ B.toList) (h) :
    LSB m X h = B := by subst e; ext i hi; simp

/-- A string as a number, with the most significant bit first. -/
def value (X : Vector Bool n) : BitVec n := .ofNat n (int X)

@[simp] theorem bitsMsb_value (X : Vector Bool n) : bitsMsb (value X) = X := bitsMsb_ofNat_natOfBitsMsb X

variable {b : Nat} [BlockSize b] (CIPH_K : Block b → Block b)

/-- Steps 2 and 3 of 6.1 double a number. -/
theorem step_bitsMsb (x : BitVec b) (h) : (if MSB 1 (bitsMsb x) h = #v[0] then shiftLeft (bitsMsb x)
    else shiftLeft (bitsMsb x) ^^^ R b) = bitsMsb (double (value (R b)) x) := by
  have := BlockSize.eq b
  have shift : shiftLeft (bitsMsb x) = bitsMsb (x <<< 1) := by
    ext i hi
    simp only [getElem_shiftLeft, getElem_bitsMsb, BitVec.getElem_shiftLeft]
    split
    · simp [show ¬b - 1 - i < 1 by omega, show b - 1 - (i + 1) = b - 1 - i - 1 by omega]
    · simp [show b - 1 - i < 1 by omega]
  have msb : MSB 1 (bitsMsb x) h = #v[x.msb] := by
    ext i hi; simp [BitVec.msb_eq_getLsbD_last, show i = 0 by omega, BitVec.getLsbD_eq_getElem (show b - 1 < b by omega)]
  have xor (y z : BitVec b) : bitsMsb (y ^^^ z) = bitsMsb y ^^^ bitsMsb z := by ext; simp
  rw [msb, double, shift]
  cases x.msb <;> simp [xor]

theorem SUBK_eq : SUBK CIPH_K = (bitsMsb (double (value (R b)) (value (CIPH_K (zeros b)))),
    bitsMsb (double (value (R b)) (double (value (R b)) (value (CIPH_K (zeros b)))))) := by
  have h (x : BitVec b) := step_bitsMsb x (by have := BlockSize.eq b; bound)
  simp only [← h, bitsMsb_value]; rfl

/-- Steps 5 and 6 of 6.2 on a sequence of blocks. -/
def chain (M : Vector (Block b) n) : Block b := M.toList.foldl (fun C m => CIPH_K (C ^^^ m)) (zeros b)

omit [BlockSize b] in
/-- The steps are CBC encryption with the zero block as the IV. -/
theorem chain_eq_CBC (M : Vector (Block b) n) (h) : chain CIPH_K M = (CBC_Encryption CIPH_K (zeros b) M h)⟦n⟧ := by
  have (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) : (M.toList.take j).foldl (fun C m => CIPH_K (C ^^^ m)) (zeros b) =
      (CBC_Encryption CIPH_K (zeros b) M h)⟦j⟧ := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [List.take_succ_eq_append_getElem (by bound), List.foldl_append, term_CBC_Encryption, previous, xor_comm]
      split
      · simp [show j = 0 by omega, term]
      · rw [ih (by omega)]; simp [term]
  rw [← this, List.take_of_length_le (by simp), chain]

/-- CMAC on complete blocks followed by `M_n*`, which has 1 to `b` bits, or is all of an
empty message. -/
theorem CMAC_eq {u : Nat} (M : Bits) (Tlen h) (complete : Vector (Block b) (n - 1)) (Mn' : Vector Bool u)
    (e : M = complete.flatten.toList ++ Mn'.toList) (hn : 1 ≤ n) (hu : u ≤ b ∧ (u = 0 → n = 1)) :
    CMAC CIPH_K M Tlen h = MSB Tlen (CIPH_K (chain CIPH_K complete ^^^
      if whole : u = b then (SUBK CIPH_K).1 ^^^ Mn'.cast whole
      else (SUBK CIPH_K).2 ^^^ (Mn' ++ (#v[1] : Vector Bool 1) ++ zeros (b - u - 1)).cast (by omega))) := by
  have pos := Nat.pos_of_neZero b
  have l : len(M) = (n - 1) * b + u := by simp [e]
  obtain rfl : n = if len(M) = 0 then 1 else ceilDiv len(M) b := by
    split
    · omega
    · exact (count_rest_unique l (by by_cases u = 0 <;> simp_all <;> omega)).1
  have s := step2 b len(M) _ rfl
  obtain rfl : u = len(M) - ((if len(M) = 0 then 1 else ceilDiv len(M) b) - 1) * b := by omega
  have e₁ (h) : MSB _ M h = complete.flatten := MSB_eq e h
  have e₂ (h) : LSB _ M h = Mn' := LSB_eq e h
  have loop {k : Nat} (X : Vector (Block b) k) :
      (between 1 k).foldl (fun C i => CIPH_K (C ^^^ term X i.1 i.2)) (zeros b) = chain CIPH_K X := by
    rw [chain, show X.toList = (between 1 k).map fun i => term X i.1 i.2 from
      List.ext_getElem (by simp [between]) (by simp [between, term]), List.foldl_map]
  simp only [CMAC, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, loop, e₁, e₂, segments_flatten]
  simp only [chain, Vector.toList_cast, Vector.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 5
  funext; congr 1
  rw [← Vector.toList_inj]; simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate]
  congr 2; omega

theorem VER_iff (Tlen : Nat) (M T' : Bits) (h) : VER CIPH_K Tlen M T' h ↔ (CMAC CIPH_K M Tlen h).toList = T' := by
  simp [VER]

/-- A shorter MAC is the start of a longer one. -/
theorem CMAC_MSB (M : Bits) (Tlen h) : CMAC CIPH_K M Tlen h = MSB Tlen (CMAC CIPH_K M b) := by
  ext i hi; simp [CMAC]

end Standards.Sp80038b
