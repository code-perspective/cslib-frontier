import Standards.Basic.Lemmas
import Standards.Sp800185

/-! The searches and loops of SP 800-185 in closed form, and Appendix A, without Mathlib. -/
namespace Standards.Sp800185
open Fips202
set_option exponentiation.threshold 2040

/-! ## 2.3 -/

theorem smallest_least (x n m : Nat) (h : n ≤ m) (hm : 2 ^ (8 * m) > x) :
    n ≤ smallest x n ∧ 2 ^ (8 * smallest x n) > x ∧ smallest x n ≤ m := by
  fun_induction smallest x n with
  | case1 => omega
  | case2 n _ ih => have := ih (Nat.lt_of_le_of_ne h (by rintro rfl; omega)); omega

theorem smallest_eq (x : Nat) : smallest x 1 = x.log2 / 8 + 1 := by
  have := smallest_least x 1 (x.log2 / 8 + 1) (by omega)
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega)))
  by_cases h : x = 0
  · simp [h] at *; omega
  · have := (Nat.log2_lt h).2 this.2.1; omega

/-- The digits `x₁, …, xₙ` of 2.3.1. -/
def digits (x : Nat) : Bytes := bytesBE (n := x.log2 / 8 + 1) (.ofNat _ x)

theorem flatMap_enc8 {n : Nat} (x : Vector Byte n) :
    ((List.finRange n).flatMap fun i => (enc8 x[i].toNat).toList) = bitsOfBytesLsb x := by
  simp only [bitsOfBytesLsb, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) (by simp [enc8]))

theorem right_encode_eq (x h) :
    right_encode x h = bitsOfBytesLsb (digits x ++ [.ofNat 8 (digits x).length]) := by
  simp only [right_encode, flatMap_enc8, digits, BitVec.ofNatLT_eq_ofNat]
  rw [← smallest_eq]
  simp [bitsOfBytesLsb, enc8, BitVec.ofNatLT_eq_ofNat]

theorem left_encode_eq (x h) : left_encode x h = bitsOfBytesLsb (.ofNat 8 (digits x).length :: digits x) := by
  simp only [left_encode, flatMap_enc8, digits, BitVec.ofNatLT_eq_ofNat]
  rw [← smallest_eq]
  simp [bitsOfBytesLsb, enc8, BitVec.ofNatLT_eq_ofNat]

theorem padToByte_eq (z : Bits) : padToByte z = z ++ zeros (-z.length mod 8) := by
  fun_induction padToByte z with
  | case1 z h ih =>
    have : (-(z.length : Int) % 8).toNat = (-((z ++ [0]).length : Int) % 8).toNat + 1 := by
      simp [Fin.ext_iff] at *; omega
    simp at this ih; simp [ih, this, List.replicate_succ]
  | case2 z h =>
    have : (-(z.length : Int) % 8).toNat = 0 := by simp [Fin.ext_iff] at *; omega
    simp [this]

/-- The loop appends `j` bytes if `len(z) / 8 + j` is a multiple of `w` and `j < w`. -/
theorem padToBlock_eq (w : Nat) [NeZero w] (z : Bits) (j : Nat) (h : j < w ∧ w ∣ z.length / 8 + j) :
    padToBlock w z = z ++ zeros (8 * j) := by
  induction j generalizing z with
  | zero =>
    have : ((z.length : Int) / 8) mod w = 0 := by
      have := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 h.2); simp_all [Fin.ext_iff]
    rw [padToBlock]; simp [this]
  | succ j ih =>
    have : ((z.length : Int) / 8) mod w ≠ 0 := fun e => by
      have := Int.emod_nonneg (z.length / 8) (b := w) (by omega)
      have : w ∣ z.length / 8 := Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero (by
        simp [Fin.ext_iff] at *; omega))
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right this).1 h.2); omega
    rw [padToBlock, if_yes this, ih _ ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using h.2⟩]
    simp [Nat.mul_succ, Nat.add_comm _ 8, ← List.replicate_append_replicate]

theorem bytepad_eq (X : Bits) (w : Nat) [NeZero w] (h) : bytepad X w h =
    left_encode w h ++ X ++ zeros (-(left_encode w h ++ X).length mod (8 * w)) := by
  have := Nat.pos_of_neZero w
  simp only [bytepad, padToByte_eq]
  generalize left_encode w h ++ X = z
  have e := Int.emod_def (-z.length) (8 * w)
  have := Int.emod_lt_of_pos (-z.length) (b := 8 * w) (by omega)
  have := Int.emod_nonneg (-z.length) (b := 8 * w) (by omega)
  rw [Int.mul_assoc] at e
  rw [padToBlock_eq w _ ((-(z.length : Int) % (8 * w)).toNat / 8) ⟨by omega,
    Int.natCast_dvd_natCast.1 ⟨-(-z.length / (8 * w)), by simp [Int.mul_neg]; omega⟩⟩]
  simp; omega

theorem substring_eq (X : Bits) (a b : Nat) : substring X a b = (X.drop a).take (b - a) := by
  unfold substring; split
  · simp; omega
  · split <;> simp [List.take_of_length_le, show ∀ h : ¬ b ≤ X.length, X.length - a ≤ b - a by omega, *]

/-! ## 3 to 6 -/

/-- 3.2. -/
theorem cSHAKE_empty (X : Bits) (L : Nat) :
    cSHAKE128 X L [] [] = SHAKE128 X L ∧ cSHAKE256 X L [] [] = SHAKE256 X L := ⟨rfl, rfl⟩

/-- The string `newX` of KMAC, for a rate of `w` bytes and the encoded length `L`. -/
def keyed (w : Nat) [NeZero w] (K X : Bits) (L : Nat)
    (h : w < 2 ^ 2040 ∧ K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 := by bound) : Bits :=
  bytepad (encode_string K) w ++ X ++ right_encode L

theorem KMAC_eq (K X L S) (h : K.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040) :
    KMAC128 K X L S h = cSHAKE128 (keyed 168 K X L) L (ascii "KMAC") S ∧
    KMAC256 K X L S h = cSHAKE256 (keyed 136 K X L) L (ascii "KMAC") S := ⟨rfl, rfl⟩

theorem KMACXOF_eq (K X L S) (h : K.length < 2 ^ 2040 ∧ S.length < 2 ^ 2040) :
    KMACXOF128 K X L S h = cSHAKE128 (keyed 168 K X 0) L (ascii "KMAC") S ∧
    KMACXOF256 K X L S h = cSHAKE256 (keyed 136 K X 0) L (ascii "KMAC") S := ⟨rfl, rfl⟩

/-- The string `z` after step 3 of TupleHash. -/
def encodeAll (X : List Bits) (h : ∀ Y ∈ X, Y.length < 2 ^ 2040) : Bits :=
  X.attach.flatMap fun Y => encode_string Y.1 (h Y.1 Y.2)

theorem foldl_encode (X : List Bits) (h : ∀ Y ∈ X, Y.length < 2 ^ 2040) :
    (List.finRange X.length).foldl (fun z (i : Fin _) => z ++ encode_string X[i] (h _ (List.getElem_mem _))) [] =
      encodeAll X h := by
  rw [List.foldl_append_eq_append, encodeAll, List.flatMap_def, List.nil_append]
  exact congrArg _ (List.ext_getElem (by simp) (by simp))

theorem TupleHash128_eq (X L S h) :
    TupleHash128 X L S h = cSHAKE128 (encodeAll X h.1 ++ right_encode L) L (ascii "TupleHash") S := by
  simp only [TupleHash128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_encode X h.1]

theorem TupleHash256_eq (X L S h) :
    TupleHash256 X L S h = cSHAKE256 (encodeAll X h.1 ++ right_encode L) L (ascii "TupleHash") S := by
  simp only [TupleHash256, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_encode X h.1]

theorem TupleHashXOF128_eq (X L S h) :
    TupleHashXOF128 X L S h = cSHAKE128 (encodeAll X h.1 ++ right_encode 0) L (ascii "TupleHash") S := by
  simp only [TupleHashXOF128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_encode X h.1]

theorem TupleHashXOF256_eq (X L S h) :
    TupleHashXOF256 X L S h = cSHAKE256 (encodeAll X h.1 ++ right_encode 0) L (ascii "TupleHash") S := by
  simp only [TupleHashXOF256, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_encode X h.1]

/-- The values of `f` on the first `n` parts of `r` bits of `X`, joined. -/
def chain {d : Nat} (f : Bits → Vector Bool d) (r : Nat) : (n : Nat) → (X : Bits) → Bits
  | 0, _ => []
  | n + 1, X => (f (X.take r)).toList ++ chain f r n (X.drop r)

theorem foldl_chain {d : Nat} (f : Bits → Vector Bool d) (X : Bits) (B n : Nat) (z : Bits) :
    (List.finRange n).foldl (fun z (i : Fin n) => z ++ (f (substring X (i * B * 8) ((i + 1) * B * 8))).toList) z =
      z ++ chain f (8 * B) n X := by
  induction n generalizing X z with
  | zero => simp [chain]
  | succ n ih =>
    have (i : Nat) : substring X ((i + 1) * B * 8) ((i + 1 + 1) * B * 8) =
        substring (X.drop (8 * B)) (i * B * 8) ((i + 1) * B * 8) := by
      simp only [substring_eq, List.drop_drop, Nat.add_mul]; congr 1; omega; congr 1; omega
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.val_succ, this, ih]
    simp [chain, substring_eq, Nat.mul_comm]

/-- The string `newX` of ParallelHash, where `f` hashes a block. -/
def final {d : Nat} (f : Bits → Vector Bool d) (X : Bits) (B : Nat) [NeZero B] (L : Nat)
    (h : B < 2 ^ 2040 ∧ ceilDiv X.length B < 2 ^ 2040 ∧ L < 2 ^ 2040 := by bound) : Bits :=
  let n := ceilDiv X.length (8 * B)
  left_encode B ++ chain f (8 * B) n X ++ right_encode n (blocks_lt h.2.1) ++ right_encode L

theorem ParallelHash128_eq (X B) [NeZero B] (L S h) : ParallelHash128 X B L S h =
    cSHAKE128 (final (SHAKE128 · 256) X B L) L (ascii "ParallelHash") S := by
  simp only [ParallelHash128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, cSHAKE_empty,
    foldl_chain (SHAKE128 · 256), final]

theorem ParallelHash256_eq (X B) [NeZero B] (L S h) : ParallelHash256 X B L S h =
    cSHAKE256 (final (SHAKE256 · 512) X B L) L (ascii "ParallelHash") S := by
  simp only [ParallelHash256, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, cSHAKE_empty,
    foldl_chain (SHAKE256 · 512), final]

theorem ParallelHashXOF128_eq (X B) [NeZero B] (L S h) : ParallelHashXOF128 X B L S h =
    cSHAKE128 (final (SHAKE128 · 256) X B 0) L (ascii "ParallelHash") S := by
  simp only [ParallelHashXOF128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, cSHAKE_empty,
    foldl_chain (SHAKE128 · 256), final]

theorem ParallelHashXOF256_eq (X B) [NeZero B] (L S h) : ParallelHashXOF256 X B L S h =
    cSHAKE256 (final (SHAKE256 · 512) X B 0) L (ascii "ParallelHash") S := by
  simp only [ParallelHashXOF256, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, cSHAKE_empty,
    foldl_chain (SHAKE256 · 512), final]

/-! ## A -/

theorem names : ascii "KMAC" ≠ [] ∧ ascii "TupleHash" ≠ [] ∧ ascii "ParallelHash" ≠ [] := by decide

theorem A.KMAC128_eq (K X L S h) : A.KMAC128 K X L S h = Sp800185.KMAC128 K X L S h := by
  simp [A.KMAC128, Sp800185.KMAC128, cSHAKE128, names]

theorem A.KMAC256_eq (K X L S h) : A.KMAC256 K X L S h = Sp800185.KMAC256 K X L S h := by
  simp [A.KMAC256, Sp800185.KMAC256, cSHAKE256, names]

theorem A.KMACXOF128_eq (K X L S h) : A.KMACXOF128 K X L S h = Sp800185.KMACXOF128 K X L S h := by
  simp [A.KMACXOF128, Sp800185.KMACXOF128, cSHAKE128, names]

theorem A.KMACXOF256_eq (K X L S h) : A.KMACXOF256 K X L S h = Sp800185.KMACXOF256 K X L S h := by
  simp [A.KMACXOF256, Sp800185.KMACXOF256, cSHAKE256, names]

theorem A.TupleHash128_eq (X L S h) : A.TupleHash128 X L S h = Sp800185.TupleHash128 X L S h := by
  simp [A.TupleHash128, Sp800185.TupleHash128, cSHAKE128, names]

theorem A.TupleHash256_eq (X L S h) : A.TupleHash256 X L S h = Sp800185.TupleHash256 X L S h := by
  simp [A.TupleHash256, Sp800185.TupleHash256, cSHAKE256, names]

theorem A.TupleHashXOF128_eq (X L S h) : A.TupleHashXOF128 X L S h = Sp800185.TupleHashXOF128 X L S h := by
  simp [A.TupleHashXOF128, Sp800185.TupleHashXOF128, cSHAKE128, names]

theorem A.TupleHashXOF256_eq (X L S h) : A.TupleHashXOF256 X L S h = Sp800185.TupleHashXOF256 X L S h := by
  simp [A.TupleHashXOF256, Sp800185.TupleHashXOF256, cSHAKE256, names]

theorem A.ParallelHash128_eq (X B) [NeZero B] (L S h) :
    A.ParallelHash128 X B L S h = Sp800185.ParallelHash128 X B L S h := by
  simp [A.ParallelHash128, Sp800185.ParallelHash128, cSHAKE128, names, SHAKE128]

theorem A.ParallelHash256_eq (X B) [NeZero B] (L S h) :
    A.ParallelHash256 X B L S h = Sp800185.ParallelHash256 X B L S h := by
  simp [A.ParallelHash256, Sp800185.ParallelHash256, cSHAKE256, names, SHAKE256]

theorem A.ParallelHashXOF128_eq (X B) [NeZero B] (L S h) :
    A.ParallelHashXOF128 X B L S h = Sp800185.ParallelHashXOF128 X B L S h := by
  simp [A.ParallelHashXOF128, Sp800185.ParallelHashXOF128, cSHAKE128, names, SHAKE128]

theorem A.ParallelHashXOF256_eq (X B) [NeZero B] (L S h) :
    A.ParallelHashXOF256 X B L S h = Sp800185.ParallelHashXOF256 X B L S h := by
  simp [A.ParallelHashXOF256, Sp800185.ParallelHashXOF256, cSHAKE256, names, SHAKE256]

end Standards.Sp800185
