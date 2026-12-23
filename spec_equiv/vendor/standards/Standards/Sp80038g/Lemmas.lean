import Standards.Modes.Lemmas
import Standards.Pseudocode.Lemmas
import Standards.Sp80038g

/-! The component functions of SP 800-38G in closed form, and decryption, without Mathlib. -/
namespace Standards.Sp80038g
open Sp80038a
variable {α : Type} {radix n : Nat}

@[simp] theorem getElem_substring (X : Vector α n) (i j h) (k : Nat) (hk) :
    (substring X i j h)[k]'hk = X[i - 1 + k]'(by omega) := by
  simp only [substring, sequence, term, Vector.getElem_ofFn]; congr 1; omega

/-! ## Strings and numbers -/

/-- The numeral of a character gives the character back, so distinct characters have distinct numerals. -/
theorem getElem_natural [DecidableEq α] (alphabet : Vector α radix) (X : Vector α n) (h) (i : Fin n) :
    alphabet[(natural alphabet X h)[i]] = X[i] := by
  simp only [natural, Fin.getElem_fin, Vector.getElem_ofFn]
  exact (Vector.getElem_toList _).symm.trans (List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (Vector.mem_toList_iff.2 (h.2 X[i] (Vector.getElem_mem _)))))

theorem NUM_eq_int (X : Vector Bool n) (h) : NUM X h = int X := by
  simp only [NUM, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have := foldl_between (a := 1) (b := n) (fun i x => x = int (X.toList.take (i - 1)))
    (fun x i => 2 * x + (term X i.val i.2).toNat) (s := 0) (by omega) rfl fun i hi x hx => by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel, Nat.add_sub_cancel, List.take_succ_eq_append_getElem (by simp; omega)]
      simp [int, natOfBitsMsb, natOfBitsLsb, term, Nat.add_comm]
  rwa [List.take_of_length_le (by simp)] at this

variable [Base radix]

theorem getElem_STR (m x h) (i : Nat) (hi : i < m) : (STR radix m x h)[i].val = x / radix ^ (m - 1 - i) % radix := by
  simp only [STR, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine (foldl_between (fun k (s : Numerals radix m × Nat) => s.2 = x / radix ^ (k - 1) ∧
    ∀ i (hi : i < m), m - i < k → s.1[i].val = x / radix ^ (m - 1 - i) % radix) _ (by omega)
    ⟨by simp, by omega⟩ fun k hk s ih => ⟨?_, fun i hi h => ?_⟩).2 i hi (by omega)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [ih.1, Nat.div_div_eq_div_mul, Nat.pow_succ]
  · simp only [assign, Vector.getElem_set]
    split
    next e => rw [val_mod, ih.1, show m - 1 - i = k - 1 by omega]; rfl
    next => exact ih.2 i hi (by omega)

theorem NUM_radix_STR (m x h) : NUM_radix (STR radix m x h) = x := by
  simp only [NUM_radix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have := foldl_between (a := 1) (b := m) (fun i y => y = x / radix ^ (m + 1 - i))
    (fun y i => y * radix + (term (STR radix m x h) i.val i.2).val) (s := 0) (by omega) (Nat.div_eq_of_lt h).symm
    fun i hi y hy => by
      rw [hy, term, getElem_STR, show m + 1 - i = m - i + 1 by omega, show m - 1 - (i - 1) = m - i by omega,
        Nat.add_sub_add_right, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']
  simpa using this

theorem STR_NUM_radix (X : Numerals radix n) (h) : STR radix n (NUM_radix X) h = X := by
  ext i hi
  rw [getElem_STR]
  simp only [NUM_radix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine foldl_between (fun k x => ∀ i (hi : i < n), i + 1 < k → x / radix ^ (k - 1 - 1 - i) % radix = X[i].val) _
    (by omega) (by omega) (fun k hk x ih i hi h => ?_) i hi (by omega)
  have := (term X k hk).isLt
  by_cases e : i = k - 1
  · subst e; simp [term, Nat.mod_eq_of_lt]
  · rw [show k + 1 - 1 - 1 - i = k - 1 - 1 - i + 1 by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add, ih i hi (by omega)]

theorem bytes_eq_binary (x s h) : bytes x s h = binary x (8 * s) (by rwa [Nat.pow_mul]) := by
  ext i hi
  simp [bytes, binary, Fin.ext_iff, getElem_STR, ← BitVec.getLsbD_eq_getElem, Nat.testBit_eq_decide_div_mod_eq]

theorem NUM_bytes (x s h) : NUM (bytes x s h) = x := by rw [NUM_eq_int, bytes_eq_binary, int_binary]

theorem bytes_NUM (X : Vector Bool n) (h h') : (bytes (NUM X h) (BYTELEN X h) h').toList = X.toList := by
  obtain ⟨s, rfl⟩ := h
  have (a b : Nat) (e : a = b) (ha hb) : (binary (int X) a ha).toList = (binary (int X) b hb).toList := by subst e; rfl
  simp only [bytes_eq_binary, NUM_eq_int]
  exact (this _ _ (by simp [BYTELEN]) _ _).trans (binary_int X)

/-! ## Reversal -/

omit [Base radix] in
theorem REV_eq_reverse (X : Numerals radix n) : REV X = X.reverse := by
  ext i hi; simp only [REV, sequence, term, Vector.getElem_ofFn, Vector.getElem_reverse]; congr 2; omega

omit [Base radix] in
theorem REV_REV (X : Numerals radix n) : REV (REV X) = X := by simp [REV_eq_reverse]

theorem getElem_REVB (X : Vector Bool n) (h) (k : Nat) (hk : k < n) :
    (REVB X h)[k] = X[8 * (n / 8 - 1 - k / 8) + k % 8]'(by omega) := by
  simp only [REVB, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, bind_pure_comp, map_pure]
  let P (l : Nat) (Y : Vector Bool n) :=
    ∀ k (hk : k < n), k < l → Y[k] = X[8 * (n / 8 - 1 - k / 8) + k % 8]'(by omega)
  refine foldl_finRange (fun i => P (8 * i)) (fun _ _ => by omega) (fun i Y hY => ?_) k hk (by simp [BYTELEN]; omega)
  refine foldl_between (a := 1) (b := 8) (fun j => P (8 * i + j - 1)) _ (by omega) hY fun j hj Y ih k hk h => ?_
  simp only [assign, Vector.getElem_set, term, BYTELEN]
  split
  · congr 1; omega
  · exact ih k hk (by omega)

theorem bytes_REVB (X : Vector Bool (8 * n)) : bytesOfBitsMsb (REVB X) = (bytesOfBitsMsb X).reverse := by
  ext1 i hi
  simp only [bytesOfBitsMsb, Vector.getElem_reverse, Vector.getElem_ofFn, getElem_REVB]
  congr 4; funext j; congr 1; omega

/-- `PRF` returns the final block of the ciphertext of the CBC mode. -/
theorem PRF_eq_CBC (CIPH_K : Block 128 → Block 128) (X : Bits) (h) (hm : 1 ≤ len(X) / 128) :
    PRF CIPH_K X h = (CBC_Encryption CIPH_K (zeros 128) (segments (len(X) / 128) 128 X))⟦len(X) / 128⟧ := by
  simp only [PRF, CBC_Encryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  generalize segments (len(X) / 128) 128 X = P
  let m := len(X) / 128
  let Y (j : Nat) : Block 128 := (P.toList.take j).foldl (fun Y x => CIPH_K (Y ^^^ x)) (zeros 128)
  have step (j : Nat) (hj : 1 ≤ j ∧ j ≤ m) : Y j = CIPH_K (Y (j - 1) ^^^ P⟦j⟧) := by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Y]; rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append]; rfl
  have comm (a b : Block 128) : a ^^^ b = b ^^^ a := by ext; simp [Bool.xor_comm]
  refine (foldl_between (fun j y => y = Y (j - 1)) _ (by omega) rfl fun j hj y ih => ?_).trans
    (foldl_between (fun j (C : Vector (Block 128) m) => ∀ h, term C (j - 1) h = Y (j - 1)) _ (by omega)
      (fun _ => ?_) (fun j hj C ih _ => ?_) _).symm
  · rw [ih, ← step j hj]; rfl
  · simp [term, assign, step 1 (by omega), comm, Y]
  · rw [ih, comm, ← step j (by omega)]; simp [term, assign]

/-! ## The Feistel structure -/

section
variable {r : Nat} {P : (i : Nat) → i ≤ r → Type} (f : ∀ i (h : i < r), P i (by omega) → P (i + 1) h)
  (g : ∀ i (h : i < r), P (i + 1) h → P i (by omega))

theorem dfoldRev_dfold (inverse : ∀ i h s, g i h (f i h s) = s) (s) : Nat.dfoldRev r g (Nat.dfold r f s) = s := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.dfold_succ, Nat.dfoldRev_succ, inverse, ih _ _ fun i _ => inverse i _]

theorem dfold_dfoldRev (inverse : ∀ i h s, f i h (g i h s) = s) (s) : Nat.dfold r f (Nat.dfoldRev r g s) = s := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.dfold_succ, Nat.dfoldRev_succ, ih _ _ fun i _ => inverse i _, inverse]
end

namespace Feistel
variable {u v r : Nat} {num : {m : Nat} → Numerals radix m → Nat} {str : (m : Nat) → Fin (radix ^ m) → Numerals radix m}
  (F_K : (i : Nat) → i < r → Numerals radix (length u v (i + 1)) → Nat)
  (num_str : ∀ m x, num (str m x) = x) (onto : ∀ m X, ∃ x, str m x = X)
include num_str onto

/-- Adding `y` and then `-y` to the number that a string represents gives the string. -/
theorem add_neg {m m' m'' : Nat} (A : Numerals radix m) (e : m = m') (e' : m' = m'') (y a c : Int) (ha : a = num A + y)
    (hc : c = num ((str m' (a mod radix ^ m')).cast e') - y) : str m' (c mod radix ^ m') = A.cast e := by
  subst e e'
  obtain ⟨x, rfl⟩ := onto _ A
  have := x.isLt
  refine congrArg _ (Fin.ext ?_)
  rw [hc, Vector.cast_rfl, num_str, val_mod, val_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_sub_emod, ha, num_str, Int.add_sub_cancel, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem Decryption_Encryption (s) : Decryption num str r F_K (Encryption num str r F_K s) = s :=
  dfoldRev_dfold (P := fun i _ => Parts radix u v i) _ _
    (fun _ _ (A, _) => Prod.ext (add_neg num_str onto A rfl _ _ _ _ rfl rfl) rfl) s

theorem Encryption_Decryption (s) : Encryption num str r F_K (Decryption num str r F_K s) = s :=
  dfold_dfoldRev (P := fun i _ => Parts radix u v i) _ _ (fun i _ (_, B) =>
    have e : length u v (i + 2) = length u v i := by bound
    Prod.ext rfl (congrArg (Vector.cast e.symm)
      (add_neg num_str onto B e rfl _ _ _ Int.sub_eq_add_neg (Int.sub_neg ..).symm))) s

end Feistel

/-- The two conventions of 4.1 for strings and numbers are inverse pairs. -/
theorem decreasing : (∀ m (x : Fin (radix ^ m)), NUM_radix (STR radix m x x.isLt) = x) ∧
    ∀ m X, ∃ x : Fin (radix ^ m), STR radix m x x.isLt = X :=
  ⟨fun m x => NUM_radix_STR m x _, fun _ X => ⟨⟨_, NUM_radix_lt X (Nat.le_refl _)⟩, STR_NUM_radix X _⟩⟩

theorem increasing : (∀ m (x : Fin (radix ^ m)), NUM_radix (REV (REV (STR radix m x x.isLt))) = x) ∧
    ∀ m X, ∃ x : Fin (radix ^ m), REV (STR radix m x x.isLt) = X :=
  ⟨fun m x => by rw [REV_REV, NUM_radix_STR],
    fun m X => let ⟨x, e⟩ := decreasing.2 m (REV X); ⟨x, by rw [e, REV_REV]⟩⟩

/-- The split of a string into two parts, and their concatenation. -/
def split (u : Nat) (X : Vector α n) (h : 1 ≤ u ∧ u < n) : Vector α u × Vector α (n - u) :=
  (X⟦1‥u⟧, X⟦u + 1‥n⟧.cast (by omega))

def join {u : Nat} (s : Vector α u × Vector α (n - u)) (h : 1 ≤ u ∧ u < n) : Vector α n :=
  (s.1 ++ s.2).cast (by omega)

theorem split_join {u : Nat} (s : Vector α u × Vector α (n - u)) (h) : split u (join s h) h = s := by
  ext i hi
  · exact (getElem_substring _ 1 u (by omega) i hi).trans (by simp [join, hi])
  · simp [split, join]

theorem join_split {u : Nat} (X : Vector α n) (h) : join (split u X h) h = X := by
  ext i hi
  simp only [split, join, Vector.getElem_cast, Vector.getElem_append]
  split
  next h => exact (getElem_substring _ 1 u _ i h).trans (by simp)
  next => rw [getElem_substring]; congr 1; omega

theorem inverse {u : Nat} (h) (e d : Vector α u × Vector α (n - u) → Vector α u × Vector α (n - u))
    (rounds : ∀ s, d (e s) = s) (X : Vector α n) : join (d (split u (join (e (split u X h)) h) h)) h = X := by
  rw [split_join, rounds, join_split]

/-- In the proofs below, the case `a` determines `F_K`. -/
theorem at_first {P : α → Prop} (a : α) (_ : P a) (all : ∀ a, P a) : ∀ a, P a := all

variable (radix minlen maxlen maxTlen : Nat) [Base radix] {t k : Nat}
attribute [local irreducible] Nat.dfold Nat.dfoldRev

namespace FF1
variable [p : Parameters radix minlen maxlen] (CIPH_K : Block 128 → Block 128) (T : Vector Bool (8 * t))
  (X : Numerals radix n) (h : (minlen ≤ n ∧ n ≤ maxlen) ∧ t ≤ maxTlen ∧ t < 2 ^ 32)

/-- FF1 has the structure of Figure 1, with ten rounds, the decreasing order and one round function. -/
theorem eq_Feistel : ∃ (split_ok : 1 ≤ n / 2 ∧ n / 2 < n) (F_K : _), ∀ X,
    Encrypt radix minlen maxlen maxTlen CIPH_K T X h =
      join (Feistel.Encryption NUM_radix (STR radix · · (Fin.isLt _)) 10 F_K (split (n / 2) X split_ok)) split_ok ∧
    Decrypt radix minlen maxlen maxTlen CIPH_K T X h =
      join (Feistel.Decryption NUM_radix (STR radix · · (Fin.isLt _)) 10 F_K (split (n / 2) X split_ok)) split_ok := by
  let P (i : Nat) (_ : i ≤ 10) := Parts radix (n / 2) (n - n / 2) i
  refine ⟨by have := p.lengths; omega, ?_⟩
  apply Exists.intro
  refine fun X => ⟨congrArg (fun f => join (@Nat.dfold 10 P f (split _ X _)) _) ?_,
    congrArg (fun f => join (@Nat.dfoldRev 10 P f (split _ X _)) _) ?_⟩
  · exact funext fun _ => funext fun _ => funext (Prod.forall.2 (at_first (.replicate _ 0) (fun _ => rfl) fun _ _ => rfl))
  · rfl

theorem Decrypt_Encrypt :
    Decrypt radix minlen maxlen maxTlen CIPH_K T (Encrypt radix minlen maxlen maxTlen CIPH_K T X h) h = X := by
  obtain ⟨_, F_K, e⟩ := eq_Feistel radix minlen maxlen maxTlen CIPH_K T h
  rw [(e _).2, (e _).1]
  refine inverse _ (Feistel.Encryption _ _ 10 F_K) (Feistel.Decryption _ _ 10 F_K) (Feistel.Decryption_Encryption F_K ?_ ?_) X
  · exact decreasing.1
  · exact decreasing.2

theorem Encrypt_Decrypt :
    Encrypt radix minlen maxlen maxTlen CIPH_K T (Decrypt radix minlen maxlen maxTlen CIPH_K T X h) h = X := by
  obtain ⟨_, F_K, e⟩ := eq_Feistel radix minlen maxlen maxTlen CIPH_K T h
  rw [(e _).1, (e _).2]
  refine inverse _ (Feistel.Decryption _ _ 10 F_K) (Feistel.Encryption _ _ 10 F_K) (Feistel.Encryption_Decryption F_K ?_ ?_) X
  · exact decreasing.1
  · exact decreasing.2

end FF1

namespace FF3
variable [p : Parameters radix minlen maxlen] (CIPH : Vector Bool (8 * k) → Block 128 → Block 128)
  (K : Vector Bool (8 * k)) (T : Vector Bool 64) (X : Numerals radix n) (h : minlen ≤ n ∧ n ≤ maxlen)

/-- FF3 has the structure of Figure 1, with eight rounds, the increasing order and one round function. -/
theorem eq_Feistel : ∃ (split_ok : 1 ≤ ceilDiv n 2 ∧ ceilDiv n 2 < n) (F_K : _), ∀ X,
    Encrypt radix minlen maxlen CIPH K T X h = join (Feistel.Encryption (NUM_radix <| REV ·)
      (REV <| STR radix · · (Fin.isLt _)) 8 F_K (split (ceilDiv n 2) X split_ok)) split_ok ∧
    Decrypt radix minlen maxlen CIPH K T X h = join (Feistel.Decryption (NUM_radix <| REV ·)
      (REV <| STR radix · · (Fin.isLt _)) 8 F_K (split (ceilDiv n 2) X split_ok)) split_ok := by
  let P (i : Nat) (_ : i ≤ 8) := Parts radix (ceilDiv n 2) (n - ceilDiv n 2) i
  refine ⟨by have := p.lengths; unfold ceilDiv; omega, ?_⟩
  apply Exists.intro
  refine fun X => ⟨congrArg (fun f => join (@Nat.dfold 8 P f (split _ X _)) _) ?_,
    congrArg (fun f => join (@Nat.dfoldRev 8 P f (split _ X _)) _) ?_⟩
  · exact funext fun _ => funext fun _ => funext (Prod.forall.2 (at_first (.replicate _ 0) (fun _ => rfl) fun _ _ => rfl))
  · rfl

theorem Decrypt_Encrypt : Decrypt radix minlen maxlen CIPH K T (Encrypt radix minlen maxlen CIPH K T X h) h = X := by
  obtain ⟨_, F_K, e⟩ := eq_Feistel radix minlen maxlen CIPH K T h
  rw [(e _).2, (e _).1]
  refine inverse _ (Feistel.Encryption _ _ 8 F_K) (Feistel.Decryption _ _ 8 F_K) (Feistel.Decryption_Encryption F_K ?_ ?_) X
  · exact increasing.1
  · exact increasing.2

theorem Encrypt_Decrypt : Encrypt radix minlen maxlen CIPH K T (Decrypt radix minlen maxlen CIPH K T X h) h = X := by
  obtain ⟨_, F_K, e⟩ := eq_Feistel radix minlen maxlen CIPH K T h
  rw [(e _).1, (e _).2]
  refine inverse _ (Feistel.Decryption _ _ 8 F_K) (Feistel.Encryption _ _ 8 F_K) (Feistel.Encryption_Decryption F_K ?_ ?_) X
  · exact increasing.1
  · exact increasing.2

end FF3

end Standards.Sp80038g
