import Standards.Sp80038a.Lemmas
import Standards.Sp80038aAdd

/-! The variants in terms of their parts, and decryption, without Mathlib. -/
namespace Standards.Sp80038aAdd
open Sp80038a
variable {b n d : Nat}

theorem parts_eq {i j k : Nat} {X : Bits} (h) (A : Vector Bool i) (B : Vector Bool j) (C : Vector Bool k)
    (e : X = A.toList ++ B.toList ++ C.toList) : parts i j k X h = (A, B, C) := by
  subst e
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext t ht <;> simp [parts, ht, List.getElem_append]
  rw [dif_no (by omega), dif_no (by omega)]; congr 1; omega

theorem parts_append {i j k : Nat} (X : Bits) (h) :
    X = (parts i j k X h).1.toList ++ (parts i j k X h).2.1.toList ++ (parts i j k X h).2.2.toList := by
  refine List.ext_getElem (by simp; omega) fun t _ _ => ?_
  simp only [parts, List.getElem_append, Vector.getElem_toList, getElem_MSB, getElem_LSB, Vector.length_toList,
    List.length_append]
  split
  · split
    · rfl
    · congr 1; omega
  · congr 1; omega

theorem flatten_push (X : Vector (Block b) n) (x : Block b) :
    (X.push x).flatten.toList = X.flatten.toList ++ x.toList := by
  cases X; simp [Vector.flatten_mk]; rfl

theorem flatten_cast {k : Nat} (X : Vector (Block b) n) (e : n = k) : (X.cast e).flatten.toList = X.flatten.toList := by
  subst e; rfl

@[simp] theorem term_first (X : Vector (Block b) n) (k h j hj) (hn : 1 ≤ j ∧ j ≤ n) :
    term (first k X.toList h) j hj = term X j hn := by simp [term]

/-- A sequence is its first `n - 1` terms and the last. -/
theorem flatten_eq (X : Vector (Block b) n) (k : Nat) (e : n = k + 1) :
    X.flatten.toList = (first k X.toList).flatten.toList ++ X⟦n⟧.toList := by
  subst e
  rw [← flatten_push]; congr 2
  exact term_ext fun j hj => by rw [term_push]; split <;> simp [*]

theorem flatten_two (X : Vector (Block b) n) (hn : 2 ≤ n) : X.flatten.toList =
    (first (n - 2) X.toList).flatten.toList ++ (term X (n - 1) (by omega)).toList ++ X⟦n⟧.toList := by
  rw [flatten_eq X (n - 1) (by omega), flatten_eq (first (n - 1) X.toList) (n - 2) (by omega),
    term_first _ _ _ _ _ (by omega)]
  congr 4; ext; simp

/-- The decryption of the first `n - 1` blocks is the start of the decryption of all. -/
theorem CBC_Decryption_start (CIPH_K_inv : Block b → Block b) (IV : Block b) (C : Vector (Block b) n) (hn : 2 ≤ n)
    (x : Block b) (e : x = term C (n - 1) (by omega)) (j : Nat) (hj : 1 ≤ j ∧ j ≤ n - 2 + 1) (h h') :
    term (CBC_Decryption CIPH_K_inv IV ((first (n - 2) C.toList h).push x)) j hj =
      term (CBC_Decryption CIPH_K_inv IV C) j h' := by
  have (i : Nat) (hi : 1 ≤ i ∧ i ≤ n - 2 + 1) : term ((first (n - 2) C.toList h).push x) i hi = term C i (by omega) := by
    rw [term_push]; split
    · simp only [e, show i = n - 1 by omega]
    · simp [term]
  simp only [term_CBC_Decryption, previous, this]

variable [NeZero b] (CIPH_K CIPH_K_inv : Block b → Block b) (IV : Block b)

/-! ## CBC-CS1 -/

/-- `P_1, …, P_(n-1), P_n`. -/
def padded (P : Blocks b n d) : Vector (Block b) n :=
  have := P.sizes
  (P.complete.push ((P.last ++ zeros (b - d)).cast (by omega))).cast (by omega)

/-- `C_1, …, C_n`. -/
def chained (P : Bits) (h : b ≤ len(P)) : Vector (Block b) (count len(P) b) :=
  have := step1 _ _ h
  have := Nat.pos_of_neZero b
  CBC_Encryption CIPH_K IV (padded (.ofBits b P))

theorem CBC_CS1_Encrypt_one (P : Bits) (h) (one : count len(P) b = 1) :
    (CBC_CS1_Encrypt CIPH_K IV P h).toList = (chained CIPH_K IV P h)⟦1⟧.toList := by
  simp only [CBC_CS1_Encrypt, dif_yes one]; rfl

theorem CBC_CS1_Encrypt_eq (P : Bits) (h) (two : count len(P) b ≠ 1) (h₁ h₂ h₃ h₄) :
    (CBC_CS1_Encrypt CIPH_K IV P h).toList =
      (first (count len(P) b - 2) (chained CIPH_K IV P h).toList h₁).flatten.toList ++
      (MSB (rest len(P) b) (term (chained CIPH_K IV P h) (count len(P) b - 1) h₂ :) h₃).toList ++
      (term (chained CIPH_K IV P h) (count len(P) b) h₄).toList := by
  simp only [CBC_CS1_Encrypt, dif_no two, Vector.toList_cast, Vector.toList_append]; rfl

theorem CBC_CS1_Decrypt_eq (C : Bits) (h) (head : Vector (Block b) (n - 2)) (Cn₁' : Vector Bool d) (Cn : Block b)
    (hn : 2 ≤ n) (hd : 1 ≤ d ∧ d ≤ b) (e : C = head.flatten.toList ++ Cn₁'.toList ++ Cn.toList) :
    (CBC_CS1_Decrypt CIPH_K_inv IV C h).toList = (CBC_Decryption CIPH_K_inv IV
      (head.push ((Cn₁' ++ LSB (b - d) (CIPH_K_inv Cn)).cast (by omega)))).flatten.toList ++
      (Cn₁' ^^^ MSB d (CIPH_K_inv Cn)).toList := by
  have l : len(C) = (n - 1) * b + d := by
    have : (n - 1) * b = (n - 2) * b + b := by rw [← Nat.succ_mul]; congr 1; omega
    simp [e]; omega
  obtain ⟨rfl, rfl⟩ := count_rest_unique l (by omega)
  simp only [CBC_CS1_Decrypt, dif_no (show ¬count len(C) b = 1 by omega), parts_eq _ _ _ _ e, segments_flatten,
    Vector.toList_cast, Vector.toList_append]

/-- With complete blocks, CBC-CS1 is CBC. -/
theorem CBC_CS1_Encrypt_complete (P : Bits) (h) (l : len(P) = n * b) (hn) : (CBC_CS1_Encrypt CIPH_K IV P h).toList =
    (CBC_Encryption CIPH_K IV (segments n b P) hn).flatten.toList := by
  have pos := Nat.pos_of_neZero b
  obtain ⟨rfl, e⟩ := count_rest_unique (n := n) (u := b) (l.trans (by rw [← Nat.succ_mul]; congr 1; omega)) (by omega)
  have : padded (.ofBits b P) = segments _ b P := by
    have := toBits_ofBits (b := b) P (show 1 ≤ len(P) by omega)
    rw [← segments_flatten (padded _) (by simp)]; congr 1
    simp only [padded, flatten_cast, flatten_push, Vector.toList_cast, Vector.toList_append, Vector.toList_replicate]
    simpa [← e, Blocks.toBits, Vector.toList_append] using this
  rw [← this]
  show _ = (chained CIPH_K IV P h).flatten.toList
  by_cases one : count len(P) b = 1
  · rw [CBC_CS1_Encrypt_one _ _ _ _ one, flatten_eq _ 0 one]; simp [one]
  · rw [CBC_CS1_Encrypt_eq _ _ _ _ one (by bound) (by omega) (by bound) (by omega),
      flatten_two (chained ..) (by omega)]
    simp [MSB, ← e, List.take_of_length_le]

theorem CBC_CS1_Decrypt_complete (C : Bits) (h) (l : len(C) = n * b) (hn) :
    (CBC_CS1_Decrypt CIPH_K_inv IV C h).toList = (CBC_Decryption CIPH_K_inv IV (segments n b C) hn).flatten.toList := by
  have pos := Nat.pos_of_neZero b
  by_cases one : n = 1
  · subst one
    have := (count_rest_unique (b := b) (l := len(C)) (n := 1) (u := b) (by simpa using l) (by omega)).1
    simp only [CBC_CS1_Decrypt, dif_yes this.symm, Vector.toList_cast]
  · have e := (flatten_segments C l).symm
    generalize segments n b C l = S at e
    rw [flatten_two _ (by omega)] at e
    rw [CBC_CS1_Decrypt_eq _ _ _ _ _ _ _ (by omega) (by omega) e,
      flatten_eq (CBC_Decryption _ _ S _) (n - 2 + 1) (by omega)]
    congr 2
    · congr 1
      exact term_ext fun j hj => (CBC_Decryption_start _ _ _ (by omega) _ (by ext; simp [*]) j hj _ (by omega)).trans
        (term_first ..).symm
    · rw [term_CBC_Decryption, previous, dif_no one, xor_comm]; congr 1; ext; simp

omit [NeZero b] in
/-- The last output block of the inverse cipher, whose end is the stolen bits because the padding is zero. -/
theorem getElem_last (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (X : Blocks b n d) (hn : 2 ≤ n) (h h₁ h₂) (i : Nat)
    (hi : i < b) : (CIPH_K_inv (term (CBC_Encryption CIPH_K IV (padded X) h) n h₁))[i] =
      ((if h : i < d then X.last[i] else false) ^^ (term (CBC_Encryption CIPH_K IV (padded X) h) (n - 1) h₂)[i]) := by
  rw [term_CBC_Encryption, inv, previous, dif_no (by omega), getElem_xor]
  simp [padded, term_push, show n - 1 + 1 = n by omega, Vector.getElem_append]

theorem CBC_CS1_Decrypt_Encrypt (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Bits) (h h') :
    (CBC_CS1_Decrypt CIPH_K_inv IV (CBC_CS1_Encrypt CIPH_K IV P h) h').toList = P := by
  have pos := Nat.pos_of_neZero b
  have := step1 _ _ h
  by_cases one : count len(P) b = 1
  · rw [CBC_CS1_Decrypt_complete (n := 1) _ _ _ _ (by simp; omega) (by omega)]
    simp only [CBC_CS1_Encrypt_complete (n := 1) CIPH_K IV P h (by omega) (by omega), segments_flatten,
      CBC_Decryption_Encryption _ _ _ inv, flatten_segments]
  · have two : 2 ≤ count len(P) b := by omega
    rw [CBC_CS1_Decrypt_eq _ _ _ _ _ _ _ two (by omega)
      (CBC_CS1_Encrypt_eq _ _ _ _ one (by bound) (by omega) (by bound) (by omega))]
    refine .trans ?_ (toBits_ofBits (b := b) P (by omega))
    rw [Blocks.toBits, Vector.toList_append,
      ← flatten_cast (Blocks.complete _) (show count len(P) b - 1 = count len(P) b - 2 + 1 by omega)]
    congr 2
    · congr 1
      refine term_ext fun j hj => (CBC_Decryption_start _ _ _ two _ ?_ j hj _ (by omega)).trans ?_
      · ext t ht
        simp only [chained, Vector.getElem_cast, Vector.getElem_append, getElem_MSB, getElem_LSB,
          Vector.getElem_toList, Vector.length_toList, getElem_last _ _ _ inv _ two _ _ (by omega)]
        split
        · rfl
        · rw [dif_no (by omega), Bool.false_xor]; congr 1; omega
      · simp only [chained, CBC_Decryption_Encryption _ _ _ inv, padded, term_cast, term_push]
        exact dif_no (by omega) ..
    · ext i hi
      simp [chained, getElem_last _ _ _ inv _ two _ _ (by omega), hi, Bool.xor_comm (Blocks.last _)[i]]

/-! ## CBC-CS2 and CBC-CS3 -/

omit [NeZero b] in
/-- The functions depend on the string alone. -/
theorem congr_string (f : (X : Bits) → b ≤ len(X) → Vector Bool len(X)) {X Y : Bits} (e : X = Y) (h h') :
    (f X h).toList = (f Y h').toList := by subst e; rfl

theorem CBC_CS2_complete (X : Bits) (h) (e : rest len(X) b = b) :
    CBC_CS2_Encrypt CIPH_K IV X h = CBC_CS1_Encrypt CIPH_K IV X h ∧
    CBC_CS2_Decrypt CIPH_K_inv IV X h = CBC_CS1_Decrypt CIPH_K_inv IV X h := by
  simp only [CBC_CS2_Encrypt, CBC_CS2_Decrypt, dif_yes e, and_self]

theorem CBC_CS2_partial (X : Bits) (h) (e : rest len(X) b ≠ b) :
    CBC_CS2_Encrypt CIPH_K IV X h = CBC_CS3_Encrypt CIPH_K IV X h ∧
    CBC_CS2_Decrypt CIPH_K_inv IV X h = CBC_CS3_Decrypt CIPH_K_inv IV X h := by
  have := step1 _ _ h
  simp only [CBC_CS2_Encrypt, CBC_CS2_Decrypt, CBC_CS3_Encrypt, CBC_CS3_Decrypt, dif_no e,
    dif_no (show ¬count len(X) b = 1 by omega), true_and, ← Vector.toList_inj, Vector.toList_cast]
  exact congr_string (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (by simp only [Vector.toList_append]) ..

/-- Decryption undoes the swap. -/
theorem CBC_CS3_Decrypt_eq (C : Bits) (h) (head : Vector Bool ((n - 2) * b)) (Cn₁ : Block b) (Cn' : Vector Bool d)
    (hn : 2 ≤ n) (hd : 1 ≤ d ∧ d ≤ b) (e : C = head.toList ++ Cn₁.toList ++ Cn'.toList) :
    (CBC_CS3_Decrypt CIPH_K_inv IV C h).toList =
      (CBC_CS1_Decrypt CIPH_K_inv IV (head.toList ++ Cn'.toList ++ Cn₁.toList)).toList := by
  have l : len(C) = (n - 1) * b + d := by
    have : (n - 1) * b = (n - 2) * b + b := by rw [← Nat.succ_mul]; congr 1; omega
    simp [e]; omega
  obtain ⟨rfl, rfl⟩ := count_rest_unique l (by omega)
  simp only [CBC_CS3_Decrypt, dif_no (show ¬count len(C) b = 1 by omega), Vector.toList_cast]
  exact congr_string (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (by simp only [parts_eq _ _ _ _ e]) ..

theorem CBC_CS3_Decrypt_Encrypt (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Bits) (h h') :
    (CBC_CS3_Decrypt CIPH_K_inv IV (CBC_CS3_Encrypt CIPH_K IV P h) h').toList = P := by
  have := step1 _ _ h
  refine .trans ?_ (CBC_CS1_Decrypt_Encrypt CIPH_K CIPH_K_inv IV inv P h (by bound))
  by_cases one : count len(P) b = 1
  · simp only [CBC_CS3_Decrypt, dif_yes (show count len(CBC_CS3_Encrypt CIPH_K IV P h) b = 1 by simpa)]
    exact congr_string (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (by simp only [CBC_CS3_Encrypt, dif_yes one]) ..
  · rw [CBC_CS3_Decrypt_eq (n := count len(P) b) (d := rest len(P) b) _ _ _ _ _ _ _ (by omega) (by omega)
      (by simp only [CBC_CS3_Encrypt, dif_no one, Vector.toList_cast, Vector.toList_append]; rfl)]
    exact congr_string (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (parts_append ..).symm ..

theorem CBC_CS2_Decrypt_Encrypt (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Bits) (h h') :
    (CBC_CS2_Decrypt CIPH_K_inv IV (CBC_CS2_Encrypt CIPH_K IV P h) h').toList = P := by
  by_cases e : rest len(P) b = b
  · rw [(CBC_CS2_complete CIPH_K _ _ _ _ (by simpa)).2]
    exact (congr_string (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (by rw [(CBC_CS2_complete _ CIPH_K_inv _ _ _ e).1]) _ (by bound)).trans
      (CBC_CS1_Decrypt_Encrypt _ _ _ inv P h _)
  · rw [(CBC_CS2_partial CIPH_K _ _ _ _ (by simpa)).2]
    exact (congr_string (CBC_CS3_Decrypt CIPH_K_inv IV · ·) (by rw [(CBC_CS2_partial _ CIPH_K_inv _ _ _ e).1]) _ (by bound)).trans
      (CBC_CS3_Decrypt_Encrypt _ _ _ inv P h _)

end Standards.Sp80038aAdd
