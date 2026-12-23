import Standards.Modes.Lemmas
import Standards.Sp80038a

/-! The loops of SP 800-38A in closed form, and decryption, without Mathlib. -/
namespace Standards.Sp80038a
variable {α : Type} {b n s u m : Nat}

/-! ## Sequences -/

@[simp] theorem term_sequence (f) (j : Nat) (h) : term (sequence (α := α) n f) j h = f j h := by
  simp only [term, sequence, Vector.getElem_ofFn]; congr 1; omega

theorem term_assign (X : Vector α n) (k : Nat) (x hk) (j : Nat) (h) :
    term (assign X k x hk) j h = if j = k then x else term X j h := by
  simp only [term, assign, Vector.getElem_set]; congr 1; simp; omega

theorem term_ext {X Y : Vector α n} (e : ∀ j h, term X j h = term Y j h) : X = Y :=
  Vector.ext fun i h => e (i + 1) (by omega)

theorem term_push (X : Vector α n) (x : α) (j : Nat) (h) :
    term (X.push x) j h = if e : j = n + 1 then x else X⟦j⟧ := by
  simp only [term, Vector.getElem_push]; split <;> split <;> first | rfl | omega

@[simp] theorem term_cast {k : Nat} (X : Vector α n) (e : n = k) (j : Nat) (h) : term (X.cast e) j h = X⟦j⟧ := rfl

@[simp] theorem xor_xor_cancel (X Y : Vector Bool n) : X ^^^ Y ^^^ Y = X := by ext; simp

theorem xor_comm (X Y : Vector Bool n) : X ^^^ Y = Y ^^^ X := by ext; simp [Bool.xor_comm]

theorem xor_cancel (X Y Z : Vector Bool n) : (X ^^^ Z) ^^^ (Y ^^^ Z) = X ^^^ Y := by
  ext i; simp only [getElem_xor]; cases Z[i] <;> simp

/-- A loop that sets `X_2, …, X_n` in turn, each from the term before, leaves its equations true. -/
theorem term_chain (f : (j : {j // 2 ≤ j ∧ j ≤ n}) → α → α) (X : Vector α n) (h : 1 ≤ n) :
    let Y := (between 2 n).foldl (fun X j => assign X j.1 (f j (term X (j.1 - 1) (by omega))) (by omega)) X
    Y⟦1⟧ = X⟦1⟧ ∧ ∀ j hj h₁ h₂, term Y j h₁ = f ⟨j, hj⟩ (term Y (j - 1) h₂) := by
  have := foldl_between (fun k (Y : Vector α n) => Y⟦1⟧ = X⟦1⟧ ∧
      ∀ j hj h₁ h₂, j < k → term Y j h₁ = f ⟨j, hj⟩ (term Y (j - 1) h₂))
    (fun X j => assign X j.1 (f j (term X (j.1 - 1) (by omega))) (by omega)) (s := X) (a := 2) (b := n) (by omega)
    ⟨rfl, by omega⟩ fun k hk Y ih => ⟨by rw [term_assign, if_no (show 1 ≠ k by omega), ih.1], fun j hj _ _ lt => by
      simp only [term_assign, show j - 1 ≠ k by omega, ↓reduceIte]
      split
      next e => cases e; rfl
      next e => exact ih.2 j hj _ _ (by omega)⟩
  exact ⟨this.1, fun j hj _ _ => this.2 j hj _ _ (by omega)⟩

/-! ## Strings as sequences -/

theorem count_rest_unique {l : Nat} [NeZero b] (e : l = (n - 1) * b + u) (h : 1 ≤ n ∧ 1 ≤ u ∧ u ≤ b) :
    n = count l b ∧ u = rest l b := by
  have : n = count l b := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm <;> simp [Nat.succ_mul] at * <;> omega
  exact ⟨this, by simp only [rest, ← this]; omega⟩

theorem index_lt {i j : Nat} (hi : i < n) (hj : j < s) : i * s + j < n * s := by
  have := Nat.mul_le_mul_right s (show i + 1 ≤ n from hi); simp [Nat.succ_mul] at this; omega

@[simp] theorem getElem_segments [NeZero s] (X : Bits) (h) (i : Nat) (hi : i < n) (j : Nat) (hj : j < s) :
    (segments n s X h)[i][j] = X[i * s + j]'(h ▸ index_lt hi hj) := by
  simp [segments, block, Nat.mul_comm]

@[simp] theorem flatten_segments [NeZero s] (X : Bits) (h) : (segments n s X h).flatten.toList = X :=
  List.ext_getElem (by simp [h]) fun i _ _ => by simp [Nat.div_add_mod']

@[simp] theorem segments_flatten [NeZero s] (X : Vector (Vector Bool s) n) (h) : segments n s X.flatten h = X := by
  ext i hi j hj
  have := Nat.pos_of_neZero s
  simp [Nat.add_comm (i * s), Nat.add_mul_div_right, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, *]

@[simp] theorem toBits_ofBits [NeZero b] (X : Bits) (h) : (Blocks.ofBits b X h).toBits.toList = X := by
  have := count_rest b h
  simp only [Blocks.toBits, Blocks.ofBits, Vector.toList_append, flatten_segments]
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp only [List.getElem_append, Vector.getElem_toList, getElem_MSB, getElem_LSB, Vector.length_toList]
  split
  · rfl
  · congr 1; omega

theorem toBits_injective [NeZero b] {X Y : Blocks b n u} (e : X.toBits = Y.toBits) : X = Y := by
  obtain ⟨e₁, e₂⟩ := Vector.append_inj e
  cases X; cases Y
  simp only [Blocks.mk.injEq] at *
  exact ⟨by simpa using congrArg (fun X : Vector Bool _ => segments (n - 1) b X) e₁, e₂⟩

/-! ## ECB and CBC -/

variable (CIPH_K CIPH_K_inv : Block b → Block b) (IV : Block b)

theorem ECB_Decryption_Encryption (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Vector (Block b) n) (h) :
    ECB_Decryption CIPH_K_inv (ECB_Encryption CIPH_K P h) h = P :=
  term_ext fun j _ => by simp [ECB_Decryption, ECB_Encryption, inv]

theorem ECB_Encryption_Decryption (inv : ∀ X, CIPH_K (CIPH_K_inv X) = X) (C : Vector (Block b) n) (h) :
    ECB_Encryption CIPH_K (ECB_Decryption CIPH_K_inv C h) h = C :=
  term_ext fun j _ => by simp [ECB_Decryption, ECB_Encryption, inv]

/-- `C_(j-1)`, where `C_0` is the IV. -/
def previous (IV : Block b) (C : Vector (Block b) n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n := by bound) : Block b :=
  if e : j = 1 then IV else C⟦j - 1⟧

theorem term_CBC_Encryption (P : Vector (Block b) n) (h) (j : Nat) (hj) :
    term (CBC_Encryption CIPH_K IV P h) j hj = CIPH_K (P⟦j⟧ ^^^ previous IV (CBC_Encryption CIPH_K IV P h) j) := by
  have := term_chain (n := n) (fun j c => CIPH_K (P⟦j.1⟧ ^^^ c))
    (assign (Vector.replicate n (zeros b)) 1 (CIPH_K (P⟦1⟧ ^^^ IV))) h
  simp only [CBC_Encryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, previous]
  split
  next e => cases e; rw [this.1, term_assign, if_yes rfl]
  next e => exact this.2 j (by omega) _ (by omega)

theorem term_CBC_Decryption (C : Vector (Block b) n) (h) (j : Nat) (hj) :
    term (CBC_Decryption CIPH_K_inv IV C h) j hj = CIPH_K_inv C⟦j⟧ ^^^ previous IV C j := by
  have := term_chain (n := n) (fun j _ => CIPH_K_inv C⟦j.1⟧ ^^^ C⟦j.1 - 1⟧)
    (assign (Vector.replicate n (zeros b)) 1 (CIPH_K_inv C⟦1⟧ ^^^ IV)) h
  simp only [CBC_Decryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, previous]
  split
  next e => cases e; rw [this.1, term_assign, if_yes rfl]
  next e => exact this.2 j (by omega) _ (by omega)

theorem CBC_Decryption_Encryption (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Vector (Block b) n) (h) :
    CBC_Decryption CIPH_K_inv IV (CBC_Encryption CIPH_K IV P h) h = P :=
  term_ext fun j _ => by rw [term_CBC_Decryption, term_CBC_Encryption, inv, xor_xor_cancel]

/-- Two sequences are equal if each term agrees once those before it do. -/
theorem term_induction {X Y : Vector α n}
    (step : ∀ j h, (∀ i hi, i < j → term X i hi = term Y i hi) → term X j h = term Y j h) : X = Y :=
  term_ext fun j => Nat.strongRecOn j fun j ih h => step j h fun i hi lt => ih i lt hi

theorem CBC_Encryption_Decryption (inv : ∀ X, CIPH_K (CIPH_K_inv X) = X) (C : Vector (Block b) n) (h) :
    CBC_Encryption CIPH_K IV (CBC_Decryption CIPH_K_inv IV C h) h = C :=
  term_induction fun j hj ih => by
    have : previous IV (CBC_Encryption CIPH_K IV (CBC_Decryption CIPH_K_inv IV C h) h) j = previous IV C j := by
      unfold previous; split
      · rfl
      · exact ih _ _ (by omega)
    rw [term_CBC_Encryption, term_CBC_Decryption, this, xor_xor_cancel, inv]

/-! ## CFB -/

/-- `I_j`: the `b` bits of `IV | C#_1 | … | C#_n` that follow the first `(j - 1)s`. -/
def window (IV : Block b) (C : Vector (Vector Bool s) n) (j : Nat) (h : 1 ≤ j ∧ j ≤ n := by bound) : Block b :=
  .ofFn fun i => (IV ++ C.flatten)[(j - 1) * s + i]'(by
    have := Nat.mul_le_mul_right s (show j - 1 ≤ n by omega); omega)

theorem window_one (C : Vector (Vector Bool s) n) (h) : window IV C 1 h = IV := by
  ext i hi; simp [window]

theorem window_succ (C : Vector (Vector Bool s) n) (hs : s ≤ b) (j : Nat) (h : 2 ≤ j ∧ j ≤ n) :
    window IV C j = (LSB (b - s) (window IV C (j - 1) :) ++ C⟦j - 1⟧).cast (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  ext i hi
  simp only [window, Vector.getElem_ofFn, Vector.getElem_cast, Vector.getElem_append (n := b - s), getElem_LSB,
    Vector.getElem_toList, Vector.length_toList, show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel, Nat.succ_mul]
  split
  · congr 1; omega
  · have e : k * s + s + i - b = i - (b - s) + k * s := by omega
    have : i - (b - s) < s := by omega
    rw [Vector.getElem_append_right _ (by omega)]
    simp [term, e, Nat.add_mul_div_right _ _ (show 0 < s by omega), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]

/-- The loop of both processes, in which `C X` is the ciphertext so far. -/
theorem term_feedback (D : Vector (Vector Bool s) n) (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b)
    (C : Vector (Vector Bool s) n → Vector (Vector Bool s) n) (hC : C = id ∨ C = fun _ => D) :
    let X := ((between 1 n).foldl (fun (r : Vector (Block b) n × Vector (Block b) n × Vector (Vector Bool s) n)
        (j : {j // 1 ≤ j ∧ j ≤ n}) =>
      let I := assign r.1 j.1 (if h₁ : j.1 = 1 then IV else (LSB (b - s) r.1⟦j.1 - 1⟧ ++ (C r.2.2)⟦j.1 - 1⟧).cast (by omega))
      let O := assign r.2.1 j.1 (CIPH_K I⟦j.1⟧)
      (I, O, assign r.2.2 j.1 (D⟦j.1⟧ ^^^ MSB s O⟦j.1⟧)))
      (.replicate n (zeros b), .replicate n (zeros b), .replicate n (zeros s))).2.2
    ∀ j (hj : 1 ≤ j ∧ j ≤ n), X⟦j⟧ = D⟦j⟧ ^^^ MSB s (CIPH_K (window IV (C X) j)) := by
  generalize e : List.foldl _ _ _ = r
  have : ∀ j (hj : 1 ≤ j ∧ j ≤ n), j < n + 1 → r.2.2⟦j⟧ = D⟦j⟧ ^^^ MSB s (CIPH_K r.1⟦j⟧) ∧ r.1⟦j⟧ =
      if h₁ : j = 1 then IV else (LSB (b - s) r.1⟦j - 1⟧ ++ (C r.2.2)⟦j - 1⟧).cast (by omega) := by
    subst e
    refine foldl_between (fun k (r : Vector (Block b) n × Vector (Block b) n × Vector (Vector Bool s) n) =>
      ∀ j (hj : 1 ≤ j ∧ j ≤ n), j < k → r.2.2⟦j⟧ = D⟦j⟧ ^^^ MSB s (CIPH_K r.1⟦j⟧) ∧ r.1⟦j⟧ =
        if h₁ : j = 1 then IV else (LSB (b - s) r.1⟦j - 1⟧ ++ (C r.2.2)⟦j - 1⟧).cast (by omega)) _ (by omega)
      (by omega) fun k hk r ih j hj lt => ?_
    have ne : j - 1 ≠ k := by omega
    by_cases e : j = k
    · subst e; rcases hC with rfl | rfl <;> simp [term_assign, ne]
    · rcases hC with rfl | rfl <;> simpa [term_assign, ne, e] using ih j hj (by omega)
  have I : ∀ j (hj : 1 ≤ j ∧ j ≤ n), r.1⟦j⟧ = window IV (C r.2.2) j := fun j => Nat.strongRecOn j fun j ih hj => by
    rw [(this j hj (by omega)).2]
    split
    next e => cases e; rw [window_one]
    next e => rw [window_succ _ _ h.2.2 j (by omega), ih (j - 1) (by omega)]
  exact fun j hj => by rw [(this j hj (by omega)).1, I]

theorem term_CFB_Encryption (P : Vector (Vector Bool s) n) (h) (j : Nat) (hj) : term (CFB_Encryption CIPH_K IV P h) j hj =
    P⟦j⟧ ^^^ MSB s (CIPH_K (window IV (CFB_Encryption CIPH_K IV P h) j)) := by
  simpa only [CFB_Encryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, id] using
    term_feedback CIPH_K IV P h id (.inl rfl) j hj

theorem term_CFB_Decryption (C : Vector (Vector Bool s) n) (h) (j : Nat) (hj) :
    term (CFB_Decryption CIPH_K IV C h) j hj = C⟦j⟧ ^^^ MSB s (CIPH_K (window IV C j)) := by
  simpa only [CFB_Decryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure] using
    term_feedback CIPH_K IV C h _ (.inr rfl) j hj

/-- `I_j` depends only on the bits of the IV from position `(j - 1)s` on, and on the segments `C#_i` with
`j - ⌈b/s⌉ ≤ i < j`. -/
theorem window_congr [NeZero s] {IV IV' : Block b} {C C' : Vector (Vector Bool s) n} (j : Nat) (h)
    (hIV : ∀ i (hi : i < b), (j - 1) * s ≤ i → IV[i] = IV'[i])
    (hC : ∀ i hi, j ≤ i + ceilDiv b s → i < j → term C i hi = term C' i hi) : window IV C j h = window IV' C' j h := by
  ext i hi
  simp only [window, Vector.getElem_ofFn, Vector.getElem_append, Vector.getElem_flatten]
  split
  · exact hIV _ _ (by omega)
  · have pos := Nat.pos_of_neZero s
    have := le_ceilDiv_mul b s
    have lt : ((j - 1) * s + i - b) / s < j - 1 := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have ge : j - 1 - ceilDiv b s ≤ ((j - 1) * s + i - b) / s := (Nat.le_div_iff_mul_le pos).2 (by
      rw [Nat.sub_mul]; omega)
    have := hC (((j - 1) * s + i - b) / s + 1) (by omega) (by omega) (by omega)
    simp only [term, Nat.add_sub_cancel] at this
    rw [this]

theorem CFB_Decryption_Encryption (P : Vector (Vector Bool s) n) (h) :
    CFB_Decryption CIPH_K IV (CFB_Encryption CIPH_K IV P h) h = P :=
  term_ext fun j _ => by rw [term_CFB_Decryption, term_CFB_Encryption, xor_xor_cancel]

theorem CFB_Encryption_Decryption (C : Vector (Vector Bool s) n) (h) :
    CFB_Encryption CIPH_K IV (CFB_Decryption CIPH_K IV C h) h = C :=
  have : NeZero s := ⟨by omega⟩
  term_induction fun j hj ih => by
    rw [term_CFB_Encryption, term_CFB_Decryption, window_congr j hj (fun _ _ _ => rfl) fun i hi _ => ih i hi,
      xor_xor_cancel]

/-! ## OFB and CTR -/

theorem OFB_Decryption_eq (C : Blocks b n u) : OFB_Decryption CIPH_K IV C = OFB_Encryption CIPH_K IV C := rfl

theorem CTR_Decryption_eq (T : Vector (Block b) n) (C : Blocks b n u) :
    CTR_Decryption CIPH_K T C = CTR_Encryption CIPH_K T C := rfl

theorem term_counters (inc : Block b → Block b) (T₁ : Block b) (h) (j : Nat) (hj) :
    term (counters inc T₁ n h) j hj = Nat.repeat inc (j - 1) T₁ := by
  have := term_chain (fun _ => inc) (assign (Vector.replicate n (zeros b)) 1 T₁) h
  simp only [counters, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => rw [this.1, term_assign]; rfl
    | succ j => rw [this.2 _ (by omega) _ (by omega)]; exact congrArg inc (ih (by omega) this)

/-- OFB is CTR with the iterates of the cipher on the IV as counters. -/
theorem OFB_eq_CTR (P : Blocks b n u) :
    OFB_Encryption CIPH_K IV P = CTR_Encryption CIPH_K (counters CIPH_K IV n P.sizes.1) P := by
  simp only [OFB_Encryption, CTR_Encryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, term_sequence,
    term_counters]
  generalize e : List.foldl _ _ _ = r
  have : ∀ j (hj : 1 ≤ j ∧ j ≤ n), j < n + 1 → r.2⟦j⟧ = CIPH_K (Nat.repeat CIPH_K (j - 1) IV) := by
    subst e
    refine foldl_between (fun k (r : Vector (Block b) n × Vector (Block b) n) => ∀ j (hj : 1 ≤ j ∧ j ≤ n), j < k →
      r.2⟦j⟧ = CIPH_K (Nat.repeat CIPH_K (j - 1) IV)) _ (by omega) (by omega) fun k hk r ih j hj lt => ?_
    simp only [term_assign, ↓reduceIte]
    split
    next e =>
      subst e; split
      next e => cases e; rfl
      next e => rw [ih _ _ (by omega), show j - 1 = j - 1 - 1 + 1 by omega]; rfl
    next e => exact ih j hj (by omega)
  have (j : Nat) (hj : 1 ≤ j ∧ j ≤ n) := this j hj (by omega)
  simp only [this]

/-- Bit `i` of the output is bit `i` of the input plus bit `i mod b` of the cipher of `T_(⌊i / b⌋ + 1)`. -/
theorem getElem_CTR_Encryption [NeZero b] (T : Vector (Block b) n) (P : Blocks b n u) (i : Nat) (hi)
    (hT : i / b < n) : (CTR_Encryption CIPH_K T P).toBits[i]'hi =
      (P.toBits[i] ^^ (CIPH_K T[i / b])[i % b]'(Nat.mod_lt _ (Nat.pos_of_neZero b))) := by
  have := P.sizes
  simp only [Blocks.toBits, CTR_Encryption, Vector.getElem_append, Vector.getElem_flatten]
  split
  · simp [sequence, term]
  · have e : i = i - (n - 1) * b + (n - 1) * b := by omega
    have lt : i - (n - 1) * b < b := by omega
    have d : i / b = n - 1 := by rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]
    have r : i % b = i - (n - 1) * b := by rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt, ← e]
    simp [term, sequence, d, r]

theorem CTR_Decryption_Encryption (T : Vector (Block b) n) (P : Blocks b n u) :
    CTR_Decryption CIPH_K T (CTR_Encryption CIPH_K T P) = P := by
  cases P
  simp only [CTR_Decryption, CTR_Encryption, term_sequence, xor_xor_cancel, Blocks.mk.injEq, and_true]
  exact term_ext fun _ _ => term_sequence ..

theorem CTR_Encryption_Decryption (T : Vector (Block b) n) (C : Blocks b n u) :
    CTR_Encryption CIPH_K T (CTR_Decryption CIPH_K T C) = C := CTR_Decryption_Encryption ..

theorem OFB_Decryption_Encryption (P : Blocks b n u) : OFB_Decryption CIPH_K IV (OFB_Encryption CIPH_K IV P) = P := by
  rw [OFB_Decryption_eq, OFB_eq_CTR, OFB_eq_CTR]; exact CTR_Decryption_Encryption ..

theorem OFB_Encryption_Decryption (C : Blocks b n u) : OFB_Encryption CIPH_K IV (OFB_Decryption CIPH_K IV C) = C :=
  OFB_Decryption_Encryption ..

/-! ## The part of a block that is incremented -/

theorem int_injective {X Y : Vector Bool m} (e : int X = int Y) : X = Y := by
  rw [← bitsMsb_ofNat_natOfBitsMsb X, ← bitsMsb_ofNat_natOfBitsMsb Y]; exact congrArg (fun x => bitsMsb (.ofNat m x)) e

namespace Part
variable (part : Part b) (X : Block b)

theorem mem_positions (p : Fin b) : p ∈ part.positions ↔ part.mask[p] := by simp [positions]

theorem positions_increasing : part.positions.Pairwise (· < ·) := (List.pairwise_lt_finRange b).filter _

theorem size_bounds : 1 ≤ part.size ∧ part.size ≤ b := by
  obtain ⟨p, hp, e⟩ := Vector.mem_iff_getElem.1 part.positive
  exact ⟨List.length_pos_of_mem ((part.mem_positions ⟨p, hp⟩).2 e),
    Nat.le_trans (List.length_filter_le ..) (by simp)⟩

/-- The bits of the part are incremented. -/
theorem bits_increment : part.bits (part.increment X) = Sp80038a.increment (part.bits X) := by
  ext i hi
  have : part.positions.Nodup := part.positions_increasing.imp Fin.ne_of_lt
  simp [bits, increment, this.idxOf_getElem]

/-- The other bits are unchanged. -/
theorem getElem_increment (p : Nat) (hp : p < b) (e : part.mask[p] = 0) : (part.increment X)[p] = X[p] := by
  simp [increment, mem_positions, e]

theorem ext_bits {X Y : Block b} (inside : part.bits X = part.bits Y)
    (outside : ∀ p (hp : p < b), part.mask[p] = 0 → X[p] = Y[p]) : X = Y := by
  ext p hp
  cases e : part.mask[p]
  · exact outside p hp e
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((part.mem_positions ⟨p, hp⟩).2 e)
    simpa [bits, e] using congrArg (·[i]) inside

theorem positions_eq (position : Vector (Fin b) m) (increasing : position.toList.Pairwise (· < ·))
    (mem : ∀ p, p ∈ position ↔ part.mask[p]) : part.positions = position.toList :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' (Fin.lt_asymm h)) part.positions_increasing increasing
    ((List.perm_ext_iff_of_nodup (part.positions_increasing.imp Fin.ne_of_lt) (increasing.imp Fin.ne_of_lt)).2
      fun p => by rw [mem_positions, Vector.mem_toList_iff, mem])

/-- These two properties determine the result, for the positions given in increasing order. -/
theorem eq_increment (position : Vector (Fin b) m) (increasing : position.toList.Pairwise (· < ·))
    (mem : ∀ p, p ∈ position ↔ part.mask[p]) (X Y : Block b)
    (inside : ∀ i (hi : i < m), Y[position[i]] = (Sp80038a.increment (position.map (X[·])))[i])
    (outside : ∀ p (hp : p < b), part.mask[p] = 0 → Y[p] = X[p]) : Y = part.increment X := by
  have e := part.positions_eq position increasing mem
  obtain rfl : m = part.size := by simp [size, e]
  have (Z : Block b) : part.bits Z = position.map (Z[·]) := by ext; simp [bits, e]
  refine part.ext_bits ?_ fun p hp h => by rw [outside p hp h, part.getElem_increment X p hp h]
  rw [bits_increment, this, this]; ext i hi; simpa using inside i hi

end Part

end Standards.Sp80038a
