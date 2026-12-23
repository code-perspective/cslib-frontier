import Standards.Basic.Lemmas
import Standards.Sp800232

/-! The functions on strings, the substitution layer and the loops of SP 800-232 in closed form, and decryption,
without Mathlib. -/
namespace Standards.Sp800232
variable {m n : Nat}

/-! ## Strings -/

theorem getElem_eq {α : Type} (X : Vector α n) (k : Nat) (h : k < n) : X[k] = X.toList[k]'(by simpa) := rfl

@[simp] theorem getElem_slice (X : Bits) (i j) (h : n = _ ∧ _) (k : Nat) (hk : k < n) :
    (slice X i j h)[k] = X[i + k]'(by omega) := by simp [slice]

@[simp] theorem getElem_assign (X : Vector Bool m) (i j) (Y : Vector Bool n) (h) (k : Nat) (hk : k < m) :
    (assign X i j Y h)[k] = if _ : i ≤ k ∧ k ≤ j then Y[k - i] else X[k] := by simp [assign]

@[simp] theorem getElem_word (X : Vector Bool 64) (j : Nat) (h : j < 64) : (word X)[j] = X[j] := by
  simp [word, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, h]

@[simp] theorem word_bitsLsb (x : BitVec 64) : word (bitsLsb x) = x := by ext; simp

theorem word_int64 (x h) : (word (int64 x h)).toNat = x := by simp [int64]

theorem toList_pad (X : Bits) (r) [NeZero r] (h : n = _) :
    (pad X r h).toList = X ++ [1] ++ (zeros ((-X.length - 1) mod r)).toList :=
  List.take_of_length_le (by have := length_padded X.length r; simp at *; omega)

/-- Bit `k` of `X ‖ 1 ‖ 0 ‖ 0 ‖ …`. -/
def padded (X : Bits) (k : Nat) : Bool := if h : k < X.length then X[k] else k = X.length

theorem getElem_pad (X : Bits) (r) [NeZero r] (h : n = _) (k : Nat) (hk : k < n) : (pad X r h)[k] = padded X k := by
  simp only [pad, padded, getElem_first, List.getElem_append, List.length_append, List.length_singleton]
  split <;> split <;> simp <;> omega

theorem padded_injective {X Y : Bits} (h : ∀ k, padded X k = padded Y k) : X = Y := by
  have len : X.length = Y.length := by
    have := h X.length; have := h Y.length; have := h (max X.length Y.length)
    grind [padded]
  exact List.ext_getElem len fun k _ _ => by simpa [padded, *] using h k

theorem pad_injective {X Y : Bits} {r} [NeZero r] {hX : m = _} {hY : n = _}
    (h : (pad X r hX).toList = (pad Y r hY).toList) : X = Y := by
  obtain rfl : m = n := by simpa using congrArg List.length h
  have := length_padded X.length r; have := length_padded Y.length r
  refine padded_injective fun k => ?_
  by_cases hk : k < m
  · rw [← getElem_pad X r hX k hk, ← getElem_pad Y r hY k hk, Vector.toList_inj.1 h]
  · simp [padded, show ¬k < X.length by omega, show ¬k < Y.length by omega]; omega

theorem getElem_parse (X : Bits) (r) [NeZero r] (i k : Nat) (hi : i < X.length / r) (hk : k < r) :
    (parse X r).1[i][k] = X[r * i + k]'(by
      have := Nat.mul_le_mul_left r hi; have := Nat.mul_div_le X.length r; simp [Nat.mul_succ] at *; omega) := by
  simp [parse, block]

theorem getElem_parse_last (X : Bits) (r) [NeZero r] (k : Nat) (hk : k < X.length % r) :
    (parse X r).2[k] = X[r * (X.length / r) + k]'(by have := Nat.div_add_mod X.length r; omega) := by
  simp [parse, Nat.mul_comm]

theorem parse_append (X : Bits) (r) [NeZero r] : (parse X r).1.flatten.toList ++ (parse X r).2.toList = X := by
  refine List.ext_getElem (by simp [Nat.div_add_mod']) fun k _ _ => ?_
  simp only [List.getElem_append, Vector.length_toList, Vector.getElem_toList]
  split
  · simp [getElem_parse, Nat.div_add_mod]
  · rw [getElem_parse_last]; congr 1; rw [Nat.mul_comm]; omega

/-- Block `i` of the padded string. -/
def paddedBlock (r : Nat) (X : Bits) (i : Nat) : Vector Bool r := .ofFn fun k => padded X (r * i + k)

theorem parse_eq (X : Bits) (r) [NeZero r] (i : Nat) (hi : i < X.length / r) :
    (parse X r).1[i] = paddedBlock r X i := by
  ext k hk
  have := Nat.mul_le_mul_left r hi; have := Nat.mul_div_le X.length r
  simp [getElem_parse, paddedBlock, padded, show r * i + k < X.length by simp [Nat.mul_succ] at *; omega]

theorem pad_eq (X : Bits) (r) [NeZero r] (h) : pad (parse X r).2 r h = paddedBlock r X (X.length / r) := by
  ext k hk
  have := Nat.div_add_mod X.length r
  simp only [getElem_pad, paddedBlock, padded, Vector.getElem_ofFn, Vector.length_toList, Vector.getElem_toList,
    getElem_parse_last]
  split <;> split <;> first | rfl | omega | (simp; omega)

theorem push_eq (X : Bits) (r) [NeZero r] (i : Nat) (hi) :
    ((parse X r).1.push (paddedBlock r X (X.length / r)))[i] = paddedBlock r X i := by
  rw [Vector.getElem_push]
  split
  · exact parse_eq ..
  · rw [show i = X.length / r by omega]

/-! ## The permutation -/

theorem getElem_words (S : State) (i j : Nat) (hi : i < 5) (hj : j < 64) : (words S)[i][j] = S[64 * i + j] := by
  simp [words]

theorem getElem_state (S : Words) (k : Nat) (hk : k < 320) : (state S)[k] = S[k / 64][k % 64] := by
  have (i : Nat) (hi : i < 5) (h : k / 64 = i) : S[i][k - 64 * i] = S[k / 64][k % 64] := by subst h; congr 1; omega
  rw [getElem_eq]
  simp only [state, Vector.toList_append, List.getElem_append, List.length_append, Vector.length_toList,
    Vector.getElem_toList, getElem_bitsLsb]
  split
  · split
    · split
      · split
        · exact this 0 (by omega) (by omega)
        · exact this 1 (by omega) (by omega)
      · exact this 2 (by omega) (by omega)
    · exact this 3 (by omega) (by omega)
  · exact this 4 (by omega) (by omega)

@[simp] theorem words_state (S : Words) : words (state S) = S := by
  ext i hi j hj
  simp [getElem_words, getElem_state, Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

@[simp] theorem state_words (S : State) : state (words S) = S := by
  ext k hk; simp [getElem_state, getElem_words, Nat.div_add_mod]

theorem ext_five {f g : Vector Bool 5 → Vector Bool 5} (h : ∀ a b c d e, f #v[a, b, c, d, e] = g #v[a, b, c, d, e]) :
    f = g := funext fun x => by
  rw [show x = #v[x[0], x[1], x[2], x[3], x[4]] by ext i; match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => omega]
  exact h ..

theorem Table6.SBOX_eq : Table6.SBOX = Sp800232.SBOX := ext_five (by decide +kernel)

/-- Figure 3: the S-box as a circuit, with `⊕`, `⊙` and complement on bits or on words. The gates are those of the
figure, and `SBOX_circuit` proves them equal to Equation 7. -/
def circuit {α : Type} (xor and : α → α → α) (not : α → α) (x : Vector α 5) : Vector α 5 :=
  let x := #v[xor x[0] x[4], x[1], xor x[2] x[1], x[3], xor x[4] x[3]]
  let x := #v[xor x[0] (and (not x[1]) x[2]), xor x[1] (and (not x[2]) x[3]), xor x[2] (and (not x[3]) x[4]),
    xor x[3] (and (not x[4]) x[0]), xor x[4] (and (not x[0]) x[1])]
  #v[xor x[0] x[4], xor x[1] x[0], not x[2], xor x[3] x[2], x[4]]

theorem SBOX_circuit : SBOX = circuit xor and not := ext_five (by decide +kernel)

theorem p_S_eq (S : Words) : p_S S = circuit (· ^^^ ·) (· &&& ·) (~~~·) S := by
  ext i hi j hj
  simp only [p_S, SBOX_circuit, Vector.getElem_ofFn, getElem_word, Fin.getElem_fin]
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp [circuit]
  | _ + 5 => omega

theorem Ascon_p_eq (rnd S h) :
    Ascon_p rnd S h = state ((List.finRange rnd).foldl (fun S i => p (c rnd i) S) (words S)) := by
  simp [Ascon_p]

/-! ## Absorbing and squeezing -/

/-- A loop over `List.finRange n` keeps an invariant `P i`, which holds before the pass for `i`. -/
theorem foldl_finRange {α : Type} (P : Nat → α → Prop) (f : α → Fin n → α) {s : α} (start : P 0 s)
    (step : ∀ (i : Fin n) s, P i s → P (i + 1) (f s i)) : P n ((List.finRange n).foldl f s) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact step (.last n) _ (ih _ fun i => step i.castSucc)

/-- `S ⊕ (X ‖ 0 ‖ 0 ‖ …)`. -/
def add (S : State) (X : Vector Bool n) : State := .ofFn fun k => if h : k < n then S[k] ^^ X[k.val] else S[k]

theorem assign_xor (S : State) (j) (X : Vector Bool n) (h h') : assign S 0 j (slice S 0 j h ^^^ X) h' = add S X := by
  ext k hk
  simp only [getElem_assign, add, Vector.getElem_ofFn]
  split <;> split <;> first | omega | simp

theorem xor_append (S : State) (X : Vector Bool 128) :
    (S[0 : 127] ^^^ X) ++ (S[128 : 319] : Vector Bool 192) = add S X := by
  ext k hk
  refine (Vector.getElem_append (n := 128) (m := 192) hk).trans ?_
  split <;> simp [add, *]
  exact getElem_congr_idx (by omega)

/-- The blocks of the padded string. -/
def blocks (r : Nat) (X : Bits) : List (Vector Bool r) := (List.range (X.length / r + 1)).map (paddedBlock r X)

/-- Each block is added to the state, and the permutation follows. -/
def absorb (rnd : Nat) (S : State) (X : List (Vector Bool n)) (h : 1 ≤ rnd ∧ rnd ≤ 16 := by bound) : State :=
  X.foldl (fun S X => Ascon_p rnd (add S X)) S

theorem foldl_absorb (rnd h) (S : State) (X : Nat → Vector Bool n) (m : Nat) :
    (List.finRange m).foldl (fun S (i : Fin m) => Ascon_p rnd (add S (X i)) h) S =
      absorb rnd S ((List.range m).map X) h :=
  foldl_finRange (fun i s => s = absorb rnd S ((List.range i).map X) h) _ rfl fun i s e => by
    simp [e, absorb, List.range_succ]

/-- `Ascon-p[12]` applied `i` times. -/
def permuted (i : Nat) (S : State) : State := Nat.repeat (Ascon_p 12 ·) i S

/-- The mode of Figure 7, on a message that has been cut into blocks. -/
def sponge (IV : Vector Bool 64) (M : List (Vector Bool 64)) (L : Nat) : Vector Bool L :=
  .ofFn fun k => (permuted (k / 64) (absorb 12 (Ascon_p 12 (IV ++ zeros 256)) M))[k.val % 64]

theorem absorb_message (S : State) (M : Bits) :
    Ascon_p 12 (add (absorb 12 S ((List.range (M.length / 64)).map (paddedBlock 64 M)))
      (paddedBlock 64 M (M.length / 64))) = absorb 12 S (blocks 64 M) := by
  simp [absorb, blocks, List.range_succ]

theorem squeeze (S : State) (h : Nat) (H : Vector (Vector Bool 64) (h + 1)) (i : Nat) (hi : i < h + 1) :
    let s := (List.finRange h).foldl (fun (s : State × Vector (Vector Bool 64) (h + 1)) (i : Fin h) =>
      (Ascon_p 12 s.1, s.2.set i s.1[0 : 63])) (S, H)
    (s.2.set h s.1[0 : 63])[i] = (permuted i S)[0 : 63] := by
  intro s
  obtain ⟨hS, hH⟩ : s.1 = permuted h S ∧
      ∀ i (hi : i < h + 1), i < h → s.2[i] = (permuted i S)[0 : 63] := by
    refine foldl_finRange (fun j (s : State × Vector (Vector Bool 64) (h + 1)) => s.1 = permuted j S ∧
      ∀ i (hi : i < h + 1), i < j → s.2[i] = (permuted i S)[0 : 63]) _ ⟨rfl, by omega⟩ ?_
    rintro j ⟨_, H⟩ ⟨rfl, hH⟩
    refine ⟨rfl, fun i hi _ => ?_⟩
    rw [Vector.getElem_set]
    split
    · subst i; rfl
    · exact hH i hi (by omega)
  rw [Vector.getElem_set, hS]
  split
  · subst i; rfl
  · exact hH i hi (by omega)

theorem Ascon_XOF128_eq (M L h) : Ascon_XOF128 M L h = sponge Ascon_XOF128.IV (blocks 64 M) L := by
  ext k hk
  have := le_ceilDiv_mul L 64
  simp only [Ascon_XOF128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor, Fin.getElem_fin, pad_eq,
    push_eq, foldl_absorb, absorb_message, getElem_slice, Vector.getElem_toList, Vector.getElem_flatten, Nat.zero_add]
  rw [squeeze]
  simp [sponge]

theorem Ascon_Hash256_eq (M) : Ascon_Hash256 M = sponge Ascon_Hash256.IV (blocks 64 M) 256 := by
  have flat (H : Vector (Vector Bool 64) 4) : H[0] ++ H[1] ++ H[2] ++ H[3] = H.flatten := by
    rw [show H = #v[H[0], H[1], H[2], H[3]] by ext i; match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega]
    exact Vector.toList_inj.1 (by simp only [Vector.toList_append]; simp [Vector.flatten, Vector.toList])
  ext k hk
  simp only [Ascon_Hash256, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor, Fin.getElem_fin, pad_eq,
    push_eq, foldl_absorb, absorb_message, flat]
  refine (Vector.getElem_flatten (n := 4) (m := 64) hk).trans ?_
  rw [squeeze]
  simp [sponge]

/-- The blocks are those of Equation 78. -/
theorem Ascon_CXOF128_eq (M L Z h) : Ascon_CXOF128 M L Z h =
    sponge Ascon_CXOF128.IV (int64 Z.length :: blocks 64 Z ++ blocks 64 M) L := by
  have custom (S : State) {m} (Z : Vector (Vector Bool 64) m) :
      (List.finRange m).foldl (fun S (i : Fin m) => Ascon_p 12 (add S Z[i.val])) S = absorb 12 S Z.toList := by
    rw [absorb, show Z.toList = (List.finRange m).map (Z[·.val]) from List.ext_getElem (by simp) (by simp),
      List.foldl_map]
  have : ((parse Z 64).1.push (paddedBlock 64 Z (Z.length / 64))).toList = blocks 64 Z :=
    List.ext_getElem (by simp [blocks]) fun i _ _ => by rw [Vector.getElem_toList, push_eq]; simp [blocks]
  have append (S : State) (X Y : List (Vector Bool 64)) : absorb 12 (absorb 12 S X) Y = absorb 12 S (X ++ Y) :=
    (List.foldl_append ..).symm
  ext k hk
  have := le_ceilDiv_mul L 64
  simp only [Ascon_CXOF128, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor, Fin.getElem_fin, pad_eq,
    push_eq, foldl_absorb, absorb_message, getElem_slice, Vector.getElem_toList, Vector.getElem_flatten, Nat.zero_add,
    custom]
  rw [squeeze]
  simp only [Vector.toList_cast, Vector.toList_append, *]
  simp [sponge]

/-! ## Authenticated encryption and decryption -/

open Ascon_AEAD128

/-- The state before the plaintext or the ciphertext is processed. -/
def start (K N : Vector Bool 128) (A : Bits) : State :=
  let S := Ascon_p 12 (IV ++ K ++ N) ^^^ (zeros 192 ++ K)
  (if A.length > 0 then absorb 8 S (blocks 128 A) else S) ^^^ (zeros 319 ++ #v[(1 : Bool)])

/-- The tag, from the state after the last block. -/
def finish (K : Vector Bool 128) (S : State) : Vector Bool 128 :=
  (Ascon_p 12 (S ^^^ (zeros 128 ++ K ++ zeros 64))).toList[192 : 319] ^^^ K

/-- The state before block `i` of the plaintext `P`. -/
def before (S : State) (P : Bits) (i : Nat) : State :=
  (List.range i).foldl (fun S i => Ascon_p 8 (add S (paddedBlock 128 P i))) S

theorem before_succ (S P i) : before S P (i + 1) = Ascon_p 8 (add (before S P i) (paddedBlock 128 P i)) := by
  simp [before, List.range_succ]

/-- A loop that changes a state and stores one value in each pass. -/
theorem foldl_set {σ β : Type} (f : σ → Nat → σ) (g : σ → Nat → β) (S : σ) (V : Vector β n) :
    (List.finRange n).foldl (fun s (i : Fin n) => (f s.1 i, s.2.set i (g s.1 i))) (S, V) =
      ((List.range n).foldl f S, .ofFn fun i => g ((List.range i).foldl f S) i) := by
  obtain ⟨hS, hV⟩ := foldl_finRange (fun j (s : σ × Vector β n) => s.1 = (List.range j).foldl f S ∧
      ∀ i (hi : i < n), i < j → s.2[i] = g ((List.range i).foldl f S) i)
    (fun s (i : Fin n) => (f s.1 i, s.2.set i (g s.1 i))) (s := (S, V)) ⟨rfl, by omega⟩ (by
      rintro j ⟨_, V⟩ ⟨rfl, hV⟩
      refine ⟨by simp [List.range_succ], fun i hi _ => ?_⟩
      rw [Vector.getElem_set]
      split
      · subst i; rfl
      · exact hV i hi (by omega))
  exact Prod.ext hS (Vector.ext fun i hi => by simp [hV i hi hi])

theorem enc_eq (K N A P) : enc K N A P =
    (.ofFn fun k => (before (start K N A) P (k / 128))[k.val % 128] ^^ P[k],
      finish K (add (before (start K N A) P (P.length / 128)) (paddedBlock 128 P (P.length / 128)))) := by
  have loop := foldl_set (n := P.length / 128) (fun S i => Ascon_p 8 (add S (paddedBlock 128 P i)))
    fun S i => ((add S (paddedBlock 128 P i))[0 : 127] : Vector Bool 128)
  unfold enc start
  by_cases hA : A.length > 0
  all_goals
    simp only [hA, ↓reduceIte, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor, Fin.getElem_fin,
      parse_eq, pad_eq, push_eq, loop]
  case' pos => simp only [xor_append, foldl_absorb]
  all_goals
    refine Prod.ext (Vector.ext fun k hk => ?_) rfl
    simp only [Vector.getElem_cast, Vector.getElem_append, Vector.getElem_flatten, Vector.getElem_ofFn, getElem_slice]
    split
    · simp [add, before, blocks, paddedBlock, padded, Nat.mod_lt, Nat.div_add_mod, hk]
    · simp [add, before, blocks, paddedBlock, padded, hk, show k / 128 = P.length / 128 by omega,
        show k - P.length / 128 * 128 = k % 128 by omega, Nat.mod_lt,
        show 128 * (P.length / 128) + k % 128 = k by omega]

/-- The state before block `i` of the ciphertext `C`. -/
def overwritten (S : State) (C : Bits) (i : Nat) : State :=
  (List.range i).foldl (fun S i => Ascon_p 8 (assign S 0 127 (paddedBlock 128 C i))) S

/-- The plaintext that is returned if the tag is valid. -/
def plaintext (S : State) (C : Bits) : Vector Bool C.length :=
  .ofFn fun k => (overwritten S C (k / 128))[k.val % 128] ^^ C[k]

theorem getElem_last (S : State) (C' : Vector Bool n) (h₁ h₂ h₃) (k : Nat) (hk : k < 320) :
    (assign (assign S n 127 (slice S n 127 h₁ ^^^ (#v[(1 : Bool)] ++ zeros (127 - n))) h₂) 0 (n - 1) C' h₃)[k] =
      if h : k < n then C'[k] else S[k] ^^ k = n := by
  simp only [getElem_assign, getElem_xor, getElem_slice, Vector.getElem_append]
  obtain h | rfl | h := Nat.lt_trichotomy k n
  · simp [h, show (k : Int) ≤ n - 1 by omega]
  · simp [show (k : Int) ≤ 127 by omega, show ¬(k : Int) ≤ k - 1 by omega]
  · simp [show ¬(k : Int) ≤ n - 1 by omega, show ¬k < n by omega, show n + (k - n) = k by omega,
      show ¬k - n = 0 by omega, show ¬k = n by omega]

/-- Encryption and decryption pass through the same states. -/
theorem before_eq {S : State} {P C : Bits} (len : P.length = C.length)
    (h : ∀ k (hk : k < P.length), before S P (k / 128) = overwritten S C (k / 128) →
      C[k] = ((before S P (k / 128))[k % 128] ^^ P[k])) (i : Nat) (hi : i ≤ P.length / 128) :
    before S P i = overwritten S C i := by
  induction i with
  | zero => simp [before, overwritten]
  | succ i ih =>
    have : add (before S P i) (paddedBlock 128 P i) = assign (overwritten S C i) 0 127 (paddedBlock 128 C i) := by
      ext k hk
      by_cases k < 128
      · have := h (128 * i + k) (by omega)
        simp only [show (128 * i + k) / 128 = i by omega, show (128 * i + k) % 128 = k by omega] at this
        simp [add, paddedBlock, padded, show 128 * i + k < C.length by omega,
          show (k : Int) ≤ 127 by omega, this (ih (by omega)), *]
      · simp [add, show ¬(k : Int) ≤ 127 by omega, ih (by omega), *]
    rw [before_succ, this]; simp [overwritten, List.range_succ]

theorem before_plaintext (S C) (i : Nat) (hi : i ≤ C.length / 128) : before S (plaintext S C) i = overwritten S C i :=
  before_eq (by simp) (fun k _ e => by rw [e]; simp [plaintext]) i (by simpa)

theorem dec_eq {lam} [TagLength lam] (K N A C) (T : Vector Bool lam) : dec K N A C T =
    let P := plaintext (start K N A) C
    if truncate lam (enc K N A P).2 = T then some P else none := by
  have loop := foldl_set (n := C.length / 128) (fun S i => Ascon_p 8 (assign S 0 127 (paddedBlock 128 C i)))
    fun S i => S[0 : 127] ^^^ paddedBlock 128 C i
  have last (S) (h₁ h₂ h₃) : let S' := overwritten S C (C.length / 128)
      assign (assign S' (C.length % 128) 127 (slice S' (C.length % 128) 127 h₁ ^^^
        (#v[(1 : Bool)] ++ zeros (127 - C.length % 128))) h₂) 0 ((C.length % 128 : Nat) - 1) (parse C 128).2 h₃ =
      add S' (paddedBlock 128 (plaintext S C) (C.length / 128)) := by
    ext k hk
    rw [getElem_last]
    split
    · simp [add, paddedBlock, padded, plaintext, getElem_parse_last, show k < 128 by omega, Nat.mod_eq_of_lt,
        show 128 * (C.length / 128) + k < C.length by omega,
        show (128 * (C.length / 128) + k) / 128 = C.length / 128 by omega]
    · by_cases h : k < 128 <;> simp [add, paddedBlock, padded, h, show ¬128 * (C.length / 128) + k < C.length by omega,
        show 128 * (C.length / 128) + k = C.length ↔ k = C.length % 128 by omega]
      simp [show ¬k = C.length % 128 by omega]
  have plain (S) (e h₂) : ((Vector.ofFn fun i : Fin (C.length / 128) =>
      (overwritten S C i)[0 : 127] ^^^ paddedBlock 128 C i).flatten ++
      (slice (overwritten S C (C.length / 128)) 0 ((C.length % 128 : Nat) - 1) h₂ ^^^ (parse C 128).2)).cast e =
      plaintext S C := by
    ext k hk
    simp only [Vector.getElem_cast, Vector.getElem_append, Vector.getElem_flatten, Vector.getElem_ofFn]
    split
    · simp [plaintext, paddedBlock, padded, Nat.div_add_mod, hk]
    · simp [plaintext, getElem_parse_last, show k / 128 = C.length / 128 by omega,
        show k - C.length / 128 * 128 = k % 128 by omega, show 128 * (C.length / 128) + k % 128 = k by omega]
  have fold (S i) : (List.range i).foldl (fun S i => Ascon_p 8 (assign S 0 127 (paddedBlock 128 C i))) S =
    overwritten S C i := rfl
  simp only [enc_eq, Vector.length_toList, before_plaintext _ _ _ (Nat.le_refl _)]
  unfold dec start
  by_cases hA : A.length > 0
  all_goals
    simp only [hA, ↓reduceIte, List.forIn_pure_yield_eq_foldl, pure_bind, Fin.getElem_fin,
      parse_eq, pad_eq, push_eq, loop, Vector.size, fold, last, plain, apply_ite Id.run, Id.run_pure, truncate, finish]
  case' pos => simp only [xor_append, foldl_absorb]
  all_goals rfl

theorem enc_plaintext (K N A C) : (enc K N A (plaintext (start K N A) C)).1.toList = C :=
  List.ext_getElem (by simp) fun k _ hk => by
    simp only [enc_eq, Vector.getElem_toList, Vector.getElem_ofFn,
      before_plaintext _ _ _ (Nat.div_le_div_right (Nat.le_of_lt hk))]
    simp [plaintext]

theorem plaintext_enc (K N A P) : (plaintext (start K N A) (enc K N A P).1).toList = P :=
  List.ext_getElem (by simp) fun k _ hk => by
    have := before_eq (S := start K N A) (P := P) (C := (enc K N A P).1) (by simp) (fun _ _ _ => by simp [enc_eq])
      (k / 128) (Nat.div_le_div_right (Nat.le_of_lt hk))
    simp only [plaintext, Vector.getElem_toList, Vector.getElem_ofFn, ← this]
    simp [enc_eq]

/-- Decryption returns `P` exactly if `C` and `T` are the result of encrypting `P` and truncating the tag. -/
theorem dec_eq_some {lam} [TagLength lam] (K N A C P) (T : Vector Bool lam) :
    (dec K N A C T).map (·.toList) = some P ↔ (enc K N A P).1.toList = C ∧ truncate lam (enc K N A P).2 = T := by
  rw [dec_eq]
  constructor
  · intro e
    dsimp only at e
    split at e
    next tagged => cases e; exact ⟨enc_plaintext .., tagged⟩
    next => cases e
  · rintro ⟨rfl, rfl⟩
    rw [if_yes (by rw [plaintext_enc]), Option.map_some, plaintext_enc]

theorem truncate_128 (T : Vector Bool 128) : truncate 128 T = T := by ext; simp [truncate]

/-! ## The numbered steps give the same functions as the algorithms -/

theorem Steps.enc_eq : Steps.enc = Ascon_AEAD128.enc := by
  funext K N A P
  unfold Steps.enc Steps.associatedData Steps.initialization Steps.finalization Ascon_AEAD128.enc
  by_cases hA : A.length > 0
  all_goals simp only [hA, ↓reduceIte, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor]
  case' pos => simp only [xor_append]
  all_goals rfl

theorem last_block_order (S : State) (X : Vector Bool n) (Y : Vector Bool m) (h₁ h₂ h₃) :
    assign (assign S 0 (n - 1) X h₁) n 127 (slice (assign S 0 (n - 1) X h₁) n 127 h₂ ^^^ Y) h₃ =
      assign (assign S n 127 (slice S n 127 (by simpa using h₃) ^^^ Y) h₃) 0 (n - 1) X h₁ := by
  ext k hk
  simp only [getElem_assign, getElem_xor, getElem_slice, Vector.getElem_toList]
  repeat' split
  all_goals first | rfl | omega

theorem Steps.dec_eq : Steps.dec = Ascon_AEAD128.dec := by
  funext K N A C T
  have whole (T : Vector Bool 128) (h) : slice T 0 ((128 : Nat) - 1) h = T := truncate_128 T
  unfold Steps.dec Steps.associatedData Steps.initialization Steps.finalization Ascon_AEAD128.dec
  by_cases hA : A.length > 0
  all_goals
    simp only [hA, ↓reduceIte, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, assign_xor, Vector.size,
      last_block_order, whole, apply_ite Id.run]
  case' pos => simp only [xor_append]
  all_goals rfl

theorem Steps.toList_blocks (M) : (Steps.blocks M).toList = Sp800232.blocks 64 M :=
  List.ext_getElem (by simp [Sp800232.blocks]) fun i _ _ => by
    simp only [Steps.blocks, pad_eq, Vector.getElem_toList, push_eq]; simp [Sp800232.blocks]

theorem Steps.absorbing_eq (S) (M : Vector (Vector Bool 64) (n + 1)) :
    Ascon_p 12 (Steps.absorbing S M) = absorb 12 S M.toList := by
  have : Steps.absorbing S M =
      (List.finRange (n + 1)).foldl (fun S (i : Fin (n + 1)) => if i < n then Ascon_p 12 (add S M[i]) else add S M[i]) S := by
    simp only [Steps.absorbing, assign_xor, ← apply_ite (fun S => (pure (.yield S) : Id (ForInStep State))), pure_bind,
      List.forIn_pure_yield_eq_foldl, Id.run_pure]
  rw [this, absorb, show M.toList = (List.finRange (n + 1)).map (M[·]) from List.ext_getElem (by simp) (by simp),
    List.foldl_map, List.finRange_succ_last, List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, List.foldl_cons, List.foldl_nil, Fin.val_last, Nat.lt_irrefl]

theorem Steps.getElem_squeezing (S h) (k : Nat) (hk) :
    (Steps.squeezing S h)[k]'hk = (permuted (k / 64) (Ascon_p 12 S))[k % 64] := by
  simp only [Steps.squeezing, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.getElem_flatten]
  rw [squeeze]
  simp

theorem Steps.Ascon_Hash256_eq : Steps.Ascon_Hash256 = Sp800232.Ascon_Hash256 := by
  funext M; ext k hk
  refine (getElem_squeezing _ 3 k hk).trans ?_
  simp [absorbing_eq, toList_blocks, Sp800232.Ascon_Hash256_eq, sponge]

theorem Steps.Ascon_XOF128_eq : @Steps.Ascon_XOF128 = @Sp800232.Ascon_XOF128 := by
  funext M L h; ext k hk
  simp [Steps.Ascon_XOF128, getElem_squeezing, absorbing_eq, toList_blocks, Sp800232.Ascon_XOF128_eq, sponge]

theorem Steps.Ascon_CXOF128_eq : @Steps.Ascon_CXOF128 = @Sp800232.Ascon_CXOF128 := by
  funext M L Z h; ext k hk
  have : (#v[int64 Z.length] ++ blocks Z ++ blocks M).toList =
    int64 Z.length :: Sp800232.blocks 64 Z ++ Sp800232.blocks 64 M := by
    simp only [Vector.toList_append, toList_blocks]; rfl
  simp only [Steps.Ascon_CXOF128, getElem_slice, Vector.getElem_toList, getElem_squeezing, absorbing_eq,
    Sp800232.Ascon_CXOF128_eq, sponge, Vector.getElem_ofFn, Nat.zero_add]
  exact congrArg (fun X => (permuted (k / 64) (absorb 12 _ X))[k % 64]) this

end Standards.Sp800232
