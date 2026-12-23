import Standards.Modes.Lemmas
import Standards.Sp80038f

/-! The wrapping function as a repeated step on a list of semiblocks, and the padding of KWP on strings. -/
namespace Standards.Sp80038f
variable {α : Type} {n : Nat} {E D : Block → Block}

/-- Under either designation, each of `CIPH_K` and its inverse undoes the other. -/
theorem Designation.CIPH_inverse (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x) (d : Designation) :
    (∀ x, (d.CIPH E D).2 ((d.CIPH E D).1 x) = x) ∧ ∀ x, (d.CIPH E D).1 ((d.CIPH E D).2 x) = x := by
  cases d
  · exact ⟨hD, hE⟩
  · exact ⟨hE, hD⟩

/-! ## Loops -/

/-- A loop from `b` down to `a` keeps an invariant `P i`, which holds after the pass for `i`. -/
theorem foldl_between_reverse {a b : Nat} (P : Nat → α → Prop) (f : α → {i // a ≤ i ∧ i ≤ b} → α) {s : α}
    (hab : a ≤ b + 1) (start : P (b + 1) s) (step : ∀ i h s, P (i + 1) s → P i (f s ⟨i, h⟩)) :
    P a ((between a b).reverse.foldl f s) := by
  have e : (between a b).reverse = (between a b).map fun i => ⟨a + b - i.val, by omega⟩ :=
    List.ext_getElem (by simp) fun i h _ => by simp [between] at h ⊢; omega
  have := foldl_between (a := a) (b := b) (fun i => P (a + b + 1 - i)) (fun s i => f s ⟨a + b - i.val, by omega⟩) hab
    (by rwa [show a + b + 1 - a = b + 1 by omega]) fun i h s hs => by
      rw [show a + b + 1 - (i + 1) = a + b - i by omega]
      exact step _ _ _ (by rwa [show a + b - i + 1 = a + b + 1 - i by omega])
  rwa [show a + b + 1 - (b + 1) = a by omega, ← List.foldl_map, ← e] at this

/-- A loop that sets the entries from `a + c` to `b + c`. -/
theorem getElem_foldl_set {a b : Nat} (c : Nat) {k : {i // a ≤ i ∧ i ≤ b} → Nat} (hk : ∀ i, k i = i.val + c)
    (g : {i // a ≤ i ∧ i ≤ b} → α) (hn : ∀ i, k i < n) (hab : a ≤ b + 1) (R : Vector α n) (j : Nat) (hj : j < n) :
    ((between a b).foldl (fun R i => R.set (k i) (g i) (hn i)) R)[j] =
      if h : a + c ≤ j ∧ j ≤ b + c then g ⟨j - c, by omega⟩ else R[j] := by
  refine foldl_between (fun i (V : Vector α n) => (hi : i ≤ b + 1) →
    V[j] = if h : a + c ≤ j ∧ j < i + c then g ⟨j - c, by omega⟩ else R[j]) _ hab
    (fun _ => by rw [dif_no (by omega)]) (fun i hi V ih _ => ?_) (Nat.le_refl _) |>.trans ?_
  · rw [Vector.getElem_set, ih (by omega), hk]
    split
    next e => rw [dif_yes (by simp at e; omega)]; congr; simp at e; omega
    next e => simp at e; split <;> split <;> first | rfl | omega
  · split <;> split <;> first | rfl | omega

/-! ## W and its inverse -/

/-- `A` and the list of the registers `R`. -/
abbrev State := Semiblock × List Semiblock

def tag (t : Nat) : Semiblock := bitsMsb (.ofNat 64 t)

theorem binary_eq (t h) : binary t 64 h = tag t := by
  simp [binary, tag, BitVec.ofNatLT_eq_ofNat]

def step (E : Block → Block) (t : Nat) : State → State
  | (A, []) => (A, [])
  | (A, r :: R) => (MSB 64 (E (A ++ r)) ^^^ tag t, R ++ [LSB 64 (E (A ++ r))])

def back (D : Block → Block) (t : Nat) (s : State) : State :=
  match s.2.getLast? with
  | none => s
  | some r => (MSB 64 (D ((s.1 ^^^ tag t) ++ r)), LSB 64 (D ((s.1 ^^^ tag t) ++ r)) :: s.2.dropLast)

/-- The steps from 1 to `t`. -/
def steps (E : Block → Block) (s : State) : (t : Nat) → State
  | 0 => s
  | t + 1 => step E (t + 1) (steps E s t)

/-- The steps from `t` down to 1. -/
def backs (D : Block → Block) : (t : Nat) → State → State
  | 0, s => s
  | t + 1, s => backs D t (back D (t + 1) s)

theorem MSB_append_LSB (B : Block) : MSB 64 B ++ LSB 64 B = B :=
  Vector.toList_inj.1 (by
    rw [Vector.toList_append]; simp [MSB, LSB, List.take_of_length_le (l := B.toList.drop 64)])

theorem MSB_append (A r : Semiblock) : MSB 64 (A ++ r : Block) = A :=
  Vector.toList_inj.1 (by simp only [MSB, toList_first]; rw [Vector.toList_append]; simp)

theorem LSB_append (A r : Semiblock) : LSB 64 (A ++ r : Block) = r :=
  Vector.toList_inj.1 (by simp only [LSB, toList_first]; rw [Vector.toList_append]; simp [List.take_of_length_le])

theorem xor_xor (A T : Semiblock) : A ^^^ T ^^^ T = A := by ext; simp

theorem back_step (h : ∀ x, D (E x) = x) (t s) : back D t (step E t s) = s := by
  rcases s with ⟨A, _ | ⟨r, R⟩⟩
  · rfl
  · simp [back, step, xor_xor, MSB_append_LSB, h, MSB_append, LSB_append]

theorem step_back (h : ∀ x, E (D x) = x) (t s) : step E t (back D t s) = s := by
  rcases s with ⟨A, R⟩
  rcases List.eq_nil_or_concat R with rfl | ⟨R, r, rfl⟩
  · rfl
  · simp [back, step, xor_xor, MSB_append_LSB, h, MSB_append, LSB_append]

theorem backs_steps (h : ∀ x, D (E x) = x) (t s) : backs D t (steps E s t) = s := by
  induction t <;> simp [backs, steps, back_step h, *]

theorem steps_backs (h : ∀ x, E (D x) = x) (t s) : steps E (backs D t s) t = s := by
  induction t generalizing s <;> simp [backs, steps, step_back h, *]

/-- A shift of the registers from number `o` on is a step. -/
theorem step_shift (t o : Nat) (ho : o ≤ n) (A : Semiblock) (R R' : Vector Semiblock (n + 1))
    (shift : ∀ j (_ : o ≤ j ∧ j < n), R'[j] = R[j + 1]) (last : R'[n] = LSB 64 (E (A ++ R[o]))) :
    step E t (A, R.toList.drop o) = (MSB 64 (E (A ++ R[o])) ^^^ tag t, R'.toList.drop o) := by
  rw [List.drop_eq_getElem_cons (by simp; omega), step]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i h _ => ?_
  simp at h
  simp only [List.getElem_append, List.getElem_drop, Vector.getElem_toList]
  split
  next h => simp at h; rw [shift _ (by omega)]; congr 1; omega
  next h => simp at h; simp [← last]; congr 1; omega

theorem back_shift (t o : Nat) (ho : o ≤ n) (A : Semiblock) (R R' : Vector Semiblock (n + 1))
    (shift : ∀ j (_ : o ≤ j ∧ j < n), R'[j + 1] = R[j]) (last : R'[o] = LSB 64 (D ((A ^^^ tag t) ++ R[n]))) :
    back D t (A, R.toList.drop o) = (MSB 64 (D ((A ^^^ tag t) ++ R[n])), R'.toList.drop o) := by
  have : (R.toList.drop o).getLast? = some R[n] := by
    simp [List.getLast?_eq_getElem?, show o + (n + 1 - o - 1) = n by omega]
  simp only [back, this]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i h _ => ?_
  simp at h
  rcases i with _ | i
  · simp [last]
  · simp [← Nat.add_assoc, shift (o + i) (by omega)]

/-- The concatenation of `A` and the registers. -/
def State.bits (s : State) : Bits := ((s.1 :: s.2).map (·.toList)).flatten

theorem length_flatten (R : List Semiblock) : len((R.map (·.toList)).flatten) = 64 * R.length := by
  induction R <;> simp_all; omega

theorem State.length_bits (s : State) : len(s.bits) = 64 * (s.2.length + 1) := length_flatten _

theorem flatten_inj {R R' : List Semiblock} (h : (R.map (·.toList)).flatten = (R'.map (·.toList)).flatten) :
    R = R' := by
  have hl : R.length = R'.length := by have := congrArg List.length h; simp only [length_flatten] at this; omega
  induction R generalizing R' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons r R ih =>
    cases R' with
    | nil => simp at hl
    | cons r' R' =>
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      rw [Vector.toList_inj.1 h1, ih h2 (by simpa using hl)]

theorem State.bits_inj {s s' : State} (h : s.bits = s'.bits) : s = s' := by
  have := flatten_inj h
  simp at this; exact Prod.ext this.1 this.2

theorem toList_flatten {m : Nat} (V : Vector (Vector α m) n) :
    V.flatten.toList = (V.toList.map (·.toList)).flatten := by
  rcases V with ⟨⟨l⟩, rfl⟩
  simp [Vector.flatten, Vector.toList, Function.comp_def]

/-- The semiblocks of a string. -/
def state (S : Semiblocks n) (h : 1 ≤ n) : State :=
  (block 64 S ⟨0, by bound⟩, List.ofFn fun i : Fin (n - 1) => block 64 S ⟨i + 1, by bound⟩)

theorem bits_state (S : Semiblocks n) (h) : (state S h).bits = S.toList := by
  have : (state S h).1 :: (state S h).2 = (Vector.ofFn fun i : Fin n => block 64 S ⟨i, by bound⟩).toList :=
    List.ext_getElem (by simp [state]; omega) fun i _ _ => by cases i <;> simp [state]
  rw [State.bits, this, ← toList_flatten]
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp [block, Nat.div_add_mod]

/-- Steps 1c and 1d, and step 3, of both algorithms. -/
theorem input (S : Semiblocks n) (h : 3 ≤ n) :
    (block 64 S ⟨1 - 1, by bound⟩, ((between 2 n).foldl (fun R i => R.set i.val (block 64 S ⟨i.val - 1, by bound⟩))
      (Vector.replicate (n + 1) (zeros 64))).toList.drop 2) = state S (by omega) := by
  refine Prod.ext rfl (List.ext_getElem (by simp [state]) fun i hi _ => ?_)
  simp at hi
  rw [List.getElem_drop, Vector.getElem_toList, getElem_foldl_set 0 (k := (·.val)) (fun _ => rfl) _ _ (by omega),
    dif_yes (by omega)]
  simp [state, show 2 + i - 1 = i + 1 by omega]

theorem output (A : Semiblock) (R : Vector Semiblock (n + 1)) (h : 3 ≤ n) (e : n * 64 = 64 * n) :
    ((Vector.ofFn fun i : Fin n => if i.val + 1 = 1 then A else R[i.val + 1]).flatten.cast e).toList =
      State.bits (A, R.toList.drop 2) := by
  rw [Vector.toList_cast, toList_flatten, State.bits]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  cases i <;> simp
  congr 1; omega

theorem W_eq (S : Semiblocks n) (h) :
    (W E S h).toList = (steps E (state S (by omega)) (6 * (n - 1))).bits := by
  simp only [W, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, binary_eq]
  rw [output _ _ h.1]
  congr 1
  refine foldl_between (fun t (s : Semiblock × Vector Semiblock (n + 1)) =>
    (s.1, s.2.toList.drop 2) = steps E (state S (by omega)) (t - 1)) _ (by omega) (input S h.1) ?_
  rintro (_ | t) ht ⟨A, R⟩ ih
  · omega
  · simp only [Nat.add_sub_cancel] at *
    rw [steps, ← ih]
    refine (step_shift _ _ (by omega) _ _ _ (fun j hj => ?_) (by simp)).symm
    rw [Vector.getElem_set_ne _ _ (by omega), getElem_foldl_set 0 (k := (·.val)) (fun _ => rfl) _ _ (by omega),
      dif_yes (by omega)]
    rfl

theorem W_inv_eq (C : Semiblocks n) (h) :
    (W_inv D C h).toList = (backs D (6 * (n - 1)) (state C (by omega))).bits := by
  simp only [W_inv, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, binary_eq]
  rw [output _ _ h.1]
  congr 1
  refine foldl_between_reverse (a := 1) (fun t (s : Semiblock × Vector Semiblock (n + 1)) =>
    backs D (t - 1) (s.1, s.2.toList.drop 2) = backs D (6 * (n - 1)) (state C (by omega))) _ (by omega)
    (congrArg _ (input C h.1)) ?_
  rintro (_ | t) ht ⟨A, R⟩ ih
  · omega
  · simp only [Nat.add_sub_cancel] at *
    rw [← ih, backs]
    congr 1
    refine (back_shift _ _ (by omega) _ _ _ (fun j hj => ?_) ?_).symm <;>
      rw [getElem_foldl_set 1 (fun _ => rfl) _ _ (by omega)]
    · rw [dif_yes (by omega)]; rfl
    · rw [dif_no (by omega)]; simp

theorem state_eq {S : Semiblocks n} {s : State} (h) (e : S.toList = s.bits) : state S h = s :=
  State.bits_inj (by rw [bits_state, e])

theorem W_inv_W (hD : ∀ x, D (E x) = x) (S : Semiblocks n) (h : 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64) :
    W_inv D (W E S h) h = S :=
  Vector.toList_inj.1 (by rw [W_inv_eq, state_eq _ (W_eq ..), backs_steps hD, bits_state])

theorem W_W_inv (hE : ∀ x, E (D x) = x) (C : Semiblocks n) (h : 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64) :
    W E (W_inv D C h) h = C :=
  Vector.toList_inj.1 (by rw [W_eq, state_eq _ (W_inv_eq ..), steps_backs hE, bits_state])

/-! ## KW -/

theorem toList_MSB (s X h) : (MSB s X h).toList = X.take s := rfl

theorem toList_LSB (s X h) : (LSB s X h).toList = X.drop (len(X) - s) := by
  simp [LSB, List.take_of_length_le (l := X.drop (len(X) - s)) (show _ ≤ s by simp; omega)]

/-- Steps 3 and 4 of Algorithm 4 undo step 2 of Algorithm 3. -/
theorem check_ICV1 (S : Semiblocks (n + 1)) (P : Semiblocks n) :
    (if MSB 64 S ≠ ICV1 then none else some (LSB (64 * n) S)) = some P ↔ (ICV1 ++ P).cast (by omega) = S := by
  simp only [ite_not, Option.ite_none_right_eq_some, Option.some.injEq, ← Vector.toList_inj, toList_MSB,
    Vector.toList_cast, Vector.toList_append]
  rw [toList_LSB, show len(S) - 64 * n = 64 by simp; omega]
  exact ⟨fun ⟨h₁, h₂⟩ => by rw [← h₁, ← h₂, List.take_append_drop], fun e => by simp [← e]⟩

theorem KW_AD_eq_some (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x) (C : Semiblocks (n + 1)) (P : Semiblocks n)
    (hC hP) : KW_AD D C hC = some P ↔ KW_AE E P hP = C := by
  refine (check_ICV1 _ _).trans ⟨fun e => ?_, fun e => ?_⟩
  · simp only [KW_AE, e, W_W_inv hE]
  · rw [← e, KW_AE, W_inv_W hD]

/-! ## KWP -/

/-- Step 5 of Algorithm 5, for every length on which `W` is defined. -/
def wrapAny (E : Block → Block) (S : Semiblocks n) (h : 2 ≤ n ∧ 6 * (n - 1) < 2 ^ 64) : Semiblocks n :=
  if e : n = 2 then (E (S.cast (by omega))).cast (by omega) else W E S

/-- Step 3 of Algorithm 6. -/
def unwrapAny (D : Block → Block) (C : Semiblocks n) (h : 2 ≤ n ∧ 6 * (n - 1) < 2 ^ 64) : Semiblocks n :=
  if e : n = 2 then (D (C.cast (by omega))).cast (by omega) else W_inv D C

theorem unwrapAny_eq_iff (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x) (S C : Semiblocks n) (h) :
    S = unwrapAny D C h ↔ wrapAny E S h = C := by
  unfold wrapAny unwrapAny
  split
  · constructor <;> rintro rfl <;> simp [hD, hE]
  · constructor <;> rintro rfl <;> simp [W_inv_W hD, W_W_inv hE]

/-- Steps 1 to 4 of Algorithm 5. -/
def enlarge (P : Bits) : Bits :=
  ICV2.toList ++ bitsMsb (.ofNat 32 (len(P) / 8)) ++ P ++ List.replicate (64 * ceilDiv len(P) 64 - len(P)) false

theorem length_enlarge (P : Bits) : len(enlarge P) = 64 * (ceilDiv len(P) 64 + 1) := by
  simp [enlarge, ceilDiv]; omega

/-- Steps 4 to 9 of Algorithm 6. -/
def recover (S : Bits) : Option Bits :=
  let Plen := int ((S.take 64).drop 32)
  if S.take 32 = ICV2 ∧ len(S) < 8 * Plen + 128 ∧ 8 * Plen + 64 ≤ len(S) ∧
    S.drop (8 * Plen + 64) = List.replicate (len(S) - (8 * Plen + 64)) false
  then some ((S.drop 64).take (8 * Plen)) else none

theorem recover_eq_some {S P : Bits} (hS : len(S) = 64 * n) (hn : 2 ≤ n) :
    recover S = some P ↔ (8 ∣ len(P) ∧ KWP_plaintext (len(P) / 8)) ∧ enlarge P = S := by
  simp only [recover, Option.ite_none_right_eq_some, Option.some.injEq, KWP_plaintext]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, rfl⟩
    have lt := int_lt ((S.take 64).drop 32)
    have l32 : len((S.take 64).drop 32) = 32 := by simp; omega
    have bin : (bitsMsb (.ofNat 32 (int ((S.take 64).drop 32)))).toList = (S.take 64).drop 32 := by
      have := binary_int ((S.take 64).drop 32)
      rwa [binary, BitVec.ofNatLT_eq_ofNat, l32] at this
    generalize int ((S.take 64).drop 32) = m at *
    have l : len((S.drop 64).take (8 * m)) = 8 * m := by simp; omega
    rw [l32] at lt
    refine ⟨by omega, ?_⟩
    rw [enlarge, l, show 8 * m / 8 = m by omega, bin, ← h₁,
      show 64 * ceilDiv (8 * m) 64 - 8 * m = len(S) - (8 * m + 64) by unfold ceilDiv; omega, ← h₄,
      show S.take 32 = (S.take 64).take 32 by simp [List.take_take], List.take_append_drop, Nat.add_comm,
      ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨h, rfl⟩
    have e : ((enlarge P).take 64).drop 32 = binary (len(P) / 8) 32 := by
      simp [enlarge, binary, BitVec.ofNatLT_eq_ofNat, List.take_append, List.take_of_length_le]
    have l := length_enlarge P
    rw [e, int_binary, show 8 * (len(P) / 8) = len(P) by omega, l]
    refine ⟨⟨?_, by unfold ceilDiv; omega, by unfold ceilDiv; omega, ?_⟩, ?_⟩ <;>
      simp [enlarge, List.drop_append, List.drop_eq_nil_of_le]
    omega

theorem KWP_AE_eq (P : Bits) (h) : KWP_AE E P h = wrapAny E (first _ (enlarge P) (by rw [length_enlarge]; omega))
    (by unfold KWP_plaintext at h; unfold ceilDiv; omega) := by
  unfold KWP_plaintext at h
  have : (len(P) ≤ 64) = (ceilDiv len(P) 64 + 1 = 2) := by unfold ceilDiv; exact propext (by omega)
  have e : 8 * (8 * ceilDiv len(P) 64 - len(P) / 8) = 64 * ceilDiv len(P) 64 - len(P) := by omega
  unfold KWP_AE
  extract_lets _ padlen PAD S
  have hS (h) : first _ (enlarge P) h = S := Vector.toList_inj.1 (by
    rw [toList_first, List.take_of_length_le (by rw [length_enlarge]; omega)]
    simp only [S, Vector.toList_cast, Vector.toList_append]
    simp [PAD, padlen, enlarge, binary, BitVec.ofNatLT_eq_ofNat, e])
  simp [hS, wrapAny, this]

theorem KWP_AD_eq (C : Semiblocks n) (h) :
    KWP_AD D C h = recover (unwrapAny D C (by unfold KWP_ciphertext at h; omega)) := by
  have hn : 2 ≤ n := h.1
  unfold KWP_AD
  extract_lets _ S m padlen
  have hm : int ((S.toList.take 64).drop 32) = m := by simp only [m, toList_LSB, Vector.length_toList]; rfl
  have hp : padlen = 8 * (n - 1) - m := rfl
  change _ = recover S
  simp only [recover, hm, ne_eq, ← Vector.toList_inj, toList_MSB, toList_LSB, Vector.length_toList,
    Vector.toList_replicate]
  by_cases h₁ : S.toList.take 32 = ICV2.toList
  · by_cases h₂ : 64 * n < 8 * m + 128 ∧ 8 * m + 64 ≤ 64 * n
    · simp [h₁, h₂, show padlen.toNat = 8 * (n - 1) - m by omega, show ¬(padlen < 0 ∨ padlen > 7) by omega,
        show 64 * n - 8 * (8 * (n - 1) - m) = 8 * m + 64 by omega, show 64 * n - 64 * (n - 1) = 64 by omega,
        show 64 * n - (8 * m + 64) = 8 * (8 * (n - 1) - m) by omega]
    · rw [if_no (by simpa using h₁), dif_yes (by omega), if_no (by omega)]
  · simp [h₁]

/-- `recover` after `unwrapAny` gives the plaintext whose enlarged form `wrapAny` takes to `C`. -/
theorem recover_unwrapAny (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x) (C : Semiblocks n) (P : Bits) (h) :
    recover (unwrapAny D C h) = some P ↔ ∃ hP, (KWP_AE E P hP).toList = C.toList := by
  rw [recover_eq_some (n := n) (by simp) h.1]
  have key (hP) (e : ceilDiv len(P) 64 + 1 = n) :
      enlarge P = (unwrapAny D C h).toList ↔ (KWP_AE E P hP).toList = C.toList := by
    subst e
    rw [KWP_AE_eq, Vector.toList_inj, ← unwrapAny_eq_iff hD hE, ← Vector.toList_inj, toList_first,
      List.take_of_length_le (by rw [length_enlarge]; omega)]
  constructor
  · exact fun ⟨hP, e⟩ => ⟨hP, (key hP (by have := congrArg List.length e; simp [length_enlarge] at this; omega)).1 e⟩
  · exact fun ⟨hP, e⟩ => ⟨hP, (key hP (by have := congrArg List.length e; simp at this; omega)).2 e⟩

theorem KWP_AD_eq_some (hD : ∀ x, D (E x) = x) (hE : ∀ x, E (D x) = x) (C : Semiblocks n) (P : Bits) (hC) :
    KWP_AD D C hC = some P ↔
      ∃ hP : 8 ∣ len(P) ∧ KWP_plaintext (len(P) / 8), (KWP_AE E P hP).toList = C.toList := by
  rw [KWP_AD_eq, recover_unwrapAny hD hE]

/-! ## Nonces -/

theorem discard_prepend {s : Nat} (nonce : Vector Bool s) (data : Bits) (h) :
    (discard s (prepend nonce data) h).toList = data := by
  rw [discard, toList_LSB, show len(prepend nonce data) - (len(prepend nonce data) - s) = s by omega]
  simp [prepend]

/-- Distinct nonces give distinct plaintexts. -/
theorem prepend_inj {s : Nat} {nonce nonce' : Vector Bool s} {data data' : Bits}
    (h : prepend nonce data = prepend nonce' data') : nonce = nonce' ∧ data = data' :=
  (List.append_inj h (by simp)).imp_left Vector.toList_inj.1

/-! ## Two runs of the inverse -/

/-- The first `k` of the steps from `s` down. -/
def unwound (D : Block → Block) (s : Nat) (x : State) : (k : Nat) → State
  | 0 => x
  | k + 1 => back D (s - k) (unwound D s x k)

theorem backs_unwound (s x k) (h : k ≤ s) : backs D (s - k) (unwound D s x k) = backs D s x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← ih (by omega), show s - k = s - (k + 1) + 1 by omega, backs, unwound]; congr 2; omega

theorem length_back (t) (x : State) : (back D t x).2.length = x.2.length := by
  rcases x with ⟨A, R⟩
  rcases List.eq_nil_or_concat R with rfl | ⟨R, r, rfl⟩ <;> simp [back]

theorem length_unwound (s x k) : (unwound D s x k).2.length = x.2.length := by
  induction k <;> simp [unwound, length_back, *]

/-- The registers in the places from `a` to `b - 1` are equal. -/
def Agree (x y : State) (a b : Nat) : Prop := ∀ j, a ≤ j → j < b → x.2[j]? = y.2[j]?

theorem Agree.back {x y : State} {m : Nat} (hx : x.2.length = m + 1) (hy : y.2.length = m + 1) (t) :
    (∀ a b, Agree x y a b → Agree (back D t x) (back D t y) (a + 1) (b + 1)) ∧
    (x.1 = y.1 → Agree x y m (m + 1) → (back D t x).1 = (back D t y).1 ∧ Agree (back D t x) (back D t y) 0 1) := by
  obtain ⟨A, R⟩ := x
  obtain ⟨B, R'⟩ := y
  obtain rfl | ⟨R, r, rfl⟩ := List.eq_nil_or_concat R
  · simp at hx
  obtain rfl | ⟨R', r', rfl⟩ := List.eq_nil_or_concat R'
  · simp at hy
  simp at hx hy
  simp only [Sp80038f.back, Agree, List.concat_eq_append, List.getLast?_concat, List.dropLast_concat]
  refine ⟨fun a b h j ha hb => ?_, fun e h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := h j (by omega) (by omega)
    by_cases hj : j < m
    · simpa [List.getElem?_append_left, hx, hy, hj] using this
    · simp [hx, hy, Nat.le_of_not_lt hj]
  · have := h m (by omega) (by omega)
    simp [hx, hy] at this
    subst e this
    exact ⟨rfl, fun j _ hj => by simp [show j = 0 by omega]⟩

/-- A round of `m` steps. If the first `c` registers are equal before it, and `A` is equal `d ≤ c` steps before
its end, then `A` and the first `d` registers are equal after it. -/
theorem Agree.round {x y : State} {m : Nat} (hx : x.2.length = m + 1) (hy : y.2.length = m + 1) {s k c k₁ : Nat}
    (h : Agree (unwound D s x k) (unwound D s y k) 0 c) (e : (unwound D s x k₁).1 = (unwound D s y k₁).1) (d k₂ : Nat)
    (hd : d ≤ c ∧ d ≤ m + 1 ∧ k₁ + d = k₂ ∧ k₂ = k + (m + 1)) :
    (unwound D s x k₂).1 = (unwound D s y k₂).1 ∧ Agree (unwound D s x k₂) (unwound D s y k₂) 0 d := by
  obtain rfl : k₁ = k + (m + 1 - d) := by omega
  have one (k) := Agree.back (D := D) ((length_unwound (D := D) s x k).trans hx)
    ((length_unwound (D := D) s y k).trans hy) (s - k)
  have drift (i) : Agree (unwound D s x (k + i)) (unwound D s y (k + i)) i (c + i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact (one _).1 _ _ ih
  have calm (i) (hi : i ≤ d) : (unwound D s x (k + (m + 1 - d) + i)).1 = (unwound D s y (k + (m + 1 - d) + i)).1 ∧
      Agree (unwound D s x (k + (m + 1 - d) + i)) (unwound D s y (k + (m + 1 - d) + i)) 0 i := by
    induction i with
    | zero => exact ⟨e, fun _ _ h => by omega⟩
    | succ i ih =>
      have ⟨e₁, e₂⟩ := ih (by omega)
      have ⟨e₃, e₄⟩ := (one _).2 e₁ fun j _ _ => by
        rw [Nat.add_assoc]; exact drift _ j (by omega) (by omega)
      refine ⟨e₃, fun j _ _ => ?_⟩
      rcases j with _ | j
      · exact e₄ 0 (by omega) (by omega)
      · exact (one _).1 _ _ e₂ _ (by omega) (by omega)
  exact hd.2.2.1 ▸ calm d (Nat.le_refl _)

theorem Agree.take_bits {x y : State} {d : Nat} (e : x.1 = y.1) (h : Agree x y 0 d) :
    x.bits.take (64 * (d + 1)) = y.bits.take (64 * (d + 1)) := by
  have (L : List Semiblock) (d) : (L.map (·.toList)).flatten.take (64 * d) = ((L.take d).map (·.toList)).flatten := by
    induction L generalizing d <;> cases d <;> simp [Nat.mul_succ, List.take_append, List.take_of_length_le, *]
  rw [State.bits, State.bits, this, this, List.take_succ_cons, List.take_succ_cons, e]
  congr 3
  exact List.ext_getElem? fun j => by rw [List.getElem?_take, List.getElem?_take]; split <;> simp [h j, *]

theorem W_inv_eq_unwound (C : Semiblocks n) (h) :
    (W_inv D C h).toList = (unwound D (6 * (n - 1)) (state C (by omega)) (6 * (n - 1))).bits := by
  rw [W_inv_eq, ← backs_unwound _ _ _ (Nat.le_refl _), Nat.sub_self, backs]

end Standards.Sp80038f
