import Standards.Fips202.Lemmas
import Standards.Rfc9861

/-! The loops of RFC 9861 in closed form, without Mathlib. -/
namespace Standards.Rfc9861

@[simp] theorem toList_slice (s : Bytes) (n m h) : (slice s n m h).toList = (s.drop n).take (m - n) := rfl

@[simp] theorem getElem_slice (s : Bytes) (n m h) (i : Nat) (hi : i < m - n) :
    (slice s n m h)[i] = s[n + i] := by simp [slice]

@[simp] theorem getElem_xor {n : Nat} (X Y : Vector Byte n) (i : Nat) (h : i < n) :
    (X ^^^ Y)[i] = X[i] ^^^ Y[i] := Vector.getElem_zipWith ..

/-! ## 2.2 -/

/-- What follows the message in the padded input, if `k` zeros are appended. -/
def ending (D : Byte) : Nat → Bytes
  | 0 => [D ^^^ 0x80]
  | k + 1 => D :: List.replicate k 0 ++ [0x80]

@[simp] theorem length_ending (D k) : (ending D k).length = k + 1 := by cases k <;> simp [ending]

theorem pad_eq (r : Nat) [NeZero r] (M D) : pad r M D = M ++ ending D (-(M.length + 1) mod r) := by
  have (k : Nat) (h) : (M ++ [D] ++ (zeroBytes k).toList).set ((M ++ [D] ++ (zeroBytes k).toList).length - 1)
      ((M ++ [D] ++ (zeroBytes k).toList)[(M ++ [D] ++ (zeroBytes k).toList).length - 1]'h ^^^ 0x80) =
      M ++ ending D k := by
    cases k <;> simp [ending, List.replicate_succ']
  simp only [pad, this]; simp

/-- `X` followed by zeros, as 200 bytes. -/
def extend (X : Bytes) : Vector Byte 200 :=
  first 200 (X ++ zeroBytes 200) (by rw [List.length_append, Vector.length_toList]; omega)

theorem getElem_extend (X : Bytes) (i : Nat) (h : i < 200) : (extend X)[i] = X[i]?.getD 0 := by
  simp only [extend, getElem_first, List.getElem_append]; split <;> simp_all [-List.reduceReplicate]

theorem cast_append {n k : Nat} (X : Vector Byte n) (h : n + k = 200) :
    (X ++ zeroBytes k).cast h = extend X := by
  ext1 i; simp only [getElem_extend, Vector.getElem_cast, Vector.getElem_append]; split <;> simp_all

/-- The state after `n` blocks of `P`. -/
def absorb (f : Vector Byte 200 → Vector Byte 200) (r : Nat) : Nat → Vector Byte 200 → Bytes → Vector Byte 200
  | 0, S, _ => S
  | n + 1, S, P => absorb f r n (f (S ^^^ extend (P.take r))) (P.drop r)

theorem absorb_eq (f r n S P) : absorb f r n S P =
    (List.range n).foldl (fun S i => f (S ^^^ extend ((P.drop (r * i)).take r))) S := by
  fun_induction absorb f r n S P <;>
    simp_all [List.range_succ_eq_map, List.foldl_map, Nat.mul_succ, Nat.add_comm]

theorem foldl_finRange {β : Type} (n : Nat) (g : β → Nat → β) (S : β) :
    (List.finRange n).foldl (fun S i => g S i.val) S = (List.range n).foldl g S := by
  rw [← List.foldl_map (f := Fin.val)]; congr 1; exact List.ext_getElem (by simp) (by simp)

theorem TurboSHAKE_eq (r : Nat) [NeZero r] (M D L hr) : TurboSHAKE r M D L hr =
    squeeze r L hr (absorb KP r ((pad r M D).length / r) (zeroBytes 200) (pad r M D)) [] := by
  simp [TurboSHAKE, cast_append, absorb_eq, ← foldl_finRange]

theorem repeat_shift {α : Type} (f : α → α) (n S) : Nat.repeat f n (f S) = Nat.repeat f (n + 1) S := by
  induction n <;> simp_all [Nat.repeat]

/-- Byte `i` of the output of a sponge is byte `i mod r` of the state after `⌊i / r⌋` more calls of `f`. -/
def stream (f : Vector Byte 200 → Vector Byte 200) (r : Nat) (S : Vector Byte 200) (i : Nat) : Byte :=
  (Nat.repeat f (i / r) S)[i % r]?.getD 0

theorem stream_lt {f r S i} (h : i < r) (h' : i < 200) : stream f r S i = S[i] := by
  simp [stream, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.repeat, h']

theorem stream_add {f r S i} (h : 0 < r) : stream f r S (i + r) = stream f r (f S) i := by
  simp [stream, Nat.add_div_right _ h, repeat_shift]

theorem getElem_squeeze (r L hr S Z) (i : Nat) (hi : i < L) :
    (squeeze r L hr S Z)[i] = if h : i < Z.length then Z[i] else stream KP r S (i - Z.length) := by
  have last (S : Vector Byte 200) (Z : Bytes) (hS) (h : i < (Z ++ (slice S 0 r hS).toList).length) :
      (Z ++ (slice S 0 r hS).toList)[i] = if h : i < Z.length then Z[i] else stream KP r S (i - Z.length) := by
    simp at h
    rw [List.getElem_append]; split
    · rfl
    · simp [stream_lt (show i - Z.length < r by omega) (by omega)]
  fun_induction squeeze r L hr S Z with
  | case1 S Z Z' h => rw [getElem_first, last]
  | case2 S Z Z' h ih =>
    rw [ih]
    split
    next h' => exact last S Z _ h'
    next h' =>
      have len : Z'.length = Z.length + r := by bound
      split
      · omega
      · rw [← stream_add hr.1]; congr 1; omega

theorem getElem_TurboSHAKE (r : Nat) [NeZero r] (M D L hr) (i : Nat) (hi : i < L) : (TurboSHAKE r M D L hr)[i] =
    stream KP r (absorb KP r ((pad r M D).length / r) (zeroBytes 200) (pad r M D)) i := by
  simp [TurboSHAKE_eq, getElem_squeeze]

/-! ## 3.3 -/

theorem digits_eq (n x : Nat) (S : Bytes) (h : x < 2 ^ (8 * n)) (least : ∀ m < n, ¬ x < 256 ^ m) :
    Pseudocode.digits x S = (bytesBE (.ofNatLT x h)).toList ++ S := by
  induction n generalizing x S with
  | zero => rw [Pseudocode.digits, if_no (by omega)]; rfl
  | succ n ih =>
    rw [Pseudocode.digits, if_yes (by have := least 0; omega),
      ih (x / 256) _ (by rw [Nat.mul_succ, Nat.pow_add] at h; omega) fun m hm e =>
        least (m + 1) (by omega) (by rw [Nat.pow_succ]; omega), ← List.append_assoc]
    simp only [bytesBE, bytesLE, Vector.toList_reverse, Vector.toList_ofFn, List.ofFn_succ, List.reverse_cons]
    congr 1
    refine congr (congrArg _ (congrArg _ (congrArg _ (funext fun i => ?_)))) (congrArg (· :: _) ?_) <;>
      apply BitVec.eq_of_toNat_eq
    · simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT, Fin.val_succ, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul]
      rw [Nat.mul_succ 8 i, Nat.pow_add, Nat.mul_comm 256]
    · simp; omega

theorem smallest_least (x n m : Nat) (hn : n ≤ m) (hm : m < smallest x n) : ¬ x < 256 ^ m := by
  fun_induction smallest x n with
  | case1 => omega
  | case2 n h ih => exact if e : m = n then e ▸ h else ih (by omega) hm

/-- The pseudocode of 3.3 computes the function that the text describes. -/
theorem Pseudocode.length_encode_eq : @Pseudocode.length_encode = @Rfc9861.length_encode := by
  funext x h
  simp [Pseudocode.length_encode, Rfc9861.length_encode, BitVec.ofNatLT_eq_ofNat,
    digits_eq _ x _ (smallest_bounds x 0 h (by omega)).1 fun m => smallest_least x 0 m (by omega)]

/-! ## 3.2 -/

theorem chunk_eq (S : Bytes) (i) : chunk S i = (S.drop (8192 * i)).take 8192 := by
  simp only [chunk, toList_slice, List.take_eq_take_iff, List.length_drop]; omega

/-- The chaining values of the first `n` chunks of `S`. -/
def chain (T : Instance) (cv : Nat) : Nat → Bytes → Bytes
  | 0, _ => []
  | n + 1, S => (T (S.take 8192) 0x0B cv).toList ++ chain @T cv n (S.drop 8192)

theorem chain_eq (T : Instance) (cv n S) : chain @T cv n S =
    (List.range n).flatMap fun i => (T ((S.drop (8192 * i)).take 8192) 0x0B cv).toList := by
  fun_induction chain @T cv n S <;>
    simp_all [List.range_succ_eq_map, List.flatMap_map, Nat.mul_succ, Nat.add_comm]

/-- The final node for a string of more than one chunk. -/
def finalNode (T : Instance) (cv : Nat) (S : Bytes) (h : S.length / 8192 < 256 ^ 255) : Bytes :=
  let n := (S.length - 1) / 8192
  S.take 8192 ++ [3, 0, 0, 0, 0, 0, 0, 0] ++ chain @T cv n (S.drop 8192) ++ length_encode n ++ [0xFF, 0xFF]

theorem KT_eq (T : Instance) (cv M C L) (h : Short M ∧ Short C) : KT @T cv M C L h =
    let S := merge M C
    if S.length ≤ 8192 then T S 0x07 L else T (finalNode @T cv S (length_merge M C h)) 0x06 L := by
  have e (m : Nat) (h : ¬ m ≤ 8192) : ceilDiv m 8192 = (m - 1) / 8192 + 1 := by simp only [ceilDiv]; omega
  have fold (n : Nat) (g : Nat → Bytes) (F : Bytes) :
      (between 1 n).foldl (fun F i => F ++ g i.val) F = F ++ (List.range n).flatMap fun i => g (i + 1) := by
    simpa [-List.foldl_append_eq_append] using foldl_between (a := 1) (b := n) (s := F)
      (fun i s => s = F ++ (List.range (i - 1)).flatMap fun i => g (i + 1))
      (fun F i => F ++ g i.val) (by omega) (by simp) fun i h s e => by
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        simp [e, List.range_succ]
  simp only [KT]
  split
  · rfl
  next hS =>
    simp only [finalNode, chunk_eq, chain_eq, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    rw [fold _ fun i => (T (((merge M C).drop (8192 * i)).take 8192) 0x0B cv).toList]
    simp only [e _ hS, List.drop_drop, Nat.mul_succ, Nat.add_comm _ 8192, Nat.add_sub_cancel]
    rfl

/-! ## A -/
namespace A

theorem getElem_squeeze (r hr n Z L S) (i : Nat) (hi : i < n + L) :
    (squeeze r hr (n := n) Z L S)[i] = if h : i < n then Z[i] else stream KP r S (i - n) := by
  fun_induction squeeze r hr Z L S with
  | case1 n Z L S h ih =>
    rw [Vector.getElem_cast, ih]
    split
    · rw [Vector.getElem_append]; split
      · rfl
      · simp [slice, stream_lt (show i - n < r by omega) (by omega)]
    · split
      · omega
      · rw [← stream_add hr.1]; congr 1; omega
  | case2 n Z L S h =>
    rw [Vector.getElem_append]; split
    · rfl
    · simp [slice, stream_lt (show i - n < r by omega) (by omega)]

theorem getD_ending (X : Bytes) (D : Byte) (k i : Nat) : (X ++ [D])[i]?.getD 0 ^^^
    (List.replicate (X.length + k) 0 ++ [0x80])[i]?.getD 0 = (X ++ ending D k)[i]?.getD 0 := by
  induction X generalizing i with
  | nil => cases k <;> cases i <;> simp [ending, List.replicate_succ]
  | cons a X ih => cases i <;> simp_all [Nat.add_right_comm _ 1, List.replicate_succ]

theorem absorb_eq (r c r' hr) (M : Bytes) (D : Byte) (offset S k) (h : offset ≤ M.length) (h')
    (hk : k < r ∧ (M.length - offset + k + 1) % r = 0) :
    absorb r c r' hr (M ++ [D]) offset S h' =
      Rfc9861.absorb KP r ((M.length - offset + k + 1) / r) S (M.drop offset ++ ending D k) := by
  generalize e : M ++ [D] = input at h' ⊢
  have len : input.length = M.length + 1 := by simp [← e]
  fun_induction absorb r c r' hr input offset S h' with
  | case1 offset S h' hlt S₁ S₂ ih =>
    have e' : M.length - offset + k + 1 = M.length - (offset + r) + k + 1 + r := by omega
    rw [e', Nat.add_mod_right] at hk
    rw [ih (by omega) hk, e', Nat.add_div_right _ (by omega), Rfc9861.absorb]
    subst e
    simp [S₂, S₁, cast_append, List.take_append_of_le_length, List.drop_append_of_le_length,
      show r ≤ M.length - offset by omega, h]
  | case2 offset S h' hge _ S₁ S₂ =>
    have : M.length - offset + k + 1 = r := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hk.2)
      rw [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt (by omega)] at hk; omega
    rw [this, Nat.div_self (by omega), Rfc9861.absorb, Rfc9861.absorb, List.take_of_length_le (by simp; omega)]
    congr 1
    ext1 i hi
    subst e
    simp only [S₂, S₁, getElem_xor, BitVec.xor_assoc]
    rw [cast_append, cast_append, getElem_extend, getElem_extend, getElem_extend, ← getD_ending]
    rw [toList_slice, List.take_of_length_le (by simp), List.drop_append_of_le_length h]
    simp [-Vector.getElem?_toList, Vector.toList_push, show M.length - offset + k = r' by omega]

theorem hop_eq (T : Instance) (cv S F offset numBlock h) :
    let n := ceilDiv (S.length - offset) 8192
    (hop @T cv S F offset numBlock h).1 = F ++ chain @T cv n (S.drop offset) ∧
    (hop @T cv S F offset numBlock h).2.1 = numBlock + n := by
  fun_induction hop @T cv S F offset numBlock h with
  | case1 F offset numBlock h hlt blockSize CV ih =>
    have e : ceilDiv (S.length - offset) 8192 = ceilDiv (S.length - (offset + blockSize)) 8192 + 1 := by
      simp only [ceilDiv, blockSize]; omega
    have e' : S.drop (offset + blockSize) = (S.drop offset).drop 8192 := by
      by_cases S.length - offset ≤ 8192
      · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp; omega)]
      · rw [List.drop_drop]; congr 1; omega
    have e'' : (slice S offset (offset + blockSize)).toList = (S.drop offset).take 8192 := by
      simp only [toList_slice, List.take_eq_take_iff, List.length_drop]; omega
    simp only [e, ih, chain]
    simp only [e', e'', CV, List.append_assoc, true_and]; omega
  | case2 F offset numBlock h hge => simp [ceilDiv, show S.length - offset = 0 by omega, chain]

/-! The parts of a round in closed form. -/

def θ (a : Lanes) : Lanes :=
  let C (x : Fin 5) := a[x][0] ^^^ a[x][1] ^^^ a[x][2] ^^^ a[x][3] ^^^ a[x][4]
  .ofFn fun x => .ofFn fun y => a[x][y] ^^^ (C ((x + 4) mod 5) ^^^ ROL64 (C ((x + 1) mod 5)) 1)

def ρπ (a : Lanes) : Lanes :=
  .ofFn fun x => .ofFn fun y => if x = 0 ∧ y = 0 then a[0][0] else
    ROL64 a[(x + 3 * y) mod 5][x] (Fips202.offset ((x + 3 * y) mod 5) x)

def χ (a : Lanes) : Lanes :=
  .ofFn fun x => .ofFn fun y => a[x][y] ^^^ (~~~a[(x + 1) mod 5][y] &&& a[(x + 2) mod 5][y])

theorem get_setLane (a : Lanes) (x y v) (x' y' : Fin 5) :
    (setLane a x y v)[x'][y'] = if x' = x ∧ y' = y then v else a[x'][y'] := by
  simp only [setLane, Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff]
  by_cases hx : x.val = x'.val <;> by_cases hy : y.val = y'.val <;> simp [hx, hy, @eq_comm _ x'.val, @eq_comm _ y'.val]

/-- Two loops, over `y` and `x`, that set lane `(x, y)` from its value and from row `y` as it was. -/
theorem foldl_setLane (g : (Fin 5 → Vector Byte 8) → Fin 5 → Vector Byte 8 → Vector Byte 8) (a : Lanes) :
    (List.finRange 5).foldl (fun a y => (List.finRange 5).foldl
      (fun b x => setLane b x y (g (a[·][y]) x b[x][y])) a) a =
      .ofFn fun x => .ofFn fun y => g (a[·][y]) x a[x][y] := by
  have row (f : Fin 5 → Vector Byte 8 → Vector Byte 8) (y x' y' : Fin 5) (xs : List _) (h : xs.Nodup) (a : Lanes) :
      (xs.foldl (fun b x => setLane b x y (f x b[x][y])) a)[x'][y'] =
        if x' ∈ xs ∧ y' = y then f x' a[x'][y] else a[x'][y'] := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih (List.nodup_cons.1 h).2, get_setLane, get_setLane]
      by_cases x' = x <;> by_cases y' = y <;> simp_all
  have rows (x' y' : Fin 5) (ys : List (Fin 5)) (h : ys.Nodup) (a : Lanes) :
      (ys.foldl (fun a y => (List.finRange 5).foldl (fun b x => setLane b x y (g (a[·][y]) x b[x][y])) a) a)[x'][y'] =
        if y' ∈ ys then g (a[·][y']) x' a[x'][y'] else a[x'][y'] := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih (List.nodup_cons.1 h).2]
      simp only [row _ _ _ _ _ (List.nodup_finRange 5)]
      by_cases y' = y <;> simp_all
  ext1 x hx; ext1 y hy
  simpa using rows ⟨x, hx⟩ ⟨y, hy⟩ _ (List.nodup_finRange 5) a

theorem theta_eq (a : Lanes) : theta a = θ a := by
  simp only [theta, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have (D : Vector (Vector Byte 8) 5) := foldl_setLane (fun _ x v => v ^^^ D[x]) a
  refine (this _).trans ?_
  simp only [θ, Fin.getElem_fin, Vector.getElem_ofFn]

theorem chi_eq (a : Lanes) : chi a = χ a := by
  simp only [chi, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Fin.getElem_fin, Vector.getElem_ofFn]
  exact foldl_setLane (fun T x _ => T x ^^^ (~~~T ((x + 1) mod 5) &&& T ((x + 2) mod 5))) a

/-- The loop of rho and pi on names of lanes: the lane that a value came from, and the rotations since. -/
private abbrev Name := (Fin 5 × Fin 5) × List Nat

private def walk (s : (Fin 5 → Fin 5 → Name) × Fin 5 × Fin 5 × Name) (t : Fin 24) :
    (Fin 5 → Fin 5 → Name) × Fin 5 × Fin 5 × Name :=
  let y := (2 * s.2.1 + 3 * s.2.2.1) mod 5
  (fun i j => if i = s.2.2.1 ∧ j = y then (s.2.2.2.1, (t.val + 1) * (t.val + 2) / 2 :: s.2.2.2.2) else s.1 i j,
    s.2.2.1, y, s.1 s.2.2.1 y)

theorem rhoPi_eq (a : Lanes) : rhoPi a = ρπ a := by
  have loop (a : Lanes) : ((List.finRange 24).foldl (fun (s : Lanes × Fin 5 × Fin 5 × Vector Byte 8) t =>
      (s.1.set s.2.2.1 (s.1[s.2.2.1].set ((2 * s.2.1 + 3 * s.2.2.1) mod 5)
          (ROL64 s.2.2.2 ((t.val + 1) * (t.val + 2) / 2))),
        s.2.2.1, (2 * s.2.1 + 3 * s.2.2.1) mod 5, s.1[s.2.2.1][(2 * s.2.1 + 3 * s.2.2.1) mod 5]))
      (a, 1, 0, a[(1 : Fin 5)][(0 : Fin 5)])).1 = ρπ a := by
    let value (n : Name) := n.2.foldr (fun y v => ROL64 v y) a[n.1.1][n.1.2]
    let state (s : (Fin 5 → Fin 5 → Name) × Fin 5 × Fin 5 × Name) : Lanes × Fin 5 × Fin 5 × Vector Byte 8 :=
      (.ofFn fun x => .ofFn fun y => value (s.1 x y), s.2.1, s.2.2.1, value s.2.2.2)
    have start : (a, 1, 0, a[(1 : Fin 5)][(0 : Fin 5)]) = state (fun x y => ((x, y), []), 1, 0, (1, 0), []) := by
      simp [state, value, Vector.ext_iff]
    have names : ∀ x y, ((List.finRange 24).foldl walk (fun x y => ((x, y), []), 1, 0, (1, 0), [])).1 x y =
        if x = 0 ∧ y = 0 then ((0, 0), []) else
          (((x + 3 * y) mod 5, x), [Fips202.offset ((x + 3 * y) mod 5) x]) := by decide +kernel
    rw [start, List.foldl_hom state (g₁ := walk)]
    · simp only [state, names, ρπ]
      congr; funext x; congr; funext y; split <;> rfl
    · intro s t
      simp only [state, walk, Fin.getElem_fin, Vector.getElem_ofFn, Prod.mk.injEq, and_true]
      ext1 x hx; ext1 y hy
      simp only [Vector.getElem_set, Vector.getElem_ofFn, Fin.ext_iff]
      split
      next e => subst e; simp only [Vector.getElem_set, Vector.getElem_ofFn, true_and, @eq_comm _ y]; split <;> rfl
      next e => simp [Ne.symm e]
  simp only [rhoPi, setLane, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, loop]

end A
end Standards.Rfc9861
