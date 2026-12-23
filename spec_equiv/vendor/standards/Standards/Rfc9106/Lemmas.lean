import Standards.Rfc9106

/-! What RFC 9106 asserts of its operations, and its loops and its set `W` in closed form, without Mathlib. -/
namespace Standards.Rfc9106
open Rfc7693 (BLAKE2b rotr digest range_eq testBit_natOfBytesLE)

/-! ## Words, hash functions and registers -/

theorem toNat_trunc (a : BitVec 64) : (trunc a).toNat = a.toNat % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod _ 32

/-- The additions of `GB`, in the integers. -/
theorem toNat_add_mul (a b : BitVec 64) : (a + b + 2 * trunc a * trunc b).toNat =
    (a.toNat + b.toNat + 2 * (trunc a).toNat * (trunc b).toNat) % 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod]; rfl

theorem int32_lt (s : Vector Byte 4) : int32 s < 2 ^ 32 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  simp [int32, testBit_natOfBytesLE, show 4 ≤ i / 8 by omega]

theorem H_eq_digest (x : Nat) (A : Bytes) (h) : H x A h = @digest BLAKE2b x [] A ⟨h.1.1, h.1.2, by simp, h.2⟩ := rfl

theorem getElem_V_zero (V1 : Vector Byte 64) (n : Nat) (h : 0 < n) : (V V1 n)[0] = V1 := by
  induction n with
  | zero => omega
  | succ n ih => cases n <;> simp_all [V, Vector.getElem_push]

theorem getElem_V_succ (V1 : Vector Byte 64) (n i : Nat) (h : i + 1 < n) : (V V1 n)[i + 1] = H 64 (V V1 n)[i] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [V]
    by_cases e : i + 1 = n
    · subst e; simp
    · simp only [Vector.getElem_push_lt (show i + 1 < n by omega), Vector.getElem_push_lt (show i < n by omega),
        ih (by omega)]

theorem H'_short (T : Nat) (A : Bytes) (h : (1 ≤ T ∧ T ≤ 64) ∧ 4 + A.length < 2 ^ 128) :
    H' T A = H T (LE32 T ++ A) := dif_yes h.1.2 ..

/-- `r` blocks of 32 bytes are followed by one of 33 to 64 bytes. -/
theorem H'_long (T : Nat) (A : Bytes) (h : (64 < T ∧ T < 2 ^ 32) ∧ 4 + A.length < 2 ^ 128) :
    ∃ r, ∃ hr : 0 < r ∧ 32 < T - 32 * r ∧ T - 32 * r ≤ 64, let V := V (H 64 (LE32 T ++ A)) r
      (H' T A).toList = V.toList.flatMap (·.toList.take 32) ++ H (T - 32 * r) V[r - 1] := by
  refine ⟨ceilDiv T 32 - 2, by simp only [ceilDiv]; omega, ?_⟩
  have flat {n : Nat} (X : Vector (Vector Byte 64) n) : (X.map fun x => first 32 x.toList).flatten.toList =
      X.toList.flatMap (·.toList.take 32) := by
    rcases X with ⟨⟨X⟩, rfl⟩
    simp [Vector.flatten, Vector.toList, List.flatMap_def, Function.comp_def, first]
  simp only [H', dif_no (show ¬T ≤ 64 by omega), ← flat]
  exact Vector.toList_append

theorem getLsbD_registers (R : Block) (k i : Nat) (hk : k < 64) (hi : i < 128) :
    (registers R)[k].getLsbD i = R[16 * k + i / 8].getLsbD (i % 8) := by
  rw [registers, Vector.getElem_ofFn, BitVec.getLsbD_ofNat, testBit_natOfBytesLE, List.getElem?_ofFn]
  simp [hi, show i / 8 < 16 by omega]

theorem getLsbD_ofRegisters (Z : Vector Register 64) (k i : Nat) (hk : k < 1024) (hi : i < 8) :
    (ofRegisters Z)[k].getLsbD i = Z[k / 16].getLsbD (8 * (k % 16) + i) := by
  have := Vector.getElem_flatten (xss := Z.map (bytesLE (n := 16))) (i := k) hk
  simp [ofRegisters, this, bytesLE, hi]

theorem registers_ofRegisters (Z : Vector Register 64) : registers (ofRegisters Z) = Z := by
  refine Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_registers _ _ _ hk hi, getLsbD_ofRegisters _ _ _ _ (by omega)]
  congr 2 <;> omega

theorem ofRegisters_registers (R : Block) : ofRegisters (registers R) = R := by
  refine Vector.ext fun k hk => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_ofRegisters _ _ _ hk hi, getLsbD_registers _ _ _ _ (by omega)]
  congr 2 <;> omega

theorem append_halves (S : Register) : (halves S).2 ++ (halves S).1 = S := by
  ext i hi; simp [halves]; grind

theorem halves_append (x y : BitVec 64) : halves (y ++ x) = (x, y) := by
  simp only [halves, Prod.mk.injEq]; constructor <;> ext i hi <;> simp <;> grind

theorem P_eq_words (S : Vector Register 8) : P S =
    let a := GB (halves S[0]).1 (halves S[2]).1 (halves S[4]).1 (halves S[6]).1
    let b := GB (halves S[0]).2 (halves S[2]).2 (halves S[4]).2 (halves S[6]).2
    let c := GB (halves S[1]).1 (halves S[3]).1 (halves S[5]).1 (halves S[7]).1
    let d := GB (halves S[1]).2 (halves S[3]).2 (halves S[5]).2 (halves S[7]).2
    let e := GB a.1 b.2.1 c.2.2.1 d.2.2.2
    let f := GB b.1 c.2.1 d.2.2.1 a.2.2.2
    let g := GB c.1 d.2.1 a.2.2.1 b.2.2.2
    let h := GB d.1 a.2.1 b.2.2.1 c.2.2.2
    #v[f.1 ++ e.1, h.1 ++ g.1, e.2.1 ++ h.2.1, g.2.1 ++ f.2.1,
      h.2.2.1 ++ g.2.2.1, f.2.2.1 ++ e.2.2.1, g.2.2.2 ++ f.2.2.2, e.2.2.2 ++ h.2.2.2] := by
  unfold P
  generalize GB = GB, halves = halves
  rfl

/-- `|W| - 1 - y` is not cut off at zero. -/
theorem zz_add (n J1 : Nat) (h : 0 < n) (hJ : J1 < 2 ^ 32) : zz n J1 + n * (J1 ^ 2 / 2 ^ 32) / 2 ^ 32 + 1 = n := by
  have : J1 ^ 2 / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_two]; exact Nat.mul_lt_mul'' hJ hJ)
  have := Nat.div_lt_of_lt_mul (Nat.mul_comm n (2 ^ 32) ▸ Nat.mul_lt_mul_of_pos_left this h)
  simp only [zz]; omega

variable [I : Inputs]

/-- `m'` is `m` rounded down to a multiple of `4p`, and the memory has `m'` blocks. -/
theorem m'_spec : 4 * p ∣ m' ∧ m' ≤ m ∧ m < m' + 4 * p ∧ p * q = m' := by
  have := I.range
  refine ⟨Nat.dvd_mul_right .., sizes.1, ?_, Nat.mul_div_cancel' ⟨4 * (m / (4 * p)), by simp [m']; ac_rfl⟩⟩
  exact Nat.lt_mul_div_succ m (show 0 < 4 * p by omega)

theorem val_previous (j : Fin q) : (previous j).val = if j.val = 0 then q - 1 else j - 1 := by
  have := sizes; have := j.isLt
  simp only [previous, val_mod]; split
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  · rw [Int.emod_eq_of_lt] <;> omega

/-- Value `k` of a segment lies in the 1024-byte value with the counter `k / 128 + 1`. -/
theorem getElem_X (r : Fin t) (l : Fin p) (sl : Fin SL) (k : Nat) (h : k < q / SL) : (Argon2i.X r l sl)[k] =
    block 8 (G (ZERO 1024) (G (ZERO 1024) (Argon2i.Z r l sl ++ LE64 (k / 128 + 1) (by
      have := I.range; have := sizes; simp at h; omega) ++ ZERO 968))).toList ⟨k % 128, by simp; omega⟩ := by
  ext b hb : 1
  simp [Argon2i.X, block, show (8 * k + b) / 1024 = k / 128 by omega, show (8 * k + b) % 1024 = 8 * (k % 128) + b by omega]

/-- `J_1` and `J_2` are 32-bit values. -/
theorem J_lt (r : Fin t) (sl : Fin SL) (B : Block) (X : Vector Byte 8) :
    (J r sl B X).1 < 2 ^ 32 ∧ (J r sl B X).2 < 2 ^ 32 := by
  simp only [J]; repeat' split
  all_goals exact ⟨int32_lt _, int32_lt _⟩

/-- Argon2d indexes by the memory alone and Argon2i without it. Argon2id works as Argon2i for the first half of the
columns of the first pass, and as Argon2d for the rest. -/
theorem J_types (r : Fin t) (sl : Fin SL) (k : Fin (q / SL)) (B : Block) (X : Vector Byte 8) : J r sl B X =
    if y = Argon2i ∨ y = Argon2id ∧ r.val = 0 ∧ (column sl k).val < q / 2 then Argon2i.J X else Argon2d.J B := by
  have := sizes; have hk : k.val < q / 4 := k.isLt
  have half : (column sl k).val < q / 2 ↔ sl = 0 ∨ sl = 1 := by
    have : sl.val = 0 ∨ sl.val = 1 ∨ sl.val = 2 ∨ sl.val = 3 := by have : sl.val < 4 := sl.isLt; omega
    rcases this with s | s | s | s <;> simp [column, Fin.ext_iff, s] <;> omega
  have : y = Argon2d ∨ y = Argon2i ∨ y = Argon2id := by have := I.y.isLt; simp only [Fin.ext_iff]; simp; omega
  rcases this with e | e | e <;> simp +decide [J, e, half]

/-! ## The set W -/

/-- `n` columns from column `a` on, counted modulo `q`. -/
def run (a n : Nat) : List (Fin q) := (List.range' a n).map (Fin.ofNat q)

theorem run_append (a n k : Nat) : run a n ++ run (a + n) k = run a (n + k) := by simp [run, ← List.map_append]

theorem run_congr {a b : Nat} (h : a % q = b % q) (n : Nat) : run a n = run b n :=
  List.ext_getElem (by simp [run]) fun i _ _ => by
    simp only [run, List.getElem_map, List.getElem_range', Fin.ext_iff, Fin.val_ofNat]
    rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]

theorem q_mul (r : Nat) (sl : Nat) : q / 4 * (4 * r + sl) = q * r + q / 4 * sl := by
  have := sizes; rw [Nat.mul_add, ← Nat.mul_assoc]; congr 2; omega

theorem segment_eq (sl : Fin SL) : segment sl = run (q / 4 * sl) (q / 4) :=
  List.ext_getElem (by simp [segment, run]) fun i h _ => by
    simp [segment] at h
    simp [segment, run, ← show (column sl ⟨i, h⟩).val = q / 4 * sl + i from rfl]

theorem finished_eq (r : Fin t) (sl : Fin SL) :
    finished r sl = run (q / 4 * (4 * r + sl - 3)) (q / 4 * min 3 (4 * r.val + sl)) := by
  have (a c : Nat) : ((List.range c).flatMap fun i : Nat => segment (((a : Int) + i) mod SL)) =
      run (q / 4 * a) (q / 4 * c) := by
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, segment_eq, Nat.mul_succ, ← run_append]
      congr 1; apply run_congr
      rw [← Nat.mul_add, ← Nat.div_add_mod (a + c) 4, q_mul, Nat.mul_add_mod]
      congr 2
  rw [← this, finished]; dsimp only; rw [fromTo, List.flatMap_map]
  congr 2
  · funext i; congr 3; simp; omega
  · simp; omega

/-- The number of elements of `W`. -/
def size (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (l : Fin p) : Nat :=
  let n := q / 4 * min 3 (4 * r.val + sl)
  if l = i then n + k - 1 else if k.val = 0 then n - 1 else n

theorem dropLast_run (a n : Nat) : (run a n).dropLast = run a (n - 1) :=
  List.ext_getElem (by simp [run]) (by simp [run])

theorem erase_run (a n : Nat) (h : n < q) : (run a (n + 1)).erase (Fin.ofNat q (a + n)) = run a n := by
  rw [← run_append, List.erase_append_right]
  · simp [run]
  · simp only [run, List.mem_map, List.mem_range'_1, Fin.ext_iff, Fin.val_ofNat]
    rintro ⟨z, hz, e⟩
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm))
    omega

/-- `W` consists of consecutive columns, from the oldest segment that it includes. -/
theorem W_eq (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (l : Fin p) :
    W r i sl k l = run (q / 4 * (4 * r + sl - 3)) (size r i sl k l) := by
  have := sizes; have hk : k.val < q / 4 := k.isLt
  simp only [W, size, finished_eq]
  split
  · have sum : q / 4 * (4 * r + sl - 3) + q / 4 * min 3 (4 * r.val + sl) = q * r + q / 4 * sl := by
      rw [← Nat.mul_add, ← q_mul]; congr 1; omega
    have : (segment sl).filter (· < column sl k) = run (q * r + q / 4 * sl) k := by
      rw [run_congr (Nat.mul_add_mod ..), ← List.take_append_drop k (segment sl), List.filter_append,
        List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
      · exact List.ext_getElem (by simp [segment_eq, run]) (by simp [segment_eq, run])
      all_goals simp [List.mem_iff_getElem, segment, column, Fin.lt_def]; grind
    rw [this, ← sum, run_append]
    generalize e : q / 4 * min 3 (4 * r.val + sl) + k = n
    cases n with
    | zero => rfl
    | succ n =>
      have := Nat.mul_le_mul_left (q / 4) (Nat.min_le_left 3 (4 * r.val + sl))
      rw [Nat.add_sub_cancel, ← erase_run _ n (by omega)]
      congr 1
      have : ((q / 4 * (4 * r + sl - 3) + n : Nat) : Int) = (q / 4 * sl + k : Nat) - 1 + q * r := by
        rw [← Int.natCast_mul]; omega
      simp only [previous, Fin.ext_iff, val_mod, Fin.val_ofNat, column]
      rw [← Int.add_mul_emod_self_left, ← this, ← Int.natCast_emod, Int.toNat_natCast]
  · split
    · exact dropLast_run ..
    · rfl

theorem reference_eq (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (J : Nat × Nat) (h) :
    ∃ h', reference r i sl k J h = (lane r i sl J.2, Fin.ofNat q
      (q / 4 * (4 * r + sl - 3) + zz (size r i sl k (lane r i sl J.2)) J.1 h')) := by
  have e : (W r i sl k (lane r i sl J.2)).length = size r i sl k (lane r i sl J.2) := by simp [W_eq, run]
  exact ⟨e ▸ W_pos h, by simp [reference, W_eq, run, zz]⟩

/-- Column `z` lies in slice `sl`. -/
def InSlice (sl : Fin SL) (z : Fin q) : Prop := q / 4 * sl ≤ z ∧ z < q / 4 * sl + q / 4

/-- A block refers to no other segment of its slice. In the first pass it refers to a block of an earlier slice, or
to an earlier block of its own lane. -/
theorem reference_spec (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (J : Nat × Nat) (h) :
    let (l, z) := reference r i sl k J h
    (l ≠ i → ¬InSlice sl z) ∧ (r.val = 0 → z < q / 4 * sl.val ∨ l = i ∧ z.val + 1 < column sl k) := by
  obtain ⟨h', e⟩ := reference_eq r i sl k J h
  rw [e]
  generalize zz .. = z
  generalize lane .. = l at *
  have := sizes; have hz := z.isLt; have hk : k.val < q / 4 := k.isLt
  have hs : sl.val = 0 ∨ sl.val = 1 ∨ sl.val = 2 ∨ sl.val = 3 := by have : sl.val < 4 := sl.isLt; omega
  simp only [InSlice, Fin.val_ofNat, column, SL]
  generalize z.val = z at *
  simp only [size] at hz
  by_cases r0 : r.val = 0
  · rcases hs with s | s | s | s <;> simp only [r0, s] at hz ⊢ <;> rw [Nat.mod_eq_of_lt] <;> grind
  · rw [show 4 * r.val + sl - 3 = 4 * (r - 1) + (sl + 1) by omega, q_mul, Nat.add_assoc, Nat.mul_add_mod]
    refine ⟨fun hl => ?_, by omega⟩
    rw [if_no hl, show min 3 (4 * r.val + sl) = 3 by omega] at hz
    by_cases c : q / 4 * (sl + 1) + z < q
    · rw [Nat.mod_eq_of_lt c, Nat.mul_succ]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt] <;> rcases hs with s | s | s | s <;> simp only [s] at c ⊢ <;>
        split at hz <;> omega

/-! ## The passes over the memory -/

theorem getElem_put (B : Memory) (i l : Fin p) (j z : Fin q) (X : Block) :
    (B.put i j X)[l][z] = if l = i ∧ z = j then X else B[l][z] := by
  simp only [Memory.put, Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff]; grind

def Memory.at (B : Memory) (lz : Fin p × Fin q) : Block := B[lz.1][lz.2]

/-- Steps 5 and 6 for block `k` of a segment. -/
def fillBlock (r : Fin t) (sl : Fin SL) (i : Fin p) (X : Vector (Vector Byte 8) (q / SL)) (B : Memory)
    (k : Fin (q / SL)) : Memory :=
  let j := column sl k
  if h : r.val = 0 → 2 ≤ j.val then
    let Y := G B[i][previous j] (B.at (reference r i sl k (J r sl B[i][previous j] X[k]) h))
    B.put i j (if r.val = 0 then Y else Y ^^^ B[i][j])
  else B

theorem fillSegment_eq (B : Memory) (r : Fin t) (sl : Fin SL) (i : Fin p) :
    fillSegment B r sl i = (List.finRange _).foldl (fillBlock r sl i (Argon2i.X r i sl)) B := by
  rw [← Id.run_pure (List.foldl ..), ← List.forIn_pure_yield_eq_foldl, fillSegment, bind_pure]
  congr 2; funext k B
  by_cases h : r.val = 0 <;> by_cases h' : 2 ≤ (column sl k).val <;> simp [fillBlock, Memory.at, h, h']

theorem pass_eq (B : Memory) (r : Fin t) : pass B r =
    (List.finRange SL).foldl (fun B sl => (List.finRange p).foldl (fun B i => fillSegment B r sl i) B) B := by
  simp only [pass, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

theorem Argon2_eq : Argon2 I =
    H' T (C ((List.finRange t).foldl pass (start H0))) (by have := I.range; bound) := by
  simp only [Argon2, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

theorem foldl_put (B : Memory) (j z : Fin q) (f : Fin p → Block) (lanes : List (Fin p)) (l : Fin p) :
    (lanes.foldl (fun B i => B.put i j (f i)) B)[l][z] = if l ∈ lanes ∧ z = j then f l else B[l][z] := by
  induction lanes generalizing B with
  | nil => simp
  | cons i lanes ih => rw [List.foldl_cons, ih, getElem_put]; grind

/-- Steps 3 and 4 set the first two columns. -/
theorem getElem_start (H0 : Vector Byte 64) (i : Fin p) (j : Fin q) : (start H0)[i][j] =
    if h : j.val < 2 then H' 1024 (H0 ++ LE32 j ++ LE32 i (by have := I.range; omega)) else ZERO 1024 := by
  have := sizes
  have one : (1 : Fin q).val = 1 := Nat.mod_eq_of_lt (show 1 < q by omega)
  simp only [start, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_put, List.mem_finRange, true_and,
    Fin.ext_iff, one, Fin.val_zero]
  rcases j with ⟨_ | _ | j, _⟩ <;> simp
  omega

theorem C_eq (B : Memory) : C B = (List.finRange p).foldl (fun C i => C ^^^ B[i][previous 0]) (ZERO 1024) := by
  simp only [C, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Fin.getElem_fin, val_previous, Fin.val_zero,
    ↓reduceIte]

/-- Two memories have the same blocks at the places in `S`. -/
def Agree (S : Fin p → Fin q → Prop) (B B' : Memory) : Prop := ∀ l z, S l z → B[l][z] = B'[l][z]

variable {r : Fin t} {sl : Fin SL} {i : Fin p} {B B' : Memory}

theorem inSlice_column (sl : Fin SL) (k) : InSlice sl (column sl k) := by
  have : k.val < q / 4 := k.isLt; simp [InSlice, column, this]

theorem Agree.fillBlock {S X k} (h : Agree S B B') (reads : ∀ J h, S i (previous (column sl k)) ∧
      S (reference r i sl k J h).1 (reference r i sl k J h).2 ∧ (r.val ≠ 0 → S i (column sl k))) :
    Agree (fun l z => S l z ∨ l = i ∧ z = column sl k ∧ (r.val = 0 → 2 ≤ z.val))
      (fillBlock r sl i X B k) (fillBlock r sl i X B' k) := by
  intro l z hS
  simp only [Rfc9106.fillBlock]
  split
  · next c =>
    rw [getElem_put, getElem_put, h _ _ (reads (0, 0) c).1, show B.at _ = B'.at _ from h _ _ (reads _ c).2.1]
    split
    · split
      · rfl
      · rw [h _ _ ((reads (0, 0) c).2.2 ‹_›)]
    · exact h l z (by grind)
  · exact h l z (by grind)

/-- A segment changes only its own blocks. -/
theorem fillSegment_frame (B : Memory) : Agree (fun l z => ¬(l = i ∧ InSlice sl z)) (fillSegment B r sl i) B := by
  rw [fillSegment_eq]
  refine List.foldlRecOn (motive := (Agree _ · B)) _ _ (fun _ _ _ => rfl) fun B' h k _ l z hS => Eq.trans ?_ (h l z hS)
  simp only [fillBlock]
  split
  · rw [getElem_put, if_no]; rintro ⟨rfl, rfl⟩; exact hS ⟨rfl, inSlice_column ..⟩
  · rfl

/-- A segment depends on no other segment of its slice. -/
theorem Agree.fillSegment (h : Agree (fun l z => l = i ∨ ¬InSlice sl z) B B') :
    Agree (fun l z => l = i ∨ ¬InSlice sl z) (fillSegment B r sl i) (fillSegment B' r sl i) := by
  simp only [fillSegment_eq]
  refine List.foldl_rel h fun k _ B B' h l z hS => h.fillBlock (fun J c => ⟨.inl rfl, ?_, fun _ => .inl rfl⟩) l z (.inl hS)
  exact Decidable.or_iff_not_imp_left.2 (reference_spec r i sl k J c).1

theorem fillSegment_comm (B : Memory) (i i' : Fin p) :
    fillSegment (fillSegment B r sl i) r sl i' = fillSegment (fillSegment B r sl i') r sl i := by
  by_cases e : i = i'
  · rw [e]
  have key (i i' : Fin p) (e : i ≠ i') (z : Fin q) :
      (fillSegment (fillSegment B r sl i') r sl i)[i][z] = (fillSegment (fillSegment B r sl i) r sl i')[i][z] :=
    (Agree.fillSegment (fun l z hS => fillSegment_frame B l z (by grind)) i z (.inl rfl)).trans
      (fillSegment_frame _ i z (by grind)).symm
  refine Vector.ext fun l hl => Vector.ext fun z hz => ?_
  by_cases c : ⟨l, hl⟩ = i
  · subst c; exact (key _ _ e ⟨z, hz⟩).symm
  by_cases c' : ⟨l, hl⟩ = i'
  · subst c'; exact key _ _ (Ne.symm e) ⟨z, hz⟩
  have f (B i) (c : ⟨l, hl⟩ ≠ i) : (fillSegment B r sl i)[l][z] = B[l][z] :=
    fillSegment_frame B ⟨l, hl⟩ ⟨z, hz⟩ (by grind)
  rw [f _ _ c, f _ _ c', f _ _ c, f _ _ c']

/-- The lanes of each slice may be taken in any order. -/
theorem pass_any_order (order : Fin SL → List (Fin p)) (h : ∀ sl, (order sl).Perm (List.finRange p)) :
    pass B r = (List.finRange SL).foldl (fun B sl => (order sl).foldl (fun B i => fillSegment B r sl i) B) B := by
  rw [pass_eq]; congr; funext B sl
  exact ((h sl).foldl_eq' (fun _ _ _ _ _ => fillSegment_comm ..) B).symm

omit I in
/-- Two loops keep a relation that may depend on the number of steps taken. -/
theorem foldl_finRange_rel {β : Type} {n : Nat} (R : Nat → β → β → Prop) (f : β → Fin n → β) {b c : β}
    (h0 : R 0 b c) (h : ∀ (i : Fin n) b c, R i b c → R (i + 1) (f b i) (f c i)) :
    R n ((List.finRange n).foldl f b) ((List.finRange n).foldl f c) := by
  have (k : Nat) (hk : k ≤ n) : R k (((List.finRange n).take k).foldl f b) (((List.finRange n).take k).foldl f c) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, List.foldl_append]
      simpa using h ⟨k, hk⟩ _ _ (ih (by omega))
  simpa [List.take_of_length_le] using this n (Nat.le_refl n)

/-- The first pass reads no block before it is set: its result depends only on the first two columns. -/
theorem first_pass (r0 : r.val = 0) (h : Agree (fun _ z => z.val < 2) B B') : pass B r = pass B' r := by
  have := sizes
  have := foldl_finRange_rel (fun sl => Agree fun _ z => z.val < 2 ∨ z < q / 4 * sl)
    (fun B sl => (List.finRange p).foldl (fun B i => fillSegment B r sl i) B) (fun l z hS => h l z (by omega))
    fun sl B B' h l z hS => foldl_finRange_rel
      (fun i => Agree fun l z => z.val < 2 ∨ z < q / 4 * sl ∨ l < i ∧ z < q / 4 * sl + q / 4) _
      (fun l z hS => h l z (by omega)) (fun i B B' h l z hS => ?_) l z (by rw [Nat.mul_succ] at hS; omega)
  · rw [pass_eq, pass_eq]
    exact Vector.ext fun l hl => Vector.ext fun z hz => this ⟨l, hl⟩ ⟨z, hz⟩ (by simp; omega)
  simp only [fillSegment_eq]
  refine foldl_finRange_rel (n := q / SL) (fun k => Agree fun l z => z.val < 2 ∨ z < q / 4 * sl ∨
    l < i ∧ z < q / 4 * sl + q / 4 ∨ l.val = i ∧ z < q / 4 * sl + k) (fillBlock r sl i _) (fun l z hS => h l z (by omega))
    (fun k B B' h l z hS => h.fillBlock (fun J c => ⟨?_, ?_, (absurd r0 ·)⟩) l z ?_) l z (by simp; omega)
  · have := c r0; simp [val_previous, column] at *; grind
  · have := reference_spec r i sl k J c
    generalize reference .. = lz at this ⊢
    have := this.2 r0; simp [column, Fin.ext_iff] at this; omega
  · simp [column, Fin.ext_iff] at *; omega

end Standards.Rfc9106
