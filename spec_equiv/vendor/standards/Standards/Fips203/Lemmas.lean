import Standards.Fips202.Lemmas
import Standards.Pseudocode.Lemmas
import Standards.Fips203

/-! The loops of FIPS 203 in closed form, without Mathlib. -/
namespace Standards.Fips203

@[simp] theorem toNat_byte (x h) : (byte x h).toNat = x := rfl

theorem ForExample_eq : ForExample = (#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], #v[256, 128, 64, 32, 16, 8, 4, 2], 8) := by
  decide +kernel

/-! ## Bits and bytes -/

theorem getElem_bytesOfBitsLsb {ℓ} (b : Vector Bool (8 * ℓ)) (i j : Nat) (hi : i < ℓ) (hj : j < 8) :
    (bytesOfBitsLsb b)[i][j] = b[8 * i + j] := by
  simp [bytesOfBitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj]

private theorem add_bit : ∀ (x : Byte) (e : Fin 8) (c : Bool), (∀ j : Fin 8, e ≤ j → x[j] = false) →
    ∀ j : Fin 8, (x + (c.toNat * 2 ^ e.val : Nat))[j] = if j = e then c else x[j] := by decide +kernel

private theorem half : ∀ (x : Byte) (j : Fin 8),
    decide (x >>> j.val % 2 = 1) = x[j] ∧ x >>> j.val / 2 = x >>> (j.val + 1) := by decide +kernel

theorem getElem_BitsToBytes {ℓ} (b : Vector Bool (8 * ℓ)) (i j : Nat) (hi : i < ℓ) (hj : j < 8) :
    (BitsToBytes b)[i][j] = b[8 * i + j] := by
  simp only [BitsToBytes, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine foldl_finRange (fun t (B : 𝔹 ℓ) => ∀ i j (hi : i < ℓ) (hj : j < 8),
    B[i][j] = if 8 * i + j < t then b[8 * i + j] else false) (by simp) (fun t B ih i j hi hj => ?_) i j hi hj
    |>.trans (by simp; omega)
  rw [Vector.getElem_set]
  split
  next e =>
    subst e
    refine (add_bit _ ⟨t % 8, by omega⟩ _ (fun j (h : t.val % 8 ≤ j.val) =>
      (ih _ j _ j.isLt).trans (by simp; omega)) ⟨j, hj⟩).trans ?_
    simp only [Fin.mk.injEq, Fin.getElem_fin, ih]
    grind
  next e => rw [ih]; grind

theorem BitsToBytes_eq {ℓ} (b : Vector Bool (8 * ℓ)) : BitsToBytes b = bytesOfBitsLsb b := by
  ext i hi j hj; rw [getElem_BitsToBytes, getElem_bytesOfBitsLsb]

theorem getElem_BytesToBits {ℓ} (B : 𝔹 ℓ) (t : Nat) (h : t < 8 * ℓ) : (BytesToBits B)[t] = B[t / 8][t % 8] := by
  simp only [BytesToBits, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (foldl_finRange (fun i (s : Vector Bool (8 * ℓ) × 𝔹 ℓ) =>
    (∀ t (h : t < 8 * ℓ), t < 8 * i → s.1[t] = B[t / 8][t % 8]) ∧ ∀ i' (h : i' < ℓ), i ≤ i' → s.2[i'] = B[i'])
    (by simp) fun i s ih => ?_).1 t h h
  have := foldl_finRange (n := 8) (fun j (s : Vector Bool (8 * ℓ) × 𝔹 ℓ) =>
    (∀ t (h : t < 8 * ℓ), t < 8 * i + j → s.1[t] = B[t / 8][t % 8]) ∧ s.2[i] = B[i] >>> j ∧
      ∀ i' (h : i' < ℓ), i + 1 ≤ i' → s.2[i'] = B[i']) (s := s)
    (f := fun s j => (s.1.set (8 * i + j) (s.2[i] % 2 = 1), s.2.set i (s.2[i] / 2)))
    ⟨ih.1, ih.2 i i.isLt (Nat.le_refl _), fun i' h _ => ih.2 i' h (by omega)⟩ fun j s ⟨h₁, h₂, h₃⟩ => by
      refine ⟨fun t h ht => ?_, ?_, fun i' h _ => ?_⟩
      · rw [Vector.getElem_set]
        split
        next e => subst e; rw [h₂, (half _ j).1]; simp [Nat.mul_add_div, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
        next => exact h₁ t h (by omega)
      · simp only [Fin.getElem_fin, Vector.getElem_set_self] at h₂ ⊢; rw [h₂, (half _ j).2]
      · rw [Vector.getElem_set_ne _ _ (by omega), h₃ i' h (by omega)]
  exact ⟨this.1, this.2.2⟩

theorem getElem_bitsOfBytesLsb (B : Bytes) (t : Nat) (h) :
    (bitsOfBytesLsb B)[t] = (B[t / 8]'(by simp at h; omega))[t % 8] := by
  induction B generalizing t with
  | nil => simp [bitsOfBytesLsb] at h
  | cons b B ih =>
    have e : bitsOfBytesLsb (b :: B) = (bitsLsb b).toList ++ bitsOfBytesLsb B := rfl
    simp only [e, List.getElem_append, Vector.length_toList]
    split
    next h => simp [bitsLsb, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    next h =>
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
      simp [ih]

theorem BytesToBits_eq {ℓ} (B : 𝔹 ℓ) : (BytesToBits B).toList = bitsOfBytesLsb B :=
  List.ext_getElem (by simp) fun t _ _ => by
    simp [getElem_BytesToBits, getElem_bitsOfBytesLsb]

theorem BytesToBits_BitsToBytes {ℓ} (b : Vector Bool (8 * ℓ)) : BytesToBits (BitsToBytes b) = b := by
  ext t h; simp only [getElem_BytesToBits, getElem_BitsToBytes, Nat.div_add_mod]

theorem BitsToBytes_BytesToBits {ℓ} (B : 𝔹 ℓ) : BitsToBytes (BytesToBits B) = B := by
  ext i hi j hj
  simp [getElem_BytesToBits, getElem_BitsToBytes, Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/-! ## Encoding and decoding -/

theorem testBit_sum (d : Nat) (b : Fin d → Bool) (j : Nat) :
    (sum d fun j => (b j).toNat * 2 ^ j.val).testBit j = if h : j < d then b ⟨j, h⟩ else false := by
  have e : (sum d fun j => (b j).toNat * 2 ^ j.val) = natOfBitsLsb (List.ofFn b) := by
    have two (d : Nat) (f : Fin d → Nat) : (sum d fun j => f j * 2) = 2 * sum d f := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [sum_succ, ih]; omega
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [sum_succ, List.ofFn_succ, natOfBitsLsb, List.foldr_cons, ← natOfBitsLsb, ← ih, ← two]
      simp [Nat.pow_succ, Nat.mul_assoc]
  rw [e, testBit_natOfBitsLsb]
  split <;> simp [*]

theorem index_lt {i d j : Nat} (hi : i < 256) (hj : j < d) : i * d + j < 8 * (32 * d) := by
  have := Nat.mul_le_mul_right d (show i ≤ 255 by omega); omega

section
variable {d m : Nat} [Modulus d m]

/-- Bit `i ⋅ d + j` of the encoding is bit `j` of `F[i]`. -/
theorem getElem_ByteEncode (F : Vector (Z m) 256) (i j : Nat) (hi : i < 256) (hj : j < d) :
    (BytesToBits (ByteEncode d F))[i * d + j]'(index_lt hi hj) = F[i].val.testBit j := by
  simp only [ByteEncode, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    BytesToBits_BitsToBytes]
  refine foldl_finRange (fun t (b : Vector Bool _) => ∀ i j (hi : i < 256) (hj : j < d), i < t →
    b[i * d + j]'(index_lt hi hj) = F[i].val.testBit j) (by simp) (fun t b ih i j hi hj h => ?_) i j hi hj hi
  refine (foldl_finRange (n := d) (fun u (s : Vector Bool _ × Nat) => (∀ (i j : Nat) (hi : i < 256) (hj : j < d),
    i < t ∨ i = t ∧ j < u → s.1[i * d + j]'(index_lt hi hj) = F[i].val.testBit j) ∧ s.2 = F[t].val >>> u)
    ⟨fun i j hi hj h => ih i j hi hj (by omega), rfl⟩ fun u s ⟨h₁, h₂⟩ => ⟨fun i j hi hj h => ?_, ?_⟩).1
    i j hi hj (by omega)
  · rw [Vector.getElem_set]
    have : i < t → (i + 1) * d ≤ t * d := Nat.mul_le_mul_right d
    split
    next e =>
      obtain ⟨rfl, rfl⟩ : i = t ∧ j = u := by grind
      rw [h₂, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; rfl
    next e => exact h₁ i j hi hj (by grind)
  · rw [Vector.getElem_set_self, Nat.shiftRight_succ, ← h₂]
    cases h : decide (s.2 % 2 = 1) <;> simp at h ⊢ <;> omega

theorem Modulus.le : m ≤ 2 ^ d := by
  rcases Modulus.valid (d := d) (m := m) with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [q]

/-- The number whose bits are segment `i` of `d` bits. -/
def segment (d : Nat) (B : 𝔹 (32 * d)) (i : Fin 256) : Nat :=
  sum d fun j => ((BytesToBits B)[i.val * d + j]'(index_lt i.isLt j.isLt)).toNat * 2 ^ j.val

theorem val_ByteDecode (B : 𝔹 (32 * d)) (i : Nat) (hi : i < 256) :
    (ByteDecode d (m := m) B)[i].val = segment d B ⟨i, hi⟩ % m := by
  simp only [ByteDecode, Vector.getElem_ofFn, val_mod, segment]; omega

omit [Modulus d m] in
theorem segment_lt (B : 𝔹 (32 * d)) (i) : segment d B i < 2 ^ d :=
  Nat.lt_pow_two_of_testBit _ fun j hj => by rw [segment, testBit_sum]; simp; omega

theorem segment_ByteEncode (F : Vector (Z m) 256) (i) : segment d (ByteEncode d F) i = F[i] := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [segment, testBit_sum]
  split
  next h => exact getElem_ByteEncode F i j i.isLt h
  next h =>
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le F[i].isLt (Modulus.le (d := d)))
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Decoding undoes encoding. -/
theorem ByteDecode_ByteEncode (F : Vector (Z m) 256) : ByteDecode d (ByteEncode d F) = F := by
  ext i hi; rw [val_ByteDecode, segment_ByteEncode]; exact Nat.mod_eq_of_lt F[i].isLt

/-- Encoding undoes decoding if and only if every segment is below the modulus. -/
theorem ByteEncode_ByteDecode_iff (B : 𝔹 (32 * d)) :
    ByteEncode d (ByteDecode d (m := m) B) = B ↔ ∀ i, segment d B i < m := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rw [← h, segment_ByteEncode]; exact Fin.isLt _
  · have hd : 0 < d := by have := Modulus.valid (d := d) (m := m); omega
    refine (BitsToBytes_BytesToBits _).symm.trans (.trans (congrArg _ ?_) (BitsToBytes_BytesToBits B))
    ext t ht
    have hi : t / d < 256 := Nat.div_lt_of_lt_mul (by omega)
    have := getElem_ByteEncode (ByteDecode d (m := m) B) _ _ hi (Nat.mod_lt t hd)
    rw [val_ByteDecode, Nat.mod_eq_of_lt (h _), segment, testBit_sum] at this
    simpa [Nat.mod_lt t hd, Nat.div_add_mod'] using this

/-- For `d < 12` the conversion is one-to-one. -/
theorem ByteEncode_ByteDecode [Modulus d (2 ^ d)] (B : 𝔹 (32 * d)) :
    ByteEncode d (ByteDecode d (m := 2 ^ d) B) = B :=
  (ByteEncode_ByteDecode_iff B).2 (segment_lt B)

theorem slice_ByteEncode_vec {k} (F : Vector (Vector (Z m) 256) k) (j : Nat) (hj : j < k) (h) :
    slice (ByteEncode.vec d F) (32 * d * j) (32 * d * (j + 1)) h = ByteEncode d F[j] := by
  ext1 i hi
  simp [ByteEncode.vec, Vector.getElem_flatMap, Nat.mul_add_div (show 0 < 32 * d by omega), Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi]

theorem ByteDecode_ByteEncode_vec {k} (F : Vector (Vector (Z m) 256) k) :
    ByteDecode.vec d (ByteEncode.vec d F) = F := by
  ext1 j hj; simp only [ByteDecode.vec, Vector.getElem_ofFn, slice_ByteEncode_vec F j hj, ByteDecode_ByteEncode]

theorem ByteEncode_ByteDecode_vec_iff {k} (B : 𝔹 (32 * d * k)) :
    ByteEncode.vec d (ByteDecode.vec d (m := m) B) = B ↔ ∀ (j : Fin k) i, segment d
      (slice B (32 * d * j) (32 * d * (j + 1)) ⟨rfl, Nat.mul_le_mul_left _ j.isLt⟩) i < m := by
  have e (j : Fin k) := slice_ByteEncode_vec (d := d) (ByteDecode.vec d (m := m) B) j j.isLt ⟨rfl, Nat.mul_le_mul_left _ j.isLt⟩
  simp only [ByteDecode.vec, Vector.getElem_ofFn] at e
  simp only [← ByteEncode_ByteDecode_iff, ← e, ByteDecode.vec]
  refine ⟨fun h j => by rw [h], fun h => Vector.ext fun x hx => ?_⟩
  have pos : 0 < 32 * d := by have := Modulus.valid (d := d) (m := m); omega
  have := congrArg (·[x % (32 * d)]'(Nat.mod_lt _ pos)) (h ⟨x / (32 * d), Nat.div_lt_of_lt_mul hx⟩)
  simpa only [getElem_slice, Nat.div_add_mod] using this

end

/-! ## SHAKE128 -/

section
variable [F : Fips202.Functions]

/-- Byte `i` of the output of SHAKE128, for any length that includes it. -/
def stream (M : Bytes) (i : Nat) : Byte := (SHAKE128 M (8 * (i + 1)) : 𝔹 (i + 1))[i]

theorem getElem_SHAKE128 (M d ℓ h) (i : Nat) (hi : i < ℓ) : (SHAKE128 M d (ℓ := ℓ) h)[i] = stream M i := by
  ext j hj
  simp only [stream, SHAKE128, getElem_bytesOfBitsLsb, Vector.getElem_cast]
  exact (F.extend ..).1

theorem Squeeze_eq (ctx : Squeezing) (d z h) : SHAKE128.Squeeze ctx d (z := z) h =
    ({ctx with extracted := ctx.extracted + z}, .ofFn fun i => stream ctx.str (ctx.extracted + i)) := by
  simp only [SHAKE128.Squeeze, Prod.mk.injEq, true_and]
  ext1; simp [getElem_SHAKE128]

/-- Equation 4.6. -/
theorem SHAKE128example_eq (str : List Bytes) (b : List Nat) :
    SHAKE128example str b = (SHAKE128 str.flatten (8 * b.sum) : 𝔹 b.sum).toList := by
  have absorb (c : Absorbing) : (str.foldl SHAKE128.Absorb c).str = c.str ++ str.flatten := by
    induction str generalizing c <;> simp_all [SHAKE128.Absorb]
  have squeeze (c : Squeezing) (out : List Bytes) : (b.foldl (fun (s : Squeezing × List Bytes) bⱼ =>
      ((SHAKE128.Squeeze s.1 (8 * bⱼ) (z := bⱼ)).1, s.2 ++ [(SHAKE128.Squeeze s.1 (8 * bⱼ) (z := bⱼ)).2.toList]))
      (c, out)).2.flatten = out.flatten ++ (List.range b.sum).map fun i => stream c.str (c.extracted + i) := by
    induction b generalizing c out with
    | nil => simp
    | cons x b ih =>
      rw [List.foldl_cons, ih, Squeeze_eq, List.sum_cons, List.range_add]
      simp only [List.flatten_append, List.append_assoc, List.map_append, List.map_map]
      congr 2
      · exact List.ext_getElem (by simp) (by simp)
      · simp [Nat.add_assoc]
  simp only [SHAKE128example, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, squeeze, absorb]
  exact List.ext_getElem (by simp) (by simp [getElem_SHAKE128, SHAKE128.Init])

/-! ## SampleNTT -/

/-- `d₁` and `d₂` in iteration `t`, counted from 0. -/
def candidates (M : Bytes) (t : Nat) : List Nat :=
  let C i := (stream M (3 * t + i)).toNat
  [C 0 + 256 * (C 1 % 16), C 1 / 16 + 16 * C 2]

def accept (d : Nat) : Option (Z q) := if h : d < q then some ⟨d, h⟩ else none

/-- The candidates below `q` in the first `t` iterations. -/
def accepted (M : Bytes) (t : Nat) : List (Z q) := ((List.range t).flatMap (candidates M)).filterMap accept

private def push (s : Tq × Nat) (d : Nat) : Tq × Nat :=
  if h : d < q ∧ s.2 < 256 then (s.1.set s.2 ⟨d, h.1⟩ h.2, s.2 + 1) else s

private def Holds (s : Tq × Nat) (l : List (Z q)) : Prop := s.2 ≤ 256 ∧ s.1.toList.take s.2 = l.take 256

omit F in
private theorem Holds.push {s l} (h : Holds s l) (d : Nat) : Holds (push s d) (l ++ [d].filterMap accept) := by
  obtain ⟨h₁, h₂⟩ := h
  have len := congrArg List.length h₂
  simp only [List.length_take, Vector.length_toList] at len
  unfold Fips203.push
  split
  next h =>
    refine ⟨h.2, ?_⟩
    rw [List.take_of_length_le (l := l) (by omega)] at h₂
    rw [List.take_succ_eq_append_getElem (by simpa using h.2), List.take_of_length_le (l := _ ++ _) (by simp [accept, h]; omega)]
    simp [accept, h, ← h₂, Vector.toList_set, List.take_set_of_le]
  next h =>
    refine ⟨h₁, h₂.trans ?_⟩
    by_cases hd : d < q
    · rw [List.take_append_of_le_length (by omega)]
    · simp [accept, hd]

private theorem Holds.next {M s t} (h : Holds s (accepted M t)) :
    Holds ((candidates M t).foldl Fips203.push s) (accepted M (t + 1)) := by
  have := (h.push ((stream M (3 * t + 0)).toNat + 256 * ((stream M (3 * t + 1)).toNat % 16))).push
    ((stream M (3 * t + 1)).toNat / 16 + 16 * (stream M (3 * t + 2)).toNat)
  rw [List.append_assoc, ← List.filterMap_append] at this
  rw [accepted, List.range_succ, List.flatMap_append, List.filterMap_append, List.flatMap_singleton]
  exact this

private theorem accepted_prefix (M : Bytes) {t u : Nat} (h : t ≤ u) : accepted M t <+: accepted M u := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [accepted, List.range_add]

/-- One turn of the loop, for any continuation. -/
private theorem turn (next : Squeezing → Tq → Nat → IfEnds Tq) (M t â j) (hj : j < 256) :
    (let (ctx, C) := XOF.Squeeze ⟨⟨M⟩, 3 * t⟩ 3
      let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
      let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
      let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
      let (â, j) := if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)
      next ctx â j) = next ⟨⟨M⟩, 3 * (t + 1)⟩ ((candidates M t).foldl push (â, j)).1
        ((candidates M t).foldl push (â, j)).2 := by
  simp [XOF.Squeeze, Squeeze_eq, candidates, push, hj, Nat.mul_succ]

private theorem while_sound (M : Bytes) (ctx â j r) (h : SampleNTT.while ctx â j = some r) :
    ∀ t, ctx = ⟨⟨M⟩, 3 * t⟩ → Holds (â, j) (accepted M t) → ∃ u, r.toList <+: accepted M u := by
  refine SampleNTT.while.partial_correctness (fun ctx â j r =>
    ∀ t, ctx = ⟨⟨M⟩, 3 * t⟩ → Holds (â, j) (accepted M t) → ∃ u, r.toList <+: accepted M u) ?_ ctx â j r h
  rintro next _ ih _ â j r h t rfl hold
  split at h
  next hj => exact ih _ _ _ _ (turn next M t â j hj ▸ h) (t + 1) rfl hold.next
  next hj =>
    obtain rfl := Option.some.inj h
    refine ⟨t, ?_⟩
    rw [← List.take_of_length_le (l := â.toList) (i := j) (by simp; omega), hold.2]
    exact List.take_prefix ..

private theorem while_ends (M : Bytes) (u t : Nat) (h : 256 ≤ (accepted M (t + u)).length) (â j)
    (hold : Holds (â, j) (accepted M t)) : (SampleNTT.while ⟨⟨M⟩, 3 * t⟩ â j).isSome := by
  induction u generalizing t â j with
  | zero =>
    have := congrArg List.length hold.2
    rw [SampleNTT.while]; simp at this h; simp [show ¬ j < 256 by omega]
  | succ u ih =>
    rw [SampleNTT.while]
    split
    next hj =>
      exact (congrArg _ (turn SampleNTT.while M t â j hj)).trans (ih (t + 1) (by rwa [Nat.add_right_comm]) _ _ hold.next)
    next => rfl

/-- The loop ends if and only if 256 candidates are below `q`, and then the output is the first 256 of them. -/
theorem SampleNTT_eq_some (B : 𝔹 34) (â : Tq) : SampleNTT B = some â ↔ ∃ t, â.toList <+: accepted B t := by
  have zero : Holds (0, 0) (accepted B 0) := ⟨by decide, rfl⟩
  refine ⟨fun h => while_sound B _ _ _ _ h 0 rfl zero, fun ⟨t, h⟩ => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (while_ends B t 0 (by simpa using h.length_le) _ _ zero)
  obtain ⟨u, hu⟩ := while_sound B _ _ _ _ hr 0 rfl zero
  refine hr.trans (congrArg _ (Vector.toList_inj.1 ?_))
  exact (List.prefix_of_prefix_length_le (hu.trans (accepted_prefix B (Nat.le_max_left u t)))
    (h.trans (accepted_prefix B (Nat.le_max_right u t))) (by simp)).eq_of_length (by simp)

/-- The context, `â` and `j` after one more iteration of steps 4 to 16, and unchanged once the loop has ended. -/
def iteration (s : Squeezing × Tq × Nat) : Squeezing × Tq × Nat :=
  let (ctx, â, j) := s
  if hj : j < 256 then
    let (ctx, C) := XOF.Squeeze ctx 3
    let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
    let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
    let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
    let (â, j) := if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)
    (ctx, â, j)
  else s

theorem while_eq (ctx â j) : SampleNTT.while ctx â j =
    let (ctx', â', j') := iteration (ctx, â, j)
    if j < 256 then SampleNTT.while ctx' â' j' else some â := by
  rw [SampleNTT.while, iteration]; split <;> simp [*]

/-- Appendix B: Algorithm 7 with a limit on the number of iterations, and `none` if it is exceeded. -/
def bounded (limit : Nat) (B : 𝔹 34) : Option Tq :=
  let (_, â, j) := limit.repeat iteration (XOF.Absorb XOF.Init B, 0, 0)
  if j < 256 then none else some â

/-- The limit is exceeded if and only if fewer than 256 of the first `2 ⋅ limit` candidates are below `q`.
Otherwise the output is that of Algorithm 7. -/
theorem bounded_eq (limit : Nat) (B : 𝔹 34) :
    bounded limit B = if (accepted B limit).length < 256 then none else SampleNTT B := by
  have inv (t : Nat) : let s := t.repeat iteration (XOF.Absorb XOF.Init B, 0, 0)
      Holds s.2 (accepted B t) ∧ (s.2.2 < 256 → s.1 = ⟨⟨B⟩, 3 * t⟩) := by
    induction t with
    | zero => exact ⟨⟨Nat.zero_le _, rfl⟩, fun _ => rfl⟩
    | succ t ih =>
      rw [Nat.repeat, Nat.iterate, ← Nat.repeat]
      generalize t.repeat iteration _ = s at *
      obtain ⟨ctx, â, j⟩ := s
      by_cases hj : j < 256
      · obtain rfl : ctx = _ := ih.2 hj
        have : iteration (⟨⟨B⟩, 3 * t⟩, â, j) = (⟨⟨B⟩, 3 * (t + 1)⟩, (candidates B t).foldl push (â, j)) := by
          simp [iteration, XOF.Squeeze, Squeeze_eq, candidates, push, hj, Nat.mul_succ]
        rw [this]; exact ⟨ih.1.next, fun _ => rfl⟩
      · have := ih.1.next
        simp only [candidates, List.foldl, push, hj, and_false, ↓reduceDIte] at this
        simp only [iteration, hj, ↓reduceDIte]; exact ⟨this, nofun⟩
  obtain ⟨⟨h₁, h₂⟩, -⟩ := inv limit
  rw [bounded]
  generalize limit.repeat iteration _ = s at *
  obtain ⟨ctx, â, j⟩ := s
  have len := congrArg List.length h₂
  simp only [List.length_take, Vector.length_toList] at len h₁ h₂ ⊢
  split
  · rw [if_yes (by omega)]
  · rw [if_no (by omega), eq_comm, SampleNTT_eq_some]
    rw [List.take_of_length_le (by simp; omega)] at h₂
    exact ⟨limit, h₂ ▸ List.take_prefix ..⟩
end

/-! ## The number-theoretic transform -/

/-- Entry `x`, and 0 beyond the end. -/
def entry (f : Vector (Z q) 256) (x : Nat) : Z q := f[x]?.getD 0

theorem entry_eq (f : Vector (Z q) 256) (x : Nat) (h : x < 256) : entry f x = f[x] := by simp [entry, h]

theorem entry_set (f : Vector (Z q) 256) (j v h x) : entry (f.set j v h) x = if x = j then v else entry f x := by
  simp only [entry, Vector.getElem?_set]; grind

/-- The entries `x` and `x + len` in block `b` of `2 ⋅ len` entries are replaced by `lo b` and `hi b` of them. -/
def layer (len : Nat) (lo hi : Nat → Z q → Z q → Z q) (f : Vector (Z q) 256) : Vector (Z q) 256 :=
  .ofFn fun x => if x % (2 * len) < len then lo (x / (2 * len)) (entry f x) (entry f (x + len))
    else hi (x / (2 * len)) (entry f (x - len)) (entry f x)

/-- Steps 7 to 11 of Algorithms 9 and 10, for any butterfly `(lo, hi)`. -/
theorem foldl_within {len start : Nat} (lo hi : Z q → Z q → Z q) (g : Vector (Z q) 256) {h}
    (step : Vector (Z q) 256 → {j // j ∈ loop start (· < start + len) (· + 1) (start + len - ·) (fun _ => True) h} → _)
    (hstep : ∀ g j x, entry (step g j) x = if x = j.val then lo (entry g j) (entry g (j + len))
      else if x = j + len then hi (entry g j) (entry g (j + len)) else entry g x) (x : Nat) :
    entry ((loop start (· < start + len) (· + 1) (start + len - ·) (fun _ => True) h).attach.foldl step g) x =
      if start ≤ x ∧ x < start + len then lo (entry g x) (entry g (x + len))
      else if start + len ≤ x ∧ x < start + 2 * len then hi (entry g (x - len)) (entry g x) else entry g x := by
  obtain ⟨e, -, he, h₁, h₂⟩ := foldl_loop (x := g) (f := step)
    (fun j g' => (start ≤ j ∧ j ≤ start + len) ∧ ∀ x, entry g' x =
      if start ≤ x ∧ x < j then lo (entry g x) (entry g (x + len))
      else if start + len ≤ x ∧ x < j + len then hi (entry g (x - len)) (entry g x) else entry g x)
    (by grind) (by
      rintro ⟨j, hj⟩ g' ⟨h₁, h₂⟩
      have : j < start + len := (loop_cond hj).2
      exact ⟨by grind, fun x => by simp only [hstep, h₂]; grind⟩)
  grind

/-- Steps 4 to 12, for any counter `i`. -/
theorem foldl_starts {ι : Type} {len} (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) (lo hi : ι → Z q → Z q → Z q)
    (next : ι → ι) (i : Nat → ι) (hi' : ∀ b < 128 / len, i (b + 1) = next (i b))
    (f : Vector (Z q) 256) (step : Vector (Z q) 256 × ι → {start // start ∈ _} → Vector (Z q) 256)
    (hstep : ∀ s start x, entry (step s start) x =
      if start.val ≤ x ∧ x < start + len then lo s.2 (entry s.1 x) (entry s.1 (x + len))
      else if start + len ≤ x ∧ x < start + 2 * len then hi s.2 (entry s.1 (x - len)) (entry s.1 x) else entry s.1 x) :
    (loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl)).attach.foldl
      (fun s start => (step s start, next s.2)) (f, i 0) =
      (layer len (lo <| i ·) (hi <| i ·) f, i (128 / len)) := by
  have pos : 0 < 2 * len := by grind
  obtain ⟨e, ⟨b, rfl⟩, he, hb, h₁, h₂⟩ := foldl_loop (x := (f, i 0)) (f := fun s start => (step s start, next s.2))
    (fun start s => start ≤ 256 ∧ s.2 = i (start / (2 * len)) ∧ ∀ x < 256, entry s.1 x =
      if x < start then entry (layer len (lo <| i ·) (hi <| i ·) f) x else entry f x) (by simp) (by
    rintro ⟨start, hs⟩ ⟨g, _⟩ ⟨-, rfl, hg⟩
    have fits := butterfly_lt hl (loop_cond hs :) (show start + len - 1 < start + len by omega)
    obtain ⟨b, rfl⟩ := (loop_cond hs).1
    have div : 2 * len * b / (2 * len) = b := Nat.mul_div_cancel_left _ pos
    dsimp only at *
    refine ⟨by omega, by rw [Nat.add_div_right _ pos, div, hi' b (by grind)], fun x hx => ?_⟩
    simp only [div, hstep]
    by_cases hb : 2 * len * b ≤ x ∧ x < 2 * len * b + 2 * len
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb.1
      have hr : r < 2 * len := by omega
      rw [entry_eq (layer ..) _ hx, layer, Vector.getElem_ofFn]
      simp only [Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
      grind
    · grind)
  obtain rfl : b = 128 / len := by grind
  refine Prod.ext (Vector.ext fun x hx => ?_) (by rw [h₁, Nat.mul_div_cancel_left _ pos])
  rw [← entry_eq, ← entry_eq, h₂ x hx]; grind

/-- `ζ^BitRev7(i) mod q`. -/
def zeta (i : Nat) : Z q := ζ ^ BitRev7 (Fin.ofNat 128 i) mod q

/-- One pass of the loop at step 3 of Algorithm 9. -/
def forward (f : Vector (Z q) 256) (len : Nat) :=
  layer len (fun b x y => x + zeta (128 / len + b) * y) (fun b x y => x - zeta (128 / len + b) * y) f

/-- One pass of the loop at step 3 of Algorithm 10. -/
def backward (f : Vector (Z q) 256) (len : Nat) :=
  layer len (fun _ x y => x + y) (fun b x y => zeta (256 / len - 1 - b) * (y - x)) f

theorem NTT_eq (f : Rq) : NTT f = [128, 64, 32, 16, 8, 4, 2].foldl forward f := by
  simp only [NTT, List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (?_ : ∀ F : Rq × Fin 128 → {len : Nat // len ∈ _} → Rq × Fin 128, (∀ s len, s.2 = .ofNat 128 (128 / len.val) →
    F s len = (forward s.1 len, .ofNat 128 (256 / len.val))) → (List.foldl F (f, 1) (List.attach _)).1 = _) _
    fun s len hs => ?_
  · intro F hF
    obtain ⟨e, h₁, h₂, h₃⟩ := foldl_loop (x := (f, (1 : Fin 128))) (f := F) (fun len s => s =
      (([128, 64, 32, 16, 8, 4, 2].filter (· > len)).foldl forward f, .ofNat 128 (128 / len))) rfl (by
      rintro ⟨len, hl⟩ _ rfl
      rw [hF _ _ rfl]
      have : len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128 := by
        have := loop_cond hl; simp at this; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    obtain rfl : e = 1 := by simp at h₁; omega
    simp [h₃]
  · obtain ⟨len, hl⟩ := len
    have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at this ⊢; omega
    rw [hs]
    refine (foldl_starts hl (fun i x y => x + (ζ ^ BitRev7 i mod q) * y) (fun i x y => x - (ζ ^ BitRev7 i mod q) * y)
      (· + 1) (fun b => .ofNat 128 (128 / len + b)) (fun b _ => by ext; simp [Fin.val_add]; omega) s.1 _
      fun s start => foldl_within (fun x y => x + (ζ ^ BitRev7 s.2 mod q) * y) (fun x y => x - (ζ ^ BitRev7 s.2 mod q) * y)
        _ _ fun g j x => ?_).trans (Prod.ext (by unfold forward zeta; rfl) (by
          simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    have : 0 < len := by simp at hl; omega
    simp only [← entry_eq, entry_set]; grind

theorem NTTinv_eq (f : Tq) : NTTinv f = (3303 : Z q) • [2, 4, 8, 16, 32, 64, 128].foldl backward f := by
  simp only [NTTinv, List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine congrArg _ ((?_ : ∀ F : Rq × Fin 128 → {len : Nat // len ∈ _} → Rq × Fin 128,
    (∀ s len, s.2 = .ofNat 128 (256 / len.val - 1) → F s len = (backward s.1 len, .ofNat 128 (128 / len.val - 1))) →
    (List.foldl F (f, 127) (List.attach _)).1 = _) _ fun s len hs => ?_)
  · intro F hF
    obtain ⟨e, h₁, h₂, h₃⟩ := foldl_loop (x := (f, (127 : Fin 128))) (f := F) (fun len s => s =
      (([2, 4, 8, 16, 32, 64, 128].filter (· < len)).foldl backward f, .ofNat 128 (256 / len - 1))) rfl (by
      rintro ⟨len, hl⟩ _ rfl
      rw [hF _ _ rfl]
      have : len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128 := by
        have := loop_cond hl; simp at this; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    obtain rfl : e = 256 := by simp at h₁; omega
    simp [h₃]
  · obtain ⟨len, hl⟩ := len
    have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at this ⊢; omega
    rw [hs]
    refine (foldl_starts hl (fun _ x y => x + y) (fun i x y => (ζ ^ BitRev7 i mod q) * (y - x))
      (· - 1) (fun b => .ofNat 128 (256 / len - 1 - b)) (fun b _ => by ext; simp [Fin.val_sub]; grind) s.1 _
      fun s start => foldl_within (fun x y => x + y) (fun x y => (ζ ^ BitRev7 s.2 mod q) * (y - x))
        _ _ fun g j x => ?_).trans (Prod.ext (by unfold backward zeta; rfl) (by
          simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    have : 0 < len := by simp at hl; omega
    simp only [← entry_eq, entry_set]; grind

/-- `ζ^(2 BitRev7(i) + 1) mod q`. -/
def gamma (i : Fin 128) : Z q := ζ ^ (2 * BitRev7 i + 1) mod q

theorem getElem_MultiplyNTTs (f g : Tq) (i : Fin 128) :
    ((f ×T g)[2 * i.val], (f ×T g)[2 * i.val + 1]) =
      BaseCaseMultiply f[2 * i.val] f[2 * i.val + 1] g[2 * i.val] g[2 * i.val + 1] (gamma i) := by
  simp only [MultiplyNTTs, List.forIn_pure_yield_eq_foldl]
  refine foldl_finRange (fun t (h : Tq) => ∀ i : Fin 128, i < t → (h[2 * i.val], h[2 * i.val + 1]) =
    BaseCaseMultiply f[2 * i.val] f[2 * i.val + 1] g[2 * i.val] g[2 * i.val + 1] (gamma i))
    (by simp) (fun t h ih i hi => ?_) i i.isLt
  by_cases e : i = t
  · subst e; simp [gamma]
  · rw [← ih i (by omega)]; simp only [Vector.getElem_set]; grind

/-- Appendix A, the first array, laid out as printed. -/
def zetas : List Nat := [
      1, 1729, 2580, 3289, 2642,  630, 1897,  848,
   1062, 1919,  193,  797, 2786, 3260,  569, 1746,
    296, 2447, 1339, 1476, 3046,   56, 2240, 1333,
   1426, 2094,  535, 2882, 2393, 2879, 1974,  821,
    289,  331, 3253, 1756, 1197, 2304, 2277, 2055,
    650, 1977, 2513,  632, 2865,   33, 1320, 1915,
   2319, 1435,  807,  452, 1438, 2868, 1534, 2402,
   2647, 2617, 1481,  648, 2474, 3110, 1227,  910,
     17, 2761,  583, 2649, 1637,  723, 2288, 1100,
   1409, 2662, 3281,  233,  756, 2156, 3015, 3050,
   1703, 1651, 2789, 1789, 1847,  952, 1461, 2687,
    939, 2308, 2437, 2388,  733, 2337,  268,  641,
   1584, 2298, 2037, 3220,  375, 2549, 2090, 1645,
   1063,  319, 2773,  757, 2099,  561, 2466, 2594,
   2804, 1092,  403, 1026, 1143, 2150, 2775,  886,
   1722, 1212, 1874, 1029, 2110, 2935,  885, 2154]

/-- Appendix A, the second array. -/
def gammas : List Int := [
     17,  -17, 2761,-2761,  583, -583, 2649,-2649,
   1637,-1637,  723, -723, 2288,-2288, 1100,-1100,
   1409,-1409, 2662,-2662, 3281,-3281,  233, -233,
    756, -756, 2156,-2156, 3015,-3015, 3050,-3050,
   1703,-1703, 1651,-1651, 2789,-2789, 1789,-1789,
   1847,-1847,  952, -952, 1461,-1461, 2687,-2687,
    939, -939, 2308,-2308, 2437,-2437, 2388,-2388,
    733, -733, 2337,-2337,  268, -268,  641, -641,
   1584,-1584, 2298,-2298, 2037,-2037, 3220,-3220,
    375, -375, 2549,-2549, 2090,-2090, 1645,-1645,
   1063,-1063,  319, -319, 2773,-2773,  757, -757,
   2099,-2099,  561, -561, 2466,-2466, 2594,-2594,
   2804,-2804, 1092,-1092,  403, -403, 1026,-1026,
   1143,-1143, 2150,-2150, 2775,-2775,  886, -886,
   1722,-1722, 1212,-1212, 1874,-1874, 1029,-1029,
   2110,-2110, 2935,-2935,  885, -885, 2154,-2154]

theorem zetas_eq : zetas = (List.range 128).map fun i => (zeta i).val := by decide +kernel

theorem gammas_eq : gammas.map (· mod q) = (List.finRange 128).map gamma := by decide +kernel

/-! ## K-PKE -/

/-- A loop in which step `i` sets entry `i` to a value with the property `R i`. -/
private theorem forIn_set {α β : Type} {n : Nat} (get : β → Fin n → α) (f : Fin n → β → Option β)
    (R : Fin n → α → Prop) (hf : ∀ i x y, f i x = some y → R i (get y i) ∧ ∀ j, j ≠ i → get y j = get x j)
    (x y : β) (h : (forIn (List.finRange n) x fun i x => .yield <$> f i x) = some y) (i) : R i (get y i) := by
  have (l : List (Fin n)) (nodup : l.Nodup) (x) (h : (forIn l x fun i x => .yield <$> f i x) = some y) :
      (∀ i ∈ l, R i (get y i)) ∧ ∀ i, i ∉ l → get y i = get x i := by
    induction l generalizing x with
    | nil => simp_all
    | cons a l ih =>
      cases e : f a x with
      | none => simp [e] at h
      | some x' => have := ih (by grind) x' (by simpa [e] using h); have := hf _ _ _ e; grind
  exact (this _ (List.nodup_finRange n) x h).1 i (List.mem_finRange i)

private theorem forIn_keeps {ι β : Type} (l : List ι) (f : ι → β → Option β) (R : β → β → Prop) (refl : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) (hf : ∀ i x y, f i x = some y → R x y) (x y)
    (h : (forIn l x fun i x => .yield <$> f i x) = some y) : R x y := by
  induction l generalizing x with
  | nil => simp_all
  | cons a l ih =>
    cases e : f a x with
    | none => simp [e] at h
    | some x' => exact trans _ _ _ (hf _ _ _ e) (ih x' (by simpa [e] using h))

private theorem forIn_ends {ι β : Type} (l : List ι) (f : ι → β → Option β) (hf : ∀ i x, (f i x).isSome) (x) :
    (forIn l x fun i x => .yield <$> f i x).isSome := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (hf a x); simpa [e] using ih y

private theorem foldl_counter {α : Type} {k : Nat} (g : Byte → α) (v : Vector α k) (N : Nat) :
    (List.finRange k).foldl (fun (s : Vector α k × Byte) (i : Fin k) => (s.1.set i (g s.2), s.2 + 1)) (v, .ofNat 8 N) =
      (.ofFn fun i => g (.ofNat 8 (N + i)), .ofNat 8 (N + k)) := by
  have := foldl_finRange (σ := Vector α k × Byte) (n := k) (s := (v, BitVec.ofNat 8 N)) (f := fun s i => (s.1.set i (g s.2), s.2 + 1))
    (fun t (s : Vector α k × Byte) => s.2 = .ofNat 8 (N + t) ∧ ∀ i (h : i < k), i < t → s.1[i] = g (.ofNat 8 (N + i)))
    (by simp) fun t s ⟨h₁, h₂⟩ => ⟨by rw [h₁, ← Nat.add_assoc, BitVec.ofNat_add (N + t)]; rfl, fun i h _ => by
      rw [Vector.getElem_set]; grind⟩
  exact Prod.ext (Vector.ext fun i h => by simpa using this.2 i h h) this.1

variable [P : ParameterSet] [F : Fips202.Functions]

/-- `Â` is the matrix that is sampled from the seed `ρ`. -/
def Expands (ρ : 𝔹 32) (Â : Vector (Vector Tq k) k) : Prop :=
  ∀ i j : Fin k, SampleNTT (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]) = some Â[i][j]

/-- Steps 3 to 7 of Algorithm 13, and steps 4 to 8 of Algorithm 14. -/
def expand (ρ : 𝔹 32) : IfEnds (Vector (Vector Tq k) k) :=
  forIn (List.finRange k) 0 fun (i : Fin k) Â => .yield <$> forIn (List.finRange k) Â fun (j : Fin k) Â => .yield <$>
    (fun a => Â.set i (Â[i].set j a)) <$> SampleNTT (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i])

theorem expand_eq_some (ρ Â) : expand ρ = some Â ↔ Expands ρ Â := by
  have sound (Â) (h : expand ρ = some Â) : Expands ρ Â := fun i j => by
    refine forIn_set (fun (A : Vector (Vector Tq k) k) i => A[i]) _
      (fun i (row : Vector Tq k) => ∀ j : Fin k, SampleNTT (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]) = some row[j])
      (fun i A A' h => ⟨?_, ?_⟩) _ _ h i j
    · refine forIn_set (fun (A : Vector (Vector Tq k) k) j => A[i][j]) _
        (fun j a => SampleNTT (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]) = some a) (fun j A A' h => ?_) _ _ h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨by simpa using ha, fun j' hj => by simp [Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hj).symm]⟩
    · refine forIn_keeps _ _ (fun (A A' : Vector (Vector Tq k) k) => ∀ j, j ≠ i → A'[j] = A[j]) (by simp) (by grind)
        (fun j A A' h => ?_) _ _ h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fun j' hj => by simp [Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hj).symm]
  refine ⟨sound Â, fun h => ?_⟩
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (show (expand ρ).isSome from
    forIn_ends _ _ (fun i _ => forIn_ends _ _ (fun j _ => by simp [h i j]) _) _)
  rw [hA]; congr 1; ext1 i hi; ext1 j hj
  exact Option.some.inj ((sound A hA ⟨i, hi⟩ ⟨j, hj⟩).symm.trans (h ..))

omit P in
/-- The polynomial that is sampled from the seed `σ` when the counter is `N`. -/
def noise (η : Nat) (σ : 𝔹 32) (N : Nat) : Rq := SamplePolyCBD η (PRF η σ (.ofNat 8 N))

omit P F in
theorem byte_eq (x h) : byte x h = .ofNat 8 x := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt h).symm

omit P in
private theorem foldl_noise {k : Nat} (η σ) (v : Vector Rq k) (N : Nat) : (List.finRange k).foldl
    (fun (s : Vector Rq k × Byte) (i : Fin k) => (s.1.set i (SamplePolyCBD η (PRF η σ s.2)), s.2 + 1)) (v, .ofNat 8 N) =
      (.ofFn fun i => noise η σ (N + i), .ofNat 8 (N + k)) :=
  foldl_counter (fun N => SamplePolyCBD η (PRF η σ N)) v N

theorem KeyGen_eq (d : 𝔹 32) : K_PKE.KeyGen d =
    let (ρ, σ) := G (d ++ [BitVec.ofNat 8 k])
    (expand ρ).map fun Â =>
      let ŝ : Vector Tq k := .ofFn fun i => NTT (noise η₁ σ i)
      let ê : Vector Tq k := .ofFn fun i => NTT (noise η₁ σ (k + i))
      (ByteEncode.vec 12 (mulVec Â ŝ + ê) ++ ρ, ByteEncode.vec 12 ŝ) := by
  simp only [K_PKE.KeyGen, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, byte_eq,
    show (0 : Byte) = .ofNat 8 0 from rfl, foldl_noise]
  simp [expand, noise, Vector.map_ofFn, Function.comp_def]

theorem Encrypt_eq (ek : 𝔹 (384 * k + 32)) (m r : 𝔹 32) : K_PKE.Encrypt ek m r =
    (expand (slice ek (384 * k) (384 * k + 32))).map fun Â =>
      let th : Vector Tq k := ByteDecode.vec 12 (slice ek 0 (384 * k))
      let ŷ : Vector Tq k := .ofFn fun i => NTT (noise η₁ r i)
      let u := (transposeMulVec Â ŷ).map NTTinv + .ofFn fun i => noise η₂ r (k + i)
      let v := NTTinv (dot th ŷ) + noise η₂ r (2 * k) + (ByteDecode 1 m).map (Decompress 1)
      (ByteEncode.vec du (u.map (·.map (Compress du))) ++ ByteEncode dv (v.map (Compress dv))).cast (by bound) := by
  simp only [K_PKE.Encrypt, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, byte_eq,
    show (0 : Byte) = .ofNat 8 0 from rfl, foldl_noise]
  simp [expand, noise, Vector.map_ofFn, Function.comp_def, Nat.two_mul]

/-- The difference between `w` at step 6 of Algorithm 15 and `μ` at step 20 of Algorithm 14, where `Â` and `σ` are
the matrix and the seed of key generation. It is `eᵀy + e₂ + c_v - sᵀ(e₁ + c_u)`, where `c_u` and `c_v` are what
compression adds to `u` and `v`. -/
def error (Â : Vector (Vector Tq k) k) (σ m r : 𝔹 32) : Rq :=
  let ŝ : Vector Tq k := .ofFn fun i => NTT (noise η₁ σ i)
  let ê : Vector Tq k := .ofFn fun i => NTT (noise η₁ σ (k + i))
  let ŷ : Vector Tq k := .ofFn fun i => NTT (noise η₁ r i)
  let e₁ : Vector Rq k := .ofFn fun i => noise η₂ r (k + i)
  let e₂ := noise η₂ r (2 * k)
  let u := (transposeMulVec Â ŷ).map NTTinv + e₁
  let v := NTTinv (dot (mulVec Â ŝ + ê) ŷ) + e₂ + (ByteDecode 1 m).map (Decompress 1)
  let cu := u.map (·.map fun x => Decompress du (Compress du x)) - u
  let cv := v.map (fun x => Decompress dv (Compress dv x)) - v
  NTTinv (dot ê ŷ) + e₂ + cv - NTTinv (dot ŝ ((e₁ + cu).map NTT))

/-! ## ML-KEM -/

omit P F in
private theorem first_toList {α n} (x : Vector α n) (h) : first n x.toList h = x := by ext1; simp

omit P F in
theorem slice_append {α m n} (x : Vector α m) (y : Vector α n) :
    slice (x ++ y) 0 m = x ∧ slice (x ++ y) m (m + n) = y := by
  constructor <;> ext1 <;> simp [*]

omit F in
theorem piece_le (j : Fin k) : 384 * j + 32 * 12 = 384 * (j.val + 1) ∧ 384 * (j.val + 1) ≤ 384 * k + 32 := by
  have := j.isLt; omega

omit F in
/-- The modulus check passes if and only if every encoded integer is below `q`. -/
theorem EncapsulationKeyCheck_eq_some (B : Bytes) (ek : 𝔹 (384 * k + 32)) : EncapsulationKeyCheck B = some ek ↔
    B = ek.toList ∧ ∀ (j : Fin k) i,
      segment 12 (slice ek (384 * j) (384 * (j + 1)) (piece_le j)) i < q := by
  have (ek : 𝔹 (384 * k + 32)) : ByteEncode.vec 12 (ByteDecode.vec 12 (k := k) (slice ek 0 (384 * k) (by simp))) =
      slice ek 0 (384 * k) (by simp) ↔ ∀ (j : Fin k) i,
      segment 12 (slice ek (384 * j) (384 * (j + 1)) (piece_le j)) i < q := by
    rw [ByteEncode_ByteDecode_vec_iff]
    refine forall_congr' fun j => forall_congr' fun i => ?_
    rw [show slice (slice ek 0 (384 * k) (by simp) : 𝔹 (32 * 12 * k)) _ _ _ =
      slice ek (384 * j) (384 * (j + 1)) (piece_le j) by ext1; simp]
  simp only [EncapsulationKeyCheck, ne_eq, this]
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    obtain rfl := Option.some.inj h
    exact ⟨(List.take_of_length_le (by omega)).symm, Classical.not_not.1 ‹_›⟩
  · rintro ⟨rfl, h⟩
    simp [first_toList, h]

omit F in
private theorem slice_dk (a : 𝔹 (384 * k)) (b : 𝔹 (384 * k + 32)) (c d : 𝔹 32) (h) :
    let dk : 𝔹 (768 * k + 96) := (a ++ b ++ c ++ d).cast h
    slice dk 0 (384 * k) = a ∧ slice dk (384 * k) (768 * k + 32) = b ∧
      slice dk (768 * k + 32) (768 * k + 64) = c ∧ slice dk (768 * k + 64) (768 * k + 96) = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext1 <;> simp only [getElem_slice, Vector.getElem_cast, Vector.getElem_append] <;> grind

/-- Generated keys pass the checks of 7.2 and 7.3. -/
theorem KeyGen_checks {d z ek dk} (h : ML_KEM.KeyGen_internal d z = some (ek, dk)) :
    EncapsulationKeyCheck ek = some ek ∧ DecapsulationKeyCheck dk = some dk := by
  simp only [ML_KEM.KeyGen_internal, KeyGen_eq, bind_pure_comp, Option.map_eq_map, Option.map_map,
    Option.map_eq_some_iff, Function.comp, Prod.mk.injEq] at h
  obtain ⟨Â, -, hek, hdk⟩ := h
  rw [hek] at hdk
  constructor
  · simp only [EncapsulationKeyCheck, first_toList]
    simp [← hek, slice_append, ByteDecode_ByteEncode_vec]
  · simp only [DecapsulationKeyCheck, first_toList]
    simp only [← hdk, slice_dk]; simp

/-- The hash check passes if and only if `dk` holds the hash of the encapsulation key that it holds. -/
theorem DecapsulationKeyCheck_eq_some (B : Bytes) (dk : 𝔹 (768 * k + 96)) : DecapsulationKeyCheck B = some dk ↔
    B = dk.toList ∧ H (slice dk (384 * k) (768 * k + 32) : 𝔹 (384 * k + 32)) = slice dk (768 * k + 32) (768 * k + 64) := by
  simp only [DecapsulationKeyCheck]
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    obtain rfl := Option.some.inj h
    exact ⟨(List.take_of_length_le (by omega)).symm, Classical.not_not.1 ‹_›⟩
  · rintro ⟨rfl, h⟩
    simp [first_toList, h]

/-- What a check returns meets the precondition of Algorithm 20 or 21. -/
theorem checked {B : Bytes} : (∀ {ek}, EncapsulationKeyCheck B = some ek → EncapsulationKeyCheck ek = some ek) ∧
    ∀ {dk}, DecapsulationKeyCheck B = some dk → DecapsulationKeyCheck dk = some dk :=
  ⟨fun h => ((EncapsulationKeyCheck_eq_some ..).1 h).1 ▸ h, fun h => ((DecapsulationKeyCheck_eq_some ..).1 h).1 ▸ h⟩

omit F in
theorem CiphertextCheck_eq_some (B : Bytes) (c : 𝔹 (32 * (du * k + dv))) : CiphertextCheck B = some c ↔ B = c.toList := by
  simp only [CiphertextCheck]
  constructor
  · intro h
    split at h; · cases h
    obtain rfl := Option.some.inj h
    exact (List.take_of_length_le (by omega)).symm
  · rintro rfl
    simp [first_toList]

/-- Steps 2 to 8 of Algorithm 14 recover `t̂` and `Â` of key generation. -/
theorem Encrypt_recovers {d ek dk} (h : K_PKE.KeyGen d = some (ek, dk)) :
    let (ρ, σ) := G (d ++ [BitVec.ofNat 8 k])
    slice ek (384 * k) (384 * k + 32) = ρ ∧ ∃ Â, Expands ρ Â ∧ ByteDecode.vec 12 (slice ek 0 (384 * k)) =
      mulVec Â (.ofFn fun i => NTT (noise η₁ σ i)) + .ofFn fun i => NTT (noise η₁ σ (k + i)) := by
  simp only [KeyGen_eq, Option.map_eq_some_iff, Prod.mk.injEq, expand_eq_some] at h
  obtain ⟨Â, h, rfl, -⟩ := h
  exact ⟨(slice_append ..).2, Â, h, by simp only [slice_append, ByteDecode_ByteEncode_vec]; rfl⟩

theorem KeyGen_internal_parts {d z ek dk} (h : ML_KEM.KeyGen_internal d z = some (ek, dk)) :
    K_PKE.KeyGen d = some (ek, slice dk 0 (384 * k)) := by
  simp only [ML_KEM.KeyGen_internal, bind_pure_comp, Option.map_eq_map, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨ek, dkPKE⟩, h, rfl, rfl⟩ := h
  simp only [slice_dk, h]

/-- Decapsulation gives the encapsulated key whenever decryption gives back `m`. -/
theorem Decaps_Encaps {d z m ek dk K c} (hk : ML_KEM.KeyGen_internal d z = some (ek, dk))
    (he : ML_KEM.Encaps_internal ek m = some (K, c)) (hd : K_PKE.Decrypt (slice dk 0 (384 * k)) c = m) :
    ML_KEM.Decaps_internal dk c = some K := by
  simp only [ML_KEM.KeyGen_internal, ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map, Option.map_eq_some_iff,
    Prod.mk.injEq] at hk he
  obtain ⟨⟨ek, dkPKE⟩, -, rfl, rfl⟩ := hk
  obtain ⟨c, he, rfl, rfl⟩ := he
  simp only [slice_dk] at hd
  simp only [ML_KEM.Decaps_internal, slice_dk, hd, he]; simp

/-- If key generation ends, then encapsulation and decapsulation with its keys end, and give no `⊥`. -/
theorem never_fails {d z ek dk} (hk : ML_KEM.KeyGen (some d) (some z) = some (some (ek, dk))) :
    ∃ h : EncapsulationKeyCheck ek = some ek ∧ DecapsulationKeyCheck dk = some dk,
      (∀ m, ∃ out, ML_KEM.Encaps ek (some m) h.1 = some (some out)) ∧ ∀ c, ∃ K', ML_KEM.Decaps dk c h.2 = some K' := by
  replace hk : ML_KEM.KeyGen_internal d z = some (ek, dk) := by
    simpa [ML_KEM.KeyGen, Option.bind_eq_some_iff] using hk
  refine ⟨KeyGen_checks hk, ?_⟩
  simp only [ML_KEM.KeyGen_internal, KeyGen_eq, bind_pure_comp, Option.map_eq_map, Option.map_map,
    Option.map_eq_some_iff, Function.comp, Prod.mk.injEq] at hk
  obtain ⟨Â, h, hek, hdk⟩ := hk
  rw [hek] at hdk
  have (m r : 𝔹 32) : ∃ c, K_PKE.Encrypt ek m r = some c := by simp [Encrypt_eq, ← hek, slice_append, h]
  refine ⟨fun m => ?_, fun c => ?_⟩
  · obtain ⟨c, hc⟩ := this m (G (m ++ H ek)).2
    simp [ML_KEM.Encaps, ML_KEM.Encaps_internal, hc]
  · simp only [ML_KEM.Decaps, ML_KEM.Decaps_internal, ← hdk, slice_dk]
    obtain ⟨c', hc⟩ := this _ (G (K_PKE.Decrypt _ c ++ H ek)).2
    rw [hc]; simp only [Option.bind_eq_bind, Option.bind_some]; split <;> simp

/-- `⊥` is returned if and only if the generator fails. -/
theorem fails_iff (d z m : RBG 32) (ek h) : (ML_KEM.KeyGen d z = some none ↔ d = none ∨ z = none) ∧
    (ML_KEM.Encaps ek m h = some none ↔ m = none) := by
  cases d <;> cases z <;> cases m <;> simp [ML_KEM.KeyGen, ML_KEM.Encaps, Option.bind_eq_some_iff]

/-- The key pair check passes if and only if its four steps do. -/
theorem KeyPairCheck_eq_some (ek dk : Bytes) (seed m ek' dk') :
    KeyPairCheck ek dk seed m = some (some (ek', dk')) ↔
      (∀ d z, seed = some (d, z) → ML_KEM.KeyGen_internal d z = some (ek', dk')) ∧
      EncapsulationKeyCheck ek = some ek' ∧ DecapsulationKeyCheck dk = some dk' ∧
      ∃ K c, ML_KEM.Encaps_internal ek' m = some (K, c) ∧ ML_KEM.Decaps_internal dk' c = some K := by
  have e (h : _) := ((EncapsulationKeyCheck_eq_some ek ek').1 h).1
  have d (h : _) := ((DecapsulationKeyCheck_eq_some dk dk').1 h).1
  have ite (c : Prop) [Decidable c] (a b : IfEnds (Option (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96)))) (x) :
      (if c then a else b) = x ↔ c ∧ a = x ∨ ¬ c ∧ b = x := by split <;> simp [*]
  unfold KeyPairCheck
  cases he : EncapsulationKeyCheck ek <;> cases hd : DecapsulationKeyCheck dk <;> rcases seed with _ | ⟨d, z⟩ <;>
    simp [Option.bind_eq_some_iff, ite] <;> grind [Vector.toList_inj]

end Standards.Fips203
