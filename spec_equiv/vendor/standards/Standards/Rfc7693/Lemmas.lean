import Standards.Basic.Lemmas
import Standards.Rfc7693

/-! What RFC 7693 asserts of its operations, and its loops in closed form, without Mathlib. -/
namespace Standards.Rfc7693

/-! ## Words and constants -/

theorem rotr_eq_rotateRight {w : Nat} (x : BitVec w) (n : Nat) (h) : rotr x n h = x.rotateRight n := by
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt h]
  ext i hi
  simp only [rotr, BitVec.rotateRightAux, BitVec.getElem_xor, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft]
  by_cases c : i < w - n
  · simp [c]
  · simp [BitVec.getLsbD_of_ge x (n + i) (by omega)]

/-- The shifts and the addition of words, in the integers. -/
theorem toNat_operators {w : Nat} (x y : BitVec w) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n ∧
    (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ w ∧ (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  ⟨Nat.shiftRight_eq_div_pow .., by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq], BitVec.toNat_add ..⟩

theorem SIGMA_perm : ∀ i : Fin 10, SIGMA[i].toList.Perm (List.finRange 16) := by decide +kernel

variable [V : Flavor]

theorem sizes : (w = 64 ∧ bb = 128 ∨ w = 32 ∧ bb = 64) ∧ hashBytes ≤ w ∧ keyBytes ≤ w := by
  have := V.range; simp at this; omega

/-- Rounds 10 and 11 use `SIGMA[0]` and `SIGMA[1]`. -/
theorem round_ten (v m : Vector Word 16) : round v m 10 = round v m 0 ∧ round v m 11 = round v m 1 := ⟨rfl, rfl⟩

theorem getElem_bytes {n : Nat} (v : Vector Word n) (i : Nat) (h : i < n * (w / 8)) :
    (bytes v)[i] = (v[i / (w / 8)]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) >>> (8 * (i % (w / 8)))).setWidth 8 := by
  simp only [bytes, Vector.getElem_flatten, Vector.getElem_map, bytesLE, Vector.getElem_ofFn]
  ext; simp

omit V in
theorem testBit_natOfBytesLE (X : Bytes) (i : Nat) :
    (natOfBytesLE X).testBit i = (X[i / 8]?.getD 0).getLsbD (i % 8) := by
  induction X generalizing i with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    rw [show natOfBytesLE (b :: X) = 2 ^ 8 * natOfBytesLE X + b.toNat from Nat.add_comm ..,
      Nat.testBit_two_pow_mul_add _ b.isLt]
    split
    · simp [show i / 8 = 0 by omega, show i % 8 = i by omega, BitVec.testBit_toNat]
    · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]; rfl

/-- Words are read from bytes and written to bytes in the same order. -/
theorem bytes_words (x : Vector Byte bb) : (bytes (words x)).toList = x.toList := by
  have := sizes
  refine List.ext_getElem (by simp; omega) fun i h h' => ?_
  simp at h'
  have := Nat.mod_lt i (show 0 < w / 8 by omega)
  rw [Vector.getElem_toList, getElem_bytes]
  ext j hj
  simp [words, word, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBytesLE, show 8 * (i % (w / 8)) + j < w by omega,
    show (8 * (i % (w / 8)) + j) / 8 = i % (w / 8) by omega, show (8 * (i % (w / 8)) + j) % 8 = j by omega,
    Nat.div_add_mod, *]
  rfl

/-- The state before the first block, for a key of `kk` bytes and a digest of `nn`. -/
def initial (kk nn : Nat) : Vector Word 8 :=
  IV.set 0 (IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat w kk <<< 8) ^^^ .ofNat w nn)

theorem initial_word (kk nn : Nat) :
    initial kk nn = IV.set 0 (IV[0] ^^^ .ofNat w (0x01010000 ^^^ (kk <<< 8) ^^^ nn)) := by
  rw [initial, BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc (Nat.cast _)]
  congr 2; ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft,
    Nat.testBit_xor, Nat.testBit_shiftLeft, BitVec.natCast_eq_ofNat, hi, show i - 8 < w by omega]
  by_cases c : 8 ≤ i <;> simp [c, ← Nat.not_le]

/-- The state starts as the exclusive or of `IV` and the parameter block. -/
theorem initial_eq (kk nn : Byte) : initial kk.toNat nn.toNat = .zipWith (· ^^^ ·) IV (p kk nn) := by
  have : 0x01010000 ^^^ (kk.toNat <<< 8) ^^^ nn.toNat = natOfBytesLE [nn, kk, 0x01, 0x01] := by
    revert kk nn; decide +kernel
  rw [initial_word, this]
  refine Vector.ext fun
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => by simp [p]

/-! ## The compression function -/

omit V in
theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := List.ext_getElem (by simp) (by simp)

omit V in
/-- A loop that changes each element of an array once. -/
theorem foldl_set {α : Type} {n : Nat} (f : Fin n → α → α) (h : Vector α n) :
    (List.finRange n).foldl (fun h i => h.set i (f i h[i])) h = .ofFn fun i => f i h[i] := by
  have (k : Nat) (hk : k ≤ n) : ((List.finRange n).take k).foldl (fun h i => h.set i (f i h[i])) h =
      .ofFn fun i => if i.val < k then f i h[i] else h[i] := by
    induction k with
    | zero => ext; simp
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, ih (by omega)]
      ext i; simp [Vector.getElem_set]; grind
  simpa [List.take_of_length_le] using this n (Nat.le_refl n)

/-- The local work vector before the first round. -/
def start (h : Vector Word 8) (t : BitVec (2 * w)) (f : Bool) : Vector Word 16 :=
  let v : Vector Word 16 := h ++ IV
  let v := v.set 12 (v[12] ^^^ t.setWidth w)
  let v := v.set 13 (v[13] ^^^ (t >>> w).setWidth w)
  if f then v.set 14 (v[14] ^^^ .allOnes w) else v

theorem F_eq (h : Vector Word 8) (m : Vector Word 16) (t : BitVec (2 * w)) (f : Bool) : F h m t f =
    let v := (List.range r).foldl (round · m) (start h t f)
    .ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8] := by
  have last (v : Vector Word 16) : (List.finRange 8).foldl (fun h i => h.set i (h[i] ^^^ v[i] ^^^ v[i.val + 8])) h =
      .ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8] :=
    foldl_set (fun i x => x ^^^ v[i] ^^^ v[i.val + 8]) h
  cases f <;> simp only [F, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, last, start, Bool.false_eq_true,
    ↓reduceIte, range_eq, List.foldl_map]

/-- The two words of the offset keep its value. -/
theorem offset_words (t : BitVec (2 * w)) :
    (t.setWidth w).toNat = t.toNat % 2 ^ w ∧ ((t >>> w).setWidth w).toNat = t.toNat / 2 ^ w := by
  refine ⟨BitVec.toNat_setWidth .., ?_⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, ← Nat.two_mul]; exact t.isLt)

/-! ## Padding and the digest -/

/-- Block `i` of a string that is followed by zeros. -/
def blockAt (X : Bytes) (i : Nat) : Vector Byte bb := .ofFn fun k => X[bb * i + k]?.getD 0

theorem length_pad (X : Bytes) : (pad X).length = ceilDiv X.length bb * bb := by
  have := sizes; simp [pad, ceilDiv]; rcases this.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] <;> omega

theorem getElem?_pad (X Y : Bytes) (i : Nat) : (X ++ pad Y)[i]?.getD 0 = (X ++ Y)[i]?.getD 0 := by
  rw [pad, ← List.append_assoc, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (l := X ++ Y) (by omega), List.getElem?_replicate]; split <;> rfl

theorem getElem_blocks (key data : Bytes) (i : Nat) (h) : (blocks key data)[i]'h = blockAt (pad key ++ data) i := by
  ext k hk : 1
  simp only [blocks, blockAt, block, Vector.getElem_ofFn, getElem_first, List.getElem_drop]
  rw [← getElem?_pad, List.getElem_eq_getElem?_get, Option.get_eq_getD (fallback := 0)]
  split
  · next e => simp [List.length_eq_zero_iff.1 e.1, List.length_eq_zero_iff.1 e.2, pad, List.getElem?_replicate]; split <;> rfl
  · rfl

/-- A key, padded with zeros, is block 0. -/
theorem blocks_key (key data : Bytes) (h : 0 < key.length ∧ key.length ≤ keyBytes) :
    ((blocks key data)[0]'(dd_pos ..)).toList = key ++ .replicate (bb - key.length) 0 := by
  have := sizes
  have e : pad key = key ++ .replicate (bb - key.length) 0 := by
    simp [pad]; rcases this.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] <;> omega
  refine List.ext_getElem (by simp; omega) fun k hk hk' => ?_
  simp only [getElem_blocks, blockAt, Vector.getElem_toList, Vector.getElem_ofFn, e, Nat.mul_zero, Nat.zero_add,
    List.getElem?_append_left hk', List.getElem?_eq_getElem hk', Option.getD_some]

/-- The blocks after those of the key hold the data, followed by zeros. -/
theorem blocks_data (key data : Bytes) (i : Nat) (h) :
    (blocks key data)[ceilDiv key.length bb + i]'h = blockAt data i := by
  ext k hk : 1
  simp [getElem_blocks, blockAt, List.getElem?_append_right, length_pad, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]

/-- The state after the first `n` blocks, none of them the last. -/
def chain (h : Vector Word 8) (d : Nat → Vector Byte bb) (n : Nat) : Vector Word 8 :=
  (List.range n).foldl (fun h i => F h (words (d i)) (.ofNat _ ((i + 1) * bb)) false) h

theorem BLAKE2_eq {dd : Nat} (d : Vector (Vector Byte bb) dd) (ll kk nn : Nat) (h) (d' : Nat → Vector Byte bb)
    (e : ∀ i (hi : i < dd), d[i] = d' i) : (BLAKE2 d ll kk nn h).toList =
    (bytes (F (chain (initial kk nn) d' (dd - 1)) (words (d' (dd - 1)))
      (.ofNat _ (if kk = 0 then ll else ll + bb)) true)).toList.take nn := by
  have loop (hd : 1 < dd) (s) : (between 0 (dd - 2)).foldl (fun h (i : {i // _}) => F h (words (d' i.val))
      (.ofNat _ ((i.val + 1) * bb)) false) s = chain s d' (dd - 1) := by
    simp only [between, chain, show dd - 1 = dd - 2 + 1 by omega, range_eq, List.foldl_map, Nat.zero_add, Nat.sub_zero]
  by_cases hd : dd > 1 <;> by_cases hk : kk = 0 <;>
    simp only [BLAKE2, hd, hk, ↓reduceIte, ↓reduceDIte, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, loop,
      e, toList_first, initial]
  all_goals rw [show dd - 1 = 0 by omega]; rfl

/-- Unless there is a key and the data have nearly the greatest length, no offset is reduced. -/
theorem offsets_fit (kk ll : Nat) (hk : kk ≤ keyBytes) (h : (if kk = 0 then ll else ll + bb) < 2 ^ (2 * w)) (i : Nat)
    (hi : i + 2 ≤ dd kk ll) : (i + 1) * bb < 2 ^ (2 * w) := by
  have := sizes
  simp only [dd, ceilDiv] at hi
  rcases this.1 with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e] at * <;> split at h <;> split at hi <;> omega

end Standards.Rfc7693
