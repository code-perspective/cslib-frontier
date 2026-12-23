import Standards.Basic.Binary
import Standards.Pseudocode.Lemmas
import Standards.Rfc5297.Lemmas
import Standards.Rfc8452
import Standards.Sp80038a.Lemmas

/-! The product by shifts, the pseudocode of RFC 8452 against its words, and decryption, without Mathlib. -/
namespace Standards.Rfc8452
open Fips197 (Block get_xor)
open Rfc5116 (AEAD bytesOfBitsMsb_eq_iff)
open Pseudocode

/-! ## The field -/

/-- The irreducible polynomial without its leading term. -/
abbrev r : Element := 0xc2000000000000000000000000000001#128

/-- The second loop of the product. -/
def reduce (p : Poly) : Element :=
  ((List.finRange 127).reverse.foldl (fun p i => if p[128 + i.val] then p ^^^ irreducible <<< i.val else p) p).setWidth 128

theorem reduce_xor (p q : Poly) : reduce (p ^^^ q) = reduce p ^^^ reduce q := by
  rw [reduce, reduce, reduce, ← BitVec.setWidth_xor]
  congr 1
  induction (List.finRange 127).reverse generalizing p q with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, BitVec.getElem_xor, ite_xor, ih]

/-- Two additive maps are equal if they agree on the powers of `x`. -/
theorem additive_ext {m n : Nat} {f g : BitVec m → BitVec n} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (h : ∀ i : Fin m, f (.twoPow m i) = g (.twoPow m i)) (a) : f a = g a := by
  have (k : Nat) (hk : k ≤ m) (a : BitVec m) (ha : ∀ i, k ≤ i → a.getLsbD i = false) : f a = g a := by
    induction k generalizing a with
    | zero =>
      obtain rfl : a = 0#m := BitVec.eq_of_getLsbD_eq fun i _ => by simp [ha]
      exact (by simpa using hf 0 0 : f 0 = 0).trans (by simpa using hg 0 0 : g 0 = 0).symm
    | succ k ih =>
      cases e : a.getLsbD k
      · exact ih (by omega) a fun i hi => if h : i = k then h ▸ e else ha i (by omega)
      · have := ih (by omega) (a ^^^ .twoPow m k) fun i hi => by
          by_cases h : i = k
          · simp [h, e, show k < m by omega]
          · simp [ha i (by omega), Ne.symm h]
        rw [hf, hg, h ⟨k, hk⟩] at this
        exact (BitVec.xor_left_inj _).1 this
  exact this m (Nat.le_refl _) a fun i hi => BitVec.getLsbD_of_ge a i hi

theorem reduce_shift (a : Element) (i : Fin 128) : reduce (poly a <<< i.val) = Nat.repeat (double r) i a := by
  have low : ∀ p : BitVec 254, reduce (p.setWidth 255 <<< 1) = double r (reduce (p.setWidth 255)) :=
    additive_ext (fun _ _ => by simp only [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, reduce_xor])
      (fun _ _ => by simp only [BitVec.setWidth_xor, reduce_xor, double_xor]) (by decide +kernel)
  have add (a b : Element) : poly (a ^^^ b) = poly a ^^^ poly b := (BitVec.xor_append (x₁ := 0#127) (x₂ := 0#127)).symm
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    rw [BitVec.shiftLeft_zero]
    exact additive_ext (f := fun a => reduce (poly a)) (g := id) (fun _ _ => by rw [add, reduce_xor])
      (fun _ _ => rfl) (by decide +kernel) a
  | succ i ih =>
    have : ((poly a <<< i).setWidth 254).setWidth 255 = poly a <<< i := by
      refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, poly, BitVec.getLsbD_append]
      by_cases h : j = 254
      · simp [h, show ¬254 - i < 128 by omega]
      · simp [hj, show j < 254 by omega]
    rw [Nat.repeat, ← ih (by omega), ← this, ← low, this, BitVec.shiftLeft_add]

theorem mul_eq_multiple (a b : Element) : a • b = multiple r a b.toNat 128 := by
  have sum (n c) (a : Element) : multiple r a c n = (List.finRange n).foldr
      (fun (i : Fin n) s => (if c.testBit i then Nat.repeat (double r) i a else 0) ^^^ s) 0 := by
    induction n generalizing a c with
    | zero => rfl
    | succ n ih =>
      have (i : Nat) : Nat.repeat (double r) (i + 1) a = Nat.repeat (double r) i (double r a) := by
        induction i <;> simp_all [Nat.repeat]
      simp [multiple, ih, List.finRange_succ, List.foldr_map, Nat.testBit_succ, this, Nat.testBit_zero, Nat.repeat]
  have loop (l : List (Fin 128)) (p) : reduce (l.foldl (fun p i => if b[i] then p ^^^ poly a <<< i.val else p) p) =
      reduce p ^^^ l.foldr (fun (i : Fin 128) s => (if b.toNat.testBit i then Nat.repeat (double r) i a else 0) ^^^ s) 0 := by
    induction l generalizing p with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih, List.foldr_cons, BitVec.testBit_toNat, BitVec.getLsbD_eq_getElem i.isLt, Fin.getElem_fin]
      cases b[i.val] <;> simp [reduce_xor, reduce_shift, BitVec.xor_assoc]
  rw [sum, ← BitVec.zero_xor (x := List.foldr ..), ← show reduce 0 = 0#128 by decide +kernel, ← loop]
  simp only [mul, reduce, ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

theorem element_string (a : Element) : element (string a) = a := by
  rw [element, string, bitsOfBytesLsb_bytesOfBitsLsb, natOfBitsLsb_bitsLsb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem POLYVAL_eq (H : Element) (X : List Element) : POLYVAL H X = X.foldl (fun S X_j => dot (S ^^^ X_j) H) 0 := by
  simp [POLYVAL]

/-! ## The pseudocode -/

variable {n : Nat} [KeyLength n]

theorem derive_keys_eq (K : Vector Byte n) (nonce : Vector Byte 12) : derive_keys K nonce = messageKeys K nonce := by
  have part {m : Nat} (V : Vector (Vector Byte 8) m) (i h) (hi : i + 1 < m) :
      V[i] ++ V[i + 1] = slice V.flatten (8 * i) (8 * i + 16) h := by
    ext1 j hj
    rw [getElem_slice, Vector.getElem_flatten, Vector.getElem_append]
    split <;> congr 1 <;> first | omega | (congr 1; omega)
  have whole {α} (V : Vector α 48) : slice V 16 32 ++ slice V 32 48 = slice (s := 16 + 16) V 16 48 := by
    ext1 j hj
    rw [Vector.getElem_append]
    split <;> simp only [getElem_slice]
    congr 1; omega
  let V (m : Nat) (h : m ≤ 6) : Vector (Vector Byte 8) m := .ofFn fun i : Fin m =>
    first 8 (AES K (bytesLE (n := 4) (.ofNatLT i (by omega)) ++ nonce)) (by simp)
  obtain rfl | rfl := KeyLength.mem (n := n)
  · exact Prod.ext (part (V 4 (by omega)) 0 (by omega) (by omega)) (part (V 4 (by omega)) 2 (by omega) (by omega))
  · have := (congr (congrArg (· ++ ·) (part (V 6 (by omega)) 2 (by omega) (by omega)))
      (part (V 6 (by omega)) 4 (by omega) (by omega))).trans (whole _)
    exact Prod.ext (part (V 6 (by omega)) 0 (by omega) (by omega)) this

theorem right_pad_eq (input : Bytes) : right_pad_to_multiple_of_16_bytes input = padded input := by
  unfold padded
  fun_induction right_pad_to_multiple_of_16_bytes input with
  | case1 input h ih =>
    have : (-input.length mod 16).val = (-(input ++ [0x00]).length mod 16).val + 1 := by
      simp [Standards.mod, Fin.ext_iff] at *; omega
    rw [ih, this, List.replicate_succ, List.append_assoc]; rfl
  | case2 input h =>
    have : (-input.length mod 16).val = 0 := by simp [Standards.mod, Fin.ext_iff] at *; omega
    rw [this]; simp

/-- The counter block after `i` steps. -/
def counter (block : Block) : Nat → Block
  | 0 => block
  | i + 1 => counter (advance block) i

theorem toList_loop (key : Vector Byte n) (block : Block) {k : Nat} (output : Vector Byte k) («in» : Bytes) :
    (AES_CTR.loop key block output «in»).toList =
      output.toList ++ «in».mapIdx fun i b => (AES key (counter block (i / 16)))[i % 16] ^^^ b := by
  fun_induction AES_CTR.loop key block output «in» with
  | case1 block k output «in» h ks block' todo output' ih =>
    rw [Vector.toList_cast, ih, Vector.toList_append, List.append_assoc]
    congr 1
    refine List.ext_getElem (by simp [todo]; omega) fun i _ hi => ?_
    simp at hi
    rw [List.getElem_append]
    split
    next h => simp at h; simp [ks, show i / 16 = 0 by omega, show i % 16 = i by omega, counter]
    next h =>
      simp at h
      simp [show todo = 16 by omega, show i / 16 = (i - 16) / 16 + 1 by omega, show (i - 16) % 16 = i % 16 by omega,
        show 16 + (i - 16) = i by omega, counter, block', advance, little_endian_uint32, read_little_endian_uint32]
  | case2 block k output «in» h => simp [Vector.toList_cast, List.length_eq_zero_iff.1 (show «in».length = 0 by omega)]

theorem toList_AES_CTR (key : Vector Byte n) (block : Block) («in» : Bytes) : (AES_CTR key block «in»).toList =
    «in».mapIdx fun i b => (AES key (counter block (i / 16)))[i % 16] ^^^ b := by
  simp [AES_CTR, Vector.toList_cast, toList_loop]

theorem AES_CTR_eq (key : Vector Byte n) (block : Block) («in» : Bytes) :
    AES_CTR key block «in» = counterMode key block «in» := by
  have on (f : Block → Block) (s : Block) :
      onBits (n := 16) f (first 128 (bitsOfBytesMsb s)) = first 128 (bitsOfBytesMsb (f s)) := by
    simp only [onBits, show bytesOfBitsMsb (n := 16) (first 128 (bitsOfBytesMsb s)) = s from
      Vector.toList_inj.1 ((bytesOfBitsMsb_eq_iff ..).2 (List.take_of_length_le (by simp)))]
  have steps (i : Nat) (s : Block) : Nat.repeat (onBits (n := 16) advance) i (first 128 (bitsOfBytesMsb s)) =
      first 128 (bitsOfBytesMsb (counter s i)) := by
    have (i : Nat) (s : Block) : counter s (i + 1) = advance (counter s i) := by
      induction i generalizing s with
      | zero => rw [counter, counter, counter]
      | succ i ih => rw [counter, ih, ← counter]
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.repeat, ih, this, on]
  have get (T : Block) (i : Nat) : (onBits (n := 16) (AES key) (first 128 (bitsOfBytesMsb T)))[i % 128]'(by omega) =
      (AES key T)[i / 8 % 16][7 - i % 8] := by
    simp only [on, getElem_first, getElem_bitsOfBytesMsb, Vector.getElem_toList,
      show i % 128 / 8 = i / 8 % 16 by omega, show i % 128 % 8 = i % 8 by omega]
  refine Vector.toList_inj.1 ?_
  rw [counterMode]
  split
  next h =>
    have T (m h) : Sp80038a.counters (onBits (n := 16) advance) (first 128 (bitsOfBytesMsb block)) m h =
        Sp80038a.sequence _ fun j _ => first 128 (bitsOfBytesMsb (counter block (j - 1))) :=
      Vector.ext fun i hi => (Sp80038a.term_counters _ _ _ (i + 1) (by omega)).trans (by simp [steps, Sp80038a.sequence])
    refine ((bytesOfBitsMsb_eq_iff ..).2 ?_).symm
    rw [Vector.toList_cast, T, Rfc5297.toList_CTR_Encryption _ fun i => first 128 (bitsOfBytesMsb (counter block i)),
      toList_AES_CTR]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    rw [List.getElem_mapIdx, get, getElem_bitsOfBytesMsb, getElem_bitsOfBytesMsb, List.getElem_mapIdx, BitVec.getElem_xor,
      Bool.xor_comm, Nat.div_div_eq_div_mul]
  next h => exact List.ext_getElem (by simp only [Vector.length_toList]) fun i hi _ => by simp at hi h; omega

theorem xor_nonce (S : Block) (nonce : Vector Byte 12) :
    (List.finRange 12).foldl (fun S i => S.set i (S[i] ^^^ nonce[i])) S =
      (slice S 0 12 ^^^ nonce) ++ (slice S 12 16 : Vector Byte 4) := by
  have loop (l : List (Fin 12)) (hl : l.Nodup) (S : Block) (j : Nat) (hj : j < 16) :
      (l.foldl (fun S i => S.set i (S[i] ^^^ nonce[i])) S)[j] =
        if h : j ∈ l.map (·.val) then S[j] ^^^ nonce[j]'(by simp at h; omega) else S[j] := by
    induction l generalizing S with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih (List.nodup_cons.1 hl).2, Vector.getElem_set]
      by_cases e : i.val = j
      · subst e; simp [Fin.val_inj, (List.nodup_cons.1 hl).1]
      · simp [e, Ne.symm e]
  refine Vector.ext fun j hj => ?_
  rw [loop _ (List.nodup_finRange 12), Vector.getElem_append]
  by_cases h : j < 12
  · rw [dif_yes (List.mem_map.2 ⟨⟨j, h⟩, List.mem_finRange _, rfl⟩), dif_yes h, get_xor]; simp
  · rw [dif_no (by simp; omega), dif_no h]; simp [show 12 + (j - 12) = j by omega]

theorem xor_sum_eq_zero (a b : Block) :
    (List.finRange 16).foldl (fun s i => s ||| (a[i] ^^^ b[i])) (0 : Byte) = 0 ↔ a = b := by
  have loop (l : List (Fin 16)) (s : Byte) :
      l.foldl (fun s i => s ||| (a[i] ^^^ b[i])) s = 0#8 ↔ s = 0#8 ∧ ∀ i ∈ l, a[i] = b[i] := by
    induction l generalizing s with
    | nil => simp
    | cons i l ih => rw [List.foldl_cons, ih]; simp [and_assoc]
  refine (loop ..).trans ⟨fun h => Vector.ext fun i hi => h.2 ⟨i, hi⟩ (List.mem_finRange _), ?_⟩
  rintro rfl; simp

theorem encrypt_eq (K : Vector Byte n) (nonce : Vector Byte 12) (P A : Bytes) : Pseudocode.encrypt K nonce P A =
    if h : P.length ≤ 2 ^ 36 ∧ A.length ≤ 2 ^ 36 then some (encrypt K nonce P A h) else none := by
  simp only [Pseudocode.encrypt, List.forIn_pure_yield_eq_foldl, pure_bind, xor_nonce, right_pad_eq, AES_CTR_eq,
    derive_keys_eq]
  split
  · rw [dif_no (by omega)]; rfl
  · split
    · rw [dif_no (by omega)]; rfl
    · rw [dif_yes (by omega)]; rfl

theorem decrypt_eq (K : Vector Byte n) (nonce : Vector Byte 12) (C A : Bytes) : Pseudocode.decrypt K nonce C A =
    if h : A.length ≤ 2 ^ 36 then decrypt K nonce C A h else none := by
  simp only [decrypt, ne_eq, ite_not]
  simp only [Pseudocode.decrypt, List.forIn_pure_yield_eq_foldl, pure_bind, xor_nonce, ne_eq, xor_sum_eq_zero, ite_not,
    right_pad_eq, AES_CTR_eq, derive_keys_eq]
  split
  · split <;> rfl
  · split
    · rw [dif_no (by omega)]; rfl
    · rw [dif_yes (by omega)]
      exact ite_congr (propext eq_comm) (fun _ => congrArg some (Vector.toList_inj.1 (List.take_of_length_le (by simp))))
        fun _ => rfl

/-! ## Encryption and decryption -/

theorem counterMode_counterMode (key : Vector Byte n) (block : Block) (input : Bytes) :
    (counterMode key block (counterMode key block input)).toList = input :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [← AES_CTR_eq, toList_AES_CTR, ← BitVec.xor_assoc]

/-- Decryption returns `P` exactly if `C` is the result of encrypting `P`. -/
theorem decrypt_eq_some (K : Vector Byte n) (nonce : Vector Byte 12) (C A P : Bytes) (h) :
    (decrypt K nonce C A h).map (·.toList) = some P ↔ ∃ h', (encrypt K nonce P A h').toList = C := by
  simp only [decrypt, encrypt, ne_eq, ite_not, Vector.toList_append, apply_dite (Option.map _), apply_ite (Option.map _),
    Option.map_some, Option.map_none, Vector.toList_cast]
  generalize messageKeys K nonce = keys
  constructor
  · intro e
    split at e
    next => cases e
    next =>
      obtain ⟨tagged, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      refine ⟨by bound, ?_⟩
      rw [← tagged, counterMode_counterMode]
      simp [List.take_of_length_le (show (C.drop (C.length - 16)).length ≤ 16 by simp; omega)]
  · rintro ⟨h', e⟩
    generalize hT : tag keys.2 .. = T at e
    have l : C.length - 16 = P.length := by simp [← e]
    have : 16 ≤ C.length := by simp [← e]
    have back (h') : first 16 (C.drop (C.length - 16)) h' = T :=
      Vector.toList_inj.1 (by rw [toList_first, l, ← e]; simp [List.take_of_length_le])
    have front (h') : (first (C.length - 16) C h').toList = counterMode keys.2 (initialCounter T) P := by
      rw [toList_first, l, ← e]; simp
    have plain (h') := (congrArg (fun x => (counterMode _ _ x).toList) (front h')).trans (counterMode_counterMode ..)
    rw [dif_no (by omega)]
    simp only [back, plain, hT, ↓reduceIte]

attribute [local irreducible] encrypt decrypt

instance : AEAD_AES_128_GCM_SIV.Correct := ⟨fun _ _ _ _ h _ => (decrypt_eq_some ..).2 ⟨h.2.2, rfl⟩⟩
instance : AEAD_AES_256_GCM_SIV.Correct := ⟨fun _ _ _ _ h _ => (decrypt_eq_some ..).2 ⟨h.2.2, rfl⟩⟩

/-- The two algorithms decrypt what they encrypt, and nothing else. -/
theorem registry_correct {id : Nat} {X : AEAD} (h : registry id = some X) : X.Correct ∧ X.Exact := by
  unfold registry at h
  split at h <;> cases h <;> refine ⟨inferInstance, fun K N A C P _ e => ?_⟩ <;>
    obtain ⟨_, e⟩ := (decrypt_eq_some ..).1 e <;> exact ⟨by bound, e.symm⟩

/-- The number of elements that POLYVAL takes, each with one `dot`. -/
theorem length_series (A P : Bytes) (h : A.length * 8 < 2 ^ 64 ∧ P.length * 8 < 2 ^ 64) :
    let a := (A.length + 15) / 16
    let p := (P.length + 15) / 16
    (series A P h).length / 16 = p + a + 1 := by
  simp [series, padded]; omega

end Standards.Rfc8452
