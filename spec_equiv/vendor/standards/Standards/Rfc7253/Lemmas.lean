import Standards.Rfc5297.Lemmas
import Standards.Rfc7253
import Standards.Sp80038f.Lemmas

/-! The loops of RFC 7253 in closed form, and decryption, without Mathlib. -/
namespace Standards.Rfc7253
open Fips197 (Combination)
open Rfc5116 (AEAD bytesOfBitsMsb_eq_iff)
open Sp80038a

/-! ## Notation -/

theorem dvd_iff_le_ntz (n : Nat) (h : 0 < n) (x : Nat) : 2 ^ x ∣ n ↔ x ≤ ntz n := by
  fun_induction ntz n h generalizing x with
  | case1 n _ even ih =>
    obtain ⟨k, rfl⟩ := even
    cases x with
    | zero => simp
    | succ x => rw [Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by omega), Nat.add_le_add_iff_right, ← ih]; simp
  | case2 n _ odd =>
    cases x with
    | zero => simp
    | succ x => exact iff_of_false (fun d => odd (Nat.dvd_trans ⟨_, Nat.pow_succ'⟩ d)) (by omega)

@[simp] theorem toList_substring (S : Bits) (i j s h) :
    (substring S i j (s := s) h).toList = (S.drop (i - 1)).take s := rfl

@[simp] theorem getElem_substring (S : Bits) (i j s h) (k : Nat) (hk : k < s) :
    (substring S i j (s := s) h)[k] = S[i - 1 + k] := by simp [substring]

/-- The doubling of RFC 5297 and of CMAC. -/
theorem double_eq (S : Block 128) : double S = Rfc5297.dbl S := by
  have : (S⟦2..128⟧ : Vector Bool 127) ++ (#v[0] : Vector Bool 1) = Sp80038b.shiftLeft S := by
    ext i hi
    by_cases h : i = 127
    · simp [Sp80038b.shiftLeft, h]
    · simp [Sp80038b.shiftLeft, show 1 + i < 128 by omega, show i < 127 by omega]
  simp only [double, Rfc5297.dbl, this, term,
    show zeros 120 ++ (#v[1, 0, 0, 0, 0, 1, 1, 1] : Vector Bool 8) = bitsMsb 0x87#128 by decide +kernel]
  cases S[0] <;> rfl

instance (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (TAGLEN h) : (AES Nk TAGLEN h).Inverse := by
  constructor <;> intro K X <;> simp only <;> generalize Fips197.KEYEXPANSION Nk _ = w
  · exact onBits_onBits (n := 16) (by exact fun x => Fips197.INVCIPHER_CIPHER x _) X
  · exact onBits_onBits (n := 16) (by exact fun x => Fips197.CIPHER_INVCIPHER x _) X

/-! ## A string as a sequence of blocks -/

def blocks (X : Bits) : List (Block 128) := List.ofFn (block 128 X)

def rest (X : Bits) : Bits := X.drop (len(X) / 128 * 128)

def join (V : List (Block 128)) (R : Bits) : Bits := (V.map (·.toList)).flatten ++ R

theorem length_join (V R) : len(join V R) = 128 * V.length + len(R) := by
  simp [join, Function.comp_def, List.map_const', Nat.mul_comm]

theorem join_inj {V V' R R'} (h : len(R) < 128) (h' : len(R') < 128) (e : join V R = join V' R') : V = V' ∧ R = R' := by
  have := congrArg List.length e
  simp only [length_join] at this
  have hl : V.length = V'.length := by omega
  clear this
  induction V generalizing V' with
  | nil => cases List.length_eq_zero_iff.1 hl.symm; exact ⟨rfl, e⟩
  | cons v V ih =>
    obtain ⟨v', V', rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
    simp only [join, List.map_cons, List.flatten_cons, List.append_assoc] at e
    obtain ⟨h1, h2⟩ := List.append_inj e (by simp)
    obtain ⟨rfl, rfl⟩ := ih h2 (by simpa using hl)
    exact ⟨by rw [Vector.toList_inj.1 h1], rfl⟩

theorem toList_join {m r : Nat} (V : Vector (Block 128) m) (R : Vector Bool r) :
    (V.flatten ++ R).toList = join V R := by rw [Vector.toList_append, Sp80038f.toList_flatten, join]

theorem join_blocks_rest (X : Bits) : join (blocks X) (rest X) = X := by
  have : ((blocks X).map (·.toList)).flatten = X.take (len(X) / 128 * 128) := by
    rw [blocks, ← Vector.toList_ofFn, ← Sp80038f.toList_flatten]
    exact List.ext_getElem (by simp; omega) fun i _ _ => by simp [block, Nat.div_add_mod]
  rw [join, this, rest, List.take_append_drop]

theorem length_rest (X : Bits) : len(rest X) < 128 := by simp [rest]; omega

theorem blocks_rest_join (V) {R} (h : len(R) < 128) : blocks (join V R) = V ∧ rest (join V R) = R :=
  join_inj (length_rest _) h (join_blocks_rest _)

theorem toList_segments (X : Bits) (l : Nat) (hl : l ≤ len(X)) (h h') :
    (segments (l / 128) 128 (substring X 1 (l / 128 * 128) (s := l / 128 * 128) h) h').toList = blocks (X.take l) := by
  refine List.ext_getElem (by simp [blocks, hl]) fun i hi _ => ?_
  simp at hi
  ext j hj
  simp [segments, blocks, block]; rfl

/-! ## The loops -/

variable (G : Parameters) (K : Vector Bool G.KEYLEN)

/-- `Offset_i`. -/
def offset (O : Block 128) : Nat → Block 128
  | 0 => O
  | i + 1 => offset O i ^^^ (keyDependent G K).2.2 (ntz (i + 1))

/-- The whole blocks and the final partial block of the result, for `f` = `ENCIPHER` or `DECIPHER`. -/
def whole (f : Block 128 → Block 128) (O : Block 128) (V : List (Block 128)) : List (Block 128) :=
  V.mapIdx fun i X => offset G K O (i + 1) ^^^ f (X ^^^ offset G K O (i + 1))

def final (O : Block 128) (m : Nat) (R : Bits) : Bits :=
  List.zipWith (· ^^ ·) R (G.ENCIPHER K (offset G K O m ^^^ (keyDependent G K).1))

def core (f : Block 128 → Block 128) (O : Block 128) (X : Bits) : Bits :=
  join (whole G K f O (blocks X)) (final G K O (blocks X).length (rest X))

/-- `R || 1 || zeros(127 - bitlen(R))`. -/
def pad (R : Bits) : Block 128 := first 128 (R ++ 1 :: List.replicate 127 0)

/-- `Tag`, for the plaintext with the whole blocks `V` and the final partial block `R`. -/
def tag (O : Block 128) (A : Bits) (V : List (Block 128)) (R : Bits) : Block 128 :=
  let (L_star, L_dollar, _) := keyDependent G K
  let Checksum := V.foldl (· ^^^ ·) (zeros 128)
  let Offset := offset G K O V.length
  if len(R) > 0 then
    G.ENCIPHER K (Checksum ^^^ pad R ^^^ (Offset ^^^ L_star) ^^^ L_dollar) ^^^ HASH G K A
  else G.ENCIPHER K (Checksum ^^^ Offset ^^^ L_dollar) ^^^ HASH G K A

/-- The loop of 4.2 if `c` chooses the input block, and that of 4.3 if it chooses the output block. -/
theorem loop {m : Nat} (f : Block 128 → Block 128) (O : Block 128) (X : Vector (Block 128) m)
    (c : Block 128 → Block 128 → Block 128)
    (step : Block 128 × Block 128 × Vector (Block 128) m → {i // 1 ≤ i ∧ i ≤ m} → _)
    (h : ∀ s i, step s i = let Offset := s.1 ^^^ (keyDependent G K).2.2 (ntz i.val)
      let Y := Offset ^^^ f (term X i.val ^^^ Offset)
      (Offset, s.2.1 ^^^ c (term X i.val) Y, assign s.2.2 i.val Y)) :
    let s := (between 1 m).foldl step (O, zeros 128, .replicate m (zeros 128))
    s.1 = offset G K O m ∧ s.2.1 = (List.zipWith c X (whole G K f O X)).foldl (· ^^^ ·) (zeros 128) ∧
      s.2.2.toList = whole G K f O X := by
  have := foldl_between (fun k (s : Block 128 × Block 128 × Vector (Block 128) m) => s.1 = offset G K O (k - 1) ∧
    s.2.1 = ((List.zipWith c X (whole G K f O X)).take (k - 1)).foldl (· ^^^ ·) (zeros 128) ∧
    s.2.2.toList.take (k - 1) = (whole G K f O X).take (k - 1)) step (s := (O, zeros 128, .replicate m (zeros 128)))
    (by omega) ⟨rfl, rfl, rfl⟩ ?_
  · simpa [List.take_of_length_le, whole] using this
  · rintro (_ | k) hk ⟨Offset, Checksum, Y⟩ ⟨h1, h2, ih⟩
    · omega
    · simp only [Nat.add_sub_cancel, h] at *
      subst h1 h2
      rw [List.take_succ_eq_append_getElem (by simp [whole]; omega),
        List.take_succ_eq_append_getElem (by simp; omega), List.take_succ_eq_append_getElem (by simp [whole]; omega), ← ih]
      simp [offset, whole, term, assign, Vector.toList_set, List.take_set_of_le]

theorem pad_eq {r : Nat} (R : Vector Bool r) (h) :
    (R ++ (#v[1] : Vector Bool 1) ++ zeros (127 - r)).cast h = pad R := by
  refine Vector.toList_inj.1 ?_
  simp [pad, Vector.toList_cast, List.take_append, List.take_of_length_le (show len(R) ≤ 128 by simp; omega),
    show 128 - r = 127 - r + 1 by omega, -List.reduceReplicate, Vector.toList_push]

theorem xor_substring {r : Nat} (R : Vector Bool r) (Pad : Block 128) (h) :
    (R ^^^ substring Pad 1 r h).toList = List.zipWith (· ^^ ·) R Pad :=
  List.ext_getElem (by simp at h ⊢; omega) fun _ _ _ => by simp

theorem L_succ (i : Nat) : (keyDependent G K).2.2 (i + 1) = double ((keyDependent G K).2.2 i) := rfl

theorem HASH_eq (A : Bits) : HASH G K A =
    let Sum := ((blocks A).mapIdx fun i X => G.ENCIPHER K (X ^^^ offset G K (zeros 128) (i + 1))).foldl (· ^^^ ·) (zeros 128)
    let Offset_star := offset G K (zeros 128) (blocks A).length ^^^ (keyDependent G K).1
    if len(rest A) > 0 then Sum ^^^ G.ENCIPHER K (pad (rest A) ^^^ Offset_star) else Sum := by
  simp only [HASH, List.forIn_pure_yield_eq_foldl, pure_bind]
  generalize hR : substring A (len(A) / 128 * 128 + 1) _ _ = R
  have hR : R.toList = rest A := by simp [← hR, rest, List.take_of_length_le]
  generalize hV : segments (len(A) / 128) 128 _ _ = V
  have hV : V.toList = blocks A := by rw [← hV, toList_segments _ _ (Nat.le_refl _), List.take_length]
  generalize hs : List.foldl .. = s
  obtain ⟨h1, h2⟩ := hs ▸ foldl_between (fun k (s : Block 128 × Block 128) => s.2 = offset G K (zeros 128) (k - 1) ∧ s.1 =
    ((V.toList.mapIdx fun i X => G.ENCIPHER K (X ^^^ offset G K (zeros 128) (i + 1))).take (k - 1)).foldl (· ^^^ ·) (zeros 128))
    _ (by omega) ⟨rfl, rfl⟩ (by
      rintro (_ | k) hk ⟨Sum, Offset⟩ ⟨h1, h2⟩
      · omega
      · simp only [Nat.add_sub_cancel] at *
        subst h1 h2
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [offset, term])
  rw [List.take_of_length_le (by simp)] at h2
  rw [Nat.add_sub_cancel] at h1
  rw [← hV, ← hR, ← h2, Vector.length_toList, Vector.length_toList, ← h1]
  split
  · simp only [pad_eq]; rfl
  · rfl

theorem length_whole (f O V) : (whole G K f O V).length = V.length := by simp [whole]

theorem zipWith_whole (f O V) : List.zipWith (fun X _ => X) V (whole G K f O V) = V ∧
    List.zipWith (fun _ Y => Y) V (whole G K f O V) = whole G K f O V :=
  ⟨List.ext_getElem (by simp [whole]) (by simp), List.ext_getElem (by simp [whole]) (by simp)⟩

theorem OCB_ENCRYPT_eq (N A P : Bits) (h) : (OCB_ENCRYPT G K N A P h).toList =
    let O := Offset_0 G K N
    core G K (G.ENCIPHER K) O P ++ (tag G K O A (blocks P) (rest P)).toList.take G.TAGLEN := by
  simp only [OCB_ENCRYPT, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  generalize hs : List.foldl .. = s
  obtain ⟨h1, h2, h3⟩ := hs ▸ loop G K (G.ENCIPHER K) _ _ (fun X _ => X) _ fun _ _ => rfl
  rw [toList_segments _ _ (Nat.le_refl _), List.take_length] at h2 h3
  rw [(zipWith_whole ..).1] at h2
  generalize hR : substring P (len(P) / 128 * 128 + 1) _ _ = R
  have hR : R.toList = rest P := by simp [← hR, rest, List.take_of_length_le]
  have : (blocks P).length = len(P) / 128 := by simp [blocks]
  rw [Vector.toList_cast, Vector.toList_append, toList_join, core, ← h3, tag, final, ← hR, this, ← h1, ← h2]
  clear hs h1 h2 h3 hR
  split
  · simp only [pad_eq, xor_substring]; simp [*]
  · have : R.toList = [] := List.length_eq_zero_iff.1 (by simp; omega)
    simp [*]

theorem OCB_DECRYPT_eq (N A C : Bits) (h) : (OCB_DECRYPT G K N A C h).map (·.toList) =
    let O := Offset_0 G K N
    let P := core G K (G.DECIPHER K) O (C.take (len(C) - G.TAGLEN))
    if (tag G K O A (blocks P) (rest P)).toList.take G.TAGLEN = C.drop (len(C) - G.TAGLEN) then some P else none := by
  have set {m} (V : Vector (Block 128) m) (i X h h') : term (assign V i X h) i h' = X := Vector.getElem_set_self _
  simp only [OCB_DECRYPT, List.forIn_pure_yield_eq_foldl, pure_bind, set]
  generalize hs : List.foldl .. = s
  obtain ⟨h1, h2, h3⟩ := hs ▸ loop G K (G.DECIPHER K) _ _ (fun _ Y => Y) _ fun _ _ => rfl
  rw [toList_segments _ _ (Nat.sub_le ..)] at h2 h3
  rw [(zipWith_whole ..).2] at h2
  generalize hR : substring C ((len(C) - G.TAGLEN) / 128 * 128 + 1) _ _ = R
  have hR : R.toList = rest (C.take (len(C) - G.TAGLEN)) := by simp [← hR, rest, List.drop_take]
  have : (blocks (C.take (len(C) - G.TAGLEN))).length = (len(C) - G.TAGLEN) / 128 := by simp [blocks]
  have parts := blocks_rest_join (whole G K (G.DECIPHER K) (Offset_0 G K N) (blocks (C.take (len(C) - G.TAGLEN))))
    (R := final G K (Offset_0 G K N) ((len(C) - G.TAGLEN) / 128) R) (by simp [final]; omega)
  rw [core, ← hR, this, parts.1, parts.2, tag, length_whole, this, ← h2, ← h3, final, ← h1]
  have hT (h) : (substring C (len(C) - G.TAGLEN + 1) len(C) (s := G.TAGLEN) h).toList = C.drop (len(C) - G.TAGLEN) := by
    simp [List.take_of_length_le (show len(C.drop (len(C) - G.TAGLEN)) ≤ G.TAGLEN by simp; omega)]
  clear hs parts h1 h2 h3 hR
  simp only [← Vector.toList_inj, hT, toList_substring]
  split
  · simp only [pad_eq, xor_substring]
    have (Pad : Block 128) : len(List.zipWith (· ^^ ·) R Pad) > 0 := by simp; omega
    simp only [this, ↓reduceIte]
    exact (apply_ite (fun x => Option.map _ (Id.run x)) ..).trans
      (ite_congr rfl (fun _ => congrArg some ((toList_join ..).trans (by rw [xor_substring]))) fun _ => rfl)
  · have : R.toList = [] := List.length_eq_zero_iff.1 (by simp; omega)
    simp only [this, List.zipWith_nil_left, List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    exact (apply_ite (fun x => Option.map _ (Id.run x)) ..).trans (by simp [Vector.toList_cast, join, Sp80038f.toList_flatten])

/-! ## What the text asserts -/

theorem HASH_nil : HASH G K [] = zeros 128 := by simp [HASH, between]

theorem length_core (f O X) : len(core G K f O X) = len(X) := by
  have := length_rest X
  rw [core, length_join, length_whole, ← congrArg List.length (join_blocks_rest X), length_join]
  simp [final]; omega

theorem core_core {f g : Block 128 → Block 128} (h : ∀ X, g (f X) = X) (O X) : core G K g O (core G K f O X) = X := by
  have := length_rest X
  have parts := blocks_rest_join (whole G K f O (blocks X)) (R := final G K O (blocks X).length (rest X))
    (by simp [final]; omega)
  have cancel (A B : Block 128) : A ^^^ B ^^^ A = B ∧ A ^^^ (B ^^^ A) = B := by
    constructor <;> ext i <;> simp <;> cases A[i] <;> simp
  rw [core, core, parts.1, parts.2, length_whole]
  refine .trans (congr (congrArg join ?_) ?_) (join_blocks_rest X)
  · exact List.ext_getElem (by simp [whole]) fun _ _ _ => by simp [whole, cancel, h]
  · exact List.ext_getElem (by simp [final]; omega) fun _ _ _ => by simp [final]

/-- Decryption returns `P` exactly if `C` is the result of encrypting `P`. -/
theorem OCB_DECRYPT_eq_some [G.Inverse] (N A C P : Bits) (h) :
    (OCB_DECRYPT G K N A C h).map (·.toList) = some P ↔ (OCB_ENCRYPT G K N A P h.1).toList = C := by
  have := G.le
  simp only [OCB_DECRYPT_eq, OCB_ENCRYPT_eq, Option.ite_none_right_eq_some, Option.some.injEq]
  generalize Offset_0 G K N _ = O
  clear h
  constructor
  · rintro ⟨e, rfl⟩
    rw [e, core_core G K (Parameters.Inverse.ENCIPHER_DECIPHER K), List.take_append_drop]
  · intro e
    have l : len(C) - G.TAGLEN = len(core G K (G.ENCIPHER K) O P) := by simp [← e, this]
    rw [l, ← e, List.take_left, List.drop_left, core_core G K (Parameters.Inverse.DECIPHER_ENCIPHER K)]
    exact ⟨rfl, rfl⟩

/-- The formatted nonce determines `N`, and `TAGLEN` modulo 128 only. -/
theorem Nonce_inj (G' : Parameters) (N N' : Bits) (h h') :
    Nonce G N h = Nonce G' N' h' ↔ N = N' ∧ G.TAGLEN % 128 = G'.TAGLEN % 128 := by
  refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by
    subst e; simp only [Nonce, show G.TAGLEN mod 128 = G'.TAGLEN mod 128 from Fin.ext (by simp only [val_mod]; omega)]⟩
  have strip (a b : Nat) (e : List.replicate a false ++ true :: N = List.replicate b false ++ true :: N') : N = N' := by
    induction a generalizing b with
    | zero => cases b <;> simp_all [List.replicate_succ]
    | succ a ih => cases b <;> simp [List.replicate_succ] at e; exact ih _ e
  have e := congrArg (·.toList) e
  simp only [Nonce, toList_first, List.append_assoc] at e
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  have := congrArg int e₁
  simp only [num2str, int_binary, val_mod] at this
  exact ⟨strip _ _ (by simpa using e₂), by omega⟩

/-- The core and the tag are the two parts of the concatenation. -/
theorem pair_append (C : Bits) (h) : (pair G C h).1.toList ++ (pair G C h).2.toList = C := by
  simp [pair, List.take_of_length_le (show len(C.drop (len(C) - G.TAGLEN)) ≤ G.TAGLEN by simp; omega)]

/-- Odd and even counters partition the nonces, and a partition keeps those of two parties distinct. -/
theorem odd_even {one other : List Bits} (h : ∀ N ∈ one, str2num N % 2 = 1) (h' : ∀ N ∈ other, str2num N % 2 = 0) :
    PermittedSpaces one other := fun N m m' => by have := h N m; have := h' N m'; omega

theorem PermittedSpaces.nonces {one other : List Bits} (h : PermittedSpaces one other) (h₁ : PermittedNonces one)
    (h₂ : PermittedNonces other) : PermittedNonces (one ++ other) :=
  List.nodup_append.2 ⟨h₁, h₂, fun N m _ m' e => h N m (e ▸ m')⟩

/-- Iteration `i` adds `2i + 3 * TAGLEN / 8` bytes, for `i` from 0 to 127. -/
theorem length_sampleC (h) : len(sampleC G h) = 8 * (127 * 128) + 128 * (3 * G.TAGLEN) := by
  simp only [sampleC, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  generalize hs : List.foldl .. = s
  have := hs ▸ foldl_between (fun i (C : Bits) => len(C) + 8 * i = 8 * (i * i) + i * (3 * G.TAGLEN)) _ (by omega) (by simp)
    fun i _ C ih => by
      simp only [List.length_append, Vector.length_toList, List.length_nil]
      grind
  omega

theorem length_sampleC_examples (h) : (G.TAGLEN = 128 → len(sampleC G h) = 8 * 22400) ∧
    (G.TAGLEN = 96 → len(sampleC G h) = 8 * 20864) ∧ (G.TAGLEN = 64 → len(sampleC G h) = 8 * 19328) := by
  have := length_sampleC G h; omega

/-! ## The AEAD algorithms -/

variable (Nk : Nat) {Nr : Nat} [Combination Nk Nr] (TAGLEN : Nat) (h : 8 ∣ TAGLEN ∧ TAGLEN ≤ 128)

theorem decrypt_eq_some (K : Vector Byte (4 * Nk)) (N A C P : Bytes) (hN) :
    decrypt Nk TAGLEN h K N A C hN = some P ↔ (encrypt Nk TAGLEN h K N P A hN).toList = C := by
  rw [encrypt, bytesOfBitsMsb_eq_iff, Vector.toList_cast, decrypt]
  split
  · exact iff_of_false (by simp) fun e => by have := congrArg List.length e; simp at this; omega
  · rw [← OCB_DECRYPT_eq_some _ _ _ _ (bitsOfBytesMsb C) (h := by bound)]
    exact Rfc5297.bytes_eq_some ..

variable (P_MAX A_MAX : Nat) [NeZero P_MAX] [NeZero A_MAX]

instance : (named P_MAX A_MAX Nk TAGLEN h).Correct :=
  ⟨fun _ _ _ _ h' _ => (decrypt_eq_some _ _ h _ _ _ _ _ h'.2.1).2 rfl⟩

theorem exact : (named P_MAX A_MAX Nk TAGLEN h).Exact := fun _ _ _ _ _ h' e => by
  have e := (decrypt_eq_some _ _ h _ _ _ _ _ h'.2.1).1 e
  have := congrArg List.length e
  exact ⟨by bound, e.symm⟩

/-- The nine algorithms decrypt what they encrypt, and nothing else. -/
theorem registry_correct {id : Nat} {X : AEAD} (h : registry P_MAX A_MAX id = some X) : X.Correct ∧ X.Exact := by
  unfold registry at h
  split at h <;> cases h <;> exact ⟨inferInstance, exact _ _ _ _ _⟩

end Standards.Rfc7253
