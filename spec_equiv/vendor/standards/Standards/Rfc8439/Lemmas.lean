import Standards.Basic.Lemmas
import Standards.Field.Lemmas
import Standards.Rfc8439

/-! The loops of RFC 8439 in closed form, the agreement of words and pseudocode, and decryption, without Mathlib. -/
namespace Standards.Rfc8439
open Pseudocode
variable (key : Vector Byte 32) (counter : Word) (nonce : Vector Byte 12)

/-! ## ChaCha20 -/

/-- The four numbers are replaced, and the others are left alone. -/
theorem QUARTERROUND_spec (s : State) (x y z w : Fin 16) (h) :
    let t := QUARTERROUND s x y z w h
    (t[x], t[y], t[z], t[w]) = quarterRound s[x] s[y] s[z] s[w] ∧ ∀ i : Fin 16, i ∉ [x, y, z, w] → t[i] = s[i] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Fin.ext_iff] at h
  simp only [QUARTERROUND, Fin.getElem_fin, Vector.getElem_set, List.mem_cons, List.not_mem_nil, Fin.ext_iff]
  grind

theorem setup_eq : setup key counter nonce = constants ++ words (n := 8) key ++ #v[counter] ++ words (n := 3) nonce := by
  unfold setup; dsimp only
  match words (n := 8) key, words (n := 3) nonce with
  | ⟨⟨[_, _, _, _, _, _, _, _]⟩, _⟩, ⟨⟨[_, _, _]⟩, _⟩ => rfl

/-- The state for the next block differs in the block counter only. -/
theorem setup_next : setup key (counter + 1) nonce =
    (setup key counter nonce).set 12 ((setup key counter nonce)[12] + 1) := rfl

theorem inner_block_eq (s : State) : inner_block s = diagonalRound (columnRound s) := rfl

/-- The 20 rounds are 10 iterations of the list of quarter rounds. -/
theorem blockFunction_eq : blockFunction key counter nonce =
    serialize (setup key counter nonce + Nat.repeat (diagonalRound ∘ columnRound) 10 (setup key counter nonce)) := by
  have : fromTo 1 20 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
  simp +decide only [blockFunction, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, this, List.foldl_cons,
    List.foldl_nil, ↓reduceIte, Nat.repeat, Nat.iterate, Function.comp]

theorem chacha20_block_eq : chacha20_block key counter nonce = blockFunction key counter nonce := by
  simp only [blockFunction_eq, chacha20_block, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← setup_eq]
  exact congrArg serialize (Vector.ext fun i _ => by simp only [Vector.getElem_add]; exact BitVec.add_comm ..)

private theorem ofNatLT_eq (j : Nat) (h) : BitVec.ofNatLT (counter.toNat + j) h = counter + .ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Byte `i` of the output is byte `i mod 64` of block `⌊i / 64⌋` plus byte `i` of the input. -/
theorem getElem_ChaCha20 (X : Bytes) (h) (i : Nat) (hi : i < X.length) : (ChaCha20 key counter nonce X h)[i] =
    (blockFunction key (counter + .ofNat 32 (i / 64)) nonce)[i % 64] ^^^ X[i] := by
  simp [ChaCha20, keystream, ofNatLT_eq]

theorem chacha20_encrypt_eq (X : Bytes) (h) :
    chacha20_encrypt key counter nonce X h = ChaCha20 key counter nonce X h := by
  ext1 i hi
  rw [getElem_ChaCha20, BitVec.xor_comm, chacha20_encrypt]
  split
  · rw [Vector.getElem_cast, Vector.getElem_append]
    split
    · simp [chacha20_block_eq, slice, ofNatLT_eq, Nat.div_add_mod']
    · have : X.length / 64 = i / 64 := by omega
      simp only [chacha20_block_eq, Fips197.get_xor, slice, ofNatLT_eq, Vector.getElem_cast, getElem_first, List.getElem_drop, this,
        Vector.getElem_toList]
      congr 2 <;> omega
  · simp [chacha20_block_eq, slice, ofNatLT_eq, Nat.div_add_mod']

/-- Decryption is done in the same way. -/
theorem ChaCha20_ChaCha20 (X : Bytes) (h h') :
    (ChaCha20 key counter nonce (ChaCha20 key counter nonce X h) h').toList = X :=
  List.ext_getElem (by simp) fun i _ _ => by simp [getElem_ChaCha20, ← BitVec.xor_assoc]

/-- If a nonce is repeated, the XOR of the ciphertexts is that of the plaintexts. -/
theorem repeated_nonce (X Y : Bytes) (h h') (i : Nat) (hi : i < X.length ∧ i < Y.length) :
    (ChaCha20 key counter nonce X h)[i] ^^^ (ChaCha20 key counter nonce Y h')[i] = X[i] ^^^ Y[i] := by
  rw [getElem_ChaCha20, getElem_ChaCha20]
  generalize (blockFunction ..)[i % 64] = k
  rw [BitVec.xor_comm k, BitVec.xor_assoc, ← BitVec.xor_assoc k, BitVec.xor_self, BitVec.zero_xor]

/-! ## Poly1305 -/

/-- Clamping meets the requirements, and changes nothing in an `r` that meets them. -/
theorem clamp_spec (r : Vector Byte 16) :
    let Clamped (r : Vector Byte 16) := (r[3] < 16 ∧ r[7] < 16 ∧ r[11] < 16 ∧ r[15] < 16) ∧
      r[4].toNat % 4 = 0 ∧ r[8].toNat % 4 = 0 ∧ r[12].toNat % 4 = 0
    Clamped (clamped r) ∧ (Clamped r → clamped r = r) := by
  have top : ∀ b : Fin 256, BitVec.ofFin (w := 8) b &&& 15 < 16 ∧
      (BitVec.ofFin (w := 8) b < 16 → BitVec.ofFin (w := 8) b &&& 15 = .ofFin b) := by decide +kernel
  have bottom : ∀ b : Fin 256, (BitVec.ofFin (w := 8) b &&& 252).toNat % 4 = 0 ∧
      ((BitVec.ofFin (w := 8) b).toNat % 4 = 0 → BitVec.ofFin (w := 8) b &&& 252 = .ofFin b) := by decide +kernel
  replace top (b : Byte) : b &&& 15 < 16 ∧ (b < 16 → b &&& 15 = b) := top b.toFin
  replace bottom (b : Byte) : (b &&& 252).toNat % 4 = 0 ∧ (b.toNat % 4 = 0 → b &&& 252 = b) := bottom b.toFin
  have get (i : Nat) (hi : i < 16) : (clamped r)[i] = _ := Vector.getElem_ofFn ..
  refine ⟨?_, fun ⟨⟨a, b, c, d⟩, e, f, g⟩ => Vector.ext fun i hi => ?_⟩
  · simp only [get]
    exact ⟨⟨(top _).1, (top _).1, (top _).1, (top _).1⟩, (bottom _).1, (bottom _).1, (bottom _).1⟩
  · simp only [get, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    split
    next h => rcases h with rfl | rfl | rfl | rfl <;> exact (top _).2 ‹_›
    split
    next h => rcases h with rfl | rfl | rfl <;> exact (bottom _).2 ‹_›
    rfl

private theorem natOfBytesLE_and (X Y : Bytes) :
    natOfBytesLE (X.zipWith (· &&& ·) Y) = natOfBytesLE X &&& natOfBytesLE Y := by
  induction X generalizing Y with
  | nil => simp [natOfBytesLE]
  | cons a X ih => cases Y with
    | nil => simp [natOfBytesLE]
    | cons b Y =>
      have bit (a : Byte) (m i : Nat) : (a.toNat + 256 * m).testBit i = _ :=
        Nat.add_comm .. ▸ Nat.testBit_two_pow_mul_add m a.isLt i
      refine Nat.eq_of_testBit_eq fun i => ?_
      simp only [natOfBytesLE, List.zipWith_cons_cons, List.foldr_cons] at *
      rw [Nat.testBit_and, bit, bit, bit, ih]
      split <;> simp

theorem clamp_eq (r : Vector Byte 16) : clamp (natOfBytesLE r) = natOfBytesLE (clamped r) := by
  have mask : 0x0ffffffc0ffffffc0ffffffc0fffffff =
      natOfBytesLE [255, 255, 255, 15, 252, 255, 255, 15, 252, 255, 255, 15, 252, 255, 255, 15] := by decide
  have full (b : Byte) : b &&& 255#8 = b := BitVec.and_allOnes
  rw [clamp, mask, ← natOfBytesLE_and]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp at hi
  have : ∀ i < 16, i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  have := this i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [clamped, full]

theorem getElem_blocks (m : Bytes) (i : Nat) (h) : (blocks m)[i]'h = (m.drop (16 * i)).take 16 := by
  simp [blocks, List.take_eq_take_iff]

theorem length_blocks (m : Bytes) : (blocks m).length = ceilDiv m.length 16 := by simp [blocks]

/-- Only the last block can be shorter, and it is not empty. -/
theorem length_getElem_blocks (m : Bytes) (i : Nat) (h) : 1 ≤ ((blocks m)[i]'h).length ∧ ((blocks m)[i]'h).length ≤ 16 ∧
    (i + 1 < (blocks m).length → ((blocks m)[i]'h).length = 16) := by
  have := length_blocks m
  simp only [getElem_blocks, ceilDiv, List.length_take, List.length_drop] at *; omega

theorem natOfBytesLE_append (X Y : Bytes) :
    natOfBytesLE (X ++ Y) = natOfBytesLE X + 2 ^ (8 * X.length) * natOfBytesLE Y := by
  induction X with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    simp only [natOfBytesLE, List.cons_append, List.foldr_cons, List.length_cons] at *
    rw [ih, Nat.mul_succ, Nat.pow_add]; grind

theorem natOfBytesLE_lt (X : Bytes) : natOfBytesLE X < 2 ^ (8 * X.length) := by
  induction X with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    simp only [natOfBytesLE, List.foldr_cons, List.length_cons] at *
    have := b.isLt; rw [Nat.mul_succ, Nat.pow_add]; omega

/-- The clamped `r`, `s`, a block with its extra bit, and the accumulator after a list of blocks. -/
def r : Nat := clamp (natOfBytesLE (key.toList.take 16))
def s : Nat := natOfBytesLE (key.toList.drop 16)
def value (block : Bytes) : Nat := natOfBytesLE block + 2 ^ (8 * block.length)
def accumulate (r : Nat) (l : List Bytes) : Nat := l.foldl (fun Acc block => (Acc + value block) * r % P) 0

theorem Poly1305_eq (m : Bytes) :
    Poly1305 key m = bytesLE (n := 16) (.ofNat 128 (accumulate (r key) (blocks m) + s key)) := by
  simp only [Poly1305, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← clamp_eq, toList_block]
  congr 3
  · exact (List.foldl_hom GF.val (init := 0) fun _ _ => by
      simp [GF.val_mul, GF.val_add, GF.val_ofNat, value, r]).symm
  · exact congrArg natOfBytesLE (List.take_of_length_le (by simp))

theorem poly1305_mac_eq (m : Bytes) : poly1305_mac m key = Poly1305 key m := by
  simp only [Poly1305_eq, poly1305_mac, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, between, accumulate,
    blocks, List.foldl_map]
  congr 3
  · congr 1
    funext a i
    have := i.isLt
    simp only [ceilDiv] at this
    rw [Nat.mul_comm, natOfBytesLE_append]
    simp only [slice, toList_first, value, List.length_drop, Nat.add_sub_cancel_left, Nat.mul_comm i.val,
      show min ((1 + i.val) * 16 - 1) (m.length - 1) + 1 - 16 * i.val = min 16 (m.length - 16 * i.val) by omega]
    simp [natOfBytesLE, r, P]
  · exact congrArg natOfBytesLE (List.take_of_length_le (by simp))

/-- The product stays below `2^255`, and so below the `2^288` of the text and the `2^256` of erratum 6025. -/
theorem product_lt (Acc : Nat) (block : Bytes) (h : Acc < 2 ^ 130 ∧ block.length ≤ 16) :
    (Acc + value block) * r key < 2 ^ 255 := by
  have := natOfBytesLE_lt block
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 * block.length ≤ 128 by omega)
  have : r key < 2 ^ 124 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' (show _ < 2 ^ 131 by simp only [value] at *; omega) this) (by decide)

/-- With `r = 0`, the tag is `s`. -/
theorem tag_of_r_zero (m : Bytes) (h : r key = 0) : Poly1305 key m = bytesLE (n := 16) (.ofNat 128 (s key)) := by
  have (l : List Bytes) : accumulate 0 l = 0 := by induction l <;> simp_all [accumulate]
  rw [Poly1305_eq, h, this, Nat.zero_add]

theorem poly1305_key_gen_eq : poly1305_key_gen key nonce = oneTimeKey key nonce := by
  simp only [oneTimeKey, poly1305_key_gen, chacha20_block_eq, slice, List.drop_zero]

/-- The first 128 bits are clamped and form `r`, and the next 128 bits become `s`. -/
theorem r_s_oneTimeKey :
    r (oneTimeKey key nonce) = clamp (natOfBytesLE ((blockFunction key 0 nonce).toList.take 16)) ∧
      s (oneTimeKey key nonce) = natOfBytesLE (((blockFunction key 0 nonce).toList.drop 16).take 16) := by
  simp only [r, s, oneTimeKey, toList_first, List.take_take, List.drop_take, Nat.reduceSub, and_true]; congr

private theorem extendNonce_inj {c d : Vector Byte 4} {x y : Vector Byte 8} (h : extendNonce c x = extendNonce d y) :
    c = d ∧ x = y := by
  have h := congrArg Vector.toList h
  simp only [extendNonce, Vector.toList_append] at h
  simpa [Vector.toList_inj] using List.append_inj h (by simp)

/-- Senders that partition the nonces use no nonce twice. -/
theorem Partitioned.permittedNonces {senders} (h : Partitioned senders) :
    PermittedNonces (senders.flatMap fun sender => sender.2.map (extendNonce sender.1)) := by
  refine List.pairwise_flatMap.2 ⟨fun s hs => List.pairwise_map.2 ((h.2 s hs).imp fun ne e => ne (extendNonce_inj e).2),
    (List.pairwise_map.1 h.1).imp fun ne x hx y hy e => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  exact ne (extendNonce_inj e).1

/-! ## The AEAD construction -/

theorem padding_spec (n : Nat) : (padding n).length ≤ 15 ∧ 16 ∣ n + (padding n).length ∧ (16 ∣ n → padding n = []) := by
  simp [padding]; omega

theorem pad16_eq (x : Bytes) : pad16 x = padding x.length := by
  unfold pad16 padding
  split
  · rw [List.eq_replicate_iff]; simp; omega
  · congr 1; simp; omega

theorem chacha20_aead_encrypt_eq (aad iv constant plaintext : Bytes)
    (h : constant.length + iv.length = 12 ∧ plaintext.length ≤ P_MAX ∧ aad.length ≤ A_MAX) :
    let (ciphertext, tag) := chacha20_aead_encrypt aad key iv constant plaintext h
    ciphertext ++ tag = encrypt key (first 12 (constant ++ iv)) plaintext aad := by
  have (c : Bytes) : padding (aad ++ (padding aad.length ++ c)).length = padding c.length := by
    have := padding_spec aad.length
    unfold padding at *; congr 1; simp at *; omega
  simp only [chacha20_aead_encrypt, encrypt, macMessage, this, chacha20_encrypt_eq, poly1305_mac_eq, pad16_eq, poly1305_key_gen_eq,
    Id.run_pure, List.append_assoc, Vector.size, Vector.length_toList]

theorem decrypt_append (N A C : Bytes) (T : Vector Byte 16) (h) : AEAD_CHACHA20_POLY1305.decrypt key N A (C ++ T) h =
    (decrypt key (first 12 N) A C T (by bound)).map (·.toList) := by
  have (C' : Bytes) (T' h') (e : C' = C ∧ T' = T) : (decrypt key (first 12 N) A C' T' h' >>= fun P => pure P.toList) =
      (decrypt key (first 12 N) A C T (by bound)).map (·.toList) := by
    cases e.1; cases e.2; cases decrypt .. <;> rfl
  exact (dif_no (by simp) ..).trans (this _ _ _ ⟨by simp, by ext1; simp⟩)

/-- Decryption returns `P` exactly if `C` is the result of encrypting `P`. -/
theorem decrypt_eq_some (N A C P : Bytes) (h) : AEAD_CHACHA20_POLY1305.decrypt key N A C h = some P ↔
    ∃ h', C = AEAD_CHACHA20_POLY1305.encrypt key N P A h' := by
  constructor
  · intro e
    have long : ¬C.length < 16 := fun short => by cases (dif_yes short ..).symm.trans e
    obtain ⟨C, T, rfl⟩ : ∃ (X : Bytes) (T : Vector Byte 16), C = X ++ T :=
      ⟨C.take (C.length - 16), first 16 (C.drop (C.length - 16)), by
        rw [toList_first, List.take_of_length_le (i := 16) (by simp; omega), List.take_append_drop]⟩
    rw [decrypt_append, decrypt] at e; dsimp only at e
    split at e
    next tagged =>
      cases e
      exact ⟨by bound, by simp only [encrypt, Vector.toList_append, ChaCha20_ChaCha20, tagged]⟩
    next => cases e
  · intro ⟨h', e⟩
    simp only [encrypt, Vector.toList_append] at e
    subst e
    rw [decrypt_append, decrypt, if_yes rfl, Option.map_some, ChaCha20_ChaCha20]

instance : AEAD_CHACHA20_POLY1305.Correct := ⟨fun _ _ _ _ h _ => (decrypt_eq_some ..).2 ⟨h, rfl⟩⟩

/-- The message is authenticated exactly if it is authentic in the sense of RFC 5116. -/
theorem decrypt_isSome (N A C : Bytes) (h) :
    (AEAD_CHACHA20_POLY1305.decrypt key N A C h).isSome ↔ AEAD_CHACHA20_POLY1305.Authentic key N A C := by
  exact Option.isSome_iff_exists.trans (exists_congr fun _ => decrypt_eq_some ..)

/-- If a nonce is repeated, the XOR of the ciphertexts is that of the plaintexts, whatever the AAD. -/
theorem repeated_nonce_AEAD (X Y A B : Bytes) (h h') (i : Nat) (hi : i < X.length ∧ i < Y.length) :
    (encrypt key nonce X A h)[i] ^^^ (encrypt key nonce Y B h')[i] = X[i] ^^^ Y[i] := by
  simp only [encrypt, Vector.getElem_append_left hi.1, Vector.getElem_append_left hi.2]
  exact repeated_nonce (hi := hi) ..

/-- Concatenation does not keep the inputs apart. -/
theorem concatenated_not_injective : concatenated [[0], []] = concatenated [[], [0]] := rfl

/-- The numbers in 2.3 and 2.8. -/
theorem sizes : 2 ^ 32 * 64 = 256 * 2 ^ 30 ∧ P_MAX = (2 ^ 32 - 1) * 64 ∧ C_MAX = P_MAX + 16 ∧
    (∀ n, Fits 1 n ↔ n ≤ P_MAX) ∧ (2 ^ 64 - 1) * 64 = 1180591620717411303360 ∧ 2 ^ 64 = 18446744073709551616 := by
  simp [P_MAX]; omega

end Standards.Rfc8439
