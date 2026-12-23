import Standards.Basic.Binary
import Standards.Modes.Lemmas
import Standards.Rfc5116.Lemmas
import Standards.Rfc5297

/-! The operations of RFC 5297 bit by bit, the counters, and decryption, without Mathlib. -/
namespace Standards.Rfc5297
open Fips197 (Combination)
open Rfc5116 (AEAD bytesOfBitsMsb_eq_iff)
open Sp80038a Figures
variable {Nk Nr n : Nat} [Combination Nk Nr]

/-! ## Notation and doubling -/

/-- The zeros are as many as are necessary. -/
theorem pad_eq (X : Bits) (h) : (pad X h).toList = Sp80038a.pad 128 X := by
  have : (-((len(X) : Int) + 1) % 128).toNat = 127 - len(X) := by omega
  simp [pad, Sp80038a.pad, this, Vector.toList_cast, Vector.toList_push]

theorem getElem_xorend (A : Bits) (B : Vector Bool n) (h) (i : Nat) (hi : i < len(A)) :
    (xorend A B h)[i] = if h' : i < len(A) - n then A[i] else A[i] ^^ B[i - (len(A) - n)] := by
  simp only [xorend, leftmost, rightmost, Vector.getElem_cast, Vector.getElem_append]
  split
  · simp
  · simp [show len(A) - n + (i - (len(A) - n)) = i by omega]

theorem dbl_bitsMsb (x : BitVec 128) : dbl (bitsMsb x) = bitsMsb (double 0x87#128 x) := by
  have shift : Sp80038b.shiftLeft (bitsMsb x) = bitsMsb (x <<< 1) := by
    ext i hi
    by_cases h : i = 127
    · simp [Sp80038b.shiftLeft, h]
    · simp [Sp80038b.shiftLeft, show 1 + i < 128 by omega, show ¬127 - i = 0 by omega]
      congr 1; omega
  have : (bitsMsb x)[0] = x.msb := by simp [BitVec.msb_eq_getLsbD_last]
  rw [dbl, double, this, shift]
  cases x.msb
  · rfl
  · ext; simp

/-- The subkeys of CMAC are `dbl(L)` and `dbl(dbl(L))`. -/
theorem SUBK_eq (CIPH_K : Block 128 → Block 128) :
    Sp80038b.SUBK CIPH_K = (dbl (CIPH_K zero), dbl (dbl (CIPH_K zero))) := by
  have (L : Block 128) : (if MSB 1 L = #v[0] then Sp80038b.shiftLeft L else Sp80038b.shiftLeft L ^^^ Sp80038b.R 128) =
      dbl L := by
    have first : MSB 1 L = #v[L[0]] := by ext i hi; simp [show i = 0 by omega]
    rw [first, dbl, show Sp80038b.R 128 = bitsMsb 0x87#128 by decide +kernel]
    cases L[0] <;> simp
  simp only [Sp80038b.SUBK, this]; rfl

/-! ## S2V -/

theorem foldl_terms {α β : Type} (f : β → α → β) (S : Vector α n) (x : α) (D : β) :
    (between 1 n).foldl (fun D i => f D (term (S.push x) i.val (by omega))) D = S.toList.foldl f D := by
  have list : S.toList = (between 1 n).map fun i => term (S.push x) i.val (by omega) :=
    List.ext_getElem (by simp [between]) fun i h _ => by simp at h; simp [between, term, h]
  rw [list, List.foldl_map]

theorem S2V_push (K : HalfKey Nk) (S : Vector Bits n) (Sn : Bits) (h) : S2V K (S.push Sn) h =
    if _ : len(Sn) ≥ 128 then S2V_long K S Sn (by simp; omega) else S2V_short K S Sn (by simp; omega) := by
  refine .trans (b := AES_CMAC K (if _ : len(Sn) ≥ 128 then xorend Sn (chain K S) else dbl (chain K S) ^^^ pad Sn)) ?_
    (by split <;> rfl)
  let T (Sn : Bits) (D : Block 128) : Bits := if _ : len(Sn) ≥ 128 then xorend Sn D else dbl D ^^^ pad Sn
  simp only [S2V, dif_no (Nat.succ_ne_zero n), List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  exact congrArg (AES_CMAC K) (congr (congrArg T Vector.getElem_push_eq)
    (foldl_terms (fun D Si => dbl D ^^^ AES_CMAC K Si) ..))

/-- The value of the chain after some components can be computed once. -/
theorem chain_append (K : HalfKey Nk) (S S' : List Bits) :
    chain K (S ++ S') = S'.foldl (fun D Si => dbl D ^^^ AES_CMAC K Si) (chain K S) := List.foldl_append

/-- The output of CMAC on each component can be computed once. -/
theorem chain_map (K : HalfKey Nk) (S : List Bits) :
    chain K S = (S.map (AES_CMAC K)).foldl (fun D Ci => dbl D ^^^ Ci) (AES_CMAC K zero) := List.foldl_map.symm

/-! ## The counter -/

theorem int_append (X Y : Bits) : int (X ++ Y) = 2 ^ len(Y) * int X + int Y := by
  simp [int, natOfBitsMsb, natOfBitsLsb_append, Nat.add_comm]

theorem int_inj {X Y : Vector Bool n} (h : int X = int Y) : X = Y := by
  rw [← bitsMsb_ofNat_natOfBitsMsb X, ← bitsMsb_ofNat_natOfBitsMsb Y]; exact congrArg (bitsMsb <| .ofNat n ·) h

theorem int_rightmost (X : Bits) (r s : Nat) (h : len(X) = r + s) :
    int (rightmost X s) = int X % 2 ^ s ∧ int (leftmost X r) = int X / 2 ^ s := by
  have e : X = (leftmost X r).toList ++ (rightmost X s).toList := by
    simp [leftmost, rightmost, MSB, LSB, h, List.take_of_length_le (show len(X.drop r) ≤ s by simp; omega)]
  have := congrArg int e
  have lt := int_lt (rightmost X s)
  rw [int_append, Vector.length_toList] at *
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt lt]
  exact ⟨rfl, rfl⟩

theorem int_add (X : Block 128) (i : Nat) : int (add X i) = (int X + i) % 2 ^ 128 ∧
    int (add32 X i) = 2 ^ 32 * (int X / 2 ^ 32) + (int X + i) % 2 ^ 32 ∧
    int (add64 X i) = 2 ^ 64 * (int X / 2 ^ 64) + (int X + i) % 2 ^ 64 := by
  have h32 := int_rightmost X 96 32 (by simp)
  have h64 := int_rightmost X 64 64 (by simp)
  refine ⟨(int_binary ..).trans ?_, ((congrArg int Vector.toList_append).trans (int_append ..)).trans ?_,
    ((congrArg int Vector.toList_append).trans (int_append ..)).trans ?_⟩  <;>
  simp only [int_binary, val_mod, h32, h64, Vector.length_toList] <;> omega

theorem bitand_mask (V : Block 128) : bitand V mask = clear V := by
  have : ∀ i : Fin 128, mask[i] = (i.val ≠ 64 ∧ i.val ≠ 96) := by decide +kernel
  ext i hi
  have := this ⟨i, hi⟩
  simp only [bitand, clear, Vector.getElem_zipWith, Vector.getElem_set]
  repeat' split
  all_goals simp_all [@eq_comm _ _ i]

theorem testBit_int (X : Block 128) (i : Nat) (h : i < 128) : (int X).testBit i = X[127 - i] := by
  simp [int, natOfBitsMsb, testBit_natOfBitsLsb, h]

/-- On a cleared counter, the narrow additions are the wide one while no carry leaves the word. -/
theorem add_clear (X : Block 128) (i : Nat) :
    (i ≤ 2 ^ 31 → add32 (clear X) i = add (clear X) i) ∧
      (i ≤ 2 ^ 63 + 2 ^ 31 → add64 (clear X) i = add (clear X) i) := by
  have := int_add (clear X) i
  have lt := int_lt (clear X)
  have h31 := testBit_int (clear X) 31 (by omega)
  have h63 := testBit_int (clear X) 63 (by omega)
  rw [show (clear X)[127 - 31] = false by simp [clear]] at h31
  rw [show (clear X)[127 - 63] = false by simp [clear]] at h63
  simp only [Vector.length_toList, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at *
  exact ⟨fun _ => int_inj (by omega), fun _ => int_inj (by omega)⟩

/-- These bounds are the greatest, and the limits on the plaintext admit more blocks. -/
theorem add_clear_ne : ∃ X, add32 (clear X) (2 ^ 31 + 1) ≠ add (clear X) (2 ^ 31 + 1) ∧
    add64 (clear X) (2 ^ 63 + 2 ^ 31 + 1) ≠ add (clear X) (2 ^ 63 + 2 ^ 31 + 1) ∧
    2 ^ 31 + 1 < (2 ^ 39 - 128 + 127) / 128 ∧ 2 ^ 63 + 2 ^ 31 + 1 < (2 ^ 71 - 128 + 127) / 128 := by
  have : int (clear (.replicate 128 1)) = 0xffffffffffffffff7fffffff7fffffff := by decide +kernel
  have := int_add (clear (.replicate 128 1)) (2 ^ 31 + 1)
  have := int_add (clear (.replicate 128 1)) (2 ^ 63 + 2 ^ 31 + 1)
  refine ⟨.replicate 128 1, fun e => ?_, fun e => ?_, by decide⟩ <;> have := congrArg (int ·.toList) e <;> omega

/-- No counter repeats within the limits on the plaintext. -/
theorem add_distinct (X : Block 128) {len i j : Nat} (hij : i < j) (hj : j < (len + 127) / 128) :
    (len ≤ 8 * 2 ^ 132 → add X i ≠ add X j) ∧ (len ≤ 2 ^ 39 - 128 → add32 X i ≠ add32 X j) ∧
      (len ≤ 2 ^ 71 - 128 → add64 X i ≠ add64 X j) := by
  have := int_add X i
  have := int_add X j
  refine ⟨fun _ e => ?_, fun _ e => ?_, fun _ e => ?_⟩ <;> have := congrArg (int ·.toList) e <;> omega

/-! ## Encryption and decryption -/

theorem CTR_CTR (P : Bits) (K : HalfKey Nk) (X : Block 128) : (CTR (CTR P K X) K X).toList = P :=
  List.ext_getElem (by simp) fun i h _ => by simp [CTR]

/-- The narrow additions give the same ciphertext while no carry leaves the word. -/
theorem CTR32_eq (P : Bits) (K : HalfKey Nk) (X : Block 128) (h : PermittedLength32 len(P))
    (short : len(P) ≤ 128 * (2 ^ 31 + 1)) :
    CTR32 P K X h = CTR P K X :=
  congrArg Vector.ofFn (funext fun j => by rw [(add_clear X _).1 (by omega)])

theorem CTR64_eq (P : Bits) (K : HalfKey Nk) (X : Block 128) (h : PermittedLength64 len(P))
    (short : len(P) ≤ 128 * (2 ^ 63 + 2 ^ 31 + 1)) :
    CTR64 P K X h = CTR P K X :=
  congrArg Vector.ofFn (funext fun j => by rw [(add_clear X _).2 (by omega)])

/-- The counter mode of SP 800-38A, bit by bit, where the counter block `T_j` is `T (j - 1)`. -/
theorem toList_CTR_Encryption (f : Block 128 → Block 128) (T : Nat → Block 128) (P : Bits) (h) :
    (CTR_Encryption f (sequence _ fun j _ => T (j - 1)) (.ofBits 128 P h)).toBits.toList =
      P.mapIdx fun i b => b ^^ (f (T (i / 128)))[i % 128] := by
  have := count_rest 128 h
  refine List.ext_getElem (by simp; omega) fun i _ hi => ?_
  simp only [List.length_mapIdx] at hi
  simp only [CTR_Encryption, Blocks.toBits, Blocks.ofBits, Vector.getElem_toList, Vector.getElem_append]
  split
  · simp [sequence, term, segments, block, Nat.div_add_mod]
  · have e : count len(P) 128 - 1 = i / 128 := by omega
    simp only [getElem_xor, getElem_LSB, getElem_MSB, Vector.getElem_toList, sequence, term, Vector.getElem_ofFn,
      List.getElem_mapIdx, Nat.add_sub_cancel, e]
    congr 2 <;> omega

theorem CTR_eq_CTR_Encryption (P : Bits) (K : HalfKey Nk) (X : Block 128) (h) : (CTR P K X).toList =
    (CTR_Encryption (E K) (sequence _ fun j _ => add (clear X) (j - 1)) (.ofBits 128 P h)).toBits.toList := by
  rw [toList_CTR_Encryption, CTR]
  exact List.ext_getElem (by simp) fun _ _ _ => by
    rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_mapIdx]; rfl

/-- `X+i` counts with the standard incrementing function of SP 800-38A. -/
theorem add_succ (X : Block 128) (i : Nat) : add X 0 = X ∧ add X (i + 1) = increment (add X i) := by
  have lt := int_lt X
  rw [Vector.length_toList] at lt
  refine ⟨int_inj ((int_add ..).1.trans (Nat.mod_eq_of_lt lt)), int_inj ((int_add ..).1.trans (Eq.trans ?_ (int_binary ..).symm))⟩
  rw [val_mod, (int_add ..).1]; omega

theorem xor_stream {p m : Nat} (P : Vector Bool p) (K : HalfKey Nk) (V : Block 128) (h) :
    (P ^^^ leftmost (Vector.ofFn fun i : Fin m => E K (add (bitand V mask) i)).flatten p h).toList = CTR P K V := by
  have (g : Nat → Block 128) (h) : (P ^^^ leftmost (Vector.ofFn fun i : Fin m => g i).flatten p h).toList =
      (Vector.ofFn fun j : Fin len(P) => P.toList[j] ^^ (g (j / 128))[j.val % 128]).toList :=
    List.ext_getElem (by simp) fun i _ _ => by simp [leftmost]
  rw [CTR, ← bitand_mask]
  exact this (fun i => E K (add (bitand V mask) i)) h

theorem SIV_ENCRYPT_eq (K : Key Nk) (P : Bits) (AD : Vector Bits n) (h) : SIV_ENCRYPT K P AD h = SIV_encrypt K P AD h :=
  congrArg (S2V (K1 K) (AD.push P) ++ ·) (Vector.toList_inj.1 ((xor_stream ..).trans (by rw [toList_first, List.take_length]; rfl)))

theorem SIV_DECRYPT_eq (K : Key Nk) (Z : Bits) (AD : Vector Bits n) (h) : SIV_DECRYPT K Z AD h = SIV_decrypt K Z AD h := by
  simp only [SIV_decrypt, ne_eq, ite_not]
  simp only [SIV_DECRYPT, xor_stream, K1, K2]
  refine ite_congr rfl (fun _ => congrArg some (Vector.toList_inj.1 ?_)) fun _ => rfl
  rw [Vector.toList_cast, xor_stream]

/-- Decryption returns `P` exactly if `Z` is the result of encrypting `P`. -/
theorem SIV_DECRYPT_eq_some (K : Key Nk) (Z P : Bits) (AD : Vector Bits n) (h) :
    (SIV_DECRYPT K Z AD h).map (·.toList) = some P ↔ (SIV_ENCRYPT K P AD h.2).toList = Z := by
  simp only [SIV_DECRYPT_eq, SIV_ENCRYPT_eq, SIV_decrypt, SIV_encrypt, ne_eq, ite_not, apply_ite (Option.map _),
    Option.map_some, Option.map_none, Option.ite_none_right_eq_some, Option.some.injEq, Vector.toList_append,
    Vector.toList_cast]
  constructor
  · rintro ⟨e, rfl⟩
    rw [e, CTR_CTR]
    simp [leftmost, rightmost, MSB, LSB, show len(Z) - (len(Z) - 128) = 128 by omega,
      List.take_of_length_le (l := Z.drop 128)]
  · intro e
    have V : leftmost Z 128 = S2V (K1 K) (AD.push P) := Vector.toList_inj.1 (by simp [leftmost, MSB, ← e])
    have C : (rightmost Z (len(Z) - 128)).toList = CTR P (K2 K) (S2V (K1 K) (AD.push P)) := by
      simp [rightmost, LSB, ← e, List.take_of_length_le]
    rw [V, C, CTR_CTR]; exact ⟨rfl, rfl⟩

/-! ## The AEAD algorithms -/

theorem bytes_eq_some {m : Nat} (X : Option (Vector Bool m)) (h : m = 8 * n) (Y : Bytes) :
    (do let x ← X; return (bytesOfBitsMsb (x.cast h)).toList) = some Y ↔ X.map (·.toList) = some (bitsOfBytesMsb Y) := by
  cases X <;> simp [bytesOfBitsMsb_eq_iff, Vector.toList_cast]

theorem decrypt_eq_some (K : Vector Byte (8 * Nk)) (N A C P : Bytes) :
    decrypt Nk K N A C = some P ↔ (encrypt Nk K N P A).toList = C := by
  rw [encrypt, bytesOfBitsMsb_eq_iff, Vector.toList_cast, decrypt]
  split
  · exact iff_of_false (by simp) fun e => by have := congrArg List.length e; simp at this; omega
  · rw [← SIV_DECRYPT_eq_some _ (bitsOfBytesMsb C) (h := by bound)]
    exact bytes_eq_some ..

variable (A_MAX N_MAX : Nat) [NeZero A_MAX] [NeZero N_MAX]

instance : (AEAD_AES_SIV_CMAC_256 A_MAX N_MAX).Correct := ⟨fun _ _ _ _ _ _ => (decrypt_eq_some ..).2 rfl⟩
instance : (AEAD_AES_SIV_CMAC_384 A_MAX N_MAX).Correct := ⟨fun _ _ _ _ _ _ => (decrypt_eq_some ..).2 rfl⟩
instance : (AEAD_AES_SIV_CMAC_512 A_MAX N_MAX).Correct := ⟨fun _ _ _ _ _ _ => (decrypt_eq_some ..).2 rfl⟩

/-- The three algorithms decrypt what they encrypt, and nothing else. -/
theorem registry_correct {id : Nat} {X : AEAD} (h : registry A_MAX N_MAX id = some X) : X.Correct ∧ X.Exact := by
  unfold registry at h
  split at h <;> cases h <;> refine ⟨inferInstance, fun K N A C P _ e => ?_⟩ <;> have e := (decrypt_eq_some ..).1 e <;>
    have := congrArg List.length e <;> exact ⟨by bound, e.symm⟩

end Standards.Rfc5297
