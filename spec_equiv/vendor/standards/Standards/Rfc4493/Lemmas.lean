import Standards.Rfc4493
import Standards.Sp80038b.Lemmas

/-! AES-CMAC is CMAC of SP 800-38B with AES-128, without Mathlib. -/
namespace Standards.Rfc4493
open Sp80038a Sp80038b
variable {n : Nat}

/-- The bits of a string of octets. -/
def bits (x : Vector Byte n) : Vector Bool (8 * n) := first _ (bitsOfBytesMsb x)

theorem toList_bits (x : Vector Byte n) : (bits x).toList = bitsOfBytesMsb x := List.take_of_length_le (by simp)

theorem getElem_bits (x : Vector Byte n) (i : Nat) (h : i < 8 * n) : (bits x)[i] = x[i / 8][7 - i % 8] := by
  simp [bits, getElem_bitsOfBytesMsb]

theorem bits_xor (x y : Vector Byte n) : bits (x ^^^ y) = bits x ^^^ bits y := by
  ext i hi
  have : (x ^^^ y)[i / 8] = x[i / 8] ^^^ y[i / 8] := Vector.getElem_zipWith ..
  simp [getElem_bits, this]

theorem bits_bytesOfBitsMsb (X : Vector Bool (8 * n)) : bits (bytesOfBitsMsb X) = X := by
  rw [← Vector.toList_inj, toList_bits, bitsOfBytesMsb_bytesOfBitsMsb]

theorem bits_shiftLeft (x : Vector Byte n) : bits (shiftLeft x) = Sp80038b.shiftLeft (bits x) := by
  simp only [shiftLeft, bits_bytesOfBitsMsb, Sp80038b.shiftLeft, toList_bits]

theorem bits_MSB (x : Vector Byte n) (h h') : #v[MSB x h] = Standards.MSB 1 (bits x) h' := by
  ext i hi; simp [MSB, bits, show i = 0 by omega]

variable (K : Vector Byte 16)

/-- AES-128 under `K` as a function on blocks of 128 bits. -/
def CIPH : Block 128 → Block 128 := onBits (n := 16) (AES_128 K)

theorem bits_AES_128 (x : Vector Byte 16) : bits (AES_128 K x) = CIPH K (bits x) := by
  rw [← Vector.toList_inj, toList_bits]
  exact (bitsOfBytesMsb_onBits _ _ _ (toList_bits x)).symm

theorem bits_constants : bits const_Zero = zeros 128 ∧ bits const_Rb = R 128 := by decide +kernel

theorem Generate_Subkey_eq : (bits (Generate_Subkey K).1, bits (Generate_Subkey K).2) = SUBK (CIPH K) := by
  have step (x : Vector Byte 16) : bits (if MSB x = 0 then shiftLeft x else shiftLeft x ^^^ const_Rb) =
      if Standards.MSB 1 (bits x) = #v[0] then Sp80038b.shiftLeft (bits x)
      else Sp80038b.shiftLeft (bits x) ^^^ R 128 := by
    rw [← bits_MSB x (by decide)]
    cases MSB x <;> simp [bits_xor, bits_shiftLeft, bits_constants]
  simp only [Generate_Subkey, SUBK, step, bits_AES_128, bits_constants]

theorem AES_CMAC_eq {len : Nat} (M : Vector Byte len) :
    bits (AES_CMAC K M) = CMAC (CIPH K) (bitsOfBytesMsb M) 128 := by
  have steps (n : Nat) (flag : Bool) (h : 1 ≤ n ∧ 16 * (n - 1) ≤ len ∧ (len = 16 * (n - 1) → n = 1) ∧
      (flag → len = 16 * (n - 1) + 16) ∧ (¬flag → len < 16 * (n - 1) + 16)) :
      bits (AES_128 K ((if h : flag = true then first 16 (M.toList.drop (16 * (n - 1))) ^^^ (Generate_Subkey K).1
        else padding (M.toList.drop (16 * (n - 1))) ^^^ (Generate_Subkey K).2) ^^^
        (between 1 (n - 1)).foldl (fun X i => AES_128 K (X ^^^ block 16 M.toList ⟨i.1 - 1, by simp; omega⟩))
          const_Zero)) = CMAC (CIPH K) (bitsOfBytesMsb M) 128 := by
    have le : len ≤ 16 * (n - 1) + 16 := by cases flag <;> simp at h <;> omega
    rw [CMAC_eq (n := n) (u := 8 * (len - 16 * (n - 1))) _ _ _ _
      (segments (n - 1) 128 (bitsOfBytesMsb (M.toList.take (16 * (n - 1)))) (by simp; omega))
      (first _ (bitsOfBytesMsb (M.toList.drop (16 * (n - 1)))))
      (by rw [flatten_segments, toList_first, List.take_of_length_le (i := 8 * _) (by simp), ← bitsOfBytesMsb_append,
        List.take_append_drop]) h.1 (by omega), bits_AES_128, bits_xor, xor_comm, ← Generate_Subkey_eq]
    have whole (X : Block 128) (h) : Standards.MSB 128 X h = X := by ext; simp
    rw [whole]
    refine congrArg (CIPH K) ?_
    congr 1
    · rw [chain, show (segments (n - 1) 128 _ _).toList = (between 1 (n - 1)).map fun i =>
          bits (block 16 M.toList ⟨i.1 - 1, by simp; omega⟩) from ?_, List.foldl_map, ← bits_constants.1]
      · exact (List.foldl_hom bits fun _ _ => by rw [bits_AES_128, bits_xor]).symm
      · refine List.ext_getElem (by simp [between]) fun i hi _ => ?_
        ext j hj
        simp [between, bits, getElem_bitsOfBytesMsb, block, show (i * 128 + j) / 8 = 16 * i + j / 8 by omega,
          show (i * 128 + j) % 8 = j % 8 by omega]
    · split
      next t =>
        rw [dif_yes (by have := h.2.2.2.1 t; omega), bits_xor, xor_comm]
        congr 1; ext; simp [bits, getElem_bitsOfBytesMsb]
      next t =>
        rw [dif_no (by have := h.2.2.2.2 t; omega), bits_xor, xor_comm, padding, bits_bytesOfBitsMsb]
        congr 1
        rw [← Vector.toList_inj, Vector.toList_cast, Vector.toList_cast]
        simp [Vector.toList_append, Vector.toList_push]
  simp only [AES_CMAC, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine steps _ (if ceilDiv len const_Bsize = 0 then false else if (len mod const_Bsize).val = 0 then true else false) ?_
  simp only [ceilDiv, Standards.mod, const_Bsize]
  by_cases e : (len + (16 - 1)) / 16 = 0 <;> simp [e] <;> omega

theorem truncate_eq {len : Nat} (M : Vector Byte len) (t : Nat) (h) :
    truncate t (AES_CMAC K M) h = CMAC (CIPH K) (bitsOfBytesMsb M) t h := by
  rw [CMAC_MSB, ← AES_CMAC_eq]
  simp only [truncate, Standards.MSB, toList_bits]

theorem Verify_MAC_eq {len : Nat} (M : Vector Byte len) (T' : Bytes) :
    Verify_MAC K M T' = VER (CIPH K) 128 (bitsOfBytesMsb M) (bitsOfBytesMsb T') := by
  rw [Bool.eq_iff_iff, VER_iff, ← AES_CMAC_eq, toList_bits]
  simp only [Verify_MAC, ite_eq_left_iff, Bool.false_eq_true, imp_false, Decidable.not_not]
  exact ⟨congrArg _, bitsOfBytesMsb_inj⟩

theorem Verify_MAC.truncated_eq {len : Nat} (M : Vector Byte len) (t : Nat) (T' : Bits) (h) :
    Verify_MAC.truncated t K M T' h = VER (CIPH K) t (bitsOfBytesMsb M) T' h := by
  simp only [truncated, VER, truncate_eq]

end Standards.Rfc4493
