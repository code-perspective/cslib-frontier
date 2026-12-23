import Standards.Basic.Lemmas
import Standards.Modes

/-! Lemmas on `Standards.Modes`, without Mathlib. -/
namespace Standards

theorem natOfBitsLsb_lt (X : Bits) : natOfBitsLsb X < 2 ^ len(X) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [testBit_natOfBitsLsb, hi]

@[simp] theorem getElem_LSB (s X h) (i : Nat) (hi : i < s) : (LSB s X h)[i] = X[len(X) - s + i] := by simp [LSB]

@[simp] theorem getElem_MSB (s X h) (i : Nat) (hi : i < s) : (MSB s X h)[i] = X[i] := by simp [MSB]

theorem int_lt (X : Bits) : int X < 2 ^ len(X) := by simpa [int, natOfBitsMsb] using natOfBitsLsb_lt X.reverse

theorem int_binary (x s h) : int (binary x s h) = x := by
  simp [int, binary, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem binary_int (X : Bits) : (binary (int X) len(X) (int_lt X)).toList = X := by
  refine List.ext_getElem (by simp) fun i _ h => ?_
  simp [int, binary, natOfBitsMsb, bitsMsb, ← BitVec.getLsbD_eq_getElem, testBit_natOfBitsLsb,
    List.getElem?_reverse (show len(X) - 1 - i < len(X) by omega), show len(X) - 1 - (len(X) - 1 - i) = i by omega, h]

theorem bitsOfBytesMsb_onBits {n : Nat} (f : Vector Byte n → Vector Byte n) (x : Vector Byte n)
    (X : Vector Bool (8 * n)) (e : X.toList = bitsOfBytesMsb x) : (onBits f X).toList = bitsOfBytesMsb (f x) := by
  have : bytesOfBitsMsb X = x := Vector.toList_inj.1 (bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb, e]))
  simp [onBits, this, List.take_of_length_le]

theorem onBits_onBits {n : Nat} {f g : Vector Byte n → Vector Byte n} (inv : ∀ x, g (f x) = x)
    (X : Vector Bool (8 * n)) : onBits g (onBits f X) = X := by
  have e := (bitsOfBytesMsb_bytesOfBitsMsb X).symm
  rw [← Vector.toList_inj, bitsOfBytesMsb_onBits g _ _ (bitsOfBytesMsb_onBits f _ X e), inv, e]

end Standards
