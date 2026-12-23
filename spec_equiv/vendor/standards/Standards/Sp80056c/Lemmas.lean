import Standards.Basic.Lsb
import Standards.Sp800108.Lemmas
import Standards.Sp80056c

/-! The change of bit order on bytes, and the loops in closed form. -/
namespace Standards.Sp80056c
open Sp800108

/-! ## 3.1 -/

theorem regroup_append (X : Vector Bool 8) (Y : Bits) : regroup (X.toList ++ Y) = X.toList.reverse ++ regroup Y := by
  obtain ⟨⟨X⟩, h⟩ := X
  match X, h with
  | [_, _, _, _, _, _, _, _], _ => simp [regroup]

theorem regroup_bits (X : Bytes) : regroup (bits X) = bitsOfBytesLsb X := by
  induction X with
  | nil => rfl
  | cons b X ih => rw [bits, bitsOfBytesMsb_cons, regroup_append, ih, bitsOfBytesLsb_cons]; simp [bitsMsb]

theorem regroup_regroup (X : Bits) : regroup (regroup X) = X := by
  fun_induction regroup X with
  | case1 => simp [regroup, *]
  | case2 X h =>
    have short (Y : Bits) (hY : Y.length = X.length) : regroup Y = Y.reverse := by
      unfold regroup; split
      · match X, hY with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact (h _ _ _ _ _ _ _ _ _ rfl).elim
      · rfl
    rw [short _ (by simp), List.reverse_reverse]

/-- On whole bytes, a regrouped function maps bytes to bytes as FIPS 202 does. -/
theorem regrouped_bits {n : Nat} (f : Bits → Vector Bool (8 * n)) (M : Bytes) :
    (regrouped f (bits M)).toList = bits (bytesOfBitsLsb (f (bitsOfBytesLsb M))) := by
  rw [regrouped, toList_first, List.take_of_length_le (by simp), regroup_bits, ← bitsOfBytesLsb_bytesOfBitsLsb,
    ← regroup_bits (Vector.toList _), regroup_regroup]

/-! ## 4.1 -/

variable {L : Nat} (A : Auxiliary L) (Z : Bytes) (FixedInfo : Bits)

theorem H_congr {x y : Bits} (e : x = y) (h) : A.H x h = A.H y (e ▸ h) := by subst e; rfl

/-- `K(i)`. -/
def OneStep.K (h : 32 + 8 * Z.length + FixedInfo.length ≤ A.max_H_inputBits) (i : Nat) : Vector Bool A.H_outputBits :=
  A.H (bitsMsb (.ofNat 32 i) ++ bits Z ++ FixedInfo) (by simp; omega)

theorem OneStep.for_eq (h) (n : Nat) : (OneStep.for A Z FixedInfo h n).1 = .ofNat 32 n ∧
    (OneStep.for A Z FixedInfo h n).2.toList = (List.range n).flatMap fun i => K A Z FixedInfo h (i + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e : (OneStep.for A Z FixedInfo h n).1 + 1 = .ofNat 32 (n + 1) := by rw [ih.1, BitVec.ofNat_add]; rfl
    refine ⟨e, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← ih.2, List.flatMap_singleton]
    refine Vector.toList_append.trans (congrArg _ (congrArg _ (H_congr A ?_ _)))
    rw [e, bits, bitsOfBytesMsb_bytesBE (n := 4)]

theorem OneStep.KDM_eq : (KDM A Z FixedInfo).map (·.toList) =
    if h : 0 < L ∧ L ≤ (2 ^ 32 - 1) * A.H_outputBits ∧ 32 + 8 * Z.length + FixedInfo.length ≤ A.max_H_inputBits then
      some (((List.range (ceilDiv L A.H_outputBits)).flatMap fun i => K A Z FixedInfo h.2.2 (i + 1)).take L)
    else none := by
  have := ceilDiv_le_iff (m := L) (n := A.H_outputBits) (k := 2 ^ 32 - 1)
  unfold KDM
  split; · rw [dif_no (by omega)]; rfl
  dsimp only
  split; · rw [dif_no (by omega)]; rfl
  split; · rw [dif_no (by omega)]; rfl
  rw [dif_yes (by omega), ← (for_eq A Z FixedInfo (by omega) _).2]; rfl

/-! ## 5.3 -/

variable (E : Extraction) (o : Order) {mode : Mode}

def Outputs.toList : {es : List (Expansion mode)} → Outputs es → List Bits
  | [], _ => []
  | _ :: _, (x, rest) => x.toList :: rest.toList

theorem Multiple.for_eq (KDK) (es : List (Expansion mode)) : (Multiple.for E o KDK es).map Outputs.toList =
    es.mapM fun e => (KDF E.PRF o KDK e).map (·.toList) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.mapM_cons, ← ih, Multiple.for]
    cases KDF E.PRF o KDK e <;> cases Multiple.for E o KDK es <;> rfl

end Standards.Sp80056c
