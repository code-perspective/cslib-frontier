import Standards.Basic.Recompile
import Standards.Rfc8018.Lemmas

/-! Compiled code iterates in constant space. -/
namespace Standards.Rfc8018
open Rfc8017 (Positive)

def PBKDF1.T.fast (Hash : Hash) (P S : Bytes) (h : (P ++ S).length < Hash.max) (c : Nat) (_ : 1 ≤ c) :
    Vector Byte Hash.L :=
  Nat.repeat (fun X => Hash X.toList (by have := Hash.sizes; bound)) (c - 1) (Hash (P ++ S) h)

@[csimp] theorem PBKDF1.T.eq_fast : @T = @T.fast := by funext Hash P S h c hc; exact T_eq ..

/-- The last of the `U_j` and their sum. -/
def F.fast (PRF : PRF) (P S : Bytes) (c : Positive) (i : Nat)
    (h : P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax ∧ i < 2 ^ 32) : Vector Byte PRF.hLen :=
  let U₁ := PRF P (S ++ INT i)
  (Nat.repeat (fun s => let U := PRF P s.1.toList (by have := PRF.sizes; bound); (U, s.2 ^^^ U)) (c - 1) (U₁, U₁)).2

@[csimp] theorem F.eq_fast : @F = @F.fast := by
  funext PRF P S ⟨c, hc⟩ i h
  obtain ⟨c, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  suffices _ = ((U PRF P S i h (c + 1))[c], F PRF P S ⟨c + 1, hc⟩ i h) from (congrArg (·.2) this).symm
  simp only [Nat.add_one_sub_one]
  induction c with
  | zero => rw [F_one, getElem_U_zero]; rfl
  | succ c ih =>
    rw [Nat.repeat, Nat.iterate, ← Nat.repeat, ih (by omega), F_succ PRF P S ⟨c + 1, by omega⟩, getElem_U_succ]
    simp only [getElem_U_of_lt _ _ _ (show c < c + 1 + 1 by omega)]

recompile PBKDF1 PBKDF2 PBES1_Encryption PBES1_Decryption PBKDF2Algorithms

end Standards.Rfc8018
