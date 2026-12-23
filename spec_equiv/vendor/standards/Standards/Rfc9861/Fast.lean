import Standards.Basic.Recompile
import Standards.Rfc9861.Lemmas

/-!
A twin of sections 2 to 6 whose time is linear in the length of the input. Each function is proved equal to the
definition of the same name, and `csimp` makes compiled code in importing files call it. Appendix A has no twin.
-/
namespace Standards.Rfc9861
namespace Fast

def TurboSHAKE (r : Nat) (M : Bytes) (D : Byte) (L : Nat) (hr : 0 < r ∧ r < 200) : Vector Byte L :=
  have : NeZero r := ⟨by omega⟩
  let P := pad r M D
  squeeze r L hr (absorb KP r (P.length / r) (zeroBytes 200) P) []

@[csimp] theorem TurboSHAKE_eq : @Rfc9861.TurboSHAKE = @TurboSHAKE := by
  funext r M D L hr; exact have : NeZero r := ⟨by omega⟩; Rfc9861.TurboSHAKE_eq ..

def KT (T : Instance) (cv : Nat) (M C : Bytes) (L : Nat) (h : Short M ∧ Short C) : Vector Byte L :=
  let S := merge M C
  if S.length ≤ 8192 then T S 0x07 L else T (finalNode @T cv S (length_merge M C h)) 0x06 L

@[csimp] theorem KT_eq : @Rfc9861.KT = @KT := by funext T cv M C L h; exact Rfc9861.KT_eq ..

end Fast

recompile TurboSHAKE128 TurboSHAKE256 KT128 KT256 HopMAC128 HopMAC256 k12_256 k12_512 registry

end Standards.Rfc9861
