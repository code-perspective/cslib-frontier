import Standards.Basic.Recompile
import Standards.Sp80038c.Lemmas

/-! Compiled code cuts a string into blocks in one pass. -/
namespace Standards.Sp80038c

def padded.fast (X : Bits) : Vector Block (ceilDiv len(X) 128) :=
  let X' := first (128 * ceilDiv len(X) 128) (X ++ (zeros (128 * ceilDiv len(X) 128 - len(X))).toList)
  .ofFn fun i => .ofFn fun j => X'[128 * i.val + j.val]

@[csimp] theorem padded.eq_fast : @padded = @padded.fast := by
  funext X; ext i hi j hj; simp [padded, padded.fast, block]

recompile blocksA format appendixA

end Standards.Sp80038c
