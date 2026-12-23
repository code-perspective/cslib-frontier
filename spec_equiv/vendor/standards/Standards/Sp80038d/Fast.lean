import Standards.Basic.Recompile
import Standards.Sp80038d.Lemmas

/-! Compiled code multiplies blocks as numbers. -/
namespace Standards.Sp80038d

def mul.fast (X Y : Block) : Block := bitsLsb (multiple 0x87#128 (value Y) (value X).toNat 128)

@[csimp] theorem mul.eq_fast : @mul = @mul.fast := by
  funext X Y; rw [mul.fast, ← value_mul, bitsLsb_value]

recompile GHASH GCM_AE GCM_AD GMAC GMAC_verify

end Standards.Sp80038d
