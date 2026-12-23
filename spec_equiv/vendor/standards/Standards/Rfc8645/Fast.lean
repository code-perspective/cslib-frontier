import Standards.Basic.Recompile
import Standards.Rfc8645.Lemmas

/-! Compiled code multiplies blocks as numbers. -/
namespace Standards.Rfc8645
open Sp80038d (value bitsLsb_value)

def mul.fast {n : Nat} [GCM.BlockSize n] (X Y : V n) : V n := bitsLsb (multiple (low n) (value Y) (value X).toNat n)

@[csimp] theorem mul.eq_fast : @mul = @mul.fast := by
  funext n _ X Y; rw [mul.fast, ← value_mul, bitsLsb_value]; rfl

recompile GHASH GCM_ACPKM_Encrypt GCM_ACPKM_Decrypt GCM_ACPKM_Master.GHASH GCM_ACPKM_Master_Encrypt
  GCM_ACPKM_Master_Decrypt joint

end Standards.Rfc8645
