import Standards.Fips197.Kernel
import Standards.Rfc3394.Lemmas

/-! The example of 4.1, evaluated by the kernel one step at a time. -/
namespace Standards.Rfc3394
open Fips197 hiding State
open Sp80038f

/-- `A`, `R1` and `R2` before the first step and after each step, as printed. -/
def registers_4_1 : Vector (BitVec 64 × BitVec 64 × BitVec 64) 13 := #v[
  (0xA6A6A6A6A6A6A6A6, 0x0011223344556677, 0x8899AABBCCDDEEFF),
  (0xF4740052E82A2250, 0x74CE86FBD7B805E7, 0x8899AABBCCDDEEFF),
  (0x06BA4EBDE7768D09, 0x74CE86FBD7B805E7, 0xD132EE38147E76F8),
  (0xFC967627BE93720B, 0xFE6E8D679C5D3460, 0xD132EE38147E76F8),
  (0x5896EA9028EE203F, 0xFE6E8D679C5D3460, 0x07B2BD973E36A6FC),
  (0x93AEA71B258D90C6, 0x25F5A3ADC2195401, 0x07B2BD973E36A6FC),
  (0xE3EE986344D878F1, 0x25F5A3ADC2195401, 0xF14863BB1E9CA90A),
  (0x2BFC21B2C20E4001, 0xB556D35ED8CEF052, 0xF14863BB1E9CA90A),
  (0x4BE8CE99C0A43A75, 0xB556D35ED8CEF052, 0x64BAE5818D0570BB),
  (0xEBE1CE91067024FA, 0xBE114B343EB00981, 0x64BAE5818D0570BB),
  (0x5A9C7B1F5B1C3B4C, 0xBE114B343EB00981, 0x4FD3D2B7D74FBB42),
  (0x93B71967EED41FF7, 0xAEF34BD8FB5A7B82, 0x4FD3D2B7D74FBB42),
  (0x1FA68B0A8112B447, 0xAEF34BD8FB5A7B82, 0x9D3E862371D2CFE5)]

/-- The registers after step `t`, in the order that shifting gives them. -/
def state_4_1 (t : Nat) (h : t < 13 := by omega) : State :=
  let (A, R₁, R₂) := registers_4_1[t]
  (bitsMsb A, if t % 2 = 0 then [bitsMsb R₁, bitsMsb R₂] else [bitsMsb R₂, bitsMsb R₁])

abbrev KEK_4_1 : KEK 4 := bytesBE 0x000102030405060708090A0B0C0D0E0F

set_option maxHeartbeats 800000 in
theorem step_4_1 (t : Nat) (h : t < 12) : step (AES KEK_4_1) (t + 1) (state_4_1 t) = state_4_1 (t + 1) := by
  delta AES CIPHER KEYEXPANSION SUBBYTES SUBWORD MIXCOLUMNS mulWord
  simp only [SBOX_eq, mul_eq_multiple]
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  iterate 12 (revert h; decide +kernel)
  omega

theorem steps_4_1 (t : Nat) (h : t < 13) : steps (AES KEK_4_1) (state_4_1 0) t = state_4_1 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, ih (by omega), step_4_1 t (by omega)]

theorem example_4_1 : wrap (Nk := 4) (bytesBE 0x000102030405060708090A0B0C0D0E0F) defaultIV
    #v[bitsMsb 0x0011223344556677#64, bitsMsb 0x8899AABBCCDDEEFF#64] =
    #v[bitsMsb 0x1FA68B0A8112B447#64, bitsMsb 0xAEF34BD8FB5A7B82#64, bitsMsb 0x9D3E862371D2CFE5#64] := by
  rw [← Vector.toList_inj, wrap_eq]
  exact congrArg (fun s : State => s.1 :: s.2) (steps_4_1 12 (by omega))

end Standards.Rfc3394
