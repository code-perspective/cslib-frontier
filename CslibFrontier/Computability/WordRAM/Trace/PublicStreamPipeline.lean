/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
public import CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead
public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# A single native program for installation, writing and final readback

The three phases use disjoint register banks and share memory. Each phase starts
with its own initial registers and the memory left by the preceding phase.

## Main results

* `exec_of_phases` composes the installer and writer executions with a final read loop,
  preserving the writer verdict and memory.
* `clock_le` bounds the instruction budget in terms of the word width, the number
  of ticks and one extra chunk.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline

/-- The writer registers lie between the 12 installer and 5 readback registers. -/
abbrev writeBank (i : Fin 23) : Fin 40 := Fin.natAdd 12 (Fin.castAdd 5 i)

/-- Install the command pairs, run the writer, and read the final stream in order. -/
@[expose] def code (dst : Fin 23) : Code .exact 40 :=
  SlotInstaller.code.followedBy ((writeTapeCode dst).followedBy FinalRead.code)

/-- The number of output bits reserved for readback by the public bounds. -/
abbrev bitCount (w n t : ℕ) : ℕ := processorCount w n t * (n / 8)

/-- The reserved readback bits exceed the stream budget `2 * (w + 1) * t` by at most one
chunk of `n / 8` bits. -/
theorem bitCount_le (w n t : ℕ) : bitCount w n t ≤ 2 * (w + 1) * t + n / 8 :=
  Nat.div_mul_le_self _ _

/-- Initialize all three disjoint register banks with one shared memory. -/
@[expose] def initial (w n source stride input base t : ℕ) (m : ℕ → ℕ) : Data 40 :=
  (SlotInstaller.initial source input t stride m).banks
    ((initialTape n base input t m).banks
      (FinalRead.initial base (bitCount w n t) m).regs).regs

/-- Instruction budget of installation, writing and final readback. -/
def clock (w n t : ℕ) : ℕ :=
  (21 * t + 2) + ((6 * headerWidth n + 23) * t + 6 + (5 * bitCount w n t + 2))

/-- The combined instruction budget is linear in the public time times the word width, plus
one rounded chunk. -/
theorem clock_le (w n t : ℕ) (hwidth : Fits w n.sqrt) :
    clock w n t ≤ (16 * w + 54) * t + 5 * (n / 8) + 10 := by
  have hheader : headerWidth n ≤ w := headerWidth_le_iff.mpr hwidth
  have hbits := bitCount_le w n t
  have hwrite := Nat.mul_le_mul_right t
    (show 6 * headerWidth n + 23 ≤ 6 * w + 23 by omega)
  calc
    clock w n t ≤ (21 * t + 2) + ((6 * w + 23) * t + 6 +
        (5 * (2 * (w + 1) * t + n / 8) + 2)) := by
      unfold clock
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right hwrite 6)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hbits) 2)) _
    _ = _ := by ring

/-- Independently verified installation and writing run as one native program. The final loop
is charged five ticks per output bit plus two, retaining the verdict and all memory. -/
theorem exec_of_phases (w n source stride input base t : ℕ) (m : ℕ → ℕ) (dst : Fin 23)
    (tape : Data 12) (written : Data 23)
    (hinstall : ExecWithin w SlotInstaller.code (SlotInstaller.initial source input t stride m)
      tape (21 * t + 2))
    (hwrite : ExecWithin w (writeTapeCode dst) (initialTape n base input t tape.mem)
      written ((6 * headerWidth n + 23) * t + 6))
    (hfit : 0 < bitCount w n t → Fits w (base + bitCount w n t)) :
    ∃ result : Data 40,
      ExecWithin w (code dst) (initial w n source stride input base t m) result (clock w n t) ∧
        result.regs (writeBank dst) = written.regs dst ∧ result.mem = written.mem := by
  let count := bitCount w n t
  let regs := (FinalRead.initial base count written.mem).regs
  have read := (FinalRead.exec w base count written.mem hfit).within
  have inner := (hwrite.banks_left regs).seq (read.banks_right written regs)
  obtain ⟨result, run, high⟩ := hinstall.followedBy inner rfl
  refine ⟨result, run, ?_, ?_⟩
  · change (result.comap (Fin.natAdd 12)).regs (Fin.castAdd 5 dst) = _
    rw [high, Data.extend_regs_of_forall_ne _ _ _ (fun i he => by
      have heq := congrArg Fin.val he
      change 23 + i.val = dst.val at heq
      omega)]
    simp only [Data.banks, Fin.addCases_left]
  · change (result.comap (Fin.natAdd 12)).mem = _
    rw [high, Data.extend_mem, FinalRead.afterReads_mem]

end Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline
