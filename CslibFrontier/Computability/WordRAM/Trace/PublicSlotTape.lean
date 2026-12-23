/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckedPublicClock
public import CslibFrontier.Computability.WordRAM.Trace.EventDecode
public import CslibFrontier.Computability.WordRAM.Trace.PublicRowInputs
public import CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Install the command tape from physical clock outputs

Read three command bits per event at a constant stride, skipping the state checks
and each raw probe. The native writer consumes one tag and payload per tick,
including idle commands. The two decoders agree on all eight bit patterns.

## Main results

* `physicalCommandIndex_val` gives the first command offset and the stride between ticks.
* `observed_install` runs the installer on the physical circuit wires, preserving
  every memory cell outside the tape.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Jobs Jobs.Writer Turing.MultiTapeTM

/-- The native installer decodes the trailing event bits exactly as the public circuit does. -/
private theorem readCommand_pair (w : ℕ) (row : BitString (outputWidth w)) :
    let bits : BitString 3 := row ∘ Fin.natAdd (probeWidth w)
    SlotInstaller.pair (bits 0).toNat (bits 1).toNat (bits 2).toNat =
      (commandTag (readCommand w row), commandPayload (readCommand w row)) := by
  let bits : BitString 3 := row ∘ Fin.natAdd (probeWidth w)
  change SlotInstaller.pair (bits 0).toNat (bits 1).toNat (bits 2).toNat =
    (commandTag (command (BitString.equivFin 3 bits).val),
      commandPayload (command (BitString.equivFin 3 bits).val))
  have hlist : List.ofFn bits = [bits 0, bits 1, bits 2] := by
    simp [List.ofFn_succ]
  rw [← ofBits_ofFn, hlist]
  cases bits 0 <;> cases bits 1 <;> cases bits 2 <;>
    simp [SlotInstaller.pair, commandTag, commandPayload, command, ofBits, Nat.bit]

/-- If event words are stored in their given row positions, the installer supplies the exact
literal tape of optional commands, including the tag and payload of every idle slot. -/
private theorem installed_commandTape (w t src dst : ℕ) (events : Fin t → BitString (outputWidth w))
    (m : ℕ → ℕ) (hsep : src + t * outputWidth w ≤ dst)
    (hsrc : ∀ (i : Fin t) (j : Fin 3),
      m (src + i.val * outputWidth w + j.val) =
        (events i (Fin.natAdd (probeWidth w) j)).toNat) :
    let commands := List.ofFn fun i => readCommand w (events i)
    let out := SlotInstaller.afterSlots t (SlotInstaller.initial src dst t (outputWidth w) m)
    ∀ j < 2 * t, out.mem (dst + j) = (commandTape commands)[j]?.getD 0 := by
  let commands := List.ofFn fun i => readCommand w (events i)
  let out := SlotInstaller.afterSlots t (SlotInstaller.initial src dst t (outputWidth w) m)
  change ∀ j < 2 * t, out.mem (dst + j) = (commandTape commands)[j]?.getD 0
  intro j hj
  let i : Fin t := ⟨j / 2, by omega⟩
  have hi : i.val < commands.length := by simp [commands]
  have hhead : commands[i.val] = readCommand w (events i) := List.getElem_ofFn hi
  obtain ⟨hma, hmb⟩ := commandTape_pair commands i.val hi
  have hstep : 3 ≤ outputWidth w := by unfold outputWidth; omega
  have h := SlotInstaller.mem_pair src dst t (outputWidth w) m hstep hsep i
  dsimp only at h
  have h₀ : m (src + i.val * outputWidth w) =
      (events i (Fin.natAdd (probeWidth w) 0)).toNat := hsrc i 0
  have h₁ : m (src + i.val * outputWidth w + 1) =
      (events i (Fin.natAdd (probeWidth w) 1)).toNat := hsrc i 1
  have h₂ : m (src + i.val * outputWidth w + 2) =
      (events i (Fin.natAdd (probeWidth w) 2)).toNat := hsrc i 2
  have hp := readCommand_pair w (events i)
  dsimp only [Function.comp_def] at hp
  rw [h₀, h₁, h₂, hp] at h
  have he : j = 2 * i.val ∨ j = 2 * i.val + 1 := by
    dsimp [i]
    omega
  rcases he with he | he
  · rw [he, hma, hhead]
    exact h.1
  · rw [he, hmb, hhead, ← Nat.add_assoc]
    exact h.2

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- Evaluation of the complete checked public clock, in its physical output wire ordering. -/
@[expose] def physicalOutputs (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    BitString (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation (graphInput s xs y)

/-- Rows of actual physical event output wires, after the public state check prefix. -/
@[expose] def physicalEvents (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    Fin t → BitString (outputWidth w) :=
  BitString.block (physicalOutputs emit addr sel cmp family alu w p t s advice xs y ∘
    Fin.castSucc ∘ Fin.natAdd (t * ((r + 2) * 1)))

/-- The three command wires of a tick follow its raw probe. -/
@[expose] def physicalCommandIndex (r w t : ℕ) (i : Fin t) (j : Fin 3) :
    Fin (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  Fin.castSucc (Fin.natAdd (t * ((r + 2) * 1))
    (finProdFinEquiv (i, Fin.natAdd (probeWidth w) j)))

/-- The actual bit indices have the constant event-row stride used by the native installer. -/
theorem physicalCommandIndex_val (r w t : ℕ) (i : Fin t) (j : Fin 3) :
    (physicalCommandIndex r w t i j).val =
      (t * ((r + 2) * 1) + probeWidth w) + i.val * outputWidth w + j.val := by
  simp only [physicalCommandIndex, Fin.val_castSucc, Fin.val_natAdd, finProdFinEquiv_apply_val,
    Nat.mul_comm (outputWidth w)]
  omega

/-- Read one optional job command per tick from the circuit's physical event outputs. -/
@[expose] def physicalSlots (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : List (Option Command) :=
  List.ofFn fun i =>
    readCommand w (physicalEvents emit addr sel cmp family alu w p t s advice xs y i)

/-- Idle slots are retained so the physical command tape has a fixed size. -/
@[simp] theorem physicalSlots_length (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    (physicalSlots emit addr sel cmp family alu w p t s advice xs y).length = t :=
  List.length_ofFn

/-- Address of the first command bit in a memory image laid out in flat physical wire order. -/
@[expose] def commandSource (r w t output : ℕ) : ℕ :=
  output + (t * ((r + 2) * 1) + probeWidth w)

/-- Room for a probe implies room for the complete event stride. -/
theorem stride_fit {w : ℕ} (h : Fits w (probeWidth w)) : Fits w (outputWidth w) := by
  have hw : 4 ≤ w := by
    by_contra! hsmall
    interval_cases w <;> simp [Fits, probeWidth] at h
  clear h
  unfold Fits outputWidth probeWidth
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

/-- On the original physical command wires, the fixed native installer supplies the tape
required by the public writer. This step preserves all addresses outside that tape. -/
theorem observed_install (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (output input : ℕ) (m : ℕ → ℕ)
    (hsep : commandSource r w t output + t * outputWidth w ≤ input)
    (hfit : Fits w (input + 2 * t))
    (hbits : ∀ (i : Fin t) (j : Fin 3),
      m (output + (physicalCommandIndex r w t i j).val) =
        (physicalOutputs emit addr sel cmp family alu w p t s advice xs y
          (physicalCommandIndex r w t i j)).toNat) :
    ∃ result : Data 12, ExecWithin w SlotInstaller.code
      (SlotInstaller.initial (commandSource r w t output) input t (outputWidth w) m)
      result (21 * t + 2) ∧
      (∀ j < 2 * t, result.mem (input + j) =
        (commandTape (physicalSlots emit addr sel cmp family alu w p t s advice xs y))[j]?.getD 0)
      ∧ ∀ a, a < input ∨ input + 2 * t ≤ a → result.mem a = m a := by
  let source := commandSource r w t output
  let result := SlotInstaller.afterSlots t (SlotInstaller.initial source input t (outputWidth w) m)
  have hstride : 3 ≤ outputWidth w := by unfold outputWidth; omega
  have hstep : Fits w (outputWidth w) := stride_fit (hfit.of_le (by
    unfold commandSource at hsep
    omega))
  have hthree := hstep.of_le hstride
  have hsrc (i : Fin t) (j : Fin 3) :
      m (source + i.val * outputWidth w + j.val) =
        (physicalEvents emit addr sel cmp family alu w p t s advice xs y i
          (Fin.natAdd (probeWidth w) j)).toNat := by
    have h := hbits i j
    rw [physicalCommandIndex_val, ← Nat.add_assoc, ← Nat.add_assoc] at h
    exact h
  have hmem : ∀ i < t, ∀ j < 3, Fits w (m (source + i * outputWidth w + j)) := by
    intro i hi j hj
    rw [hsrc ⟨i, hi⟩ ⟨j, hj⟩]
    exact hthree.of_le ((Bool.toNat_le _).trans (by decide))
  refine ⟨result, (SlotInstaller.code_exec w source input t (outputWidth w) m hthree hstride
    hstep (hfit.of_le (hsep.trans (Nat.le_add_right ..))) hfit hmem).1, ?_, fun a ha =>
      SlotInstaller.mem_outside source input t (outputWidth w) m a ha⟩
  exact EventOutput.installed_commandTape w t source input _ m hsep hsrc

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
