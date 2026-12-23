/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ObservedPath

/-!
# Counting the complete register and event guesses of a native clock

For fixed slots and register rows, exactly one event assignment has the emitted format.
Its weight survives precisely when the bank checks and memory replay succeed. This
identifies the sum with the terminal projection of `PublicCount.observed`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean PublicWiring PublicBuses
open Probe

variable {t r w k : ℕ}

/-- Test the register transitions, all emitted bits, and all memory reads after initialization. -/
def Valid (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (s : Row r k) (m : ℕ → ℕ)
    (xs : Fin t → BinaryChoice.Slot w) (ys : Fin t → Row r k)
    (es : Fin t → BitString (EventOutput.outputWidth w)) : Prop :=
  (replayMemory (List.ofFn fun j => Probe.readProbe (w + 1) w (es j ∘ Fin.castAdd 3)) m).isSome ∧
    BankAccepts cmp (clockSignals family alu w p) t xs (readRow s) ys ∧
    ∀ j, let y := PublicBuses.previous s ys j
      List.ofFn (es j) = EventOutput.format w (y .status).val
        (clockSignals family alu w p (readRow y) (xs j)).action

/-- The contribution of the guessed terminal register row, including the zero-clock case. -/
def terminalWeight {R : Type*} [Zero R] (s : Row r k) (ys : Fin t → Row r k)
    (g : Result r → R) : R := (readRow (terminalRow s ys)).elim 0 g

open Classical in
/-- Sum away the guessed event tape, retaining the checked terminal result. -/
theorem count_events {R : Type*} [AddCommMonoid R] (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → BinaryChoice.Slot w)
    (ys : Fin t → Row r (busWidth r w s.pc t)) (g : Result r → R) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    (∑ es, if Valid cmp family alu p start (adviceMemory advice) xs ys es then
      terminalWeight start ys g else 0) = (PublicCount.observed emit addr sel cmp family alu
        w p t s advice xs ((rowBits r k t).symm ys)).elim 0 (fun z => g z.result) := by
  classical
  intro k start
  let bank := BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys
  let mem (es : Fin t → BitString (EventOutput.outputWidth w)) :=
    (replayMemory (List.ofFn fun j => Probe.readProbe (w + 1) w (es j ∘ Fin.castAdd 3))
      (adviceMemory advice)).isSome
  let f es := if mem es ∧ bank then terminalWeight start ys g else 0
  let x := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
  let run := EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  let canonical := BitString.block (run.eval interpretation x ∘ Fin.natAdd (t * ((r + 2) * 1)))
  trans f canonical
  · rw [← EventOutput.sum_emitted emit addr sel cmp family alu (word_le_busWidth _ _ _ _)
      p start ys xs f]
    apply Finset.sum_congr rfl
    intro es _
    let emitted := ∀ j, let y := PublicBuses.previous start ys j
      List.ofFn (es j) = EventOutput.format w (y .status).val
        (clockSignals family alu w p (readRow y) (xs j)).action
    have hv : Valid cmp family alu p start (adviceMemory advice) xs ys es ↔
        mem es ∧ bank ∧ emitted := Iff.rfl
    by_cases he : emitted
    · rw [ite_eq_left he]
      simp [hv, he, f]
    · rw [ite_eq_right he]
      simp [hv, he]
  · have hc := PublicClock.all_circuitry_iff addr sel cmp family alu (pc := s.pc) p start ys xs
    have hm := EventOutput.eval_checkMemory_verdict advice run x
    have hr := EventOutput.eval_circuitry_checks emit addr sel cmp family alu
      (word_le_busWidth r w s.pc t) p x
    unfold PublicCount.observed PublicCount.graphCircuit PublicCount.graphInput
    dsimp only
    rw [EventOutput.eval_checkMemory_outputs, hr, (rowBits r k t).apply_symm_apply ys]
    change f canonical = (if _ then if _ then _ else none else none).elim 0 _
    dsimp only at hc
    by_cases hb : bank
    · rw [ite_eq_left (hc.mpr hb)]
      by_cases he : mem canonical
      · rw [ite_eq_left (hm.mpr he)]
        simp only [f, he, hb, and_self, ↓reduceIte, terminalWeight]
        change (readRow (terminalRow start ys)).elim 0 g =
          ((readRow (terminalRow start ys)).map _).elim 0 _
        cases readRow (terminalRow start ys) <;> rfl
      · rw [ite_eq_right (mt hm.mp he)]
        simp [f, he]
    · rw [ite_eq_right (mt hc.mp hb)]
      simp [f, hb]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
