/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterGraph
public import CslibFrontier.Computability.WordRAM.Trace.WriterVerdict

/-!
# The augmented public graph with fixed stream outputs

The checked public clock `graphCircuit` is a circuit whose designated outputs include the
physical command wires. The augmented graph runs it next to the clock of the fixed native writer.
The writer's source tape is filled from those command wires, and the final reads of the
writer's reserved stream are exposed on fixed output pins. One memory verdict checks the
writer's probes together with the final reads.

## Main definitions

* `writerReadAddress`: the address of each final stream read, counted from the writer's base.
* `augmentedGraphCircuit`: both clocks with the writer's memory check and the read pins.
* `augmentedReadOutputIndex`: the output pin of each final stream read.

## Main results

* `augmentedReadOutputIndex_injective`: distinct final reads have distinct output pins.
* `eval_augmentedGraphCircuit_read`: the read pins return the proposed stream bits.
* `size_augmentedGraphCircuit`: the two clocks, one sorter and six gates account for every gate.
* `writerFits_of_fits`: a word bound that does not mention the stream length gives
  `WriterFits`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

/-- The writer fits the word once the word holds the writer's base followed by one scratch
chunk past each possible job and a bound on the reserved stream. -/
theorem writerFits_of_fits {r w n t : ℕ}
    (h : Fits w (writerBase r w t + ((t + 2) * (n / 8) + 1 + (2 * (w + 1) * t + n / 8)))) :
    WriterFits r w n t := by
  have := StreamPipeline.bitCount_le w n t
  unfold WriterFits
  fits

/-- The final reads of the reserved stream, at consecutive addresses from the writer's base. -/
@[expose] def writerReadAddress (r w n t : ℕ) (h : WriterFits r w n t)
    (i : Fin (StreamPipeline.bitCount w n t)) : Fin (2 ^ (w + 1)) :=
  ⟨writerBase r w t + i.val, by
    have hf := h.of_le (Nat.add_le_add_left (le_max_right ..) (writerBase r w t))
    exact (Nat.add_lt_add_left i.isLt _).trans (hf.mono (Nat.le_succ w))⟩

/-- Combine the public clock and the writer's clock with one memory check for the writer and
fixed pins for its final stream reads. -/
@[expose] def augmentedGraphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :=
  let W := w + 1
  attachWriter (graphCircuit emit addr sel cmp family alu W p t s advice)
    (writerClock emit addr sel cmp family alu W n t dst) []
    (writerSourceIndex r W t) (writerSource r W t h.writerInput_le) (writerReadAddress r W n t h)

/-- The output pin of each final read. It depends on neither clock's witness. -/
@[expose] def augmentedReadOutputIndex (r w n t : ℕ) (i : Fin (StreamPipeline.bitCount w n t)) :
    Fin (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1) :=
  Fin.castSucc (Fin.natAdd _ i)

/-- Distinct final reads have distinct output pins. -/
theorem augmentedReadOutputIndex_injective (r w n t : ℕ) :
    Function.Injective (augmentedReadOutputIndex r w n t) :=
  (Fin.castSucc_injective _).comp (Fin.natAdd_injective _ _)

/-- The read pins return the proposed stream bits, whatever the two clocks' inputs. -/
theorem eval_augmentedGraphCircuit_read (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : BitString (clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t))
    (ys : BitString (clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)))
      ((w + 1) + 1) (writerTicks (w + 1) n t)))
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t))
    (i : Fin (StreamPipeline.bitCount (w + 1) n t)) :
    (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
      interpretation (Fin.append (Fin.append xs ys) bs)
      (augmentedReadOutputIndex r (w + 1) n t i) = bs i := by
  unfold augmentedGraphCircuit augmentedReadOutputIndex
  exact (congrFun (eval_attachWriter_outputs _ _ _ _ _ _ xs ys bs) (Fin.natAdd _ i)).trans
    (Fin.append_right _ _ _)

/-- The two clock circuits and one augmented memory sorter account for every gate. -/
theorem size_augmentedGraphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    let W := w + 1
    let rows := t * 3 + writerTicks W n t + StreamPipeline.bitCount W n t
    (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).size =
      (graphCircuit emit addr sel cmp family alu W p t s advice).size +
      (writerClock emit addr sel cmp family alu W n t dst).size +
      (traceCheck (Nat.clog 2 rows) (W + 1) W).size + 6 := by
  dsimp only [augmentedGraphCircuit]
  rw [size_attachWriter, List.length_nil, Nat.zero_add]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
