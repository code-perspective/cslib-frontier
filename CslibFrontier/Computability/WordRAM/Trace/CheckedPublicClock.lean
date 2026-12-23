/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventClock
public import CslibFrontier.Computability.WordRAM.Trace.EventMemory

/-!
# The checked public clock and its input bits

The public clock with event outputs is followed by one memory sorter, whose verdict is the last
output. Its input is the pinned initial row, then the witnessed rows, then the slot bits. The
physical outputs, the observed job path and the writer's halt memory all evaluate this circuit or
its clock part on this input, so the command wires that the writer reads and those that the
observer checks are the same wires.

## Main definitions

* `graphCircuit`: the event clock of a program followed by the memory sorter for its advice.
* `graphInput`: the initial row, the witnessed rows and the slot bits in input order.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput

/-- The checked public clock, whose designated outputs are the retained public buses and
the memory verdict. -/
@[expose] def graphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    Circuit signature (clockWidth (rowWidth r (busWidth r w s.pc t)) (w + 1) t)
      (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  EventOutput.checkMemory advice (EventOutput.circuitry emit addr sel cmp family alu w
    (busWidth r w s.pc t) t (word_le_busWidth _ _ _ _) p)

/-- The pinned initial row followed by the witnessed rows and slot bits of the public clock. -/
@[expose] def graphInput {r w t : ℕ} (s : Registers r) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    BitString (clockWidth (rowWidth r (busWidth r w s.pc t)) (w + 1) t) :=
  Fin.append (Fin.append (packedRow (initialRow (busWidth r w s.pc t) s)) y) (slotBits xs)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
