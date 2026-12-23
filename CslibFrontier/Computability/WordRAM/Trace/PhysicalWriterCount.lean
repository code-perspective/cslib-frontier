/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckedEvents
public import CslibFrontier.Computability.WordRAM.Trace.CheckedPublicClock
public import CslibFrontier.Computability.WordRAM.Trace.WriterTraceReplay

/-!
# Final memory of a writer on the physical public clock

The clock retains the halt word and the memory obtained by replaying raw probes.
The reserved idle address must start at zero. The comparison assumes that command
emission succeeds at every register state, which excludes appendBit instructions.

## Main results

* `clockHaltMemory_eq` recovers the native result for each accepted witness.
* `sum_clockHaltMemory` sums weights on halt words and final memories.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

open Classical in
/-- The observed auxiliary clock keeps checked halts with their chronological final
memory. The probe wires are those of the physical circuit, including idle reads. -/
@[expose] noncomputable def clockHaltMemory (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (m : ℕ → ℕ) :
    Option (ℕ × (ℕ → ℕ)) :=
  let k := busWidth r w s.pc t
  let bits := (EventOutput.circuitry emit addr sel cmp family alu w k t
    (word_le_busWidth _ _ _ _) p).eval interpretation (graphInput s xs y)
  let events := BitString.block (bits ∘ Fin.natAdd (t * ((r + 2) * 1)))
  if PublicClock.Accepts addr sel cmp family alu w p t s xs y then
    match readRow (terminalRow (initialRow k s) (rowBits r k t y)) with
    | some (.halt v) =>
      (replayMemory (List.ofFn (EventOutput.readProbe w ∘ events)) m).map fun m' => (v, m')
    | _ => none
  else none

/-- For an accepted register witness, replaying the decoded probes gives the native
halt word and final memory. The comparison discards the final registers. -/
theorem clockHaltMemory_eq (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (hcmd : ∀ s : Registers r, ∃ es, Jobs.emit p s = some es) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (m : ℕ → ℕ) (hs : ∀ i, Fits w (s.regs i)) (hblank : m (2 ^ w) = 0) :
    clockHaltMemory emit addr sel cmp family alu w p t s xs y m =
      @ite _ (PublicClock.Accepts addr sel cmp family alu w p t s xs y) (Classical.propDecidable _)
        ((replay w (erase p) t xs (.running (s.attach m))).bind haltedMemory) none := by
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let ys := rowBits r k t y
  let events := BitString.block
    ((EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p).eval
      interpretation (graphInput s xs y) ∘ Fin.natAdd (t * ((r + 2) * 1)))
  classical
  unfold clockHaltMemory
  refine if_ctx_congr Iff.rfl (fun hc => ?_) fun _ => rfl
  obtain ⟨result, decoded⟩ := checked_events emit addr sel cmp family alu p s xs y hs hc
  let path := generateWith w (compiledEvent family alu w p) t xs (.next s)
  have same : path = generate w p t xs (.next s) :=
    generateWith_eq w p _ (fun st u h => compiledEvent_eq family alu w p st u h
      (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs
  change path.map (fun z => z.result) = _ at result
  change (match readRow (terminalRow start ys) with
    | some (.halt v) => (replayMemory (List.ofFn (EventOutput.readProbe w ∘ events)) m).map
        (fun m' => (v, m'))
    | _ => none) = _
  rw [← haltMemory_generate_eq_replay w p hcmd t xs s m,
    ← same, ← result]
  cases hz : path with
  | none => simp [haltMemory]
  | some z =>
    obtain ⟨hlog, _, hpad⟩ := decoded z hz
    change accesses events = z.log at hlog
    cases hh : z.result with
    | next | fault => simp [haltMemory, hh]
    | halt v =>
      simp only [Option.map_some, hh, haltMemory, Option.bind_some]
      change (replayMemory (List.ofFn fun j => EventOutput.readProbe w (events j)) m).map
        (fun m' => (v, m')) = _
      rw [← replay_accesses events _ hblank hpad, hlog]

/-- Summing the physical clock's witness rows and slots transfers every halt-memory weight to
the native clock with exactly its binary multiplicity. -/
theorem sum_clockHaltMemory {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (hcmd : ∀ s : Registers r, ∃ es, Jobs.emit p s = some es) (t : ℕ) (s : Registers r)
    (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) (hblank : m (2 ^ w) = 0)
    (f : (ℕ × (ℕ → ℕ)) → M) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      (clockHaltMemory emit addr sel cmp family alu w p t s xs y m).elim 0 f) =
    ((paths w (erase p) t (.running (s.attach m))).map
      (fun c => (haltedMemory c).elim 0 f)).sum := by
  classical
  let k := busWidth r w s.pc t
  rw [← sum_replay (M := M) w (erase p) t (.running (s.attach m)) hs
    (fun c => (haltedMemory c).elim 0 f)]
  apply Finset.sum_congr rfl
  intro xs _
  let canonical := fun j => (trajectory (clockSignals family alu w p) t xs
    (some (.next s)) j).row k
  have hRows (y : BitString (t * rowWidth r k)) :
      PublicClock.Accepts addr sel cmp family alu w p t s xs y ↔
        y = (rowBits r k t).symm canonical :=
    (accepts_iff addr sel cmp family alu w p t s xs hs.1 y).trans
      (rowBits r k t).eq_symm_apply.symm
  simp_rw [clockHaltMemory_eq emit addr sel cmp family alu w p hp hcmd t s _ _ m hs.1 hblank,
    hRows]
  have he (y : BitString (t * rowWidth r k)) :
      (if y = (rowBits r k t).symm canonical then
          (replay w (erase p) t xs (.running (s.attach m))).bind haltedMemory
        else none).elim 0 f =
      if y = (rowBits r k t).symm canonical then
        (replay w (erase p) t xs (.running (s.attach m))).elim 0
          (fun c => (haltedMemory c).elim 0 f)
      else 0 := by
    split <;> cases replay w (erase p) t xs (.running (s.attach m)) <;> rfl
  simp [he]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
