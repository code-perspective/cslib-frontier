/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.WriterTraceReplay
import CslibFrontier.Computability.WordRAM.Trace.PhysicalWriterCount
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Counting the augmented public graph through its stream outputs

A witness of the augmented public graph consists of the public clock's witness, the writer
clock's slots and rows, and proposed bits for the reserved stream. The writer witness is
accepted when its clock checks pass, its terminal row halts with word one, and the memory
verdict holds. Fix a public witness whose observed path halts with output one. Weighting each
accepted writer witness by a function of the read pins and summing over the writer witnesses
and the proposed bits gives that function on the stream that the writer produces from the
path's jobs, or zero when the path's command stream does not decode. A public witness with a
decodable stream therefore reaches the read pins exactly once.

## Main definitions

* `WriterAccepts`: the writer witness passes the clock checks, the halt test and the memory
  verdict of the augmented graph.
* `augmentedOutputCount`: the weighted count over writer witnesses, gated by the public halt.

## Main results

* `sum_augmented_writer`: the sum over writer witnesses is a sum over the native writer's
  paths, weighting each halt with word one by its final memory.
* `augmentedOutputCount_eq`: the count is the weight of the stream written from the accepted
  jobs, and zero when the public path rejects or its job stream is malformed.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits.Boolean Jobs Jobs.Writer BinaryChoice RowAdjacency
open OutputBuses PublicBuses PublicWiring EventOutput

/-- Flattened successive rows of the writer's clock. -/
abbrev WriterRows (w n t : ℕ) :=
  BitString (writerTicks w n t * rowWidth 40 (busWidth 40 w 0 (writerTicks w n t)))

/-- The writer witness passes the writer clock's comparisons, its terminal row halts with
word one, and the memory verdict of the augmented graph holds. The verdict also checks the
proposed stream bits against the writer's final memory. -/
@[expose] def WriterAccepts (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → Slot (w + 1)) (ys : WriterRows (w + 1) n t)
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) : Prop :=
  let W := w + 1
  let u := writerTicks W n t
  let start := writerInitial r W n t
  let k := busWidth 40 W 0 u
  let circuit := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  let inputs := Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs
  PublicClock.Accepts addr sel cmp family alu W (writerInstructions dst) u start slots ys ∧
    readRow (terminalRow (initialRow k start) (rowBits 40 k u ys)) = some (.halt 1) ∧
    circuit.eval interpretation inputs (Fin.last _) = true

private theorem writerAccepts_iff (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → Slot (w + 1)) (ys : WriterRows (w + 1) n t)
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
    let W := w + 1
    let u := writerTicks W n t
    let start := writerInitial r W n t
    let bits := physicalOutputs emit addr sel cmp family alu W p t s advice xs y
    let mem := writerMemory r W t h.writerInput_le (bits ∘ writerSourceIndex r W t)
    WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs ↔
      ∃ m, clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
        slots ys mem = some (1, m) ∧ ∀ i, m (writerBase r W t + i.val) = (bs i).toNat := by
  classical
  intro W u start bits mem
  have hr := eval_attachWriter_verdict (graphCircuit emit addr sel cmp family alu W p t s advice)
    (writerClock emit addr sel cmp family alu W n t dst) [] (writerSourceIndex r W t)
    (writerSource r W t h.writerInput_le) (writerReadAddress r W n t h)
    (graphInput s xs y) (graphInput start slots ys) bs
  unfold WriterAccepts clockHaltMemory
  dsimp only
  rw [show (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
    interpretation (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
      (Fin.last _) = true ↔ _ from hr]
  constructor
  · rintro ⟨hc, hl, a, ha, hbits⟩
    refine ⟨a, ?_, hbits⟩
    rw [ite_eq_left hc, show readRow _ = some (.halt 1) from hl, Option.map_eq_some_iff]
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, hbits⟩
    split_ifs at ha with hc
    split at ha
    · obtain ⟨_, hm, ⟨⟩⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨hc, ‹_›, a, hm, hbits⟩
    · contradiction

/-- Summing over the writer clock's witnesses and the proposed stream bits, weighted through
the read pins, gives the weight of each native writer path that halts with word one, read from
its final memory. -/
theorem sum_augmented_writer {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (hp : ∀ pc : ℕ, let f := fields (writerInstructions dst)[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M) :
    let W := w + 1
    let u := writerTicks W n t
    let start := writerInitial r W n t
    let L := StreamPipeline.bitCount W n t
    let bits := physicalOutputs emit addr sel cmp family alu W p t s advice xs y
    let mem := writerMemory r W t h.writerInput_le (bits ∘ writerSourceIndex r W t)
    let value := fun (q : ℕ × (ℕ → ℕ)) =>
      if q.1 = 1 then
        ∑ bs : BitString L, @ite M (∀ i : Fin L, q.2 (writerBase r W t + i.val) = (bs i).toNat)
          (Classical.propDecidable _) (f bs) 0
      else 0
    (∑ slots : Fin u → Slot W, ∑ ys : WriterRows W n t, ∑ bs : BitString L,
      @ite M (WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs)
        (Classical.propDecidable _)
        (f (fun i =>
          (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
            interpretation (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys))
              bs) (augmentedReadOutputIndex r W n t i))) 0) =
    ((paths W (erase (writerInstructions dst)) u (.running (start.attach mem))).map
      (fun c => (haltedMemory c).elim 0 value)).sum := by
  classical
  intro W u start L bits mem value
  have hm : (start.attach mem).data.Bounded W :=
    ⟨writer_initial_fit h, writerMemory_fits h.writerInput_le _⟩
  have hblank : mem (2 ^ W) = 0 := writerMemory_zero_at _ _ _ h.writerInput_fits.le
  rw [← sum_clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst)
    hp (fun s => ⟨[], emit_map_native (writerProgram dst) s⟩) u start mem hm hblank value]
  refine Finset.sum_congr rfl fun slots _ => Finset.sum_congr rfl fun ys _ => ?_
  trans ∑ bs : BitString L,
      if ∃ m, clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
        slots ys mem = some (1, m) ∧ ∀ i : Fin L, m (writerBase r W t + i.val) = (bs i).toNat
      then f bs else 0
  · exact Finset.sum_congr rfl fun bs _ => if_congr
      (writerAccepts_iff emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs)
      (congrArg f (funext fun i => eval_augmentedGraphCircuit_read emit addr sel cmp family alu
        w n t p s advice dst h (graphInput s xs y) (graphInput start slots ys) bs i)) rfl
  generalize clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
    slots ys mem = q
  rcases q with _ | ⟨v, mem'⟩
  · simp
  · by_cases hv : v = 1
    · subst v
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', Option.elim_some,
        value, ↓reduceIte]
      exact Finset.sum_congr rfl fun bs _ => by convert rfl
    · simp [value, hv]

open Classical in
/-- Weight each accepted writer witness by its read pins, provided the public clock's witness
is observed with a halt of word one. -/
@[expose] noncomputable def augmentedOutputCount {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M) : M :=
  let W := w + 1
  let start := writerInitial r W n t
  if ∃ z, observed emit addr sel cmp family alu W p t s advice xs y = some z ∧
      z.result = .halt 1 then
    ∑ slots : Fin (writerTicks W n t) → Slot W, ∑ ys : WriterRows W n t,
      ∑ bs : BitString (StreamPipeline.bitCount W n t),
        if WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs then
          f (fun i =>
            (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
              interpretation
                (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
                (augmentedReadOutputIndex r W n t i)) else 0
  else 0

/-- The augmented public graph passes the stream written from the accepted jobs of the public
path to its read pins exactly once. A rejecting path or a malformed job stream contributes
zero. -/
theorem augmentedOutputCount_eq {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (hp : ∀ pc : ℕ, let f := fields (writerInstructions dst)[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M) (hn : 4096 ≤ n) :
    augmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h xs y f =
      (observed emit addr sel cmp family alu (w + 1) p t s advice xs y).elim 0 (fun z =>
        (z.accepted n.sqrt).elim 0 fun js => f (writer (w + 1) n t js)) := by
  classical
  unfold augmentedOutputCount
  dsimp only
  cases hobs : observed emit addr sel cmp family alu (w + 1) p t s advice xs y with
  | none => simp
  | some z =>
    simp only [Option.some.injEq, Option.elim_some, exists_eq_left']
    by_cases hz : z.result = .halt 1
    · rw [ite_eq_left hz, JobPath.accepted, hz]
      rw [sum_augmented_writer emit addr sel cmp family alu w n t p s advice dst h hp xs y f]
      unfold paths
      cases hd : Jobs.decode n.sqrt z.commands with
      | none =>
        obtain ⟨result, hr⟩ :=
          native_writer_verdict emit addr sel cmp family alu (w + 1) n t p s advice xs y z
            hobs dst hn h
        rw [hr]
        simp [hd, haltedMemory]
      | some js =>
        obtain ⟨result, hr, hread⟩ :=
          native_writer_halted emit addr sel cmp family alu (w + 1) n t p s advice xs y z hobs
            dst js hn h hd
        rw [hr]
        simp only [OracleComp.interpret_pure, haltedMemory, Option.elim_some]
        have hmatch (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
            (∀ i : Fin (StreamPipeline.bitCount (w + 1) n t),
              result.mem (writerBase r (w + 1) t + i.val) = (bs i).toNat) ↔
                bs = writer (w + 1) n t js :=
          ⟨fun hb => funext fun i => Bool.toNat_inj.mp ((hb i).symm.trans (hread i)),
            fun h => h ▸ hread⟩
        simp [hmatch]
    · rw [ite_eq_right hz]
      have hf : z.accepted n.sqrt = none := by
        unfold JobPath.accepted
        split <;> simp_all
      rw [hf, Option.elim_none]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
