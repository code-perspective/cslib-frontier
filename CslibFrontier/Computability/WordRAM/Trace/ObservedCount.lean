/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ObservedPath
import CslibFrontier.Computability.WordRAM.Trace.CheckedEvents
import CslibFrontier.Computability.WordRAM.Trace.EventAdvice

/-!
# Counting the results and commands of the physical clock

A checked observation reads the terminal register row and the command wires
of the same circuit that checks memory. The full job path includes its commands,
so the weight may depend on their order as well as the terminal result.

## Main results

* `observed_eq` identifies the path for one fixed slot and register assignment.
* `sum_observed` sums these physical witnesses with the native multiplicities.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- The physically checked witness recovers the logical path and its issued commands. -/
theorem observed_eq (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (hblank : Probe.adviceMemory advice (2 ^ w) = 0) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    observed emit addr sel cmp family alu w p t s advice xs y =
      @ite (Option (JobPath r)) (PublicClock.Accepts addr sel cmp family alu w p t s xs y)
        (Classical.propDecidable _)
        (verifyJobs w p t xs s (Probe.adviceMemory advice)) none := by
  classical
  let k := busWidth r w s.pc t
  let x := graphInput s xs y
  let run := EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  let output := (checkMemory advice run).eval interpretation x
  let events := BitString.block (run.eval interpretation x ∘ Fin.natAdd (t * ((r + 2) * 1)))
  have hchecks := eval_circuitry_checks emit addr sel cmp family alu (word_le_busWidth r w s.pc t)
    p x
  have hmemory := eval_checkMemory_outputs advice run x
  unfold observed graphCircuit
  dsimp only
  rw [hmemory, hchecks]
  refine if_ctx_congr Iff.rfl (fun hc => ?_) fun _ => rfl
  obtain ⟨result, decoded⟩ := checked_events emit addr sel cmp family alu p s xs y hs hc
  have same := generateWith_eq w p _ (fun st u h => compiledEvent_eq family alu w p st u h
    (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs
  rw [same] at result decoded
  rw [← result, verifyJobs, sortGenerated_eq_replay w t _ _ (Probe.adviceMemory_fits advice)
    (fun _ hz => generate_log_bound w p t xs s hs hz)]
  cases hz : generate w p t xs (.next s) with
  | none => simp
  | some z =>
    obtain ⟨hlog, hcmd, hpad⟩ := decoded z hz
    change accesses events = z.log at hlog
    change commands events = z.commands at hcmd
    have hm : output (Fin.last _) = true ↔
        (Probe.replayMemory (accesses events) (Probe.adviceMemory advice)).isSome = true :=
      eval_checkMemory_accesses advice run x hblank hpad
    rw [hlog] at hm
    change (if output (Fin.last _) then _ else none) = _
    by_cases hv : output (Fin.last _) = true
    · dsimp only [events] at hcmd
      simp [hv, hm.mp hv, hcmd]
    · simp [hv, mt hm.mpr hv]

/-- Summing the original Boolean witness and slot bits, using only the public circuit's
checks and physically issued commands, preserves every native job-path weight. -/
theorem sum_observed {M : Type*} [AddCommMonoid M] (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (hblank : Probe.adviceMemory advice (2 ^ w) = 0) (g : JobPath r → M) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      (observed emit addr sel cmp family alu w p t s advice xs y).elim 0 g) =
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map
        (fun o => o.elim 0 g)).sum := by
  classical
  rw [← PublicClock.sum_circuitry addr sel cmp family alu w p hp t s (Probe.adviceMemory advice)
    ⟨hs, Probe.adviceMemory_fits advice⟩ g]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
  rw [observed_eq emit addr sel cmp family alu w p hp t s hs advice hblank xs y,
    verifyCompiled_eq family alu w p hp t xs s _ hs]
  by_cases h : PublicClock.Accepts addr sel cmp family alu w p t s xs y <;> simp [h]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
