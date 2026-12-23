/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance

/-!
# Checking jobs along binary public RAM traces

The public trace generates its register transitions, job commands and chronological
memory records without reading mutable memory. A single address-sorted verifier at
the public clock checks the entire memory record. The resulting sum identity works
for any additive weight assigned to the accepted job lists.

## Main definitions

* `nativeJobs` records commands during native random execution.
* `generateWith` builds a trace from a single-tick function. `generate` uses `nativeEvent`.
* `sortGenerated` pads the log to a power of two fixed by the clock and checks it with a circuit.
* `verifyJobs` combines generation and sorting. `JobPath.accepted` decodes successful jobs.

## Main results

* `generateWith_eq` allows bounded-register replacement of the tick implementation.
* `generate_log_bound` bounds the probe count, addresses and values.
* `sortGenerated_eq_replay` characterizes acceptance by memory replay.
* `sum_verifyJobs` identifies the slot sum with the native execution sum.
* `verifyJobs_map_native` reduces verification of an ordinary program to native replay.
* `JobPath.accepted_cost` bounds the encoded size of accepted jobs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace and wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs

variable {B : Basis} {r : ℕ}

/-- Forget mutable memory and retain the register, halt or fault result. -/
@[expose] def view : RandCfg r → Result r
  | .running s => .next ⟨s.pc, s.data.regs⟩
  | .halted v _ => .halt v
  | .faulted => .fault

/-- Read commands from a running state. A terminal state emits no commands. -/
@[expose] def emitAt (p : List (Instruction B r)) : Result r → Option (List Command)
  | .next s => emit p s
  | _ => some []

/-- Terminal register state and chronological output commands of a public path. -/
structure JobPath (r : ℕ) where
  /-- Register/control result after the allotted ticks. -/
  result : Result r
  /-- All private job commands, in issue order. -/
  commands : List Command

/-- Prefix a path with the commands of an earlier tick. -/
@[expose] def prepend (es : List Command) (z : JobPath r) : JobPath r :=
  ⟨z.result, es ++ z.commands⟩

/-- Native oracle execution recording the job instructions from the registers seen on
this particular path. A malformed append rejects the path. -/
@[expose] def nativeJobs (w : ℕ) (p : List (Instruction B r)) :
    ℕ → RandCfg r → ProbComp (Option (JobPath r))
  | 0, c => pure (some ⟨view c, []⟩)
  | t + 1, c =>
    match emitAt p (view c) with
    | none => pure none
    | some es => do
      let d ← stepRand w (erase p) c
      let z ← nativeJobs w p t d
      return z.map (prepend es)

private def replayJobs (w : ℕ) (p : List (Instruction B r)) :
    (t : ℕ) → (Fin t → Slot w) → RandCfg r → Option (JobPath r)
  | 0, _, c => some ⟨view c, []⟩
  | t + 1, xs, c => (emitAt p (view c)).bind fun es =>
      (checkSlot w (erase p) c (xs 0)).bind fun d =>
        (replayJobs w p t (Fin.tail xs) d).map (prepend es)

private theorem sum_replayJobs {M : Type*} [AddCommMonoid M] (w : ℕ) (p : List (Instruction B r))
    (t : ℕ) (c : RandCfg r) (hc : c.Bounded w) (f : JobPath r → M) :
    ∑ xs : Fin t → Slot w, (replayJobs w p t xs c).elim 0 f =
      ((OracleComp.interpret (spec := unifSpec) answers (nativeJobs w p t c)).map
        (fun o => o.elim 0 f)).sum := by
  classical
  induction t generalizing c f with
  | zero => simp [replayJobs, nativeJobs]
  | succ t ih =>
    cases he : emitAt p (view c) with
    | none => simp [nativeJobs, replayJobs, he]
    | some es =>
      rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Slot w)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, replayJobs, he, Option.bind_some,
        Fin.cons_zero, Fin.tail_cons]
      let weight (d : RandCfg r) := ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t d)).map (fun o => o.elim 0 (f ∘ prepend es))).sum
      have hh (x : Slot w) :
          (∑ xs : Fin t → Slot w, ((checkSlot w (erase p) c x).bind (fun d =>
            (replayJobs w p t xs d).map (prepend es))).elim 0 f) =
            (checkSlot w (erase p) c x).elim 0 weight := by
        cases h : checkSlot w (erase p) c x with
        | none => simp
        | some d =>
          rw [checkSlot_eq] at h
          split at h
          · simp only [Option.bind_some, Option.elim_some]
            convert ih d (select_bounded _ _ _ _ hc d h) (f ∘ prepend es) using 1
            apply Finset.sum_congr rfl
            intro xs _
            cases replayJobs w p t xs d <;> rfl
          · contradiction
      rw [Finset.sum_congr rfl (fun x _ => hh x), sum_slots w (erase p) c hc]
      simp only [nativeJobs, he, OracleComp.interpret_bind, OracleComp.interpret_pure,
        List.bind_eq_flatMap, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
        Function.comp_def, weight]
      congr 1
      apply List.map_congr_left
      intro d _
      congr 1
      apply List.map_congr_left
      intro o _
      cases o <;> simp

/-- The bounded-clock local output before memory consistency is checked. -/
structure Generated (r : ℕ) extends JobPath r where
  /-- The memory probes produced by the local instructions in public order. -/
  log : List Probe

/-- Prepend one tick's commands and probes to its chronological suffix. -/
@[expose] def consLog (es : List Command) (ps : List Probe) (z : Generated r) : Generated r :=
  ⟨⟨z.result, es ++ z.commands⟩, ps ++ z.log⟩

/-- One transaction of a running public path. -/
structure Event (r : ℕ) where
  /-- Continuing register state, halt, or fault. -/
  next : Result r
  /-- Memory accesses in this tick, at most one. -/
  log : List Probe
  /-- Job instructions emitted by this tick, at most one. -/
  commands : List Command

/-- The single-tick interface used by the bounded path and job checker. -/
@[expose] def nativeEvent (w : ℕ) (p : List (Instruction B r)) (s : Registers r) (x : Slot w) :
    Option (Event r) := do
  let cmds ← emit p s
  if (loadAddress (erase p) s).isSome ∨ x.2.val = 0 then
    let u ← localTick w (erase p) s x.2.val x.1
    some ⟨u, probes (erase p) s x.2.val, cmds⟩
  else none

/-- Generate a complete chronological trace from a single-tick implementation.
A terminal slot has exactly one padding choice. -/
@[expose] def generateWith (w : ℕ) (event : Registers r → Slot w → Option (Event r)) :
    (t : ℕ) → (Fin t → Slot w) → Result r → Option (Generated r)
  | 0, _, z => some ⟨⟨z, []⟩, []⟩
  | t + 1, xs, .next s => (event s (xs 0)).bind fun e =>
    (generateWith w event t (Fin.tail xs) e.next).map (consLog e.commands e.log)
  | t + 1, xs, u => if xs 0 = (false, 0) then generateWith w event t (Fin.tail xs) u else none

/-- Generate a trace from the native single-tick function without reading mutable memory. -/
@[expose] def generate (w : ℕ) (p : List (Instruction B r)) :=
  generateWith w (nativeEvent w p)

private theorem generate_next (w : ℕ) (p : List (Instruction B r)) (t : ℕ)
    (xs : Fin (t + 1) → Slot w) (s : Registers r) :
    generate w p (t + 1) xs (.next s) = (emit p s).bind fun es =>
      if (loadAddress (erase p) s).isSome ∨ (xs 0).2.val = 0 then
        (localTick w (erase p) s (xs 0).2.val (xs 0).1).bind fun u =>
          (generate w p t (Fin.tail xs) u).map (consLog es (probes (erase p) s (xs 0).2.val))
      else none := by
  simp only [generate, generateWith, nativeEvent]
  cases emit p s <;> cases localTick w (erase p) s (xs 0).2.val (xs 0).1 <;> split <;> rfl

private def reviewed (m : ℕ → ℕ) (o : Option (Generated r)) : Option (JobPath r) :=
  o.bind fun z => if (Probe.replayMemory z.log m).isSome then some z.toJobPath else none

private theorem reviewed_cons (m : ℕ → ℕ) (es : List Command) (ps : List Probe)
    (o : Option (Generated r)) :
    reviewed m (o.map (consLog es ps)) = (Probe.replayMemory ps m).bind
      (fun m' => (reviewed m' o).map (prepend es)) := by
  cases o with
  | none => simp [reviewed]
  | some z =>
    cases hm : Probe.replayMemory ps m <;>
      simp [reviewed, consLog, prepend, Probe.replayMemory_append, hm, apply_ite (Option.map _)]

private def Compatible (c : RandCfg r) (m : ℕ → ℕ) : Prop :=
  ∀ s, c = .running s → s.data.mem = m

private theorem view_restore (s : Registers r) (old new : ℕ → ℕ) (u : Result r) :
    view (.ofOutcome (s.attach old).data (restore new u)) = u ∧
      Compatible (.ofOutcome (s.attach old).data (restore new u)) new := by
  cases u <;> simp [view, Compatible, restore, RandCfg.ofOutcome, Registers.attach]

private theorem reviewed_generate (w : ℕ) (p : List (Instruction B r)) (t : ℕ) (xs : Fin t → Slot w)
    (c : RandCfg r) (m : ℕ → ℕ) (hc : Compatible c m) :
    reviewed m (generate w p t xs (view c)) = replayJobs w p t xs c := by
  induction t generalizing c m with
  | zero => simp [generate, generateWith, reviewed, Probe.replayMemory, replayJobs]
  | succ t ih =>
    cases c with
    | halted v d | faulted =>
      rw [replayJobs, checkSlot_terminal _ _ _ (by simp) (xs 0)]
      simp only [view, generate, generateWith, emitAt, Option.bind_some]
      split
      · simpa only [Option.bind_some, show prepend ([] : List Command) = @id (JobPath r) from rfl,
          Option.map_id_fun, view, generate, id_eq] using ih (Fin.tail xs) _ m hc
      · rfl
    | running st =>
      obtain rfl := hc st rfl
      obtain ⟨pc, regs, mem⟩ := st
      let s : Registers r := ⟨pc, regs⟩
      let x := xs 0
      let qs := Fin.tail xs
      change reviewed mem (generate w p (t + 1) xs (.next s)) =
        replayJobs w p (t + 1) xs (.running (s.attach mem))
      rw [replayJobs, checkSlot_running]
      simp only [generate_next, view, emitAt, Registers.attach]
      cases he : emit p s with
      | none => rfl
      | some es =>
        simp only [Option.bind_some]
        change reviewed mem (if (loadAddress (erase p) s).isSome ∨ x.2.val = 0 then
          (localTick w (erase p) s x.2.val x.1).bind (fun u =>
            (generate w p t qs u).map (consLog es (probes (erase p) s x.2.val))) else none) =
          ((if (loadAddress (erase p) s).isSome ∨ x.2.val = 0 then
            Probe.replayMemory (probes (erase p) s x.2.val) mem else none).bind
            (fun m' => (localTick w (erase p) s x.2.val x.1).map (fun u =>
              RandCfg.ofOutcome (s.attach mem).data (restore m' u)))).bind
            (fun d => (replayJobs w p t qs d).map (prepend es))
        by_cases hg : (loadAddress (erase p) s).isSome ∨ x.2.val = 0
        · rw [ite_eq_left hg, ite_eq_left hg]
          cases hu : localTick w (erase p) s x.2.val x.1 with
          | none => simp [reviewed]
          | some u =>
            rw [Option.bind_some, reviewed_cons]
            cases hm : Probe.replayMemory (probes (erase p) s x.2.val) mem with
            | none => rfl
            | some m' =>
              obtain ⟨hv, hb⟩ := view_restore s mem m' u
              have hh := ih qs _ m' hb
              rw [hv] at hh
              simp only [Option.bind_some, Option.map_some, hh]
        · rw [ite_eq_right hg, ite_eq_right hg]; rfl

private def Bounded (w : ℕ) : Result r → Prop
  | .next s => ∀ i, Fits w (s.regs i)
  | _ => True

/-- Replacing native ticks by equal bounded-register events preserves every path's
terminal result, probe log and command stream, including rejected slot assignments. -/
theorem generateWith_eq (w : ℕ) (p : List (Instruction B r))
    (event : Registers r → Slot w → Option (Event r))
    (hevent : ∀ s x, (∀ i, Fits w (s.regs i)) → event s x = nativeEvent w p s x)
    (t : ℕ) (xs : Fin t → Slot w) (s : Registers r) (hs : ∀ i, Fits w (s.regs i)) :
    generateWith w event t xs (.next s) = generate w p t xs (.next s) := by
  suffices ∀ z, Bounded w z → generateWith w event t xs z = generate w p t xs z from
    this (.next s) hs
  induction t with
  | zero => intro z _; rfl
  | succ t ih =>
    intro z hb
    cases z with
    | halt v | fault =>
      simp only [generateWith, generate]
      split
      · exact ih _ _ hb
      · rfl
    | next st =>
      rw [generateWith, hevent _ _ hb]
      cases he : emit p st with
      | none => simp [nativeEvent, generate_next, he]
      | some es =>
        simp only [nativeEvent, generate_next, he, Option.bind_some]
        split
        · rename_i hg
          cases hu : localTick w (erase p) st (xs 0).2.val (xs 0).1 with
          | none => simp
          | some u =>
            have hbu : Bounded w u := by
              cases u with
              | next s' => exact localTick_bounded _ _ _ _ hb _ hu
              | halt | fault => trivial
            simp [ih _ u hbu]
        · rfl

private theorem generate_bounds (w : ℕ) (p : List (Instruction B r)) (t : ℕ) (xs : Fin t → Slot w)
    (s : Result r) (hs : Bounded w s) (z : Generated r) (hz : generate w p t xs s = some z) :
    z.log.length ≤ t ∧ ∀ a ∈ z.log, Fits w a.address ∧ Fits w a.value := by
  induction t generalizing s z with
  | zero =>
    simp only [generate, generateWith, Option.some.injEq] at hz
    subst z; simp
  | succ t ih =>
    cases s with
    | halt v | fault =>
      simp only [generate, generateWith] at hz
      split at hz
      · obtain ⟨hl, hp⟩ := ih _ _ hs _ hz
        exact ⟨hl.trans (Nat.le_succ _), hp⟩
      · contradiction
    | next s =>
      cases he : emit p s with
      | none => simp [generate_next, he] at hz
      | some es =>
        simp only [generate_next, he, Option.bind_some] at hz
        split at hz
        · rename_i hg
          cases hu : localTick w (erase p) s (xs 0).2.val (xs 0).1 with
          | none => simp only [hu, Option.bind_none, reduceCtorEq] at hz
          | some u =>
            have hb : Bounded w u := by
              cases u with
              | next d => exact localTick_bounded _ _ _ _ hs _ hu
              | halt | fault => trivial
            cases ht : generate w p t (Fin.tail xs) u with
            | none => simp only [hu, ht, Option.bind_some, Option.map_none, reduceCtorEq] at hz
            | some y =>
              simp only [hu, ht, Option.bind_some, Option.map_some, Option.some.injEq] at hz
              subst z
              obtain ⟨hl, hp⟩ := ih _ _ hb _ ht
              have hplen := probes_length (erase p) s (xs 0).2.val
              have hread := readWord_const (erase p) s (xs 0).2.val hg
              have hsize := probes_bounded w (erase p) s (fun _ => (xs 0).2.val)
                ⟨hs, fun _ => (xs 0).2.isLt⟩
              rw [hread] at hsize
              refine ⟨?_, fun a ha => (List.mem_append.mp ha).elim (hsize a) (hp a)⟩
              · change (probes (erase p) s (xs 0).2.val ++ y.log).length ≤ _
                rw [List.length_append]; omega
        · contradiction

/-- A generated path from bounded registers has at most one bounded access per tick. -/
theorem generate_log_bound (w : ℕ) (p : List (Instruction B r)) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (hs : ∀ i, Fits w (s.regs i)) {z : Generated r}
    (hz : generate w p t xs (.next s) = some z) :
    z.log.length ≤ t ∧ ∀ a ∈ z.log, Fits w a.address ∧ Fits w a.value := by
  exact generate_bounds w p t xs (.next s) hs z hz

open Circuits.Boolean Probe

private theorem eval_reservedRows (w t : ℕ) (log : List Probe) (m : ℕ → ℕ)
    (hm : ∀ a, Fits w (m a)) (hlen : log.length ≤ t)
    (hs : ∀ a ∈ log, Fits w a.address ∧ Fits w a.value) :
    let d := Nat.clog 2 t
    (traceCheck d w w).eval interpretation (traceInput d w w (reservedRows d log m) m) 0 = true ↔
      (replayMemory log m).isSome := by
  have hfit := reservedRows_fits (d := Nat.clog 2 t) (m := m) hs (hm 0)
  have hrows := ofFn_reservedRows _ log m (hlen.trans (Nat.le_pow_clog (by decide : 1 < 2) t))
  simpa only [hrows, replayMemory_padded] using
    eval_traceCheck _ w w _ m (fun i => (hfit i).1) (fun i => (hfit i).2) (fun _ => hm _)

/-- Apply the public clock's sorter to a supplied chronological path and retain its
issued commands when the shared memory check accepts. -/
@[expose] def sortGenerated (w t : ℕ) (m : ℕ → ℕ)
    (o : Option (Generated r)) : Option (JobPath r) := do
  let z ← o
  let d := Nat.clog 2 t
  if (traceCheck d w w).eval interpretation (traceInput d w w (reservedRows d z.log m) m) 0 then
    some z.toJobPath else none

/-- The padded checker retains a generated path exactly when its bounded probe log replays. -/
theorem sortGenerated_eq_replay (w t : ℕ) (m : ℕ → ℕ) (o : Option (Generated r))
    (hm : ∀ a, Fits w (m a))
    (ho : ∀ z, o = some z →
      z.log.length ≤ t ∧ ∀ a ∈ z.log, Fits w a.address ∧ Fits w a.value) :
    sortGenerated w t m o =
      o.bind (fun z => if (Probe.replayMemory z.log m).isSome then some z.toJobPath else none) := by
  cases o with
  | none => rfl
  | some z =>
    obtain ⟨hl, hb⟩ := ho z rfl
    simp only [sortGenerated, Option.bind_eq_bind, Option.bind_some]
    exact if_congr (eval_reservedRows w t z.log m hm hl hb) rfl rfl

/-- Verify every generated memory access with one Boolean sorting and adjacency
circuit. Its depth parameter depends only on the clock, even across differing branches. -/
@[expose] def verifyJobs (w : ℕ) (p : List (Instruction B r)) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (m : ℕ → ℕ) : Option (JobPath r) :=
  sortGenerated w t m (generate w p t xs (.next s))

private theorem verifyJobs_eq (w : ℕ) (p : List (Instruction B r)) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    verifyJobs w p t xs s m = replayJobs w p t xs (.running (s.attach m)) := by
  have hh := reviewed_generate w p t xs (.running (s.attach m)) m
    (by simp [Compatible, Registers.attach])
  change reviewed m (generate w p t xs (.next s)) = _ at hh
  rw [← hh]
  exact sortGenerated_eq_replay w t m _ hs.2 (fun _ hz => generate_log_bound w p t xs s hs.1 hz)

/-- One common public memory sorter preserves the native binary path sum for any
weight depending jointly on the terminal state and the commands that path issued. -/
theorem sum_verifyJobs {M : Type*} [AddCommMonoid M] (w : ℕ) (p : List (Instruction B r))
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) (f : JobPath r → M) :
    ∑ xs : Fin t → Slot w, (verifyJobs w p t xs s m).elim 0 f =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 f)).sum := by
  simpa only [verifyJobs_eq w p t _ s m hs] using sum_replayJobs w p t (.running (s.attach m)) hs f

/-- A program made solely of native instructions erases to the original assembly. -/
theorem erase_map_native (p : Program B r) : erase (p.map .native) = p := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_erase, List.getElem?_map]
  cases p[i]? <;> rfl

private theorem emitAt_map_native (p : Program B r) (u : Result r) :
    emitAt (p.map .native) u = some [] := by
  cases u with
  | next s => exact emit_map_native p s
  | halt | fault => rfl

private theorem replayJobs_map_native (w : ℕ) (p : Program B r) (t : ℕ) (xs : Fin t → Slot w)
    (c : RandCfg r) :
    replayJobs w (p.map .native) t xs c = (replay w p t xs c).map (fun q => ⟨view q, []⟩) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [replayJobs, emitAt_map_native, Option.bind_some, erase_map_native, replay]
    cases checkSlot w p c (xs 0) with
    | none => rfl
    | some d =>
      simp only [Option.bind_some, ih]
      cases replay w p t (Fin.tail xs) d <;> rfl

/-- A program of ordinary instructions issues no commands, so verifying it along a slot
assignment gives the terminal view of native replay, with an empty command list. -/
theorem verifyJobs_map_native (w : ℕ) (p : Program B r) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    verifyJobs w (p.map .native) t xs s m =
      (replay w p t xs (.running (s.attach m))).map (fun q => ⟨view q, []⟩) := by
  rw [verifyJobs_eq w _ t xs s m hs, replayJobs_map_native]

/-- The issued private inputs on a successful public path. Require output one and
parse the entire path's command stream under its private input bound. -/
@[expose] def JobPath.accepted (cap : ℕ) (z : JobPath r) : Option (List (List Bool)) :=
  match z.result with
  | .halt 1 => decode cap z.commands
  | _ => none

/-- An accepted path supplies bounded jobs, whose serialization accounts for every command. -/
theorem JobPath.accepted_cost (cap : ℕ) (z : JobPath r) (js : List (List Bool))
    (h : z.accepted cap = some js) :
    issueCost js + js.length = z.commands.length ∧ ∀ j ∈ js, j.length ≤ cap := by
  unfold JobPath.accepted at h
  split at h
  · obtain ⟨he, hj⟩ := decode_spec cap z.commands js h
    exact ⟨(length_encode js).symm.trans (congrArg List.length he), hj⟩
  · contradiction

end Cslib.WordRAM.RegisterTrace.BinaryChoice
