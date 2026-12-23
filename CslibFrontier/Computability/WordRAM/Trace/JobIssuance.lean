/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RegisterTransitions

/-!
# Private jobs issued by public RAM instructions

Begin, append and end advance the public program counter without accessing RAM. The job
stream is an output of the public computation. Only the append instruction can copy a
register bit into the current private job. Malformed command streams are rejected.

## Main results

* `decode_iff`: the parser accepts exactly the encodings of job lists within the per-job cap.
* `issued_iff_unique_verify`: an accepting native run and its jobs are recovered by exactly one
  padded load transcript.
* `verify_cost_ticks`: the public issuing cost of the verified jobs fits the native duration.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

variable {B : Basis} {r : ℕ}

/-- A single public instruction in the RAM with private job output. -/
inductive Instruction (B : Basis) (r : ℕ) where
  /-- Ordinary RAM instruction. -/
  | native (i : Instr B r)
  /-- Begin an empty private job. -/
  | beginJob
  /-- Append the current bit in the named register. -/
  | appendBit (i : Fin r)
  /-- Finish the open job. -/
  | endJob

/-- Job commands consume a public tick and preserve every register and memory cell. -/
@[expose] def Instruction.erase (pc : ℕ) : Instruction B r → Instr B r
  | .native i => i
  | _ => .jump (pc + 1)

/-- An ordinary public instruction executes unchanged in the erased program. -/
@[simp] theorem Instruction.erase_native (pc : ℕ) (i : Instr B r) :
    Instruction.erase pc (.native i) = i := rfl

/-- Erase the output actions while keeping every program-counter slot. -/
def erase (p : List (Instruction B r)) : Program B r :=
  List.ofFn fun i : Fin p.length => (p[i.val]).erase i

/-- Indexing the erased program recovers the native instruction at precisely that slot. -/
theorem getElem?_erase (p : List (Instruction B r)) (i : ℕ) :
    (erase p)[i]? = p[i]?.map (Instruction.erase i) := by
  by_cases hi : i < p.length <;> simp [erase, hi]

/-- Every output-only instruction advances the PC and leaves the entire public data
state unchanged, so output buffers cannot be inspected via public memory reads. -/
theorem step_output (w : ℕ) (p : List (Instruction B r)) (s : State r)
    (i : Instruction B r) (hi : p[s.pc]? = some i) (hout : ∀ a, i ≠ .native a) :
    step w (erase p) s = .next ⟨s.pc + 1, s.data⟩ := by
  cases i with
  | native a => exact (hout a rfl).elim
  | beginJob | appendBit | endJob => simp [step, getElem?_erase, hi, Instruction.erase]

/-- The public output actions, after reading an append instruction's operand. -/
inductive Command where
  /-- Open a fresh job. -/
  | beginJob
  /-- Emit one bit. -/
  | bit (b : Bool)
  /-- Close the current job. -/
  | endJob
  deriving DecidableEq

/-- A single slot emits at most one command. A nonbit append operand rejects. -/
@[expose] def emit (p : List (Instruction B r)) (s : Registers r) : Option (List Command) :=
  match p[s.pc]? with
  | some .beginJob => some [.beginJob]
  | some (.appendBit i) => match s.regs i with
    | 0 => some [.bit false]
    | 1 => some [.bit true]
    | _ => none
  | some .endJob => some [.endJob]
  | _ => some []

/-- Collect the job commands from the same register transitions and load slots seen by
the public checker. Halting stops the output stream. -/
@[expose] def commands (w : ℕ) (p : List (Instruction B r)) :
    List ℕ → Registers r → Option (List Command)
  | [], _ => none
  | q :: qs, s => do
    let head ← emit p s
    let tail ← match tick w (erase p) s q with
      | .halt _ => some []
      | .next t => commands w p qs t
      | .fault => none
    return head ++ tail

/-- A program of ordinary instructions emits no job command. -/
theorem emit_map_native (p : Program B r) (s : Registers r) : emit (p.map .native) s = some [] := by
  rw [emit, List.getElem?_map]
  cases p[s.pc]? <;> rfl

/-- One instruction emits at most one private job command. -/
theorem emit_length (p : List (Instruction B r)) (s : Registers r) {cs : List Command}
    (h : emit p s = some cs) : cs.length ≤ 1 := by
  unfold emit at h
  split at h <;> (try split at h) <;> cases h <;> decide

/-- Each emitted command uses both a slot of the transcript and a tick of any
successful local run. A halt leaves the remaining slots unused. -/
private theorem commands_bounds (w : ℕ) (p : List (Instruction B r)) (qs : List ℕ)
    (s : Registers r) (cs : List Command) (hc : commands w p qs s = some cs) :
    cs.length ≤ qs.length ∧
      ∀ z, localRun w (erase p) qs s = some z → cs.length ≤ z.ticks := by
  induction qs generalizing s cs with
  | nil => simp [commands] at hc
  | cons q qs ih =>
    simp only [commands, Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at hc
    obtain ⟨head, hh, ht⟩ := hc
    have hhead := emit_length p s hh
    cases step : tick w (erase p) s q with
    | fault => simp [step] at ht
    | halt v =>
      simp only [step, Option.bind_some, Option.some.injEq, List.append_nil] at ht
      subst cs
      refine ⟨by simp; omega, fun z hz => ?_⟩
      have htime := localRun_cons_ticks _ _ _ _ _ _ hz
      rw [step] at htime
      simpa only [show z.ticks = 1 from htime] using hhead
    | next t =>
      simp only [step, Option.bind_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨tail, htail, rfl⟩ := ht
      obtain ⟨hslots, hticks⟩ := ih t tail htail
      rw [List.length_append, List.length_cons]
      refine ⟨by omega, fun z hz => ?_⟩
      have htime := localRun_cons_ticks _ _ _ _ _ _ hz
      rw [step] at htime
      obtain ⟨y, hy, hlen⟩ := htime
      have := hticks y hy
      omega

/-- The number of commands issued on a public execution fits its original clock. -/
theorem commands_length (w : ℕ) (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r)
    (cs : List Command) (h : commands w p qs s = some cs) : cs.length ≤ qs.length :=
  (commands_bounds w p qs s cs h).1

private theorem commands_length_ticks (w : ℕ) (p : List (Instruction B r)) (qs : List ℕ)
    (s : Registers r) (cs : List Command) (z : Report) (hc : commands w p qs s = some cs)
    (hz : localRun w (erase p) qs s = some z) : cs.length ≤ z.ticks := by
  exact (commands_bounds w p qs s cs hc).2 z hz

/-- The commands specifying whole jobs in their public order. -/
@[expose] def encode : List (List Bool) → List Command
  | [] => []
  | j :: js => .beginJob :: j.map .bit ++ .endJob :: encode js

/-- An unfinished parser state. Both buffers are stored in reverse order. -/
structure Parser where
  /-- Jobs closed so far, newest first. -/
  doneRev : List (List Bool)
  /-- Data of an open job, most recent bit first. -/
  current : Option (List Bool)
  deriving DecidableEq

/-- Apply a job command, rejecting an invalid delimiter or an overlong job. -/
@[expose] def accept (cap : ℕ) (s : Parser) : Command → Option Parser
  | .beginJob => if s.current.isNone then some ⟨s.doneRev, some []⟩ else none
  | .bit b => do
    let bits ← s.current
    if bits.length < cap then some ⟨s.doneRev, some (b :: bits)⟩ else none
  | .endJob => s.current.map fun bits => ⟨bits.reverse :: s.doneRev, none⟩

/-- Parse a command block from a given state. A block may end inside a job. -/
@[expose] def scan (cap : ℕ) : Parser → List Command → Option Parser
  | s, [] => some s
  | s, c :: cs => (accept cap s c).bind fun t => scan cap t cs

/-- Parse the complete stream. A pending job at halt rejects. -/
@[expose] def decode (cap : ℕ) (cs : List Command) : Option (List (List Bool)) := do
  let s ← scan cap ⟨[], none⟩ cs
  if s.current.isNone then some s.doneRev.reverse else none

private theorem encode_append (xs ys : List (List Bool)) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp [encode, ih]

private def written (s : Parser) : List Command :=
  encode s.doneRev.reverse ++ (s.current.map (fun xs => .beginJob :: xs.reverse.map .bit)).getD []

private def Bounded (cap : ℕ) (s : Parser) : Prop :=
  (∀ j ∈ s.doneRev, j.length ≤ cap) ∧ ∀ j ∈ s.current, j.length ≤ cap

private theorem accept_spec (cap : ℕ) (s : Parser) (c : Command) (t : Parser)
    (ht : accept cap s c = some t) (hs : Bounded cap s) :
    written t = written s ++ [c] ∧ Bounded cap t := by
  obtain ⟨done, cur⟩ := s
  cases c <;> cases cur <;> simp only [accept, Option.isNone_none, Option.isNone_some,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq, Option.bind_eq_bind,
    Option.bind_none, Option.bind_some, Option.ite_none_right_eq_some, Option.map_none,
    Option.map_some] at ht
  · subst t; simpa [written, Bounded] using hs
  · obtain ⟨hlen, rfl⟩ := ht
    simpa [written, Bounded, List.reverse_cons, hlen] using hs.1
  · subst t
    simpa [written, Bounded, List.reverse_cons, encode_append, encode, and_comm] using hs

private theorem scan_spec (cap : ℕ) (s : Parser) (cs : List Command) (t : Parser)
    (ht : scan cap s cs = some t) (hs : Bounded cap s) :
    written t = written s ++ cs ∧ Bounded cap t := by
  induction cs generalizing s with
  | nil => simp [scan] at ht; subst t; simp [hs]
  | cons c cs ih =>
    rw [scan, Option.bind_eq_some_iff] at ht
    obtain ⟨u, ha, hscan⟩ := ht
    obtain ⟨hu, hbu⟩ := accept_spec cap s c u ha hs
    obtain ⟨hv, hb⟩ := ih u hscan hbu
    exact ⟨by rw [hv, hu]; simp, hb⟩

/-- Every accepted public stream determines all job boundaries and bits uniquely, and
every emitted job satisfies the private input limit. -/
theorem decode_spec (cap : ℕ) (cs : List Command) (js : List (List Bool))
    (h : decode cap cs = some js) :
    encode js = cs ∧ ∀ j ∈ js, j.length ≤ cap := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.isNone_iff_eq_none, Option.some.injEq] at h
  obtain ⟨⟨done, cur⟩, ht, hcur, heq⟩ := h
  dsimp only at hcur heq
  subst cur js
  simpa [written, Bounded, encode] using scan_spec cap _ cs _ ht (by simp [Bounded])

/-- A command stream can be parsed in successive blocks, propagating failure. -/
theorem scan_append (cap : ℕ) (s : Parser) (xs ys : List Command) :
    scan cap s (xs ++ ys) = (scan cap s xs).bind (fun t => scan cap t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases h : accept cap s c <;> simp [scan, h, ih]

private theorem scan_bits (cap : ℕ) (done : List (List Bool)) (rev xs : List Bool)
    (h : rev.length + xs.length ≤ cap) :
    scan cap ⟨done, some rev⟩ (xs.map .bit) = some ⟨done, some (xs.reverse ++ rev)⟩ := by
  induction xs generalizing rev with
  | nil => simp [scan]
  | cons b bs ih =>
    have hlo : rev.length < cap := by simp only [List.length_cons] at h; omega
    have hrest : (b :: rev).length + bs.length ≤ cap := by
      simp only [List.length_cons] at h ⊢; omega
    simpa [scan, accept, hlo, List.reverse_cons] using ih (b :: rev) hrest

private theorem scan_jobs (cap : ℕ) (done js : List (List Bool)) (h : ∀ j ∈ js, j.length ≤ cap) :
    scan cap ⟨done, none⟩ (encode js) = some ⟨js.reverse ++ done, none⟩ := by
  induction js generalizing done with
  | nil => rfl
  | cons j js ih =>
    have hj := scan_bits cap done [] j (by simpa using h j (by simp))
    simp only [List.append_nil] at hj
    have hjs := ih (j :: done) (fun x hx => h x (by simp [hx]))
    simpa [encode, scan, accept, scan_append, hj, List.reverse_cons] using hjs

/-- Issuing any list of jobs within the individual length limit parses back to exactly
that list, including empty jobs. -/
theorem decode_encode (cap : ℕ) (js : List (List Bool)) (h : ∀ j ∈ js, j.length ≤ cap) :
    decode cap (encode js) = some js := by
  simp [decode, scan_jobs cap [] js h]

/-- The complete job parser accepts exactly well-formed bounded job streams. -/
theorem decode_iff (cap : ℕ) (cs : List Command) (js : List (List Bool)) :
    decode cap cs = some js ↔ encode js = cs ∧ ∀ j ∈ js, j.length ≤ cap := by
  constructor
  · exact decode_spec cap cs js
  · rintro ⟨rfl, h⟩; exact decode_encode cap js h

/-- One tick per issued job and one per payload bit, as charged by the public clock. -/
@[expose] def issueCost (js : List (List Bool)) : ℕ := (js.map fun j => j.length + 1).sum

/-- The command clock covers the public issuing cost, including empty jobs. -/
theorem length_encode (js : List (List Bool)) :
    (encode js).length = issueCost js + js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [encode, List.length_cons, List.length_append, List.length_map, ih, issueCost,
      List.map_cons, List.sum_cons]
    omega

/-- The native run and the jobs actually issued along its program-counter path. -/
@[expose] def issued (w cap n : ℕ) (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) :
    Option (Report × List (List Bool)) := do
  let z ← record w (erase p) n s m
  let js ← (commands w p (claims w (erase p) n s m) s).bind (decode cap)
  return (z, js)

/-- Check a candidate register trace and collect exactly its private jobs. -/
@[expose] def verify (w cap : ℕ) (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r)
    (m : ℕ → ℕ) : Option (Report × List (List Bool)) := do
  let z ← circuitChecked w m (localRun w (erase p) qs s)
  let js ← (commands w p qs s).bind (decode cap)
  return (z, js)

/-- Every successful certificate issues exactly the native jobs, and every incorrect
load transcript rejects before it can alter the private processor inputs. -/
theorem verify_eq_issued (w cap : ℕ) (p : List (Instruction B r)) (qs : List ℕ)
    (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    verify w cap p qs s m =
      if qs = claims w (erase p) qs.length s m then issued w cap qs.length p s m else none := by
  rw [verify, circuitChecked_localRun _ _ _ _ _ hs, checked_localRun]
  split
  · rename_i h; rw [issued, ← h]
  · rfl

/-- An accepting native run and its private inputs are recovered by exactly one padded
load transcript. Private job issuance introduces no public witness multiplicity. -/
theorem issued_iff_unique_verify (w cap n : ℕ) (p : List (Instruction B r)) (s : Registers r)
    (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) (z : Report) (js : List (List Bool)) :
    issued w cap n p s m = some (z, js) ↔
      ∃! qs : List ℕ, qs.length = n ∧ verify w cap p qs s m = some (z, js) := by
  constructor
  · intro h
    refine ⟨claims w (erase p) n s m, ⟨length_claims .., ?_⟩, ?_⟩
    · simpa [verify_eq_issued _ _ _ _ _ _ hs] using h
    · rintro qs ⟨hlen, hv⟩
      rw [verify_eq_issued _ _ _ _ _ _ hs, hlen] at hv
      split at hv <;> simp_all
  · rintro ⟨qs, ⟨hlen, hv⟩, _⟩
    rw [verify_eq_issued _ _ _ _ _ _ hs, hlen] at hv
    split at hv <;> simp_all

/-- A successful verification fixes both the native report and the complete command stream. -/
private theorem verify_spec {w cap : ℕ} {p : List (Instruction B r)} {qs : List ℕ}
    {s : Registers r} {m : ℕ → ℕ} {z : Report} {js : List (List Bool)}
    (h : verify w cap p qs s m = some (z, js)) :
    localRun w (erase p) qs s = some z ∧ commands w p qs s = some (encode js) ∧
      ∀ j ∈ js, j.length ≤ cap := by
  simp only [verify, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hr, _, ⟨cs, hc, hd⟩, rfl, rfl⟩ := h
  obtain ⟨henc, hj⟩ := decode_spec _ _ _ hd
  exact ⟨eq_some_of_circuitChecked _ _ _ _ hr, by rwa [henc], hj⟩

/-- The verified instructions meet both the individual private input cap and the
aggregate public charge for every issued job and payload bit. -/
theorem verify_cost (w cap : ℕ) (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r)
    (m : ℕ → ℕ) (z : Report) (js : List (List Bool)) (h : verify w cap p qs s m = some (z, js)) :
    issueCost js + js.length ≤ qs.length ∧ ∀ j ∈ js, j.length ≤ cap := by
  obtain ⟨-, hc, hj⟩ := verify_spec h
  rw [← length_encode]
  exact ⟨commands_length w p qs s _ hc, hj⟩

/-- The issuing cost fits the actual native duration, even when the trace has additional
padding slots after an early halt. -/
theorem verify_cost_ticks (w cap : ℕ) (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r)
    (m : ℕ → ℕ) (z : Report) (js : List (List Bool)) (h : verify w cap p qs s m = some (z, js)) :
    issueCost js + js.length ≤ z.ticks := by
  obtain ⟨hr, hc, -⟩ := verify_spec h
  rw [← length_encode]
  exact commands_length_ticks _ _ _ _ _ _ hc hr

end Cslib.WordRAM.RegisterTrace.Jobs
