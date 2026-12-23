/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-bit and bounded-prefix oracle query machines

`coinMachine` emits a single fair bit in one step. `queryTakePTM op` realizes the primitive
bounded-prefix oracle call on an encoded pair `encProd encBits encUnary (q, limit)`: it undelimits
`q` into channel `op`'s query buffer, submits the query once, copies at most `limit` reply bits
while scanning the unary limit, and rewinds the input head.

## Main definitions

* `Turing.MultiTapePTM.coinMachine`: one-step fair-bit emitter.
* `Turing.MultiTapePTM.queryTakePTM`: tidy machine for `List.take limit <$> query (op, q)`.

## Main results

* `Turing.MultiTapePTM.runsWords_coinMachine`: the word emitted for a sampled bit.
* `Turing.MultiTapePTM.runsWords_queryTakePTM`: the prefix emitted for an oracle reply.

## References

Adapts the probabilistic oracle machines of the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to the tidy-machine conventions of
crei:crei/tidy-universal @7f7c0696.
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine MultiTapeMachine.Sequential MultiTapeTM

variable {Operation OracleState : Type} [DecidableEq Operation]

/-! ### Fair-bit machine -/

/-- One-state machine that emits a single fair bit and halts without moving any head. -/
def coinMachine : MultiTapePTM 0 Bool Unit Operation where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    (fun _ => none) (fun _ => 0)

/-- In one step, `coinMachine` appends the encoding of a uniformly sampled bit. -/
theorem runsWords_coinMachine (x out₀ : List Bool) :
    (coinMachine (Operation := Operation)).RunsWords x (fun _ => []) out₀ 1
      (ProbOracleComp.sample (ProbComp.uniform Bool)) (fun _ _ => []) encBool := by
  intro OracleState oracle s cfg htapes hbuf
  have hs : cfg.tapes.state = some () := by rw [htapes]; rfl
  dsimp only [runOracleConfigFrom, runConfigFrom]
  simp only [MultiTapeMachine.runConfigFrom, hs, coinMachine, bind_map_left,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    run_interpret_sample_uniform_bool, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def]
  constructor
  · change (PMF.uniformOfFintype Bool).map _ = (PMF.uniformOfFintype Bool).map _
    refine congrArg (fun f => (PMF.uniformOfFintype Bool).map f) (funext fun bit => ?_)
    refine Prod.ext ?_ rfl
    rw [Config.step, htapes]
    tm_step
  · rintro ⟨finalCfg, finalState⟩ hfinal op
    supp_cases hfinal
    simp [Config.step, hbuf op]

/-! ### Bounded-prefix query machine -/

/-- Control states of `queryTakeCore`: read frame marker, read framed query bit, submit query,
and copy reply bits while scanning the unary limit. -/
inductive QueryTakeState where
  | marker
  | bit
  | submit
  | copyReply
  deriving DecidableEq

instance : Finite QueryTakeState :=
  Finite.of_injective
    (fun
      | .marker => (0 : Fin 4)
      | .bit => 1
      | .submit => 2
      | .copyReply => 3)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- Undelimit the query word from the input into channel `op`, submit the query, and copy at most
`limit` reply bits while scanning the unary suffix. -/
def queryTakeCore (op : Operation) : MultiTapePTM 0 Bool QueryTakeState Operation where
  initial := .marker
  tr state symbol _ answer _ := match state with
    | .marker => match symbol with
      | some true => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .bit }
        (fun _ => none) (fun _ => 0)
      | some false => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .submit }
        (fun _ => none) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .bit => match symbol with
      | some b => .step
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .marker }
        (Function.update (fun _ => none) op (some b)) (fun _ => 0)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)
    | .submit => .query op .copyReply
    | .copyReply => match symbol with
      | some _ => .step
        { inputTape := 1, workTapes := Fin.elim0, output := answer op, state := some .copyReply }
        (fun _ => none) (Function.update (fun _ => 0) op 1)
      | none => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
        (fun _ => none) (fun _ => 0)

/-- Run `queryTakeCore op` and then rewind the input head to position `1`. -/
noncomputable def queryTakePTM (op : Operation) :
    MultiTapePTM 0 Bool (QueryTakeState ⊕ RewindState) Operation :=
  (queryTakeCore op).seq (ofDeterministic (MultiTapeTM.rewindInput Bool))

namespace QueryTakeCore

variable (op : Operation)

/-- Configuration of `queryTakeCore` at 0-based input index `idx ≤ x.length`. -/
def config (x : List Bool) (state : Option QueryTakeState) (idx : ℕ) (hidx : idx ≤ x.length)
    (out : List Bool) (ch : Operation → Channel Bool) :
    Config 0 Bool QueryTakeState Operation x where
  tapes :=
    { state := state
      inputPos := ⟨idx + 1, by lia⟩
      workTapes := Fin.elim0
      workTapePos := Fin.elim0
      output := out }
  channels := ch

omit [DecidableEq Operation] in
private theorem head_toList_append_tail_take (l : List Bool) (r : ℕ) :
    l.head?.toList ++ l.tail.take r = l.take (r + 1) := by
  cases l <;> simp

omit [DecidableEq Operation] in
private theorem getElem?_toList_append_drop_take (answer : List Bool) (pos r : ℕ) :
    (answer[pos]?).toList ++ (answer.drop (pos + 1)).take r =
      (answer.drop pos).take (r + 1) := by
  simpa using head_toList_append_tail_take (answer.drop pos) r

omit [DecidableEq Operation] in
private theorem inputSymbol_config_append {x pre suf : List Bool} {b : Bool}
    (h : x = pre ++ b :: suf) (state : Option QueryTakeState)
    (out : List Bool) (ch : Operation → Channel Bool) :
    (config x state pre.length (by subst h; simp) out ch).tapes.inputSymbol = some b := by
  have hlt : pre.length < x.length := by subst h; simp
  rw [inputSymbolInner pre.length (by simp [config]; lia) hlt]
  cases h
  simp

/-- Read one input bit and continue from the next cell, updating only channel `op`.
The same step is taken for every coin, so the external oracle state is preserved. -/
private theorem run_read_right {x pre suf : List Bool} {bit : Bool}
    (hread : x = pre ++ bit :: suf)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (fuel : ℕ) (s : OracleState) (state next : QueryTakeState) (out : List Bool)
    (ch : Operation → Channel Bool) (emit write : Option Bool) (replyMove : SignType)
    (htr : ∀ work coin,
      (queryTakeCore op).tr state (some bit) work (fun other => (ch other).answerSymbol) coin =
        .step { inputTape := 1, workTapes := Fin.elim0, output := emit, state := some next }
          (Function.update (fun _ => none) op write) (Function.update (fun _ => 0) op replyMove)) :
    ProbOracleComp.runWith oracle
        ((queryTakeCore op).runOracleConfigFrom (fuel + 1)
          (config x (some state) pre.length (by subst hread; simp) out ch)) s =
      ProbOracleComp.runWith oracle
        ((queryTakeCore op).runOracleConfigFrom fuel
          (config x (some next) (pre ++ [bit]).length (by subst hread; simp)
            (out ++ emit.toList)
            (Function.update ch op
              { ch op with queryBuffer := (ch op).queryBuffer ++ write.toList
                           answerPos := (ch op).answerPos + replyMove }))) s := by
  rw [run_interpret_runOracleConfigFrom_succ_step (queryTakeCore op) oracle fuel _ s rfl
    (fun coin => by
      rw [inputSymbol_config_append hread]
      exact htr _ coin)]
  apply congrArg (fun cfg => ProbOracleComp.runWith oracle
    ((queryTakeCore op).runOracleConfigFrom fuel cfg) s)
  refine Config.ext ?_ (funext fun other => ?_)
  · refine Cfg.ext_zero_tapes rfl ?_ rfl
    apply Fin.ext
    change (moveInputPos _ .pos).val = (pre ++ [bit]).length + 1
    rw [moveInputPos_pos_of_ne_right _ (by subst hread; simp [config])]
    simp [config]
  · by_cases heq : other = op <;> simp [Config.step, config, heq]

/-- Scanning `List.replicate remLimit true` in state `.copyReply` appends `(answer.drop pos).take
remLimit` to `out` and halts at the right boundary in `remLimit + 1` steps. -/
theorem run_copyReply (x : List Bool)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (remLimit : ℕ) :
    ∀ (pre : List Bool) (h : x = pre ++ List.replicate remLimit true)
      (pos : ℕ) (answer out : List Bool) (ch : Operation → Channel Bool)
      (_hch : ch op = ⟨[], answer, (pos : ℤ)⟩) (s : OracleState),
      ProbOracleComp.runWith oracle
        ((queryTakeCore op).runOracleConfigFrom (remLimit + 1)
          (config x (some .copyReply) pre.length (by subst h; simp) out ch)) s =
        PMF.pure
          (config x none x.length le_rfl (out ++ (answer.drop pos).take remLimit)
            (Function.update ch op ⟨[], answer, (pos + remLimit : ℤ)⟩), s) := by
  induction remLimit with
  | zero =>
    intro pre h pos answer out ch hch s
    have hlen : pre.length = x.length := by subst h; simp
    have hsym := inputSymbol_eq_none_of_boundary
      (cfg := (config x (some .copyReply) pre.length (by lia) out ch).tapes)
      (Or.inr (by simp [config, hlen]))
    rw [run_interpret_runOracleConfigFrom_succ_step (queryTakeCore op) oracle 0
      (config x (some .copyReply) pre.length (by lia) out ch) s rfl
      (fun _ => by rw [hsym]; rfl)]
    dsimp only [runOracleConfigFrom, runConfigFrom, MultiTapeMachine.runConfigFrom]
    simp only [ProbOracleComp.runWith_pure]
    congr 1
    refine Prod.ext ?_ rfl
    tm_step [Config.step, config, hch]
  | succ remLimit ih =>
    intro pre h pos answer out ch hch s
    have hread : x = pre ++ true :: List.replicate remLimit true := by
      simpa only [List.replicate_succ] using h
    let ch' := Function.update ch op ⟨[], answer, (pos : ℤ) + 1⟩
    have hstep := run_read_right op hread oracle (remLimit + 1) s .copyReply .copyReply out ch
      (emit := answer[pos]?) (write := none) (replyMove := 1) fun _ _ => by
        simp [queryTakeCore, hch, Channel.answerSymbol, Function.update_eq_self]
    simp only [hch, Option.toList_none, List.append_nil, SignType.coe_one] at hstep
    have hsplit : pre ++ List.replicate (remLimit + 1) true =
        (pre ++ [true]) ++ List.replicate remLimit true := by
      rw [List.replicate_succ, ← List.singleton_append, List.append_assoc]
    rw [hstep,
      ih (pre ++ [true]) (h.trans hsplit) (pos + 1) answer
        (out ++ (answer[pos]?).toList) ch' (by simp [ch']) s]
    congr 1
    refine Prod.ext ?_ rfl
    tm_step [config, ch', List.append_assoc, getElem?_toList_append_drop_take]

/-- Scanning `delimit rem` in state `.marker` appends `rem` to channel `op`'s query buffer and
submits the accumulated query in `2 * rem.length + 2` steps, entering `.copyReply`. -/
theorem run_delimit (x : List Bool)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (rem : List Bool) :
    ∀ (pre suf : List Bool) (h : x = pre ++ delimit rem ++ suf)
      (out : List Bool) (ch : Operation → Channel Bool) (s : OracleState),
      ProbOracleComp.runWith oracle
        ((queryTakeCore op).runOracleConfigFrom (2 * rem.length + 2)
          (config x (some .marker) pre.length (by subst h; simp) out ch)) s =
        (oracle (op, (ch op).queryBuffer ++ rem) s).map
          (fun (answer, s') =>
            (config x (some .copyReply) (pre.length + (delimit rem).length)
              (by subst h; simp) out (Function.update ch op ⟨[], answer, 0⟩), s')) := by
  induction rem with
  | nil =>
    intro pre suf h out ch s
    have hread : x = pre ++ false :: suf := by
      simpa [List.append_assoc] using h
    have hstep := run_read_right op hread oracle 1 s .marker .submit out ch none none 0
      fun _ _ => by simp [queryTakeCore, Function.update_eq_self]
    simp only [List.length_append, List.length_singleton, Option.toList_none, List.append_nil,
      SignType.coe_zero, add_zero, Function.update_eq_self] at hstep
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [hstep,
      run_interpret_runOracleConfigFrom_succ_query (queryTakeCore op) oracle 0
        (config x (some .submit) (pre.length + 1) (by subst h; simp) out ch) s rfl
        (fun _ => rfl)]
    dsimp only [runOracleConfigFrom, runConfigFrom, MultiTapeMachine.runConfigFrom]
    simp only [ProbOracleComp.runWith_pure, List.append_nil]
    rfl
  | cons b rem ih =>
    intro pre suf h out ch s
    have hmarker : x = pre ++ true :: b :: (delimit rem ++ suf) := by
      simpa [delimit_cons, List.append_assoc] using h
    have hbit : x = (pre ++ [true]) ++ b :: (delimit rem ++ suf) := by
      simpa [List.append_assoc] using hmarker
    let ch' := Function.update ch op
      { ch op with queryBuffer := (ch op).queryBuffer ++ [b] }
    have hstep₁ := run_read_right op hmarker oracle ((2 * rem.length + 2) + 1) s .marker .bit
      out ch none none 0 fun _ _ => by simp [queryTakeCore, Function.update_eq_self]
    have hstep₂ := run_read_right op hbit oracle (2 * rem.length + 2) s .bit .marker
      out ch (emit := none) (write := some b) (replyMove := 0) fun _ _ => by
        simp [queryTakeCore, Function.update_eq_self]
    simp only [List.length_append, List.length_singleton, Option.toList_none, List.append_nil,
      SignType.coe_zero, add_zero, Function.update_eq_self] at hstep₁
    simp only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.reduceAdd,
      Option.toList_none, Option.toList_some, List.append_nil, SignType.coe_zero,
      add_zero] at hstep₂
    have h2 : 2 * (b :: rem).length + 2 = (2 * rem.length + 2) + 1 + 1 := by simp; lia
    have hsplit : pre ++ delimit (b :: rem) ++ suf = (pre ++ [true, b]) ++ delimit rem ++ suf := by
      simp [delimit_cons, List.append_assoc]
    have hrest := ih (pre ++ [true, b]) suf (h.trans hsplit) out ch' s
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at hrest
    rw [h2, hstep₁, hstep₂, hrest]
    congr 1
    · funext p
      refine Prod.ext (Config.ext ?_ ?_) rfl
      · refine Cfg.ext_zero_tapes rfl ?_ rfl
        apply Fin.ext
        simp only [config, List.length_cons, length_delimit, delimit_cons, Nat.add_right_cancel_iff]
        lia
      · funext other
        by_cases heq : other = op <;> simp [config, ch', heq]
    · simp [ch', List.append_assoc]

end QueryTakeCore

/-- In `4 * q.length + 2 * limit + 6` steps, `queryTakePTM op` queries `(op, q)`
and appends `answer.take limit` to the output tape. -/
theorem runsWords_queryTakePTM (op : Operation) (q : List Bool) (limit : ℕ) (out₀ : List Bool) :
    (queryTakePTM op).RunsWords (encProd encBits encUnary (q, limit)) (fun _ => []) out₀
      (4 * q.length + 2 * limit + 6) (ProbOracleComp.query (op, q)) (fun _ _ => [])
      (List.take limit) := by
  let x := encProd encBits encUnary (q, limit)
  have hx : x = delimit q ++ List.replicate limit true := by
    simp [x, encProd_apply, encBits_apply, encUnary_apply]
  have hxlen : x.length = 2 * q.length + 1 + limit := by simp [hx]
  let t₁ := 2 * q.length + 2
  let t₂ := limit + 1
  let tCore := t₁ + t₂
  let tRew := 2 * q.length + limit + 3
  intro OracleState oracle s cfg htapes hbuf
  let cfg₀ : Config 0 Bool QueryTakeState Operation x :=
    QueryTakeCore.config x (some .marker) 0 (Nat.zero_le _) out₀ cfg.channels
  have hcfg : cfg = Sequential.left (ofDeterministic (MultiTapeTM.rewindInput Bool)) cfg₀ := by
    refine Config.ext ?_ rfl
    rw [htapes]
    exact Cfg.ext_zero_tapes rfl rfl rfl
  -- Combine `run_delimit` and `run_copyReply` for `queryTakeCore op`
  have hcore :
      ProbOracleComp.runWith oracle ((queryTakeCore op).runOracleConfigFrom tCore cfg₀) s =
      (oracle (op, q) s).map
        (fun (answer, s') =>
          (QueryTakeCore.config x none x.length le_rfl (out₀ ++ answer.take limit)
            (Function.update cfg.channels op ⟨[], answer, (limit : ℤ)⟩), s')) := by
    dsimp only [tCore, runOracleConfigFrom, runConfigFrom]
    rw [MultiTapeMachine.runConfigFrom_add, ProbOracleComp.runWith_bind]
    have hframe := QueryTakeCore.run_delimit op x oracle q [] (List.replicate limit true)
      (by simp [hx]) out₀ cfg.channels s
    dsimp only [runOracleConfigFrom, runConfigFrom] at hframe
    simp only [List.length_nil, Nat.zero_add, hbuf op, List.nil_append] at hframe
    rw [hframe, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ _ ?_).trans rfl
    rintro ⟨answer, s₁⟩ _
    dsimp only [Function.comp_def, t₂]
    have hcopy := QueryTakeCore.run_copyReply op x oracle limit (delimit q) hx 0 answer out₀
      (Function.update cfg.channels op ⟨[], answer, 0⟩) (by simp) s₁
    dsimp only [runOracleConfigFrom, runConfigFrom] at hcopy
    simpa only [List.drop_zero, Nat.cast_zero, zero_add, Function.update_idem] using hcopy
  have hhalt₁ : ∀ result ∈ (ProbOracleComp.runWith oracle
      ((queryTakeCore op).runOracleConfigFrom tCore cfg₀) s).support,
      result.1.tapes.state = none := by
    intro result hresult
    rw [hcore] at hresult
    obtain ⟨⟨answer, s₁⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresult
    rfl
  have hrew (answer : List Bool) :
      (MultiTapeTM.rewindInput Bool).runFrom
        (Sequential.start (ofDeterministic (MultiTapeTM.rewindInput Bool) :
          MultiTapePTM 0 Bool RewindState Operation)
          (QueryTakeCore.config x none x.length le_rfl (out₀ ++ answer.take limit)
            (Function.update cfg.channels op ⟨[], answer, (limit : ℤ)⟩))).tapes tRew =
        wordsCfg x none (fun _ => []) (out₀ ++ answer.take limit) := by
    have htime : tRew = (⟨x.length + 1, by lia⟩ : Fin (x.length + 2)).val - 1 + 2 := by
      dsimp only [tRew]
      lia
    rw [htime]
    exact (MultiTapeTM.runFrom_rewindInput ⟨x.length + 1, by lia⟩ Fin.elim0 Fin.elim0
      (out₀ ++ answer.take limit)).trans (Cfg.ext_zero_tapes rfl rfl rfl)
  have hhalt₂ : ∀ result ∈ (ProbOracleComp.runWith oracle
      ((queryTakeCore op).runOracleConfigFrom tCore cfg₀) s).support,
      ∀ final ∈ (ProbOracleComp.runWith oracle
        ((ofDeterministic (MultiTapeTM.rewindInput Bool)).runOracleConfigFrom tRew
          (Sequential.start (ofDeterministic (MultiTapeTM.rewindInput Bool)) result.1))
          result.2).support,
        final.1.tapes.state = none := by
    rintro result hresult ⟨finalCfg, finalState⟩ hfinal
    supp_cases hresult [hcore] with ⟨⟨answer, s₁⟩, -, rfl⟩
    supp_cases hfinal [run_interpret_runOracleConfigFrom_ofDeterministic, hrew answer]
    rfl
  have htotal : 4 * q.length + 2 * limit + 6 = tCore + tRew := by
    dsimp only [tCore, t₁, t₂, tRew]
    lia
  dsimp only [queryTakePTM]
  rw [htotal, hcfg,
    run_interpret_runOracleConfigFrom_seq (queryTakeCore op)
      (ofDeterministic (MultiTapeTM.rewindInput Bool))
      oracle cfg₀ tCore tRew s hhalt₁ hhalt₂,
    hcore]
  constructor
  · simp only [PMF.bind_map, PMF.map_bind, Function.comp_def,
      run_interpret_runOracleConfigFrom_ofDeterministic, hrew, PMF.pure_map,
      ProbOracleComp.runWith_query, Sequential.right, Cfg.mapState,
      wordsCfg_state, Option.map_none]
    rfl
  · rintro ⟨finalCfg, finalState⟩ hfinal other
    supp_cases hfinal [run_interpret_runOracleConfigFrom_ofDeterministic, hrew]
    by_cases heq : other = op <;>
      simp [Sequential.right, Sequential.start, QueryTakeCore.config, heq, hbuf]

end Turing.MultiTapePTM
