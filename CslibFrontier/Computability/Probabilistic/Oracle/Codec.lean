/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational oracle codecs and typed-to-word simulation

`Cslib.OracleCodec` (`CslibFrontier.Languages.Probabilistic.Oracle.Codec`) adapts function-oracle
programs `FunctionOracleComp Op α` to typed oracles via `OracleCodec.adapt` and
`OracleCodec.functionOracle`. This module supplies the dual typed-to-word direction and strict
`IsOraclePPTOn` composition rules, with explicit reply caps, reply decoders, and fallback queries
(no hidden encoding typeclasses):

1. **Fixed-width bit-string codecs (`OracleCodec.bitStrings`)**: `n`-bit queries with `w`-bit
   replies on the single word channel, specializing at `w = n` to `OracleCodec.bitString n`.
2. **Typed-to-word lifting (`OracleCodec.queryWord`, `OracleCodec.toWord`)**: translates a typed
   program `ProbOracleComp spec α` into `FunctionOracleComp Op α` by charging a prefix
   `List.take (replyCap q)` of each word reply and applying `decodeReply q`. Under
   `c.functionOracle`, `runWith_functionOracle_toWord` and `run_functionOracle_toWord` establish
   exact joint-state and output bisimulation whenever supported replies fit in `replyCap q`;
   `adapt_toWord` gives the syntactic round-trip when the cap holds for all replies; and
   `isCostBounded_toWord` / `isQueryBounded_toWord` preserve query budgets.
3. **Strict `IsOraclePPTOn` composition (`IsOraclePPTOn.queryWord`,
   `IsOraclePPTOn.functionOracle_state`, `IsOraclePPTOn.run_functionOracle_open`)**: certifies
   typed-to-word calls across multi-channel `Op` via `IsOraclePPTOn.finite_cases`, lifts typed
   stateful handlers to word handlers via `c.functionOracle`, and substitutes them into strict
   oracle-PPT word programs via `IsOraclePPTOn.run_interpret_preprocess_open` while restricting
   invariant obligations to valid typed queries.

## Main definitions

* `Cslib.OracleCodec.bitStrings`: `n`-bit queries with `w`-bit replies on channel `Unit`.
* `Cslib.OracleCodec.queryWord`, `Cslib.OracleCodec.toWord`: explicit capped typed-to-word query and
  program translation.
* `Cslib.Probability.PolyCodec`: syntactic word-level polynomial-time codec bundle pairing a
  single-channel `OracleCodec` with polynomial-time coders and a reply-truncation schedule.
* `Cslib.Probability.encStatefulQuery`: framed tuple encoding of a stateful oracle call
  `(caller, query, state)`.

## Main results

* `Cslib.OracleCodec.adapt_toWord`, `Cslib.OracleCodec.runWith_functionOracle_toWord`,
  `Cslib.OracleCodec.run_functionOracle_toWord`: syntactic round-trip and stateful/stateless
  bisimulation against `c.functionOracle`.
* `Cslib.OracleCodec.isCostBounded_toWord`, `Cslib.OracleCodec.isQueryBounded_toWord`: query-budget
  preservation for `toWord`.
* `Cslib.OracleCodec.exists_query_enc_length_le`,
  `Cslib.OracleCodec.exists_decodeReply_enc_length_le`,
  `Cslib.Probability.PolyCodec.exists_query_enc_length_le`,
  `Cslib.Probability.PolyCodec.exists_decodeReply_enc_length_le`: polynomial query- and capped-reply
  encoding-length bounds for polynomial-time `OracleCodec` coders and `PolyCodec` bundles.
* `Cslib.Probability.IsOraclePPTOn.queryWord`,
  `Cslib.Probability.IsOraclePPTOn.queryWord_const`,
  `Cslib.Probability.IsOraclePPTOn.functionOracle_state`,
  `Cslib.Probability.IsOraclePPTOn.run_functionOracle_open`,
  `Cslib.Probability.IsOraclePPTOn.run_polyCodec_open_of_bounded_growth`: strict `IsOraclePPTOn`
  certificates for typed-to-word calls and open stateful `functionOracle` substitution.
-/

public section

namespace Cslib.OracleCodec

open Probability

/-- `n`-bit queries with `w`-bit replies on the single word channel `Unit`: a request carries a
query if and only if its payload has `n` bits. -/
@[expose] def bitStrings (n w : ℕ) : OracleCodec Unit (BitString n) fun _ => BitString w where
  encodeQuery x := ((), List.ofFn x)
  decodeQuery request := if request.2.length = n then some (BitString.ofList n request.2) else none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ x
    by_cases hlength : word.length = n
    · simp only [hlength, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨fun h => h ▸ BitString.ofFn_ofList hlength, fun h => h ▸ BitString.ofList_ofFn x⟩
    · simp only [hlength, ↓reduceIte, reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
      rintro rfl
      simp at hlength
  encodeReply _ := ⟨List.ofFn, List.ofFn_injective⟩

/-- At equal input and output widths, `bitStrings n n` is `bitString n`. -/
@[simp] theorem bitStrings_same (n : ℕ) : bitStrings n n = bitString n := rfl

section ToWord

variable {Op Q α β : Type} {spec : OracleSpec Q} (c : OracleCodec Op Q spec)

/-- Perform one typed query `q : Q` on the word channel `Op`: send `c.encodeQuery q`, read at most
`replyCap q` bits of the word reply, and decode them with `decodeReply q`. -/
@[expose] def queryWord (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q) (q : Q) :
    FunctionOracleComp Op (spec q) :=
  decodeReply q <$> (List.take (replyCap q) <$> ProbOracleComp.query (c.encodeQuery q))

/-- Translate a typed oracle program `ProbOracleComp spec α` into a
`FunctionOracleComp Op α` program using `c.queryWord replyCap decodeReply`, forwarding private coin
draws unchanged. -/
@[expose] def toWord (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (program : ProbOracleComp spec α) :
    FunctionOracleComp Op α :=
  ProbOracleComp.simulate (c.queryWord replyCap decodeReply) program

@[simp] theorem toWord_pure (replyCap : Q → ℕ)
    (decodeReply : (q : Q) → List Bool → spec q) (a : α) :
    c.toWord replyCap decodeReply (pure a) = pure a := rfl

@[simp] theorem toWord_bind (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (program : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    c.toWord replyCap decodeReply (program >>= next) =
      c.toWord replyCap decodeReply program >>= fun a => c.toWord replyCap decodeReply (next a) :=
  ProbOracleComp.simulate_bind _ _ _

@[simp] theorem toWord_map (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (f : α → β) (program : ProbOracleComp spec α) :
    c.toWord replyCap decodeReply (f <$> program) =
      f <$> c.toWord replyCap decodeReply program :=
  ProbOracleComp.simulate_map _ _ _

@[simp] theorem toWord_sample (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (program : ProbComp α) :
    c.toWord replyCap decodeReply (ProbOracleComp.sample program) =
      ProbOracleComp.sample program :=
  ProbOracleComp.simulate_sample _ _

@[simp] theorem toWord_query (replyCap : Q → ℕ)
    (decodeReply : (q : Q) → List Bool → spec q) (q : Q) :
    c.toWord replyCap decodeReply (ProbOracleComp.query q) =
      c.queryWord replyCap decodeReply q :=
  ProbOracleComp.simulate_query _ _

/-- **Syntactic round-trip (`adapt ∘ toWord = id`)**: when every encoded reply fits within
`replyCap q` and `decodeReply q` left-inverts `c.encodeReply q`, adapting `c.toWord` back to the
typed interface recovers `program` identically. -/
theorem adapt_toWord {replyCap : Q → ℕ} {decodeReply : (q : Q) → List Bool → spec q}
    (hcap : ∀ q r, (c.encodeReply q r).length ≤ replyCap q)
    (hdec : ∀ q r, decodeReply q (c.encodeReply q r) = r)
    (program : ProbOracleComp spec α) :
    c.adapt (c.toWord replyCap decodeReply program) = program := by
  rw [adapt, toWord, ProbOracleComp.simulate_simulate]
  have hid : (fun q => ProbOracleComp.simulate (c.functionOracle ProbOracleComp.query)
      (c.queryWord replyCap decodeReply q)) = ProbOracleComp.query := by
    funext q
    simp only [queryWord, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      functionOracle_encodeQuery, Functor.map_map, List.take_of_length_le (hcap q _), hdec]
    exact id_map _
  rw [hid, ProbOracleComp.simulate_query_self]

/-- **Stateful `runWith` bisimulation**: running `c.toWord replyCap decodeReply program` against
`c.functionOracle oracle` has the exact same joint `(α × State)` distribution as running `program`
directly against `oracle`, provided every supported reply of `oracle` has encoded length at most
`replyCap q` and `decodeReply q` left-inverts `c.encodeReply q`. -/
theorem runWith_functionOracle_toWord {State : Type}
    (oracle : (q : Q) → StateT State PMF (spec q))
    {replyCap : Q → ℕ} {decodeReply : (q : Q) → List Bool → spec q}
    (hcap : ∀ q s r s', (r, s') ∈ (oracle q s).support → (c.encodeReply q r).length ≤ replyCap q)
    (hdec : ∀ q r, decodeReply q (c.encodeReply q r) = r)
    (program : ProbOracleComp spec α) (s : State) :
    ProbOracleComp.runWith (c.functionOracle oracle) (c.toWord replyCap decodeReply program) s =
      ProbOracleComp.runWith oracle program s := by
  rw [toWord, ProbOracleComp.runWith_simulate]
  have hstep : (fun q => ProbOracleComp.runWith (c.functionOracle oracle)
      (c.queryWord replyCap decodeReply q)) = oracle := by
    funext q st
    simp only [queryWord, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      functionOracle_encodeQuery]
    rw [show (c.encodeReply q <$> oracle q) st = ((c.encodeReply q <$> oracle q)).run st from rfl,
      StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]
    refine (PMF.map_congr_on_support (oracle q st) _ _root_.id fun ⟨r, s'⟩ hmem => ?_).trans
      (PMF.map_id _)
    simp only [Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le (hcap q st r s' hmem), hdec q r]
  rw [hstep]

/-- **Stateless `ProbComp` bisimulation**: evaluating `(c.toWord replyCap decodeReply program).run
(c.functionOracle oracle)` matches `program.run oracle` whenever every supported reply of `oracle`
fits in `replyCap q`. -/
theorem run_functionOracle_toWord (oracle : (q : Q) → ProbComp (spec q))
    {replyCap : Q → ℕ} {decodeReply : (q : Q) → List Bool → spec q}
    (hcap : ∀ q r, r ∈ (ProbComp.eval (oracle q)).support → (c.encodeReply q r).length ≤ replyCap q)
    (hdec : ∀ q r, decodeReply q (c.encodeReply q r) = r)
    (program : ProbOracleComp spec α) :
    ProbComp.eval ((c.toWord replyCap decodeReply program).run (c.functionOracle oracle)) =
      ProbComp.eval (program.run oracle) := by
  let stOracle (q : Q) : StateT Unit PMF (spec q) := fun s => (ProbComp.eval (oracle q)).map (·, s)
  have hstate : c.functionOracle stOracle =
      fun req (s : Unit) => (ProbComp.eval (c.functionOracle oracle req)).map (·, s) := by
    funext req ⟨⟩
    unfold functionOracle
    cases c.decodeQuery req with
    | none =>
      change ((pure [] : StateT Unit PMF (List Bool))).run () = _
      simp [StateT.run_pure, PMF.monad_pure_eq_pure, ProbComp.eval_pure]
    | some q =>
      dsimp only
      change ((c.encodeReply q <$> stOracle q)).run () = _
      rw [StateT.run_map]
      simp [stOracle, StateT.run, PMF.monad_map_eq_map, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def]
  have hrun := c.runWith_functionOracle_toWord stOracle
    (replyCap := replyCap) (decodeReply := decodeReply)
    (fun q _ r _ hmem => by
      obtain ⟨r', hr', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      exact (Prod.mk.inj heq).1 ▸ hcap q r' hr')
    hdec program ()
  rw [hstate, ProbOracleComp.runWith_memoryless, ProbOracleComp.runWith_memoryless] at hrun
  have hid : (Prod.fst ∘ fun x : α => (x, ())) = _root_.id := rfl
  simpa only [PMF.map_comp, hid, PMF.map_id, ProbOracleComp.eval_run,
    OracleComp.evalWith_eq_interpret] using congrArg (PMF.map Prod.fst) hrun

/-- `toWord` preserves cost budgets whenever each encoded word request costs at most the typed
query's cost. It charges the same sampling costs in both programs. -/
theorem isCostBounded_toWord {coinCost : ℕ → ℕ} {cost : Q → ℕ} {wordCost : Op × List Bool → ℕ}
    (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (hcost : ∀ q, wordCost (c.encodeQuery q) ≤ cost q)
    {program : ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim coinCost cost) program n) :
    OracleComp.IsCostBounded (Sum.elim coinCost wordCost)
      (c.toWord replyCap decodeReply program) n := by
  refine ProbOracleComp.isCostBounded_simulate (fun q => ?_) h
  simp only [queryWord, OracleComp.isCostBounded_map_iff]
  exact (OracleComp.IsCostBounded.query (cost := Sum.elim coinCost wordCost)
    (.inr (c.encodeQuery q))).mono (hcost q)

/-- `toWord` preserves predicates on private samples and transports predicates on
external queries along the request encoding. -/
theorem queriesSatisfy_toWord {coin : ℕ → Prop} {p : Q → Prop} {pw : Op × List Bool → Prop}
    (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    (hp : ∀ q, p q → pw (c.encodeQuery q)) {program : ProbOracleComp spec α}
    (h : OracleComp.QueriesSatisfy (Sum.elim coin p) program) :
    OracleComp.QueriesSatisfy (Sum.elim coin pw) (c.toWord replyCap decodeReply program) := by
  classical
  have htyped : OracleComp.IsCostBounded
      (Sum.elim (fun k => if coin k then 0 else 1) (fun q => if p q then 0 else 1)) program 0 :=
    OracleComp.IsCostBounded.of_le h fun q => by cases q <;> rfl
  have hword := c.isCostBounded_toWord (wordCost := fun q => if pw q then 0 else 1)
    replyCap decodeReply (fun q => by
      by_cases hq : p q
      · simp [hq, hp q hq]
      · rw [ite_eq_right hq]
        split <;> decide) htyped
  exact hword.of_le fun q => by cases q <;> rfl

/-- `toWord` preserves external query budgets (`IsQueryBounded`). -/
theorem isQueryBounded_toWord (replyCap : Q → ℕ) (decodeReply : (q : Q) → List Bool → spec q)
    {program : ProbOracleComp spec α} {n : ℕ}
    (h : program.IsQueryBounded n) :
    (c.toWord replyCap decodeReply program).IsQueryBounded n :=
  c.isCostBounded_toWord replyCap decodeReply (fun _ => le_rfl) h

end ToWord

section EncodingBounds

open Turing.MultiTapeTM

/-- When `c.decodeQuery` is polynomial-time under a zero-length channel tag encoding `encOp`, the
canonical encoding length `(encQ q).length` of every typed query `q` is polynomially bounded by
the encoded word payload length `(c.encodeQuery q).2.length`. -/
theorem exists_query_enc_length_le {Op Q : Type} {spec : OracleSpec Q}
    (c : OracleCodec Op Q spec) {encOp : Op ↪ List Bool} {encQ : Q ↪ List Bool}
    (hOp : ∀ op : Op, (encOp op).length = 0)
    (hDecode : ComputableInPolyTime c.decodeQuery
      (encProd encOp encBits) (encSilentOption encQ)) :
    ∃ c₀ d : ℕ, ∀ q : Q, (encQ q).length ≤ c₀ * ((c.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c₀, d, hlen⟩ := hDecode.polyBounded_length.exists_le
  refine ⟨c₀ * 2 ^ d, d, fun q => ?_⟩
  have h := hlen (c.encodeQuery q)
  rw [c.decodeQuery_encodeQuery] at h
  have h2 : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
  have h3 : (encProd encOp encBits (c.encodeQuery q)).length = (c.encodeQuery q).2.length + 1 := by
    rw [length_encProd, hOp, encBits_apply]
    omega
  rw [h2, h3] at h
  have h1 : (encQ q).length ≤ c₀ * ((c.encodeQuery q).2.length + 2) ^ d := by
    have heq : (c.encodeQuery q).2.length + 1 + 1 = (c.encodeQuery q).2.length + 2 :=
      Nat.add_assoc _ 1 1
    rw [heq] at h
    omega
  calc (encQ q).length ≤ c₀ * ((c.encodeQuery q).2.length + 2) ^ d := h1
    _ ≤ c₀ * (2 * ((c.encodeQuery q).2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (by omega) d)
    _ = c₀ * 2 ^ d * ((c.encodeQuery q).2.length + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

/-- When `replyCap` and `decodeReply` are polynomial-time, the encoded length of a capped decoded
reply is polynomially bounded in `(encQ q).length`, uniformly over raw word replies `w`. -/
theorem exists_decodeReply_enc_length_le {Q R : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {replyCap : Q → ℕ} {decodeReply : Q → List Bool → R}
    (hReplyCap : ComputableInPolyTime replyCap encQ encUnary)
    (hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
      (encProd encQ encBits) encR) :
    ∃ c₀ d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (decodeReply q (List.take (replyCap q) w))).length ≤
        c₀ * ((encQ q).length + 1) ^ d := by
  obtain ⟨cr, dr, hcap⟩ := hReplyCap.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdec⟩ := hDecodeReply.polyBounded_length.exists_le
  refine ⟨cd * (2 + cr) ^ dd, (dr + 1) * dd, fun q w => ?_⟩
  let n := (encQ q).length + 1
  have hw : (List.take (replyCap q) w).length ≤ cr * n ^ dr := (List.length_take_le _ _).trans
    (by simpa only [encUnary_apply, List.length_replicate] using hcap q)
  have h1 : n ≤ n ^ (dr + 1) := Nat.le_self_pow (Nat.succ_ne_zero dr) n
  have h2 : cr * n ^ dr ≤ cr * n ^ (dr + 1) :=
    Nat.mul_le_mul_left cr (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr))
  have hbase : (encProd encQ encBits (q, List.take (replyCap q) w)).length + 1 ≤
      (2 + cr) * n ^ (dr + 1) := by
    rw [Nat.add_mul]
    enc_len
  exact (hdec (q, List.take (replyCap q) w)).trans
    ((Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hbase dd)).trans_eq
      (by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]))

end EncodingBounds

end Cslib.OracleCodec

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- A typed single-channel word codec paired with polynomial-time query/reply coders and a reply
truncation cap, used to certify typed oracle reductions with `IsOraclePPTOn`.

`PolyCodec` certifies **syntactic word-level PPT runtime** on encoded queries and replies under
`encQ` and `encR` (fixed-parameter `IsOraclePPTOn` overhead; it does not certify asymptotic
security-parameter scaling or concrete hardware timing). -/
structure PolyCodec (Q R : Type) (encQ : Q ↪ List Bool) (encR : R ↪ List Bool) where
  /-- Underlying `OracleCodec` between typed queries `Q → R` and single-channel word requests. -/
  codec : OracleCodec Unit Q (fun _ => R)
  /-- Polynomial-time query decoder. -/
  hDecodeQuery : ComputableInPolyTime codec.decodeQuery (encProd encUnit encBits)
    (encSilentOption encQ)
  /-- Polynomial-time query encoder. -/
  hEncodeQuery : ComputableInPolyTime codec.encodeQuery encQ (encProd encUnit encBits)
  /-- Polynomial-time reply encoder. -/
  hEncodeReply : ComputableInPolyTime (fun p : Q × R => codec.encodeReply p.1 p.2)
    (encProd encQ encR) encBits
  /-- Per-query word-reply truncation cap. -/
  replyCap : Q → ℕ
  /-- Total reply decoder from capped word replies. -/
  decodeReply : Q → List Bool → R
  /-- Polynomial-time reply-cap schedule. -/
  hReplyCap : ComputableInPolyTime replyCap encQ encUnary
  /-- Polynomial-time reply decoder. -/
  hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
    (encProd encQ encBits) encR
  /-- Inhabited fallback query for dead `Option.getD` branches. -/
  defaultQuery : Q

/-- Polynomial query-encoding length bound for a `PolyCodec`. -/
theorem PolyCodec.exists_query_enc_length_le {Q R : Type} {encQ : Q ↪ List Bool}
    {encR : R ↪ List Bool} (pc : PolyCodec Q R encQ encR) :
    ∃ c₀ d : ℕ, ∀ q : Q, (encQ q).length ≤ c₀ * ((pc.codec.encodeQuery q).2.length + 1) ^ d :=
  pc.codec.exists_query_enc_length_le (fun _ => rfl) pc.hDecodeQuery

/-- Polynomial capped-reply encoding length bound for a `PolyCodec`. -/
theorem PolyCodec.exists_decodeReply_enc_length_le {Q R : Type} {encQ : Q ↪ List Bool}
    {encR : R ↪ List Bool} (pc : PolyCodec Q R encQ encR) :
    ∃ c₀ d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length ≤
        c₀ * ((encQ q).length + 1) ^ d :=
  OracleCodec.exists_decodeReply_enc_length_le pc.hReplyCap pc.hDecodeReply

/-- Performing a single typed query `c.queryWord` over a finite multi-channel word interface `Op` is
strict oracle PPT whenever `c.encodeQuery`, `replyCap`, and `decodeReply` are computable in plain
polynomial time. -/
@[fun_prop]
theorem IsOraclePPTOn.queryWord {Op Q R α : Type} [DecidableEq Op] [Finite Op]
    (c : OracleCodec Op Q fun _ => R)
    {input : α ↪ List Bool} {opEncoding : Op ↪ List Bool} {replyEncoding : R ↪ List Bool}
    {replyCap : α → Q → ℕ} {decodeReply : Q → List Bool → R} {q : α → Q}
    (henc : ComputableInPolyTime (fun a => c.encodeQuery (q a))
      input (encProd opEncoding encBits))
    (hcap : ComputableInPolyTime (fun a => replyCap a (q a)) input encUnary)
    (hdec : ComputableInPolyTime (fun p : α × List Bool => decodeReply (q p.1) p.2)
      (encProd input encBits) replyEncoding) :
    IsOraclePPTOn input replyEncoding
      (fun a => c.queryWord (replyCap a) decodeReply (q a)) := by
  exact (IsOraclePPTOn.query_take_with henc.fst' henc.snd' hcap).map_with
    (f := fun a w => decodeReply (q a) w) hdec

/-- Specializes `IsOraclePPTOn.queryWord` to a constant reply cap `maxReply` and query-independent
reply decoder `decR`. -/
theorem IsOraclePPTOn.queryWord_const {Op Q R : Type} [DecidableEq Op] [Finite Op]
    (c : OracleCodec Op Q fun _ => R) {opEncoding : Op ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (hEncQ : ComputableInPolyTime c.encodeQuery encQ (encProd opEncoding encBits))
    {decR : List Bool → R} (hDecR : ComputableInPolyTime decR encBits encR) (maxReply : ℕ) :
    IsOraclePPTOn encQ encR (c.queryWord (fun _ => maxReply) (fun _ => decR)) :=
  IsOraclePPTOn.queryWord c (opEncoding := opEncoding) hEncQ
    (ComputableInPolyTime.const maxReply) (by realize_ppt)

/-- Framed tuple encoding of a stateful oracle call `(caller, query, state)`. -/
abbrev encStatefulQuery {Caller Q State : Type} (encCaller : Caller ↪ List Bool)
    (encQ : Q ↪ List Bool) (encState : State ↪ List Bool) :
    Caller × Q × State ↪ List Bool :=
  encProd encCaller (encProd encQ encState)

/-- Lifting a strict oracle-PPT typed stateful handler `typed : Caller → Q → StateT State
(FunctionOracleComp External) R` through `c.functionOracle` produces a strict oracle-PPT word
handler on `encHandlerCall`. The explicit `defaultQuery : Q` is used only as the dead fallback of
`Option.getD` after testing `(c.decodeQuery request).isSome`. -/
theorem IsOraclePPTOn.functionOracle_state
    {Op External Q R Caller State : Type} [DecidableEq External]
    (c : OracleCodec Op Q fun _ => R) (defaultQuery : Q)
    {input : Caller ↪ List Bool} {opEncoding : Op ↪ List Bool}
    {queryEncoding : Q ↪ List Bool} {replyEncoding : R ↪ List Bool}
    {stateEncoding : State ↪ List Bool}
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    (hdecode : ComputableInPolyTime c.decodeQuery
      (encProd opEncoding encBits) (encSilentOption queryEncoding))
    (hencodeReply : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd queryEncoding replyEncoding) encBits)
    (htyped : IsOraclePPTOn
      (encStatefulQuery input queryEncoding stateEncoding)
      (encProd replyEncoding stateEncoding)
      (fun p => typed p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encHandlerCall input opEncoding stateEncoding)
      (encProd encBits stateEncoding)
      (fun ⟨caller, request, state⟩ => c.functionOracle (typed caller) request state) := by
  have : Finite External := htyped.finite_operations
  refine (by realize_ppt : IsOraclePPTOn (encHandlerCall input opEncoding stateEncoding)
      (encProd encBits stateEncoding)
      (fun x : Caller × (Op × List Bool) × State =>
        if (c.decodeQuery x.2.1).isSome then
          (fun res => (c.encodeReply ((c.decodeQuery x.2.1).getD defaultQuery) res.1, res.2)) <$>
            typed x.1 ((c.decodeQuery x.2.1).getD defaultQuery) x.2.2
        else pure ([], x.2.2))).congr ?_
  rintro ⟨caller, request, state⟩ ExtState oracle ext
  refine congrArg (fun p => ProbOracleComp.runWith oracle p ext) ?_
  dsimp only [OracleCodec.functionOracle]
  cases c.decodeQuery request with
  | none => rfl
  | some q =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [show (c.encodeReply q <$> typed caller q) state =
        ((c.encodeReply q <$> typed caller q)).run state from rfl,
      StateT.run_map]
    rfl

/-- Open stateful substitution through `c.functionOracle`: certify running an `IsOraclePPTOn` word
program against `c.functionOracle (typed a)` from `initial a`, checking invariant preservation and
reply/state size bounds only on valid typed queries `q : Q` (with `request = c.encodeQuery q`). -/
theorem IsOraclePPTOn.run_functionOracle_open
    {Op External Q R α β Caller State : Type} [DecidableEq Op] [DecidableEq External]
    (c : OracleCodec Op Q fun _ => R) (defaultQuery : Q)
    {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
    {opEncoding : Op ↪ List Bool} {queryEncoding : Q ↪ List Bool} {replyEncoding : R ↪ List Bool}
    {stateEncoding : State ↪ List Bool}
    {program : α → FunctionOracleComp Op β}
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    {prepare : Caller → α} {initial : Caller → State} {resources : Caller → List Bool → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hdecode : ComputableInPolyTime c.decodeQuery
      (encProd opEncoding encBits) (encSilentOption queryEncoding))
    (hencodeReply : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd queryEncoding replyEncoding) encBits)
    (htyped : IsOraclePPTOn
      (encStatefulQuery input queryEncoding stateEncoding)
      (encProd replyEncoding stateEncoding)
      (fun p => typed p.1 p.2.1 p.2.2))
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (invariant : Caller → State → Prop) (hinit : ∀ a, invariant a (initial a))
    (hresources : ComputableInPolyTime (fun pair => resources pair.1 pair.2)
      (encProd input encBits) encUnary)
    (hpreserve : ∀ a q state, invariant a state →
      ∀ result ∈ OracleComp.support (typed a q state),
        invariant a result.2 ∧
        (c.encodeReply q result.1).length ≤ resources a (c.encodeQuery q).2 ∧
        (stateEncoding result.2).length ≤
          (stateEncoding state).length + resources a (c.encodeQuery q).2) :
    IsOraclePPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (c.functionOracle (typed a)))
        (program (prepare a))).run (initial a)) := by
  refine hprogram.run_interpret_preprocess_open hprepare
    (IsOraclePPTOn.functionOracle_state c defaultQuery hdecode hencodeReply htyped)
    hinitial invariant hinit hresources ?_
  intro a request state hinv result hresult
  unfold OracleCodec.functionOracle at hresult
  cases hd : c.decodeQuery request with
  | none =>
    simp only [hd] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hresult
    rw [show (c.encodeReply q <$> typed a q) state =
        ((c.encodeReply q <$> typed a q)).run state from rfl,
      StateT.run_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hreq : c.encodeQuery q = request := (c.decodeQuery_eq_some_iff request q).mp hd
    rw [← hreq]
    exact hpreserve a q state hinv raw hraw

/-- Open stateful bounded-growth substitution through a `PolyCodec`: certifies preprocessing
`caller` with `prepare` and running an `IsOraclePPTOn` single-channel word program `AWord` against
`pcIn.codec.functionOracle (typed caller)` from `init`, checking invariant preservation and
per-call additive state growth only on decoded typed queries `q : Q`. -/
theorem IsOraclePPTOn.run_polyCodec_open_of_bounded_growth
    {External Caller Q R α β State : Type} [DecidableEq External]
    {source : α ↪ List Bool} {input : Caller ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : β ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR)
    {AWord : α → FunctionOracleComp Unit β}
    (hA : IsOraclePPTOn source encOut AWord)
    {prepare : Caller → α}
    (hprepare : ComputableInPolyTime prepare input source)
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    (htyped : IsOraclePPTOn (encStatefulQuery input encQ encSt) (encProd encR encSt)
      fun p => typed p.1 p.2.1 p.2.2)
    (init : State) (inv : Caller → State → Prop) (hinit : ∀ caller, inv caller init)
    {growth : Caller → List Bool → ℕ}
    (hgrowth : PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ caller q st, inv caller st →
      ∀ res ∈ OracleComp.support (typed caller q st),
        inv caller res.2 ∧
        (encSt res.2).length ≤ (encSt st).length + growth caller (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn input (encProd encOut encSt) fun caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (pcIn.codec.functionOracle (typed caller))) (AWord (prepare caller))).run init := by
  have hhandler := IsOraclePPTOn.functionOracle_state (Caller := Caller)
    (input := input) (opEncoding := encUnit) (typed := typed)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply htyped
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := input) (prepare := prepare) (initial := fun _ => init)
    (growth := growth) hprepare hhandler (.const init) inv hinit hgrowth ?_
  intro caller req st hinv res hres
  unfold OracleCodec.functionOracle at hres
  cases hd : pcIn.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hres
    change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typed caller q).run st) at hres
    rw [StateT.run_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
    rw [← hreq]
    exact hpreserve caller q st hinv raw hraw

end Cslib.Probability
