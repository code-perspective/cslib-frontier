/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BatchVerify.Security
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Batch-Verification Machine Reductions and Tightness Witnesses

Provides query-budget accounting, end-to-end concrete Discrete-Logarithm machine reductions, and
`0`-query soundness tightness witnesses for the word-level Schnorr and shared-public-key BLS batch
verifiers in `CslibFrontier.Crypto.Computational.BatchVerify.Security` (which hosts the pointwise
concrete reductions `succProbability_batchSchnorrSmallGame_le`,
`succProbability_batchSchnorrGame_le`, and `succProbability_batchBLSGame_le`):

* **Query-budget accounting:** `isQueryBounded_batchToSingleSchnorrForger` and
  `isQueryBounded_batchToSingleBLSForger` track `q ↦ q + bound` queries for any batch forger
  emitting at most `bound` entries.
* **End-to-end concrete Schnorr batch → DiscreteLog reductions:**
  `exists_batchSchnorrSmall_concreteDiscreteLogReduction`,
  `exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction`,
  `exists_batchSchnorr_concreteDiscreteLogReduction`, and
  `exists_batchSchnorr_uniformConcreteDiscreteLogReduction` compile a batch forger's `MultiTapePTM`
  (with unary polynomial-time computable step schedule `clockFn` / `cap`) with
  `batchToSingleSchnorrForger` into a single `MultiTapePTM` and plug directly into
  `SchnorrSignature.Concrete` (`schnorrConcreteForkingAdversary`, `schnorrConcreteError`).
* **Unconditional `0`-query sharpness & `Game.SuccWithin` refutations:** `batchSchnorrZeroSigForger`
  and `batchBLSZeroSigForger` make `0` external queries and establish concrete lower bounds
  `(2 ^ ℓ)⁻¹` (small-exponent Schnorr), `(F.order d)⁻¹ - 1 / 2 ^ n` (full-scalar Schnorr), and
  `(P.G₀.order d)⁻¹ - 1 / 2 ^ n` (shared-PK BLS), refuting any `Game.SuccWithin` claim strictly
  below those soundness floors over arbitrary admitting resource predicates.

## Main definitions

* `Cslib.Crypto.batchSchnorrZeroSigForger`: `0`-query constant all-zero-signature Schnorr batch
  forger.
* `Cslib.Crypto.batchBLSZeroSigForger`: `0`-query constant zero-signature shared-PK BLS batch
  forger.

## Main results

* `Cslib.Crypto.isQueryBounded_batchToSingleSchnorrForger`,
  `Cslib.Crypto.isQueryBounded_batchToSingleBLSForger`: explicit `q + bound` query accounting.
* `DecodablePrimeOrderGroupFamily.exists_batchSchnorrSmall_concreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorr_concreteDiscreteLogReduction`,
  `DecodablePrimeOrderGroupFamily.exists_batchSchnorr_uniformConcreteDiscreteLogReduction`:
  end-to-end concrete `(t, q, ε)` reductions to `PrimeOrderGroupFamily.discreteLogGame`.
* `DecodablePrimeOrderGroupFamily.inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorrSmall_succWithin_of_lt`,
  `DecodablePrimeOrderGroupFamily.inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorr_succWithin_of_lt`,
  `DecodablePairingGroupFamily.inv_order_sub_le_succProbability_batchBLSGame_zeroSig`,
  `DecodablePairingGroupFamily.not_batchBLS_succWithin_of_lt`: unconditional
  `0`-query soundness lower bounds and `Game.SuccWithin` refutations.

## Scope

* Concrete machine-time reductions (`ComputesOracleInTime`, `MultiTapePTM.runOracle`) inherit the
  resource-model note from `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete` and
  `CslibFrontier.Crypto.Game.Concrete` (`#5285`: `ComputesInControlTimeOn` and
  `WithinDiscreteLogControl` fix finite-control dimensions `(tapes, states)` uniformly across
  parameter triples / security parameters, while the resulting `(tapes, states, C_d, D_d)` and
  `ControlProfile` are existential depending on `(machine, F, width)` and raise `clock'` to `D_d`),
  and require unary polynomial-time computable (`ComputableInPolyTime _ encUnary encUnary`, hence
  polynomially bounded in `n`) schedules (`clockFn`, or `cap`, `q`, `bound`, `pkLen` in the
  schedule-uniform theorems); query-budget and `0`-query soundness lower bounds are unconditional.
* Pointwise concrete batch-to-single reductions (`succProbability_batch*_le`) and asymptotic
  `Negligible` EUF-CMA theorems live in `CslibFrontier.Crypto.Computational.BatchVerify.Security`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
  (BLS and Schnorr).
* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998 (background motivation).
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Shared decoders, query accounting, and machine compilation -/

section SharedHelpers

private def decWordSchnorrBatchEntry : Decoder encWordSchnorrBatchEntry :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun e => (e.pk, e.msg, e.sig))
    (fun _ => rfl) (fun _ => rfl)

private theorem isQueryBounded_bind_of_runWith_length_le {Entry α : Type}
    {p : FunctionOracleComp Bool (List Entry)} {k : List Entry → FunctionOracleComp Bool α}
    {q bound : ℕ}
    (hp : p.IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List Entry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle p s).support → entries.length ≤ bound)
    (hk : ∀ entries : List Entry, (k entries).IsQueryBounded entries.length) :
    (p >>= k).IsQueryBounded (q + bound) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun TState toracle ts ts' res tr hmem => ?_
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨entries, ts₁, tr₁⟩, h1, h2⟩ := hmem
  change (res, ts', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript toracle) (k entries)
    (ts₁, tr₁)).support at h2
  rw [ProbOracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff] at h2
  obtain ⟨⟨res', ts₂, tr₂⟩, h2', hEq⟩ := h2
  rcases Prod.mk.inj hEq with ⟨_, hst⟩
  rcases Prod.mk.inj hst with ⟨_, htr⟩
  have hlenE : entries.length ≤ bound :=
    hlen (TState × _) (OracleComp.withTranscript toracle) (ts, []) (ts₁, tr₁) entries h1
  have htr1 : tr₁.length ≤ q := hp.length_transcript_le toracle h1
  have htr2 : tr₂.length ≤ entries.length := (hk entries).length_transcript_le toracle h2'
  rw [← htr, List.length_append]
  omega

private theorem isQueryBounded_queryPick {Entry : Type} (default : Entry)
    (msg sig key : Entry → List Bool) (entries : List Entry) :
    (do
      let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
      let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
      let chosen := entries.getD (idxOpt.getD 0) default
      return (msg chosen, sig chosen) :
      FunctionOracleComp Bool (List Bool × List Bool)).IsQueryBounded entries.length := by
  have hmap : (entries.mapM fun e =>
      List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded
      entries.length := by
    induction entries with
    | nil => exact .pure [] 0
    | cons e es ih =>
      rw [List.mapM_cons]
      have h1 : (List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      exact (h1.bind fun _ => ih.bind fun _ => .pure _ 0).mono (by
        simp only [List.length_cons]
        omega)
  exact hmap.bind fun _ => (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

/-- `batchToSingleSchnorrForger` adds at most `bound` external random-oracle queries whenever
every supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleSchnorrForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleSchnorrForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig
      WordSchnorrBatchEntry.hashKey)

/-- `batchToSingleBLSForger` adds at most `bound` external random-oracle queries whenever every
supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleBLSForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordBLSBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleBLSForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], []⟩ WordBLSBatchEntry.msg WordBLSBatchEntry.sig
      WordBLSBatchEntry.msg)

private theorem exists_computesOracleInTime_of_clockFn {Entry : Type}
    (encEntry : Entry ↪ List Bool) (decEntry : Decoder encEntry) (default : Entry)
    (msg sig key : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits)
    (hkey : ComputableInPolyTime key encEntry encBits)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {clockFn : ℕ → ℕ} (hclock : ComputableInPolyTime clockFn encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (c d : ℕ),
      ∀ (n pkLen : ℕ) (adv : List Bool → FunctionOracleComp Bool (List Entry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle
            ((encProd encBits encBits) <$> (do
              let entries ← adv pk
              let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
              let idxOpt ← ProbOracleComp.sample
                (Cslib.ProbComp.sampleUniformInterval entries.length 1)
              let chosen := entries.getD (idxOpt.getD 0) default
              return (msg chosen, sig chosen))) s =
            ProbOracleComp.runWith oracle
              (machine'.runOracle (c * (n + pkLen + 1) ^ d)
                (encProd encUnary encBits (n, pk))) s := by
  let clk : List Bool → ℕ := fun w => clockFn ((Decoder.unary.pair Decoder.bits).decode w).1
  have _ := (Decoder.unary.pair Decoder.bits).computableInPolyTime
  have hclk : ComputableInPolyTime clk encBits encUnary := hclock.comp (by realize_ppt)
  have hr1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p)) :=
    ((IsOraclePPTOn.runOracle_of_clock machine hclk).preprocess
      (ComputableInPolyTime.of_eq (encIn := encProd encUnary encBits) (encOut := encBits)
        fun _ => rfl)).congr fun p _ _ _ => by
          dsimp only [clk]
          rw [show delimit (encUnary p.1) ++ encBits p.2 = encProd encUnary encBits p from rfl,
            (Decoder.unary.pair Decoder.bits).decode_enc]
  have hqp : IsOraclePPTOn encBits (encProd encBits encBits)
      (fun raw => queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    (isOraclePPTOn_queryAndPickEntry encEntry default msg sig key hmsg hsig hkey).preprocess
      (Decoder.list decEntry).computableInPolyTime
  have hbind : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p) >>= fun raw =>
          queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    hr1.bind hqp
  obtain ⟨t, ht, _, k', Control', hfin, m', hm'⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hbind
  obtain ⟨c0, d, htle⟩ := ht.exists_le
  refine ⟨k', Control', hfin, m', c0 * 2 ^ d, d, fun n pkLen adv hadv pk hpk State oracle s => ?_⟩
  obtain ⟨hlaw_m, hhalt_m⟩ := hm' (n, pk) State oracle s
  refine Eq.trans ?_ (hlaw_m.trans ?_)
  · have hmap :
        (ProbOracleComp.runWith oracle (adv pk) s).map (Prod.map (encList encEntry) id) =
        ProbOracleComp.runWith oracle
          (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s := by
      simpa [ProbOracleComp.runWith_map] using hadv pk hpk State oracle s
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_bind, ← hmap, PMF.bind_map]
    refine congrArg (PMF.map (Prod.map (encProd encBits encBits) id))
      (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
    simp [queryAndPickEntry, (Decoder.list decEntry).decode_enc]
  · have hlen_in : (encProd encUnary encBits (n, pk)).length + 1 ≤ 2 * (n + pkLen + 1) := by
      enc_len
    have hle_step : t (n, pk) ≤ c0 * 2 ^ d * (n + pkLen + 1) ^ d :=
      (htle (n, pk)).trans ((Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hlen_in d)).trans_eq
        (by rw [Nat.mul_pow, ← Nat.mul_assoc]))
    rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted m' oracle _ hle_step s hhalt_m]

end SharedHelpers

/-! ### 1. End-to-end concrete `(t, q, ε)` Schnorr batch → DiscreteLog reductions -/

namespace DecodablePrimeOrderGroupFamily

private theorem exists_batchToSingleSchnorr_discreteLog_of_clockFn
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n d (width n))
            (batchToSingleSchnorrForger (fun _ => adv) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q + bound) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) := by
  obtain ⟨k', Control', hfin', m', c₁, d₁, hm'⟩ := exists_computesOracleInTime_of_clockFn
    encWordSchnorrBatchEntry decWordSchnorrBatchEntry ⟨[], [], []⟩
    WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    (by realize_ppt) (by realize_ppt) (by realize_ppt [WordSchnorrBatchEntry.hashKey])
    machine hclockFn
  obtain ⟨tapes, states, C_d, D_d, htime⟩ :=
    F.toPrimeOrderGroupFamily.exists_computesInControlTimeOn_schnorrConcreteForkingAdversary
      m' hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime,
    F.toPrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary_uncurried m' hwidth,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  let clock' := c₁ * (n + pkLen + 1) ^ d₁
  exact F.toPrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le
    m' width n clock' (q + bound) pkLen d hm hpk
    (batchToSingleSchnorrForger (fun _ => adv) n)
    (fun pk hpk_len => isQueryBounded_batchToSingleSchnorrForger (fun _ => adv)
      (hq pk hpk_len) (fun State oracle s s' entries hmem =>
        hbound pk hpk_len State oracle s s' entries hmem))
    (fun pk hpk_len State oracle s => by
      simpa [batchToSingleSchnorrForger] using
        hm' n pkLen adv hadv pk hpk_len State oracle s)

private theorem schnorrKeyGen_length_le_and_logged_bound
    (F : DecodablePrimeOrderGroupFamily) {n m bound pkLen : ℕ} {d : F.Desc}
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    {adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hbound : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
        entries.length ≤ bound)
    {keys : List Bool × List Bool} (hk : keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support)
    {entries : List WordSchnorrBatchEntry}
    {st : List (List Bool × List Bool) × List (List Bool × BitString m)}
    (hmem : (entries, st) ∈ (ProbOracleComp.runWith
      (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
      (adv keys.1) ([], [])).support) :
    entries.length ≤ bound := by
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
  obtain ⟨α, _, rfl⟩ := hk
  exact hbound _ (hpk (α • F.generator d)) _ _ _ _ _ hmem

/-- **End-to-end non-uniform concrete Schnorr small-exponent batch → DiscreteLog reduction**:
given any oracle `MultiTapePTM` `machine` with unary polynomial-time computable (hence polynomially
bounded in `n`) clock schedule `clockFn`, produces one fixed compiled forger `MultiTapePTM`
`machine'` and existential finite-control constants `(tapes, states, C_d, D_d, c₁, d₁)` (with
`clock'` raised to `D_d`) certifying one uncurried finite-control solver
(`ComputesInControlTimeOn` and `IsPPTOn` on `F.encSchnorrConcreteForkInput`), such that for every
`(n, q, bound, pkLen, ℓ, d)` and batch forger `adv` realized by `machine` in `clockFn n` steps with
`q` queries and batch length `bound`, `dlAdv` reduces `batchSchnorrSmallGame` to `F.discreteLogGame`
in `clock' := c₁ * (n + pkLen + 1) ^ d₁` steps with advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL + ((F.order d)⁻¹ + (2 ^ ℓ)⁻¹)`. -/
theorem exists_batchSchnorrSmall_concreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen ℓ : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (F.batchSchnorrSmallGame n d (width n) ℓ adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            ((F.order d : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt,
    fun n q bound pkLen ℓ d hm hpk adv hq hadv hbound => ?_⟩
  have hsingle := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n d (width n) ℓ bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

private theorem exists_batchToSingleSchnorr_uniform_discreteLog
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n))
            (batchToSingleSchnorrForger (fun _ => adv n) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, -, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hcap hwidth
  have hclock' : ComputableInPolyTime (fun n => c₁ * (n + pkLen n + 1) ^ d₁) encUnary encUnary := by
    fun_prop
  have hqb : ComputableInPolyTime (fun n => q n + bound n) encUnary encUnary := by fun_prop
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    F.toPrimeOrderGroupFamily.exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary
      m' hwidth hclock' hqb hpkLenPoly
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B, hBpoly, htime,
    F.toPrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary m' hwidth hclock' hqb
      hpkLenPoly, hBwithin, fun n => ?_⟩
  have hadv_n : ∀ pk : List Bool, pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv n pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (cap n) (encProd encUnary encBits (n, pk))) s := by
    intro pk hpk_len State oracle s
    obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
    rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _
        (hcap_le n pk.length hpk_len) s hhalt]
  exact hcore n (q n) (bound n) (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n) hadv_n
    (hbound n)

/-- **Uniform end-to-end concrete Schnorr small-exponent batch → DiscreteLog reduction**: given a
batch forger `adv` realized by `ComputesOracleInTime` within unary polynomial-time computable
(hence polynomially bounded in `n`) schedules `(cap, q, bound, pkLen)`, yields one fixed compiled
forger `MultiTapePTM` `machine'`, existential finite-control constants
`(tapes, states, C_d, D_d, c₁, d₁)` (raising `clock'` to `D_d`), a single polynomially bounded
`ControlProfile` `B`, and a single schedule-uniform discrete-logarithm adversary `dlAdv` certified
`IsPPTOn` and `WithinDiscreteLogControl n B` across all security parameters `n`. -/
theorem exists_batchSchnorrSmall_uniformConcreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen weightBits : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability
            (F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) +
            ((F.order (description n) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
      hBpoly, htime, hppt, hBwithin, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hqPoly hboundPoly hpkLenPoly
      hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
    hBpoly, htime, hppt, hBwithin, fun n => ?_⟩
  have hsingle := hcore n
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n (description n) (width n)
    (weightBits n) (bound n) (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

/-- **End-to-end non-uniform concrete Schnorr full-scalar batch → DiscreteLog reduction**:
given any oracle `MultiTapePTM` `machine` with unary polynomial-time computable (hence polynomially
bounded in `n`) clock schedule `clockFn`, produces one fixed compiled forger `MultiTapePTM`
`machine'` and existential finite-control constants `(tapes, states, C_d, D_d, c₁, d₁)` (with
`clock'` raised to `D_d`) certifying one uncurried finite-control solver
(`ComputesInControlTimeOn` and `IsPPTOn` on `F.encSchnorrConcreteForkInput`), such that for every
`(n, q, bound, pkLen, d)` and batch forger `adv` realized by `machine` in `clockFn n` steps with
`q` queries and batch length `bound`, `dlAdv` reduces `batchSchnorrGame` to `F.discreteLogGame` in
`clock' := c₁ * (n + pkLen + 1) ^ d₁` steps with advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL +`
`((F.order d)⁻¹ + bound / 2 ^ n)`. -/
theorem exists_batchSchnorr_concreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (F.batchSchnorrGame n d (width n) adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            ((F.order d : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  have hsingle := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrGame_le n d (width n) bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

/-- **Uniform end-to-end concrete Schnorr full-scalar batch → DiscreteLog reduction**: given a
batch forger `adv` realized by `ComputesOracleInTime` within unary polynomial-time computable
(hence polynomially bounded in `n`) schedules `(cap, q, bound, pkLen)`, yields one fixed compiled
forger `MultiTapePTM` `machine'`, existential finite-control constants
`(tapes, states, C_d, D_d, c₁, d₁)` (raising `clock'` to `D_d`), a single polynomially bounded
`ControlProfile` `B`, and a single schedule-uniform discrete-logarithm adversary `dlAdv` certified
`IsPPTOn` and `WithinDiscreteLogControl n B` across all security parameters `n`. -/
theorem exists_batchSchnorr_uniformConcreteDiscreteLogReduction
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (F.batchSchnorrGame n (description n) (width n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) +
            ((F.order (description n) : ℝ≥0)⁻¹ + (bound n : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
      hBpoly, htime, hppt, hBwithin, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hqPoly hboundPoly hpkLenPoly
      hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
    hBpoly, htime, hppt, hBwithin, fun n => ?_⟩
  have hsingle := hcore n
  have hbatch := F.succProbability_batchSchnorrGame_le n (description n) (width n) (bound n)
    (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

end DecodablePrimeOrderGroupFamily

/-! ### 2. Unconditional `0`-query soundness tightness witnesses and `SuccWithin` refutations -/

/-- `0`-query constant Schnorr batch forger outputting
`[⟨pk, msg, encProd encBits encBits (R0, [])⟩]`, making zero signing and zero random-oracle
queries on every key. -/
@[expose] def batchSchnorrZeroSigForger (R0 msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry) :=
  fun _ pk => pure [⟨pk, msg, encProd encBits encBits (R0, [])⟩]

/-- `batchSchnorrZeroSigForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchSchnorrZeroSigForger (R0 msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchSchnorrZeroSigForger R0 msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchSchnorrZeroSigForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchSchnorrZeroSigForger (R0 msg : List Bool) :
    IsOraclePPT (encList encWordSchnorrBatchEntry) (batchSchnorrZeroSigForger R0 msg) := by
  realize_ppt [batchSchnorrZeroSigForger]

/-- `0`-query constant shared-PK BLS batch forger outputting `[⟨msg, sig0⟩]`, making zero signing
and zero random-oracle queries on every key. -/
@[expose] def batchBLSZeroSigForger (sig0 msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry) :=
  fun _ _ => pure [⟨msg, sig0⟩]

/-- `batchBLSZeroSigForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchBLSZeroSigForger (sig0 msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchBLSZeroSigForger sig0 msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchBLSZeroSigForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchBLSZeroSigForger (sig0 msg : List Bool) :
    IsOraclePPT (encList encWordBLSBatchEntry) (batchBLSZeroSigForger sig0 msg) := by
  realize_ppt [batchBLSZeroSigForger]

section SharpnessHelpers

private theorem inv_order_sub_le_of_zero {q n : ℕ} [NeZero q] {sample : ProbComp ℕ}
    (hadv : ∀ k : ZMod q → Game,
      Game.advantage ((ProbComp.eval sample).bind fun w => k (w : ZMod q))
        ((PMF.uniformOfFintype (ZMod q)).bind k) ≤ 1 / 2 ^ n)
    (k : ZMod q → Game) (hk0 : k 0 = PMF.pure true) :
    (q : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤
      Game.succProbability ((ProbComp.eval sample).bind fun w => k (w : ZMod q)) := by
  have hunif : (q : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype (ZMod q)).bind k) true := by
    rw [PMF.bind_apply]
    have hterm : (q : ℝ≥0∞)⁻¹ ≤ (PMF.uniformOfFintype (ZMod q) (0 : ZMod q)) * k 0 true := by
      simp [PMF.uniformOfFintype_apply, hk0]
    exact hterm.trans (le_tsum (fun a => (PMF.uniformOfFintype (ZMod q) a) * k a true) 0)
  have hunifNN : (q : ℝ≥0)⁻¹ ≤ Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k) := by
    rw [Game.le_succProbability_iff_le_apply_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast]
    exact hunif
  exact tsub_le_iff_right.mpr
    (hunifNN.trans (Game.succProbability_le_add_of_advantage_le
      (by rw [Game.advantage_comm]; exact hadv k)))

private theorem bind_bind_bind_comm {α β γ δ : Type*} (μ : PMF α) (ν : α → PMF β)
    (ξ : PMF γ) (f : α → β → γ → PMF δ) :
    (μ.bind fun a => (ν a).bind fun b => ξ.bind fun c => f a b c) =
      ξ.bind fun c => μ.bind fun a => (ν a).bind fun b => f a b c := by
  have h1 : ∀ a, ((ν a).bind fun b => ξ.bind fun c => f a b c) =
      ξ.bind fun c => (ν a).bind fun b => f a b c := fun a => PMF.bind_comm _ _ _
  simp_rw [h1]
  exact PMF.bind_comm _ _ _

end SharpnessHelpers

namespace DecodablePrimeOrderGroupFamily

private theorem batchSchnorrCheck_zeroSig_of_weight_zero (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : F.Carrier d) (msg c : List Bool) {w : ℕ}
    (hw : (w : ZMod (F.order d)) = 0) :
    F.batchSchnorrCheck d [⟨F.encode d u, msg, encProd encBits encBits (F.encode d 0, [])⟩]
      [c] [w] = true := by
  let pk := F.encode d u
  let R0 := F.encode d 0
  let sig := encProd encBits encBits (R0, [])
  have hdec : (Decoder.bits.pair Decoder.bits).decode sig = (R0, []) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (R0, [])
  have hpkElem : F.isElem (d, pk) = true := F.isElem_encode d u
  have hR0Elem : F.isElem (d, R0) = true := F.isElem_encode d 0
  have hwc : (((w * ofBits c) % F.order d : ℕ) : ZMod (F.order d)) = 0 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hw, zero_mul]
  have hLHS : F.smul (d, (0 + w * ofBits ([] : List Bool)) % F.order d,
      F.encode d (F.generator d)) = R0 := by
    change F.smul (d, (0 + w * 0) % F.order d, F.encode d (F.generator d)) = R0
    simp only [mul_zero, add_zero, Nat.zero_mod, F.smul_encode, Nat.cast_zero, zero_smul]
    rfl
  have hRHS : F.add (d, R0, F.add (d, F.smul (d, w, R0),
      F.smul (d, (w * ofBits c) % F.order d, pk))) = R0 := by
    simp only [R0, pk, F.smul_encode, F.add_encode, smul_zero, hwc, zero_smul, add_zero]
  simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, pk, R0, sig, hdec, hpkElem,
    hR0Elem, List.zip_cons_cons, List.zip_nil_right, List.length_singleton, decide_true,
    List.all_cons, List.all_nil, Bool.and_self, Bool.true_and, List.foldl_cons, List.foldl_nil,
    ite_true]
  exact beq_iff_eq.mpr (hLHS.trans hRHS.symm)

/-- **Sharp `0`-query `(2 ^ ℓ)⁻¹` soundness lower bound for `batchSchnorrSmallGame`:** across every
prime-order group family `F`, parameter `n`, group `d`, challenge width `m`, and weight length `ℓ`,
the `0`-query constant forger `batchSchnorrZeroSigForger (F.encode d 0) msg` wins with
probability at least `(2 ^ ℓ : ℝ≥0)⁻¹`. -/
theorem inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m ℓ : ℕ) (msg : List Bool) :
    (2 ^ ℓ : ℝ≥0)⁻¹ ≤ Game.succProbability
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrZeroSigForger (F.encode d 0) msg n)) := by
  rw [Game.le_succProbability_iff_le_apply_true, ENNReal.coe_inv (by positivity),
    show ((2 ^ ℓ : ℝ≥0) : ℝ≥0∞) = ((2 ^ ℓ : ℕ) : ℝ≥0∞) from by push_cast; rfl]
  simp only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame, batchSchnorrZeroSigForger,
    runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
    DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall, List.length_singleton,
    OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil,
    runWith_norm, pmf_norm, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
    beq_self_eq_true]
  refine Probability.PMF.le_bind_apply_on_support _ fun α _ => ?_
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c, _⟩ _ => ?_
  dsimp only
  rw [BitString.eval_sampleList, PMF.bind_apply]
  have hzero : F.batchSchnorrCheck d
      [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
        encProd encBits encBits (F.encode d 0, [])⟩]
      [List.take m (List.ofFn c)] [ofBits (List.replicate ℓ false)] = true :=
    F.batchSchnorrCheck_zeroSig_of_weight_zero d
      ((α : ZMod (F.order d)) • F.generator d) msg _ (by simp [ofBits_replicate_false])
  have hunif : ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤ (BitString.uniformList ℓ) (List.replicate ℓ false) := by
    rw [BitString.uniformList, ← List.ofFn_const ℓ false]
    simpa [PMF.uniformOfFintype_apply] using
      Probability.PMF.le_map_apply (PMF.uniformOfFintype (Fin ℓ → Bool)) List.ofFn
        (fun _ : Fin ℓ => false)
  have hterm : (BitString.uniformList ℓ) (List.replicate ℓ false) =
      (BitString.uniformList ℓ) (List.replicate ℓ false) *
        (PMF.pure (F.batchSchnorrCheck d
          [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩]
          [List.take m (List.ofFn c)] [ofBits (List.replicate ℓ false)])) true := by
    rw [PMF.pure_apply, hzero]
    simp only [↓reduceIte, mul_one]
  exact hunif.trans (hterm.trans_le (le_tsum (fun a => (BitString.uniformList ℓ) a *
    (PMF.pure (F.batchSchnorrCheck d
      [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
        encProd encBits encBits (F.encode d 0, [])⟩]
      [List.take m (List.ofFn c)] [ofBits a])) true) (List.replicate ℓ false)))

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrSmallGame`:** any resource predicate
`Within` admitting the `0`-query strict-PPT forger
`batchSchnorrZeroSigForger (F.encode d₀ 0) msg` at `(n, r)` cannot satisfy `Game.SuccWithin` at any
threshold `ε n r < (2 ^ ℓ n)⁻¹`. -/
theorem not_batchSchnorrSmall_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width weightBits : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg))
    (hε : ε n r < (2 ^ weightBits n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrSmallGame k (description k) (width k) (weightBits k) (A k))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_pow_le_succProbability_batchSchnorrSmallGame_zeroSig n (description n) (width n)
        (weightBits n) msg))

/-- **Sharp `0`-query `(F.order d)⁻¹ - 2 ^ (-n)` soundness lower bound for `batchSchnorrGame`:**
across every `F`, `n`, `d`, `m`, and `msg`, `batchSchnorrZeroSigForger (F.encode d 0) msg` wins
full-scalar `batchSchnorrGame` with probability at least `(F.order d)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool) :
    (F.order d : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (F.batchSchnorrGame n d m (batchSchnorrZeroSigForger (F.encode d 0) msg n)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let g : ZMod (F.order d) → Game := fun w =>
    (ProbComp.eval (F.sampleExp n d)).bind fun (α : ℕ) =>
      ((oracle (BitString m)
          (⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩ : WordSchnorrBatchEntry).hashKey).run
          []).bind fun p =>
        PMF.pure (F.batchSchnorrCheck d
          [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
            encProd encBits encBits (F.encode d 0, [])⟩]
          [List.take m (List.ofFn p.1)] [w.val])
  have hg0 : g 0 = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨c, _⟩ _ => ?_
    rw [F.batchSchnorrCheck_zeroSig_of_weight_zero d
      ((α : ZMod (F.order d)) • F.generator d) msg _ (by simp)]
  have heq : F.batchSchnorrGame n d m (batchSchnorrZeroSigForger (F.encode d 0) msg n) =
      (ProbComp.eval (F.sampleExp n d)).bind fun w => g (w : ZMod (F.order d)) := by
    have hchk : ∀ (α : ℕ) (c : BitString m) (w : ℕ),
        F.batchSchnorrCheck d
            [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
              encProd encBits encBits (F.encode d 0, [])⟩]
            [List.take m (List.ofFn c)] [w] =
          F.batchSchnorrCheck d
            [⟨F.encode d ((α : ZMod (F.order d)) • F.generator d), msg,
              encProd encBits encBits (F.encode d 0, [])⟩]
            [List.take m (List.ofFn c)] [(w : ZMod (F.order d)).val] := by
      intro α c w
      simp only [DecodablePrimeOrderGroupFamily.batchSchnorrCheck, List.zip_cons_cons,
        List.zip_nil_right, List.length_singleton, List.foldl_cons, List.foldl_nil,
        (Decoder.bits.pair Decoder.bits).decode_enc, ZMod.val_natCast, F.smul_encode,
        ZMod.natCast_mod, Nat.mod_mul_mod, show ofBits ([] : List Bool) = 0 from rfl,
        mul_zero, add_zero]
    simp only [DecodablePrimeOrderGroupFamily.batchSchnorrGame, batchSchnorrZeroSigForger,
      runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord, List.length_singleton,
      OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil,
      runWith_norm, pmf_norm, List.map_nil, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
      beq_self_eq_true]
    rw [bind_bind_bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun w _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ =>
        PMF.bind_congr_on_support _ _ _ fun c _ => by
          exact congrArg PMF.pure (hchk α c.1 w)
  rw [heq]
  exact inv_order_sub_le_of_zero (F.advantage_bind_sampleExp_le n d) g hg0

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrGame`:** any resource predicate
`Within` admitting `batchSchnorrZeroSigForger (F.encode (description n) 0) msg` at `(n, r)` cannot
satisfy `Game.SuccWithin` at any threshold `ε n r < (F.order (description n))⁻¹ - 1 / 2 ^ n`. -/
theorem not_batchSchnorr_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg))
    (hε : ε n r < (F.order (description n) : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrGame k (description k) (width k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrZeroSigForger (F.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_order_sub_le_succProbability_batchSchnorrGame_zeroSig n (description n) (width n)
        msg))

end DecodablePrimeOrderGroupFamily

namespace DecodablePairingGroupFamily

private theorem batchBLSCheckShared_zeroSig_of_weight_zero (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (u : P.G₁.Carrier d) (msg : List Bool) (hEl : P.G₀.Carrier d) {w : ℕ}
    (hw : (w : ZMod (P.G₀.order d)) = 0) :
    P.batchBLSCheckShared d (P.G₁.encode d u) [⟨msg, P.G₀.encode d 0⟩]
      [P.G₀.encode d hEl] [w] = true := by
  have hs0 : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
    DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (0 : P.G₀.Carrier d)
  have hh : P.isElem₀ (d, P.G₀.encode d hEl) = true :=
    DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d hEl
  simp only [DecodablePairingGroupFamily.batchBLSCheckShared, List.zip_cons_cons,
    List.zip_nil_right, List.length_singleton, decide_true, List.all_cons, List.all_nil,
    hs0, hh, Bool.and_self, List.foldl_cons, List.foldl_nil, ite_true,
    P.G₀.smul_encode, P.G₀.add_encode, smul_zero, hw, zero_smul, add_zero,
    P.pairEncoded_encode, map_zero, LinearMap.zero_apply, beq_self_eq_true]

/-- **Sharp `0`-query `(P.G₀.order d)⁻¹ - 2 ^ (-n)` soundness lower bound for `batchBLSGame`:**
across every pairing family `P`, `n`, `d`, `limit` covering all encoded `G₀` elements, and `msg`,
`batchBLSZeroSigForger (P.G₀.encode d 0) msg` wins `batchBLSGame` with probability at least
`(P.G₀.order d)⁻¹ - 1 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchBLSGame_zeroSig
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (limit : ℕ) (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (msg : List Bool) :
    (P.G₀.order d : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let g : ZMod (P.G₀.order d) → Game := fun w =>
    (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun (α : ℕ) =>
      ((oracle (P.G₀.Carrier d) msg).run []).bind fun p =>
        PMF.pure (P.batchBLSCheckShared d
          (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
          [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d p.1)] [w.val])
  have hg0 : g 0 = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun α _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨h, _⟩ _ => ?_
    dsimp only
    rw [List.take_of_length_le (hlim h),
      P.batchBLSCheckShared_zeroSig_of_weight_zero d
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) msg h
        (ZMod.natCast_zmod_val (0 : ZMod (P.G₀.order d)))]
  have heq : P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun w => g (w : ZMod (P.G₀.order d)) := by
    have hchk : ∀ (α : ℕ) (h : P.G₀.Carrier d) (w : ℕ),
        P.batchBLSCheckShared d
            (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
            [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d h)] [w] =
          P.batchBLSCheckShared d
            (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))
            [⟨msg, P.G₀.encode d 0⟩] [List.take limit (P.G₀.encode d h)]
            [(w : ZMod (P.G₀.order d)).val] := by
      intro α h w
      rw [List.take_of_length_le (hlim h)]
      have hs0 : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
        DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (0 : P.G₀.Carrier d)
      have hh0 : P.isElem₀ (d, P.G₀.encode d h) = true :=
        DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d h
      simp only [DecodablePairingGroupFamily.batchBLSCheckShared, List.zip_cons_cons,
        List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.length_singleton, hs0, hh0,
        ite_true, P.G₀.smul_encode, ZMod.natCast_zmod_val]
    simp only [DecodablePairingGroupFamily.batchBLSGame, batchBLSZeroSigForger, runLoggedForger,
      routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily,
      DecodablePairingGroupFamily.batchVerifyBLSWordShared, List.length_singleton,
      OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons,
      List.mapM_nil, runWith_norm, pmf_norm, List.map_nil, List.any_cons, List.any_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false]
    rw [bind_bind_bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun w _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ =>
        PMF.bind_congr_on_support _ _ _ fun h _ => by
          exact congrArg PMF.pure (hchk α h.1 w)
  rw [heq]
  exact inv_order_sub_le_of_zero (P.G₀.advantage_bind_sampleExp_le n d) g hg0

/-- **Concrete `Game.SuccWithin` refutation for `batchBLSGame`:** any resource predicate `Within`
admitting `batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg` at `(n, r)` cannot satisfy
`Game.SuccWithin` at any threshold `ε n r < (P.G₀.order (description n))⁻¹ - 1 / 2 ^ n`. -/
theorem not_batchBLS_succWithin_of_lt (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (limit : ℕ → ℕ)
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A k => P.batchBLSGame k (description k) (limit k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (P.inv_order_sub_le_succProbability_batchBLSGame_zeroSig n (description n) (limit n)
        (hlim n) msg))

end DecodablePairingGroupFamily

end Cslib.Crypto
