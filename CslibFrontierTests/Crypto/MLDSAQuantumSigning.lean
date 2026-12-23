/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MLDSA.PublicPairSigningPolyTime
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofCoverage
import CslibFrontier.Crypto.Computational.MLDSA.SharedKeyGame
import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMask
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
meta import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowPrediction
meta import CslibFrontier.Crypto.Computational.MLDSA.SecretRowServices

/-!
# Quantum access and XOF wire-boundary tests for ML-DSA signing

Concrete bit-level checks for pure-mode formatting vs private nonce overlap, expansion-hit
filtering, terminal write replay, SHAKE128/SHAKE256 wire order, commitment-address collision with
mask seeds, query-cancellation invariance, independent SHAKE variants, `MessagesFit` boundary,
cross-`module` unfolding of the ideal signing-mask box and public signing simulator, finite-domain
`IsOraclePPTOn` (`d = 0`) collapse on `PublicPairInput s`, and input-reading/querying end-to-end
witnesses for `publicPairSigningController` and `publicPairWitnessController`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204 Cslib.Quantum Cslib.Probability

-- The ideal signing-mask box and the public simulator's finishing step unfold across the
-- `module` boundary down to their coefficient intervals and verifier checks, for every public key.
example (P : MLDSA.Params) (x : Fin P.ℓ → Fin P.n → ZMod P.q) :
    x ∈ MLDSA.signingMaskSet P ↔
      ∀ i j, ∃ z : ℤ, (1 - (P.γ₁ : ℤ) ≤ z ∧ z ≤ P.γ₁) ∧ (z : ZMod P.q) = x i j := by
  simp [MLDSA.signingMaskSet, MLDSA.intervalVectors, Fintype.mem_piFinset]

example (P : MLDSA.Params) (d ω : ℕ) (pk : MLDSA.PublicKey P) (c : Fin P.n → ZMod P.q)
    (z : Fin P.ℓ → Fin P.n → ZMod P.q)
    (h : ¬ MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z c)) :
    MLDSA.finishSimulatedAttempt P d ω pk c z = none := by
  simp [MLDSA.finishSimulatedAttempt, h]

-- FIPS 204 commitment address widths and little-endian byte/bit boundary.
example : [Level.mlDSA44, .mlDSA65, .mlDSA87].map Level.commitmentInputBits =
    [6656, 6656, 8704] := by decide

#guard Keccak.bytesToBitsLE [128, 1] ==
  List.ofFn (fun i : Fin 16 => decide (i.val = 7 ∨ i.val = 8))

-- Empty pure-mode formatting appends two zero bytes, matching the first private nonce when the
-- two 64-byte prefixes agree; changing any input breaks the equality.
private def keyRowMatches (tr r : FixedBytes 64) (ctx : List Byte) (m : List Bool)
    (j : ℕ) : Bool :=
  representativeInput tr.toList (formatMessage m ctx) ==
    Keccak.bytesToBitsLE (nonceInput r.toList j)

#guard keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 8) (fun _ => 7) [] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [] 1
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [0] [] 0
#guard !keyRowMatches (fun _ => 7) (fun _ => 7) [] [false] 0

-- Empty context and a 496-bit message give a 512-bit input colliding with `maskSeedInput`.
#guard (formatMessage (List.replicate 496 false) []).length == 512

example (key rnd : FixedBytes 32) :
    let m := formatMessage (List.replicate 496 false) []
    representativeInput (key.toList ++ rnd.toList) m = maskSeedInput key.toList rnd m := rfl

-- ML-DSA-44 reads four secret and four error polynomials (indices 0..7); index 8 is excluded.
private def expansionHit := hitsExpansionInput .mlDSA44 (fun _ => 1) (fun _ => 2)

#guard expansionHit (some (keySeedInput .mlDSA44 (fun _ => 1)))
#guard !expansionHit (some (keySeedInput .mlDSA65 (fun _ => 1)))
#guard expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 7)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 2) 8)))
#guard !expansionHit (some (Keccak.bytesToBitsLE (nonceInput (List.replicate 64 1) 7)))
#guard !expansionHit none

-- Replaying terminal writes at the same address overwrites only the digest prefix.
private def testWrite (d : Byte) (reply : Option (List Byte)) : TerminalSigningWrite .mlDSA44 :=
  ⟨⟨[], []⟩, fun _ _ => 0, [true], fun _ => d, reply⟩

private def replayed := TerminalSigningWrite.replay Xofs.shake [testWrite 13 (some [1]),
  testWrite 7 none]

#guard replayed.h256.read [true] 33 ==
  List.replicate 32 7 ++ (Xofs.shake.h256.read [true] 33).drop 32
#guard replayed.h256.read [false] 33 == Xofs.shake.h256.read [false] 33
#guard replayed.h128.read [true] 33 == Xofs.shake.h128.read [true] 33

-- First bytes of SHAKE128 and SHAKE256 on the empty string in wire order.
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 false [] (by decide))) ==
  [true, true, true, true, true, true, true, false]
#guard List.ofFn (Xofs.shake.queryTable 2 1 (Xofs.queryAddress 2 true [] (by decide))) ==
  [false, true, true, false, false, false, true, false]

private theorem unquery {a b m : ℕ} (H : BitString a → BitString b)
    (st : DeviceState m Unit Unit) : (st.instruction H .query).instruction H .query = st := by
  let codes : OracleCircuit := [.query]
  let U := (OracleCircuit.toCircuit m H codes).matrix
  have cancel : U * U = 1 := by
    apply Subtype.ext
    ext i j
    have h := congrArg (fun ψ : Qubits m => ψ.ofLp i)
      (OracleCircuit.eval_toCircuit_replicate_query_pairs H 1 (ket j))
    change ((OracleCircuit.toCircuit m H (codes ++ codes)).eval (ket j)).ofLp i = _ at h
    simpa [Circuit.eval, OracleCircuit.toCircuit_append, Circuit.matrix_append, U, ket_apply,
      Matrix.one_apply, Matrix.mulVec, dotProduct, eq_comm] using h
  rw [DeviceState.instruction_eq_evolve, DeviceState.instruction_eq_evolve]
  change (st.evolve U).evolve U = st
  rw [← DeviceState.evolve_mul, cancel, DeviceState.evolve_one]

open QuantumSigningForger in
example (C : QuantumSigningForger) (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (st : C.State) :
    ((C.commands H s sk (.inl .query) st).bind fun p =>
      (C.commands H s sk (.inr q) p.2).bind fun r =>
        (C.commands H s sk (.inl .query) r.2).map (fun u => (r.1, u.2))) =
      (H.signingOracle s sk q st.2).map (fun r => (r.1, st.1, r.2)) := by
  simp [commands, statefulSigningCommands, deviceCommand, OracleComp.sumHandler,
    deviceHandler_query, Function.comp_def, unquery, PMF.map]

-- On the empty input, SHAKE128 and SHAKE256 draw independent uniform bytes.
example (base : Xofs) : ((base.uniformPrefixes 0 1).map fun H =>
    (H.h128.byteAt [] 0, H.h256.byteAt [] 0)) = PMF.uniformOfFintype (Byte × Byte) := by
  let empty := Xofs.rawWord (a := 0) [] (by decide)
  have unique (w : Xofs.RawWord 0) : w = empty := by
    obtain ⟨⟨n, hn⟩, bits⟩ := w
    obtain rfl : n = 0 := by lia
    have eq : bits = BitString.ofList 0 [] := Subsingleton.elim _ _
    cases eq
    rfl
  let e : Xofs.PrefixTable 0 1 ≃ Byte := {
    toFun := fun t => t (empty, 0)
    invFun := fun b _ => b
    left_inv := by
      intro t
      funext ⟨w, i⟩
      rw [unique w, Subsingleton.elim i 0]
    right_inv := fun _ => rfl }
  have eq := PMF.uniformOfFintype_map_equiv ((Equiv.prodCongr e e).trans (Equiv.prodComm _ _))
  rw [Xofs.uniformPrefixes_eq_independentTables, PMF.uniformOfFintype_bind_map, PMF.map_comp]
  refine Eq.trans ?_ eq
  congr 1
  funext ⟨t₂, t₁⟩
  simp [Xofs.byteAt_installPrefixTable, e, empty]

-- Tight `MessagesFit` boundary: 3-bit query fits at bound 3 and fails at bound 2.
private def switchMessage : QuantumSigningForger where
  addressBits := 2
  responseBytes := 1
  workQubits := 0
  program _ := .liftBind (.inr (.inr ⟨[], [true, false, true]⟩)) fun reply =>
    .pure ⟨[], [false], reply.getD []⟩

example : switchMessage.MessagesFit 3 ∧ ¬ switchMessage.MessagesFit 2 := by
  refine ⟨fun pk => ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨le_rfl, fun _ => OracleComp.QueriesSatisfy.pure _⟩, fun f hf => ?_⟩,
    fun fit => (by decide : ¬ 3 ≤ 2) (OracleComp.QueriesSatisfy.liftBind_iff.mp (fit []).1).1⟩
  simp only [switchMessage, OracleComp.support, OracleComp.supportWith, Set.mem_iUnion,
    Set.mem_univ, Set.mem_singleton_iff, exists_prop, true_and] at hf
  obtain ⟨_, rfl⟩ := hf
  exact (by decide : 1 ≤ 3)

-- Cross-`module` transparency for `SharedSecretExpansion` (plain `import`, no `import all`):
example (H : Xofs) (s : Level) (seed : FixedBytes 32) :
    matrixSeed H s seed = (fun i => ((H.expandKeySeed s seed).take 32)[i.val]!) ∧
      expansionSeed H s seed = (fun j => ((H.expandKeySeed s seed).drop 32)[j.val]!) :=
  ⟨rfl, rfl⟩

example (A : PublicMatrix .mlDSA44) (x : Fin Level.mlDSA44.params.ℓ → Poly)
    (e : Fin Level.mlDSA44.params.k → Poly) :
    generatedPair (s := .mlDSA44) (some A) (some (x, e)) =
        some ⟨A, ModuleLWE.sample A x e⟩ ∧
      generatedPair (s := .mlDSA44) none (some (x, e)) = none :=
  ⟨rfl, rfl⟩

example (base : Xofs) (s : Level) {a b : ℕ} (ha : 528 ≤ a) (hb : 481 ≤ b) :
    base.sampleSecretExpansionViews s ha hb =
      let U := PMF.uniformOfFintype (Xofs.PrefixTable a b)
      U.bind fun T => U.bind fun M =>
        (PMF.uniformOfFintype (FixedBytes 32)).bind fun seed =>
          (PMF.uniformOfFintype (SecretNonce s × Fin 481 → Byte)).map fun rows =>
            let H : Xofs :=
              ⟨Xofs.installPrefixTable base.h128 M, Xofs.installPrefixTable base.h256 T⟩
            let rho := (H.expandKeySeed s seed).take 32
            let e := secretPoint s (expansionSeed H s seed) ha hb
            { shared := ⟨H.h128, Xofs.installPrefixTable base.h256 (Function.extend e rows T)⟩
              background := H
              keySeed := seed
              secretSeed := expansionSeed H s seed
              publicSeed := matrixSeed H s seed
              pair :=
                generatedPair (H.expandA s rho) (secretVectors s (secretRowPair s rows)) } :=
  rfl

-- Cross-module kernel transparency (`@[expose]`) for `queryAddress`, `unpad`,
-- `shake256QueryInput`, `queryTable`, and `prefixLookup`, including malformed all-`false` addresses
-- and length-preserving encoding of `[false]` vs `[]`.
example :
    Xofs.unpad [false, true, true, false] = some [true, false] ∧
      Xofs.unpad [false, false] = none ∧
      Xofs.queryAddress 2 true [false] (by decide) ≠ Xofs.queryAddress 2 true [] (by decide) ∧
      Xofs.shake256QueryInput (some (Xofs.queryAddress 2 true [false] (by decide))) =
        some [false] ∧
      Xofs.shake256QueryInput (a := 2) (some 0) = none ∧
      Xofs.shake256QueryInput (a := 2) (some (Fin.cons true 0)) = none ∧
      Xofs.shake.queryTable 2 1 0 = 0 ∧
      Xofs.prefixLookup 1 (Xofs.queryAddress 2 false [true] (by decide)) = (fun _ => true) ∧
      Xofs.prefixLookup 1 (0 : BitString 4) = 0 := by
  decide

-- Computable `DecidableEq` and `Fintype.card` on `Xofs.RawWord 3` across strict `module` opacity:
-- `rawWord` agrees with explicit structure fields, distinguishes differing lengths and bitstrings,
-- and `Fintype.card (Xofs.RawWord 3) = 1 + 2 + 4 + 8 = 15`.
example :
    let w := Xofs.rawWord (a := 3) [true, false] (by decide)
    w = { len := ⟨2, by decide⟩, bits := fun i => decide (i.val = 0) } ∧
      w.len.val = 2 ∧
      List.ofFn w.bits = [true, false] ∧
      w ≠ Xofs.rawWord (a := 3) [false, true] (by decide) ∧
      w ≠ Xofs.rawWord (a := 3) [true, false, false] (by decide) ∧
      Xofs.rawWord (a := 3) [] (by decide) ≠ Xofs.rawWord (a := 3) [false] (by decide) ∧
      Fintype.card (Xofs.RawWord 3) = 15 := by
  decide

private def zeroStream : ExtendableOutput where
  read _ n := List.replicate n 0
  length_read _ _ := List.length_replicate
  take_read _ _ _ h := by simp only [List.take_replicate, Nat.min_eq_left h]

-- `shake256QueryInput_of_queryTable_ne` applies even when `H.h128 ≠ G.h128` globally (differing on
-- long inputs `x.length > a`), as long as `h128` agrees on `x.length ≤ a` at `b`.
example :
    let h128' : ExtendableOutput := zeroStream.withPrefixes fun x =>
      if x.length = 3 then some [1] else none
    let h256' : ExtendableOutput := zeroStream.withPrefixes fun x =>
      if x = [true] then some [1] else none
    let H : Xofs := ⟨zeroStream, zeroStream⟩
    let G : Xofs := ⟨h128', h256'⟩
    H.h128 ≠ G.h128 ∧
      ∃ raw, Xofs.shake256QueryInput (some (Xofs.queryAddress 2 true [true] (by decide))) =
        some raw ∧ H.h256.read raw 1 ≠ G.h256.read raw 1 := by
  intro h128' h256' H G
  refine ⟨fun heq => by
      have hb : zeroStream.read [false, false, false] 1 = h128'.read [false, false, false] 1 :=
        congrArg (fun f => f.read [false, false, false] 1) heq
      exact (by decide : [0] ≠ ([1] : List Byte)) hb,
    Xofs.shake256QueryInput_of_queryTable_ne (a := 2) (b := 1) (H := H) (G := G)
      (fun x hx => by
        have hne : x.length ≠ 3 := by omega
        simp [H, G, h128', ExtendableOutput.withPrefixes, hne])
      (addr := some (Xofs.queryAddress 2 true [true] (by decide)))
      (by
        simp only [Option.any_some, decide_eq_true_eq]
        intro eq
        have hbit := congrArg List.ofFn eq
        rw [Xofs.queryTable_queryAddress, Xofs.queryTable_queryAddress] at hbit
        exact (by decide : [0] ≠ ([1] : List Byte)) (Keccak.bytesToBitsLE_injective hbit))⟩

section PublicPairSigningPolyTimeWitnesses

/-! ### (a) Negative finite-domain (`d = 0`) `IsOraclePPTOn` collapse on `PublicPairInput s` -/

-- On the finite domain `PublicPairInput s`, any constant-clock oracle PTM with arbitrary constant
-- fuel `C` satisfies `IsOraclePPTOn` at degree `d = 0` (`C * ((enc inp).length + 1) ^ 0 = C`).
theorem isOraclePPTOn_publicPairInput_constClock (s : Level) {Operation : Type}
    [DecidableEq Operation] [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Operation) (C : ℕ) :
    IsOraclePPTOn (encPublicPairInput s) Turing.MultiTapeTM.encBits
      (fun inp => machine.runOracle C (encPublicPairInput s inp)) := by
  simpa only [pow_zero, Nat.mul_one] using
    (IsOraclePPTOn.of_machine (input := encPublicPairInput s) machine C 0)

-- Because `PublicPairInput s` is finite at fixed `s : Level`, `IsOraclePPTOn` over
-- `encPublicPairInput s` collapses identically to arbitrary finite-clock realizability (`d = 0`)
-- and cannot distinguish polynomial step schedules from arbitrary `t : PublicPairInput s -> Nat`.
theorem isOraclePPTOn_publicPairInput_iff_exists_computesOracleInTimeOn (s : Level)
    {Operation β : Type} [DecidableEq Operation] (encOut : β ↪ List Bool)
    (prog : PublicPairInput s → FunctionOracleComp Operation β) :
    IsOraclePPTOn (encPublicPairInput s) encOut prog ↔
      ∃ t : PublicPairInput s → ℕ,
        ComputesOracleInTimeOn (encPublicPairInput s) encOut t prog := by
  constructor
  · intro h
    obtain ⟨t, _, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp h
    exact ⟨t, hcomp⟩
  · rintro ⟨t, hcomp⟩
    let _ := Fintype.ofFinite (PublicPairInput s)
    let C := Finset.univ.sup t
    have hconst : ComputesOracleInTimeOn (encPublicPairInput s) encOut (fun _ => C) prog :=
      hcomp.mono fun inp => Finset.le_sup (Finset.mem_univ inp)
    exact hconst.isOraclePPTOn
      (Turing.MultiTapeTM.PolyBounded.of_forall_le C 0 fun _ => by
        simp only [pow_zero, Nat.mul_one, le_rfl])

/-! ### (b) Positive input-reading, query-making witness for the public-pair controllers -/

@[irreducible] private def zeroSigTail44 : List Byte := List.replicate 2419 0

@[local fun_prop]
private theorem cpt_zeroSigTail44 {α : Type} {input : α ↪ List Bool} :
    Turing.MultiTapeTM.ComputableInPolyTime (fun _ : α => zeroSigTail44)
      input Keccak.encByteStringLE :=
  Turing.MultiTapeTM.ComputableInPolyTime.const zeroSigTail44

-- Non-trivial word quantum forger that reads the first byte of `pk`, issues a classical signing
-- query on its 8 little-endian bits, and packs the oracle reply bit-prefix into a canonical
-- 2420-byte ML-DSA-44 signature candidate.
private def queryingForger (pk : List Byte) :
    FunctionOracleComp (DeviceOperation ⊕ Unit) Forgery := do
  let msg := Keccak.bytesToBitsLE (pk.take 1)
  let replyBits ← List.take 8 <$>
    ProbOracleComp.query (.inr (), encSigningQuery ⟨[], msg⟩)
  return ⟨pk.take 1, msg, Keccak.bitsToBytesLE 1 replyBits ++ zeroSigTail44⟩

private theorem isOraclePPTOn_queryingForger :
    IsOraclePPTOn Keccak.encByteStringLE encForgery queryingForger := by
  unfold queryingForger
  realize_ppt

-- Fixed-level finite-clock oracle-PTM realizability holds for both controllers on `queryingForger`.
theorem queryingForger_controllers_computesOracleInTimeOn (s : Level) :
    (∃ C : ℕ,
      ComputesOracleInTimeOn (encPublicPairInput s) (encPublicPairSigningOutput s)
        (fun _ => C) (publicPairSigningController s queryingForger)) ∧
    (∃ C : ℕ,
      ComputesOracleInTimeOn (encPublicPairInput s) (encSelfTargetCandidateOption s)
        (fun _ => C) (publicPairWitnessController s queryingForger)) :=
  ⟨exists_computesOracleInTimeOn_publicPairSigningController s queryingForger
      isOraclePPTOn_queryingForger,
    exists_computesOracleInTimeOn_publicPairWitnessController s queryingForger
      isOraclePPTOn_queryingForger⟩

private def onesStream : ExtendableOutput where
  read _ n := List.replicate n 255
  length_read _ _ := List.length_replicate
  take_read _ _ _ h := by simp only [List.take_replicate, Nat.min_eq_left h]

private def allOnesXofs : Xofs := ⟨onesStream, onesStream⟩

private theorem take_one_encodePublic (s : Level) (rho : FixedBytes 32)
    (t : Fin s.params.k → Poly) :
    (encodePublic s rho.toList t).take 1 = [rho 0] := by
  unfold encodePublic
  have hlen : 1 ≤ rho.toList.length := by simp [FixedBytes.length_toList]
  rw [List.take_append_of_le_length hlen]
  rfl

private theorem parse_replicate_255 (m : ℕ) {i k : ℕ} (hi : i < (255 : Byte).val) :
    ChallengeRow.parse i (k + 1) (List.replicate m (255 : Byte)) = none := by
  induction m with
  | zero => exact ChallengeRow.parse_nil i k
  | succ m ih =>
    rw [List.replicate_succ, ChallengeRow.parse_cons]
    simp only [hi, ↓reduceDIte, ih, Option.map_none]

private theorem parse_replicate_zero_isSome (k : ℕ) :
    ∀ (i m : ℕ), k ≤ m → (ChallengeRow.parse i k (List.replicate m (0 : Byte))).isSome = true := by
  induction k with
  | zero => intro i m _; simp [ChallengeRow.parse_zero]
  | succ k ih =>
    intro i m hkm
    cases m with
    | zero => omega
    | succ m =>
      have h0 : ¬ i < (0 : Byte).val := Nat.not_lt_zero i
      rw [List.replicate_succ, ChallengeRow.parse_cons]
      simp only [h0, ↓reduceDIte, Option.isSome_map]
      exact ih (i + 1) m (by omega)

private theorem queryingForger_program_eq (pk : List Byte) :
    (WordQuantumForger.toQuantumSigningForger 2 1 0 queryingForger).program pk =
      ((fun reply => Forgery.mk (pk.take 1) (Keccak.bytesToBitsLE (pk.take 1))
          (Keccak.bitsToBytesLE 1 ((encSigningReply reply).take 8) ++ zeroSigTail44)) <$>
        ProbOracleComp.query
          (Sum.inr (SigningQuery.mk [] (Keccak.bytesToBitsLE (pk.take 1))))) := by
  let q : SigningQuery := ⟨[], Keccak.bytesToBitsLE (pk.take 1)⟩
  have hdec : decSigningQuery.decode (encSigningQuery q) = some q :=
    (decSigningQuery.decode_eq_some_iff _ _).mpr rfl
  change OracleComp.interpret _ (queryingForger pk) = _
  unfold queryingForger
  rw [bind_pure_comp, Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query]
  dsimp only
  rw [hdec, Functor.map_map]
  rfl

private theorem publicDraw_allOnesXofs_isSome (pair : MLDSA.PublicKey Level.mlDSA44.params)
    {firstDraw : Option (QuantumSigningForger.Terminal .mlDSA44 allOnesXofs)}
    (hdraw : firstDraw ∈ (QuantumSigningForger.publicDraw .mlDSA44 pair allOnesXofs).support) :
    ∃ w, firstDraw = some w := by
  have hball (d : FixedBytes (digestBytes .mlDSA44)) :
      allOnesXofs.sampleInBall .mlDSA44 d.toList = none := by
    change sampleInBallBytes .mlDSA44 (List.replicate 221 255) = none
    have hp : ChallengeRow.parse 217 39 (List.replicate 213 (255 : Byte)) = none :=
      parse_replicate_255 213 (i := 217) (k := 38) (by decide)
    rw [sampleInBallBytes]
    dsimp only [Level.params, MLDSA.Params.mldsa44]
    rw [List.drop_replicate, show 221 - 8 = 213 from rfl, hp]
    rfl
  unfold QuantumSigningForger.publicDraw QuantumSigningForger.draw at hdraw
  rw [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hdraw
  obtain ⟨d, _, hdraw2⟩ := hdraw
  split at hdraw2
  · rw [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hdraw2
    obtain ⟨_, _, hpure⟩ := hdraw2
    rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hpure
    exact ⟨_, hpure⟩
  · rename_i c hsb
    rw [hball d] at hsb
    cases hsb

-- Running `publicPairSigningController` with `queryingForger` genuinely reads `inp.rho` and
-- executes a classical signing query that installs one `TerminalSigningWrite` in `writes`
-- (unlike `trivialForger`, which ignores `pk` and produces `writes = []`).
theorem publicPairSigningController_queryingForger_reads_and_queries
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey Level.mlDSA44.params) :
    ((ProbOracleComp.runWith (publicPairHandler allOnesXofs 2 1 0)
        (publicPairSigningController .mlDSA44 queryingForger ⟨rho, pair⟩)
        (initialQuantumDevice (2 + 2 + 8 * 1 + 0), allOnesXofs)).map
      fun ((f, writes), _) => (f.context, writes.map TerminalSigningWrite.request)) =
    PMF.pure ([rho 0], [⟨[], Keccak.bytesToBitsLE [rho 0]⟩]) := by
  have hlaw := congrArg
    (PMF.map fun (f, writes, _, _) => (f.context, writes.map TerminalSigningWrite.request))
    (runWith_publicPairSigningController_eq .mlDSA44 allOnesXofs rho pair 2 1 0 queryingForger)
  simp only [PMF.map_comp, Function.comp_def] at hlaw
  rw [hlaw]
  let pk := encodePublic .mlDSA44 rho.toList pair.t
  have hpk1 : pk.take 1 = [rho 0] := take_one_encodePublic .mlDSA44 rho pair.t
  let q : SigningQuery := ⟨[], Keccak.bytesToBitsLE [rho 0]⟩
  refine (PMF.map_congr_on_support _ _ (fun _ => ([rho 0], [q])) fun r hr => ?_).trans
    (PMF.map_const _ _)
  let C := WordQuantumForger.toQuantumSigningForger 2 1 0 queryingForger
  change r ∈ (C.publicPairSigning .mlDSA44 allOnesXofs rho pair).support at hr
  dsimp only [QuantumSigningForger.publicPairSigning, QuantumSigningForger.runProgrammed] at hr
  rw [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨f, dev, hist⟩, hrun, hrRet⟩ := hr
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hrRet
  subst hrRet
  dsimp only [QuantumSigningForger.runSigningProgram] at hrun
  change (f, dev, hist) ∈ (ProbOracleComp.runWith _ (C.program pk) _).support at hrun
  rw [queryingForger_program_eq pk, hpk1, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨reply, dev', hist'⟩, hcall, hpair0⟩ := hrun
  dsimp only [Prod.map, id] at hpair0
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hpair0 |>.imp id Prod.mk.inj
  dsimp only [QuantumSigningForger.programmedCommands, QuantumSigningForger.statefulSigningCommands,
    OracleComp.sumHandler, StateT.run, QuantumSigningForger.signingCall] at hcall
  rw [PMF.mem_support_map_iff] at hcall
  obtain ⟨⟨rep, hist''⟩, hcall', hpair⟩ := hcall
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Prod.mk.inj hpair).2
  have hctx : ¬ 255 < ([] : List Byte).length := by decide
  simp only [hctx, ↓reduceIte] at hcall'
  rw [PMF.monad_bind_eq_bind] at hcall'
  obtain ⟨x0, tail813, h814⟩ : ∃ x xs, List.range 814 = x :: xs :=
    ⟨0, List.map Nat.succ (List.range 813), List.range_succ_eq_map (n := 813)⟩
  rw [h814, List.findSomeM?_cons, PMF.mem_support_bind_iff] at hcall'
  obtain ⟨optW, hfind, hret⟩ := hcall'
  rw [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hfind
  obtain ⟨firstDraw, hdraw, hfirst⟩ := hfind
  obtain ⟨w, rfl⟩ := publicDraw_allOnesXofs_isSome pair hdraw
  dsimp only at hfirst
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hfirst
  subst hfirst
  dsimp only at hret
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hret
  obtain ⟨_, rfl⟩ := Prod.mk.inj hret
  rfl

-- Distinct inputs `rho` yield distinct controller output distributions under `queryingForger`.
theorem publicPairSigningController_queryingForger_ne
    (pair : MLDSA.PublicKey Level.mlDSA44.params) :
    let rho₀ : FixedBytes 32 := fun _ => 0
    let rho₁ : FixedBytes 32 := fun _ => 1
    ProbOracleComp.runWith (publicPairHandler allOnesXofs 2 1 0)
        (publicPairSigningController .mlDSA44 queryingForger ⟨rho₀, pair⟩)
        (initialQuantumDevice (2 + 2 + 8 * 1 + 0), allOnesXofs) ≠
      ProbOracleComp.runWith (publicPairHandler allOnesXofs 2 1 0)
        (publicPairSigningController .mlDSA44 queryingForger ⟨rho₁, pair⟩)
        (initialQuantumDevice (2 + 2 + 8 * 1 + 0), allOnesXofs) := by
  intro rho₀ rho₁ heq
  have hproj := congrArg
    (PMF.map fun ((f, writes), _) => (f.context, writes.map TerminalSigningWrite.request)) heq
  rw [publicPairSigningController_queryingForger_reads_and_queries rho₀ pair,
    publicPairSigningController_queryingForger_reads_and_queries rho₁ pair] at hproj
  have hval := congrArg (fun p => p ([0], [⟨[], Keccak.bytesToBitsLE [0]⟩])) hproj
  simp [rho₀, rho₁, PMF.pure_apply] at hval

-- Running `publicPairWitnessController` with `queryingForger` on `zeroStream` extracts `some`
-- self-target candidate on every supported path (whereas `trivialForger` always yields `none`).
theorem publicPairWitnessController_queryingForger_extracts_some
    (rho : FixedBytes 32) (pair : MLDSA.PublicKey Level.mlDSA44.params) :
    let zeroXofs : Xofs := ⟨zeroStream, zeroStream⟩
    ((ProbOracleComp.runWith (publicPairHandler zeroXofs 2 1 0)
        (publicPairWitnessController .mlDSA44 queryingForger ⟨rho, pair⟩)
        (initialQuantumDevice (2 + 2 + 8 * 1 + 0), zeroXofs)).map
      fun (cand, _) => cand.isSome) =
    PMF.pure true := by
  intro zeroXofs
  have hwit := congrArg (PMF.map Option.isSome)
    (runWith_publicPairWitnessController_eq .mlDSA44 zeroXofs rho pair 2 1 0 queryingForger)
  simp only [PMF.map_comp, Function.comp_def] at hwit
  rw [hwit]
  dsimp only [QuantumSigningForger.publicPairWitness]
  rw [PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ (fun _ => true) fun res hres => ?_).trans
    (PMF.map_const _ _)
  dsimp only [Function.comp_apply]
  let C := WordQuantumForger.toQuantumSigningForger 2 1 0 queryingForger
  let pk := encodePublic .mlDSA44 rho.toList pair.t
  change res ∈ (C.publicPairSigning .mlDSA44 zeroXofs rho pair).support at hres
  dsimp only [QuantumSigningForger.publicPairSigning, QuantumSigningForger.runProgrammed] at hres
  rw [PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
  obtain ⟨⟨f, dev, hist⟩, hrun, hret⟩ := hres
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hret
  subst hret
  dsimp only [QuantumSigningForger.runSigningProgram] at hrun
  change (f, dev, hist) ∈ (ProbOracleComp.runWith _ (C.program pk) _).support at hrun
  rw [queryingForger_program_eq pk, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨reply, _, _⟩, _, hpair0⟩ := hrun
  obtain ⟨rfl, _⟩ := Prod.mk.inj hpair0
  have hheadLen : (Keccak.bitsToBytesLE 1 ((encSigningReply reply).take 8)).length = 1 :=
    Keccak.length_bitsToBytesLE 1 _
  obtain ⟨b0, hb0⟩ : ∃ b0 : Byte,
      Keccak.bitsToBytesLE 1 ((encSigningReply reply).take 8) = [b0] := by
    cases hlist : Keccak.bitsToBytesLE 1 ((encSigningReply reply).take 8) with
    | nil => simp [hlist] at hheadLen
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa [hlist] using hheadLen)
      exact ⟨x, by simp [hxs]⟩
  have hsigDec : (sigDecode .mlDSA44 ([b0] ++ zeroSigTail44)).isSome = true := by
    unfold sigDecode zeroSigTail44
    have hlen : ([b0] ++ List.replicate 2419 (0 : Byte)).length =
        digestBytes .mlDSA44 +
          32 * (Level.mlDSA44.params.γ₁.log2 + 1) * Level.mlDSA44.params.ℓ +
          hintLimit .mlDSA44 + Level.mlDSA44.params.k := by
      rw [List.length_append, List.length_singleton, List.length_replicate]
      decide
    have hdrop : ([b0] ++ List.replicate 2419 (0 : Byte)).drop
        (digestBytes .mlDSA44 +
          32 * (Level.mlDSA44.params.γ₁.log2 + 1) * Level.mlDSA44.params.ℓ) =
        List.replicate 84 0 := by
      change (b0 :: List.replicate 2419 (0 : Byte)).drop 2336 = List.replicate 84 0
      rw [List.drop_succ_cons, List.drop_replicate]
    simp only [hlen, guard, Option.pure_def, Option.bind_eq_bind, hdrop]
    have hunpack : (unpackHint .mlDSA44 (List.replicate 84 0)).isSome = true := by decide
    cases h : unpackHint .mlDSA44 (List.replicate 84 0) with
    | none => rw [h] at hunpack; cases hunpack
    | some _ => rfl
  have hball0 : (sampleInBallBytes .mlDSA44 (List.replicate 221 0)).isSome = true := by
    have hp : (ChallengeRow.parse 217 39 (List.replicate 213 (0 : Byte))).isSome = true :=
      parse_replicate_zero_isSome 39 217 213 (by decide)
    rw [sampleInBallBytes]
    dsimp only [Level.params, MLDSA.Params.mldsa44]
    rw [List.drop_replicate, show 221 - 8 = 213 from rfl]
    cases hc : ChallengeRow.parse 217 39 (List.replicate 213 (0 : Byte)) with
    | none => rw [hc] at hp; cases hp
    | some _ => rfl
  dsimp only [Xofs.extractFull, Xofs.sampleInBall, ExtendableOutput.readBytes, zeroXofs, zeroStream]
  rw [hb0]
  cases hs : sigDecode .mlDSA44 ([b0] ++ zeroSigTail44) with
  | none => rw [hs] at hsigDec; cases hsigDec
  | some σ =>
    cases hc : sampleInBallBytes .mlDSA44 (List.replicate 221 0) with
    | none => rw [hc] at hball0; cases hball0
    | some c => rfl

end PublicPairSigningPolyTimeWitnesses
