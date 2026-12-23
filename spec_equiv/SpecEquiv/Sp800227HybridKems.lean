import CslibFrontier.Crypto.Computational.Encryption.Hybrid
import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.Profiles
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Framing
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
import SpecEquiv.Basic
import Standards.Sp800227

/-!
# Equivalence Between `CslibFrontier` KEM/Hybrid-KEM Specifications and `Standards.Sp800227`

Proves formal equivalence on the overlapping scope of NIST SP 800-227 (September 2025) between
`CslibFrontier` (`KEM`, `KEMDEM`, `Hybrid`, `HybridCombiner/{Core,Framing,Frameworks}`, and
`HybridCombiner/Concrete/Profiles`) and the normative reference specification `Standards.Sp800227`
(`anthropics/crypto-notes`, `notes/000014-standards`, commit
`a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, dual-licensed
MIT OR CC0-1.0):

1. **KEM Syntax, Correctness, IND-CPA, and IND-CCA (SP 800-227 Definition 1, Definition 2,
   Figure 2, Figure 3)**: explicit-coin bridges between `Cslib.Crypto.KEM` / `ComponentKEM` and
   `Standards.Sp800227.KEM`, proving exact correctness biconditionals, pointwise and PMF-level
   IND-CPA agreement, and punctured IND-CCA decapsulation-oracle correspondence.
2. **KEM-DEM Hybrid Encryption (SP 800-227 Section 5.2.1 & Figure 7)**: exact equivalence between
   `Cslib.Crypto.KEM.hybrid` (`KEMDEM.lean`) / `Cslib.Crypto.Encryption.hybridDecrypt`
   (`Hybrid.lean`) and `Standards.Sp800227.KD_PKE` / `Standards.Sp800227.Figure7.run`.
3. **Composite Hybrid KEM Combiners (SP 800-227 Section 4.6.1 & Equation 16)**: exact structural
   isomorphism between `qsfHybridKEM`, `naiveHybridKEM`, `ckExpandedKEM`, `ugComponentKEM`,
   `cgComponentKEM`, `ckComponentKEM`, and wire-byte `ugByteKEM` / `cgByteKEM` / `ckByteKEM`
   against `Standards.Sp800227.Composite.kem` and `Composite.Choice.keysOnly`.
4. **Hash-Based Key Combiner `KeyCombine` (SP 800-227 Section 4.6.2 & Equation 15)**: unconditional
   bit-regrouping bridge for `Standards.Sp80056c.SHA3_256`, proving exact agreement of
   `Keccak.sha3256` over `encodeUniversalBytes`, `encodeQSFBytes`, `encodeC2PRIBytes`, and
   `encodeXWingBytes` with `Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256`
   (parameterized by the FIPS 202 SHA3-256 byte-equivalence hypothesis `SHA3256BytesEquiv`),
   together with formal structural separation theorems showing how `C2PRICombiner` omits
   `(ct_PQ, ek_PQ)` and how CFRG combiners omit the SP 800-56C one-step 4-byte counter `0x00000001`.
5. **Concrete CFRG Profiles (`MLKEM768-P256`, `MLKEM768-X25519` / X-Wing, `MLKEM1024-P384`) and
   SP 800-227 Sections 4.6.3, 5.1.1, and 5.1.3**: domain-separator `RecommendedSeparators`
   compliance, ML-KEM-768/1024 and P-256/P-384 parameter bridges, and end-to-end wire-byte
   decapsulation equivalence for all three profiles against `Composite.kem` + `KeyCombine`.
-/

namespace SpecEquiv.Sp800227HybridKems

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM
open Cslib.Crypto.Protocols.KEM.HybridCombiner
open Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
open Cslib.Probability
open Standards.Sp800227

/-! ## Section 1: `Standards.Sp800227.Result` and Explicit-Coin Bridges -/

@[simp] theorem result_ofOption_some {α : Type} (a : α) :
    Result.ofOption (some a) = pure a := rfl

@[simp] theorem result_ofOption_none {α : Type} :
    Result.ofOption (none : Option α) = failure := rfl

@[simp] theorem result_ofOption_bind {α β : Type} (x : Option α) (f : α → Option β) :
    (Result.ofOption x >>= fun a => Result.ofOption (f a)) = Result.ofOption (x.bind f) := by
  cases x <;> rfl

@[simp] theorem result_ofOption_map {α β : Type} (x : Option α) (f : α → β) :
    (f <$> Result.ofOption x) = Result.ofOption (x.map f) := by
  cases x <;> rfl

theorem result_ofOption_injective {α : Type} : Function.Injective (@Result.ofOption α) := by
  intro x y h
  exact Option.some.inj h

@[simp] theorem result_pure_inj {α : Type} {a b : α} :
    (pure a : Result α) = pure b ↔ a = b :=
  ⟨fun h => Option.some.inj (Option.some.inj h), congrArg pure⟩

@[simp] theorem result_failure_ne_pure {α : Type} (a : α) :
    (failure : Result α) ≠ pure a := nofun

theorem result_ofOption_eq_pure_iff {α : Type} {x : Option α} {a : α} :
    Result.ofOption x = pure a ↔ x = some a := by
  cases x <;> simp

/-- Explicit-coin realization of a total KEM (`Cslib.Crypto.KEM` and `Standards.Sp800227.KEM`). -/
structure ExplicitCoinKEM (PK SK CT K R S : Type) where
  keyGen : R → PK × SK
  encaps : PK → S → CT × K
  decaps : SK → CT → Option K
  sampleR : ProbComp R
  sampleS : ProbComp S

namespace ExplicitCoinKEM

variable {PK SK CT K R S : Type}

/-- Lift an explicit-coin KEM to `Cslib.Crypto.KEM`. -/
def toCslib (E : ExplicitCoinKEM PK SK CT K R S) : Cslib.Crypto.KEM PK SK CT K where
  keyGen := E.keyGen <$> E.sampleR
  encaps pk := E.encaps pk <$> E.sampleS
  decaps := E.decaps

/-- Lift an explicit-coin KEM to `Standards.Sp800227.KEM` (SP 800-227 Definition 1).
Note the tuple-order swap `(ct, k)` in `Cslib.Crypto.KEM` versus `(K, c)` in SP 800-227. -/
@[reducible] def toStd (E : ExplicitCoinKEM PK SK CT K R S) : Standards.Sp800227.KEM where
  ParamSets := Unit
  EK _ := PK
  DK _ := SK
  CT _ := CT
  K _ := K
  R _ := R
  S _ := S
  KeyGen _ r := pure (E.keyGen r)
  Encaps _ ek s := let ck := E.encaps ek s; pure (ck.2, ck.1)
  Decaps _ dk c := Result.ofOption (E.decaps dk c)

end ExplicitCoinKEM

/-- Explicit-coin realization of a fallible `ComponentKEM` (matching CFRG fallible key generation
and encapsulation). -/
structure ExplicitFallibleKEM (PK SK CT K R S : Type) where
  deriveKeyPair : R → Option (PK × SK)
  encaps : PK → S → Option (CT × K)
  decaps : SK → CT → Option K
  sampleR : ProbComp R
  sampleS : ProbComp S

namespace ExplicitFallibleKEM

variable {PK SK CT K R S : Type}

/-- Lift an explicit-coin fallible KEM to `ComponentKEM`. -/
def toComponentKEM (E : ExplicitFallibleKEM PK SK CT K R S) : ComponentKEM PK SK CT K R where
  generateKeyPair := E.deriveKeyPair <$> E.sampleR
  deriveKeyPair := E.deriveKeyPair
  encaps pk := E.encaps pk <$> E.sampleS
  decaps := E.decaps

/-- Lift an explicit-coin fallible KEM to `Standards.Sp800227.KEM`. -/
@[reducible] def toStd (E : ExplicitFallibleKEM PK SK CT K R S) : Standards.Sp800227.KEM where
  ParamSets := Unit
  EK _ := PK
  DK _ := SK
  CT _ := CT
  K _ := K
  R _ := R
  S _ := S
  KeyGen _ r := Result.ofOption (E.deriveKeyPair r)
  Encaps _ ek s := Result.ofOption ((E.encaps ek s).map Prod.swap)
  Decaps _ dk c := Result.ofOption (E.decaps dk c)

end ExplicitFallibleKEM

/-- Explicit-coin realization of a symmetric encryption scheme (`Cslib.Crypto.Cipher` and
`Standards.Sp800227.Sym`). -/
structure ExplicitCoinSym (K M C S : Type) where
  enc : K → M → S → C
  dec : K → C → Option M
  sampleS : ProbComp S

namespace ExplicitCoinSym

variable {K M C S : Type}

/-- Lift an explicit-coin symmetric cipher to `Cslib.Crypto.Cipher`. -/
def toCslib (D : ExplicitCoinSym K M C S) : Cslib.Crypto.Cipher K M C where
  encrypt k m := D.enc k m <$> D.sampleS
  decrypt := D.dec

/-- Lift an explicit-coin symmetric cipher to `Standards.Sp800227.Sym`. -/
@[reducible] def toStd (D : ExplicitCoinSym K M C S) : Standards.Sp800227.Sym K where
  M := M
  CT := C
  S := S
  Enc k m s := pure (D.enc k m s)
  Dec k c := Result.ofOption (D.dec k c)

end ExplicitCoinSym

/-! ## Section 2: SP 800-227 Definition 2, Figure 2 (`IND_CPA`), and Figure 3 (`IND_CCA`) -/

/-- Exact pointwise equivalence for SP 800-227 Definition 2 (`correctness`). -/
theorem correctness_equiv {PK SK CT K R S : Type} (E : ExplicitCoinKEM PK SK CT K R S)
    (r : R) (s : S) :
    Standards.Sp800227.correctness E.toStd () r s =
      Result.ofOption
        ((E.toCslib.decaps (E.keyGen r).2 (E.encaps (E.keyGen r).1 s).1).map
          fun k' => ((E.encaps (E.keyGen r).1 s).2, k')) := by
  simp only [Standards.Sp800227.correctness, ExplicitCoinKEM.toStd, ExplicitCoinKEM.toCslib,
    pure_bind]
  cases h : E.decaps (E.keyGen r).2 (E.encaps (E.keyGen r).1 s).1 <;> rfl

/-- Exact biconditional between `Cslib.Crypto.KEM.Correct` and SP 800-227 Definition 2
`correctness` when coin samplers have full support. -/
theorem kem_correct_iff_std_correctness {PK SK CT K R S : Type}
    (E : ExplicitCoinKEM PK SK CT K R S)
    (hR : ∀ r : R, r ∈ (ProbComp.eval E.sampleR).support)
    (hS : ∀ s : S, s ∈ (ProbComp.eval E.sampleS).support) :
    E.toCslib.Correct ↔
      ∀ r s, Standards.Sp800227.correctness E.toStd () r s =
        pure ((E.encaps (E.keyGen r).1 s).2, (E.encaps (E.keyGen r).1 s).2) := by
  constructor
  · intro hC r s
    have hk : E.keyGen r ∈ (ProbComp.eval E.toCslib.keyGen).support := by
      simp only [ExplicitCoinKEM.toCslib, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨r, hR r, rfl⟩
    have hc : E.encaps (E.keyGen r).1 s ∈ (ProbComp.eval (E.toCslib.encaps (E.keyGen r).1)).support := by
      simp only [ExplicitCoinKEM.toCslib, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨s, hS s, rfl⟩
    have hdec := hC (E.keyGen r) hk (E.encaps (E.keyGen r).1 s) hc
    rw [correctness_equiv, hdec]
    rfl
  · intro hStd keys hkeys ck hck
    simp only [ExplicitCoinKEM.toCslib, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys hck
    obtain ⟨r, _, rfl⟩ := hkeys
    obtain ⟨s, _, rfl⟩ := hck
    have h := hStd r s
    rw [correctness_equiv] at h
    have hopt := result_ofOption_eq_pure_iff.mp h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hopt
    obtain ⟨k', hdec, _, rfl⟩ := hopt
    exact hdec

/-- Exact biconditional between fallible `ComponentKEM.Correct` and SP 800-227 Definition 2
`correctness` conditioned on succeeding `KeyGen` and `Encaps`. -/
theorem componentKEM_correct_iff_std_correctness {PK SK CT K R S : Type}
    (E : ExplicitFallibleKEM PK SK CT K R S)
    (hS : ∀ s : S, s ∈ (ProbComp.eval E.sampleS).support) :
    E.toComponentKEM.Correct ↔
      ∀ r ek dk s ct ss,
        E.toStd.KeyGen () r = pure (ek, dk) →
        E.toStd.Encaps () ek s = pure (ss, ct) →
        Standards.Sp800227.correctness E.toStd () r s = pure (ss, ss) := by
  have hgen : DeriveKeyPairDistEq E.toComponentKEM E.sampleR := rfl
  constructor
  · intro hC r ek dk s ct ss hkg henc
    have hkg' : E.deriveKeyPair r = some (ek, dk) := result_ofOption_eq_pure_iff.mp hkg
    have hencOpt : (E.encaps ek s).map Prod.swap = some (ss, ct) :=
      result_ofOption_eq_pure_iff.mp henc
    simp only [Option.map_eq_some_iff, Prod.swap] at hencOpt
    obtain ⟨⟨ct', ss'⟩, henc', hpair⟩ := hencOpt
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hsupp : some (ct', ss') ∈ (ProbComp.eval (E.toComponentKEM.encaps ek)).support := by
      simp only [ExplicitFallibleKEM.toComponentKEM, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨s, hS s, henc'⟩
    have hdec : E.decaps dk ct' = some ss' := hC.derive_correct r (ek, dk) hkg' ct' ss' hsupp
    rw [Standards.Sp800227.correctness, hkg]
    simp only [pure_bind, henc', Option.map_some, Prod.swap_prod_mk, result_ofOption_some, hdec]
  · intro hStd
    refine ComponentKEM.Correct.of_derive_eq hgen fun r keys hder ct ss hout => ?_
    dsimp only [ExplicitFallibleKEM.toComponentKEM] at hder
    simp only [ExplicitFallibleKEM.toComponentKEM, ProbComp.eval_map, PMF.mem_support_map_iff] at hout
    obtain ⟨s, _, henc⟩ := hout
    have hkg : E.toStd.KeyGen () r = pure (keys.1, keys.2) := by
      change Result.ofOption (E.deriveKeyPair r) = pure (keys.1, keys.2)
      rw [hder]
      rfl
    have henc' : E.toStd.Encaps () keys.1 s = pure (ss, ct) := by
      change Result.ofOption ((E.encaps keys.1 s).map Prod.swap) = pure (ss, ct)
      rw [henc]
      rfl
    have hcorr := hStd r keys.1 keys.2 s ct ss hkg henc'
    rw [Standards.Sp800227.correctness, hkg] at hcorr
    simp only [pure_bind, henc, Option.map_some, Prod.swap_prod_mk, result_ofOption_some] at hcorr
    cases hdec : E.decaps keys.2 ct with
    | none =>
      rw [hdec] at hcorr
      exact absurd hcorr (result_failure_ne_pure _)
    | some k' =>
      rw [hdec] at hcorr
      simp only [result_ofOption_some, pure_bind, result_pure_inj, Prod.mk.injEq] at hcorr
      exact hdec.trans (congrArg some hcorr.2)

/-- SP 800-227 Figure 2 (`IND_CPA`) pointwise correspondence with deterministic distinguishers
on `Cslib.Crypto.KEM.Challenge`. -/
theorem ind_cpa_pointwise_equiv {PK SK CT K R S : Type}
    (E : ExplicitCoinKEM PK SK CT K R S)
    (A : Cslib.Crypto.KEM.Challenge PK CT K → Bool)
    (r : R) (s : S) (k₁ : K) (b : Bool) :
    Standards.Sp800227.IND_CPA E.toStd () (fun ek c k => pure (A ⟨ek, c, k⟩)) r s k₁ b =
      pure (decide (b = A ⟨(E.keyGen r).1, (E.encaps (E.keyGen r).1 s).1,
        if b then k₁ else (E.encaps (E.keyGen r).1 s).2⟩)) := rfl

/-- Exact PMF-level correspondence between `Cslib.Crypto.KEM.cpaExperiment` (`KEM.lean`) and
SP 800-227 Figure 2 (`Standards.Sp800227.IND_CPA`): evaluating `IND_CPA` over coin draws
`(r ← sampleR, s ← sampleS, k₁ ← sampleKey)` equals mapping the win-bit comparison `b = b'` over
`E.toCslib.cpaExperiment sampleKey (fun ch => pure (A ch)) b`. -/
theorem ind_cpa_dist_equiv {PK SK CT K R S : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (sampleKey : ProbComp K)
    (A : Cslib.Crypto.KEM.Challenge PK CT K → Bool) (b : Bool) :
    ProbComp.eval (do
      let r ← E.sampleR
      let s ← E.sampleS
      let k₁ ← sampleKey
      return Standards.Sp800227.IND_CPA E.toStd ()
        (fun ek c k => pure (A ⟨ek, c, k⟩)) r s k₁ b) =
      (ProbComp.eval (E.toCslib.cpaExperiment sampleKey (fun ch => pure (A ch)) b)).map
        (fun b' => pure (decide (b = b'))) := by
  cases b <;>
    simp only [Cslib.Crypto.KEM.cpaExperiment, ExplicitCoinKEM.toCslib, ind_cpa_pointwise_equiv,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, Function.comp_def]

/-- SP 800-227 Figure 3 (`IND_CCA`) punctured decapsulation oracle agrees with
`HybridCombiner.ccaDecapsOracle` under `Result.ofOption`. -/
theorem ccaDecapsOracle_equiv_std {PK SK CT K R S : Type} [DecidableEq CT]
    (E : ExplicitCoinKEM PK SK CT K R S) (sk : SK) (ctStar c' : CT) :
    (if c' = ctStar then failure else E.toStd.Decaps () sk c') =
      Result.ofOption (if c' = ctStar then none else E.toCslib.decaps sk c') ∧
    ccaDecapsOracle E.toCslib sk ctStar c' =
      pure (if c' = ctStar then none else E.toCslib.decaps sk c') := by
  by_cases h : c' = ctStar
  · subst h
    simp [ccaDecapsOracle]
  · simp [ccaDecapsOracle, h, ExplicitCoinKEM.toStd, ExplicitCoinKEM.toCslib]

/-- Zero-query specialization of SP 800-227 Figure 3 (`IND_CCA`) matches `ccaExperiment`
(and `KEM.cpaExperiment`) on every coin draw. -/
theorem ind_cca_zero_query_dist_equiv {PK SK CT K R S : Type} [DecidableEq CT]
    (E : ExplicitCoinKEM PK SK CT K R S) (sampleKey : ProbComp K)
    (A : Cslib.Crypto.KEM.Challenge PK CT K → Bool) (b : Bool) :
    ProbComp.eval (do
      let r ← E.sampleR
      let s ← E.sampleS
      let k₁ ← sampleKey
      return Standards.Sp800227.IND_CCA E.toStd ()
        (fun ek c k _ => pure (A ⟨ek, c, k⟩)) r s k₁ b) =
      (ProbComp.eval (ccaExperiment E.toCslib sampleKey
        (fun ch => ProbOracleComp.sample (pure (A ch))) b)).map
        (fun b' => pure (decide (b = b'))) := by
  rw [eval_ccaExperiment_sample]
  exact ind_cpa_dist_equiv E sampleKey A b

/-- Design difference on challenge-ciphertext resubmission in Figure 3 (`IND_CCA`) vs
`Core.ccaExperiment`: `Standards.Sp800227.IND_CCA` fails when the adversary binds `O c`, whereas
`Core.ccaDecapsOracle` returns `pure none`, allowing the adversary to inspect `none` and return a
`Bool`. -/
theorem ind_cca_challenge_resubmit_design_diff {PK SK CT K R S : Type} [DecidableEq CT]
    (E : ExplicitCoinKEM PK SK CT K R S) (r : R) (s : S) (k₁ : K) (b : Bool) :
    Standards.Sp800227.IND_CCA E.toStd ()
      (fun _ c _ O => do let _ ← O c; return true) r s k₁ b = failure ∧
    ccaDecapsOracle E.toCslib (E.keyGen r).2 (E.encaps (E.keyGen r).1 s).1
      (E.encaps (E.keyGen r).1 s).1 = pure none := by
  refine ⟨?_, ccaDecapsOracle_self E.toCslib _ _⟩
  simp only [Standards.Sp800227.IND_CCA, ExplicitCoinKEM.toStd, ↓reduceIte, pure_bind]
  rfl

/-! ## Section 3: SP 800-227 Section 5.2.1 & Figure 7 (KEM-DEM) vs `KEMDEM.lean` and `Hybrid.lean` -/

/-- SP 800-227 Section 5.2.1 (`KD_PKE.Encrypt`) matches `Cslib.Crypto.KEM.hybrid` encryption on
every coin pair `(s, s')`. -/
theorem kemdem_encrypt_equiv {PK SK CT K M C R S S' : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (D : ExplicitCoinSym K M C S')
    (ek : PK) (m : M) (s : S) (s' : S') :
    (Standards.Sp800227.KD_PKE E.toStd (fun _ => D.toStd)).Encrypt () ek m (s, s') =
      pure ((E.encaps ek s).1, D.enc (E.encaps ek s).2 m s') := rfl

/-- Exact PMF-level equivalence of `Cslib.Crypto.KEM.hybrid.encrypt` (`KEMDEM.lean`) with
`Standards.Sp800227.KD_PKE.Encrypt`. -/
theorem kemdem_encrypt_dist_equiv {PK SK CT K M C R S S' : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (D : ExplicitCoinSym K M C S') (ek : PK) (m : M) :
    ProbComp.eval (do
      let s ← E.sampleS
      let s' ← D.sampleS
      return (Standards.Sp800227.KD_PKE E.toStd (fun _ => D.toStd)).Encrypt () ek m (s, s')) =
      (ProbComp.eval ((E.toCslib.hybrid D.toCslib).encrypt ek m)).map pure := by
  simp only [Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toCslib, ExplicitCoinSym.toCslib,
    Standards.Sp800227.KD_PKE, ExplicitCoinKEM.toStd, ExplicitCoinSym.toStd, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Exact deterministic equivalence of `Cslib.Crypto.KEM.hybrid.decrypt` (`KEMDEM.lean`) with
`Standards.Sp800227.KD_PKE.Decrypt` (SP 800-227 Section 5.2.1), including failure propagation. -/
theorem kemdem_decrypt_equiv {PK SK CT K M C R S S' : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (D : ExplicitCoinSym K M C S')
    (sk : SK) (ct : CT × C) :
    (Standards.Sp800227.KD_PKE E.toStd (fun _ => D.toStd)).Decrypt () sk ct =
      Result.ofOption ((E.toCslib.hybrid D.toCslib).decrypt sk ct) := by
  cases ct with
  | mk cπ cΞ =>
    simp only [Standards.Sp800227.KD_PKE, Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toStd,
      ExplicitCoinKEM.toCslib, ExplicitCoinSym.toStd, ExplicitCoinSym.toCslib,
      result_ofOption_bind]

/-- Exact pointwise equivalence of SP 800-227 Figure 7 (`Figure7.run`) with the full
`Cslib.Crypto.KEM.hybrid` round-trip (`KEMDEM.lean`). -/
theorem kemdem_figure7_run_equiv {PK SK CT K M C R S S' : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (D : ExplicitCoinSym K M C S')
    (m : M) (r : R) (s : S) (s' : S') :
    Standards.Sp800227.Figure7.run E.toStd () D.toStd m r s s' =
      Result.ofOption ((E.toCslib.hybrid D.toCslib).decrypt (E.keyGen r).2
        ((E.encaps (E.keyGen r).1 s).1, D.enc (E.encaps (E.keyGen r).1 s).2 m s')) := by
  simp only [Standards.Sp800227.Figure7.run, ExplicitCoinKEM.toStd, ExplicitCoinSym.toStd,
    Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toCslib, ExplicitCoinSym.toCslib,
    pure_bind, result_ofOption_bind]

/-- Exact biconditional between `(E.toCslib.hybrid D.toCslib).Correct` (`KEMDEM.lean`) and
SP 800-227 Figure 7 recovering `pure m` for all coins `(r, s, s')`. -/
theorem kemdem_correct_iff_figure7 {PK SK CT K M C R S S' : Type}
    (E : ExplicitCoinKEM PK SK CT K R S) (D : ExplicitCoinSym K M C S')
    (hR : ∀ r : R, r ∈ (ProbComp.eval E.sampleR).support)
    (hS : ∀ s : S, s ∈ (ProbComp.eval E.sampleS).support)
    (hS' : ∀ s' : S', s' ∈ (ProbComp.eval D.sampleS).support) :
    (E.toCslib.hybrid D.toCslib).Correct ↔
      ∀ m r s s', Standards.Sp800227.Figure7.run E.toStd () D.toStd m r s s' = pure m := by
  constructor
  · intro hC m r s s'
    have hk : E.keyGen r ∈ (ProbComp.eval (E.toCslib.hybrid D.toCslib).keyGen).support := by
      simp only [Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toCslib, ProbComp.eval_map,
        PMF.mem_support_map_iff]
      exact ⟨r, hR r, rfl⟩
    have hc : ((E.encaps (E.keyGen r).1 s).1, D.enc (E.encaps (E.keyGen r).1 s).2 m s') ∈
        (ProbComp.eval ((E.toCslib.hybrid D.toCslib).encrypt (E.keyGen r).1 m)).support := by
      simp only [Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toCslib, ExplicitCoinSym.toCslib,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
      exact ⟨E.encaps (E.keyGen r).1 s, ⟨s, hS s, rfl⟩,
        D.enc (E.encaps (E.keyGen r).1 s).2 m s', ⟨s', hS' s', rfl⟩, rfl⟩
    rw [kemdem_figure7_run_equiv, hC (E.keyGen r) hk m _ hc]
    rfl
  · intro hStd keys hkeys m ct hct
    simp only [Cslib.Crypto.KEM.hybrid, ExplicitCoinKEM.toCslib, ExplicitCoinSym.toCslib,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hkeys hct
    obtain ⟨r, _, rfl⟩ := hkeys
    obtain ⟨_, ⟨s, _, rfl⟩, _, ⟨s', _, rfl⟩, rfl⟩ := hct
    have h := hStd m r s s'
    rw [kemdem_figure7_run_equiv] at h
    exact result_ofOption_eq_pure_iff.mp h

/-- Exact equivalence of word-level `Cslib.Crypto.Encryption.hybridDecrypt` (`Hybrid.lean`) on
canonical framed pairs with `ctSpace n ctKem = true` against `Standards.Sp800227.KD_PKE.Decrypt`. -/
theorem word_hybridDecrypt_equiv_kdPKE {Msg R S S' : Type}
    (ctSpace : ℕ → List Bool → Bool)
    (E : ExplicitCoinKEM (List Bool) (List Bool) (List Bool) (List Bool) R S)
    (D : ExplicitCoinSym (List Bool) Msg (List Bool) S')
    (n : ℕ) (sk ctKem ctDem : List Bool) (hct : ctSpace n ctKem = true) :
    Result.ofOption
      (Cslib.Crypto.Encryption.hybridDecrypt ctSpace (fun _ => E.decaps) (fun _ => D.dec) n sk
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits (ctKem, ctDem))) =
      (Standards.Sp800227.KD_PKE E.toStd (fun _ => D.toStd)).Decrypt () sk (ctKem, ctDem) := by
  rw [Cslib.Crypto.Encryption.hybridDecrypt_encProd, hct]
  simp only [↓reduceIte, ExplicitCoinKEM.toStd, ExplicitCoinSym.toStd]
  cases h : E.decaps sk ctKem <;> rfl

/-! ## Section 4: SP 800-227 Section 4.6.1 & Equation 16 (Composite Hybrid KEM Combiners) -/

/-- Forward map `HybridPublicKey PK₁ PK₂ → PK₁ × PK₂` (`Standards.Sp800227.Composite.EK`). -/
def toStdEK {PK₁ PK₂ : Type} (pk : HybridPublicKey PK₁ PK₂) : PK₁ × PK₂ := (pk.pq, pk.trad)

/-- Reverse map `PK₁ × PK₂ → HybridPublicKey PK₁ PK₂`. -/
def ofStdEK {PK₁ PK₂ : Type} (pk : PK₁ × PK₂) : HybridPublicKey PK₁ PK₂ := ⟨pk.1, pk.2⟩

/-- Forward map `HybridSecretKey SK₁ SK₂ PK₁ PK₂ → (SK₁ × SK₂) × (PK₁ × PK₂)`
(`Standards.Sp800227.Composite.kem.DK`). -/
def toStdDK {SK₁ SK₂ PK₁ PK₂ : Type} (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) :
    (SK₁ × SK₂) × (PK₁ × PK₂) :=
  ((sk.skPQ, sk.skTrad), (sk.pkPQ, sk.pkTrad))

/-- Reverse map `(SK₁ × SK₂) × (PK₁ × PK₂) → HybridSecretKey SK₁ SK₂ PK₁ PK₂`. -/
def ofStdDK {SK₁ SK₂ PK₁ PK₂ : Type} (dk : (SK₁ × SK₂) × (PK₁ × PK₂)) :
    HybridSecretKey SK₁ SK₂ PK₁ PK₂ :=
  ⟨dk.1.1, dk.1.2, dk.2.1, dk.2.2⟩

/-- Forward map `HybridCiphertext CT₁ CT₂ → CT₁ × CT₂` (`Standards.Sp800227.Composite.CT`). -/
def toStdCT {CT₁ CT₂ : Type} (ct : HybridCiphertext CT₁ CT₂) : CT₁ × CT₂ := (ct.pq, ct.trad)

/-- Reverse map `CT₁ × CT₂ → HybridCiphertext CT₁ CT₂`. -/
def ofStdCT {CT₁ CT₂ : Type} (ct : CT₁ × CT₂) : HybridCiphertext CT₁ CT₂ := ⟨ct.1, ct.2⟩

@[simp] theorem ofStdEK_toStdEK {PK₁ PK₂ : Type} (pk : HybridPublicKey PK₁ PK₂) :
    ofStdEK (toStdEK pk) = pk := rfl
@[simp] theorem toStdEK_ofStdEK {PK₁ PK₂ : Type} (pk : PK₁ × PK₂) :
    toStdEK (ofStdEK pk) = pk := rfl
@[simp] theorem ofStdDK_toStdDK {SK₁ SK₂ PK₁ PK₂ : Type} (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) :
    ofStdDK (toStdDK sk) = sk := rfl
@[simp] theorem toStdDK_ofStdDK {SK₁ SK₂ PK₁ PK₂ : Type} (dk : (SK₁ × SK₂) × (PK₁ × PK₂)) :
    toStdDK (ofStdDK dk) = dk := rfl
@[simp] theorem ofStdCT_toStdCT {CT₁ CT₂ : Type} (ct : HybridCiphertext CT₁ CT₂) :
    ofStdCT (toStdCT ct) = ct := rfl
@[simp] theorem toStdCT_ofStdCT {CT₁ CT₂ : Type} (ct : CT₁ × CT₂) :
    toStdCT (ofStdCT ct) = ct := rfl

/-- `Standards.Sp800227.Composite.Choice` induced by a `QSFInput` combiner function and label. -/
@[reducible] def qsfChoice {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ L K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L) :
    Composite.Choice E₁.toStd E₂.toStd where
  chosen _ := True
  K _ := K
  KeyCombine _ k₁ k₂ c₁ c₂ ek₁ ek₂ := pure (combine ⟨k₁, k₂, c₁, c₂, ek₁, ek₂, label⟩)

/-- Canonical composite parameter witness `⟨((), ()), trivial⟩`. -/
abbrev unitParam {chosen : Unit × Unit → Prop} (h : chosen ((), ())) : Subtype chosen :=
  ⟨((), ()), h⟩

/-- SP 800-227 Section 4.6.1 `Composite.kem.KeyGen` matches `Core.qsfHybridKEM.keyGen`
(under `toStdEK`, `toStdDK`). -/
theorem qsfHybridKEM_keyGen_equiv {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ L K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L) (r₁ : R₁) (r₂ : R₂) :
    (Composite.kem (qsfChoice E₁ E₂ combine label)).KeyGen (unitParam trivial) (r₁, r₂) =
      pure (toStdEK ⟨(E₁.keyGen r₁).1, (E₂.keyGen r₂).1⟩,
        toStdDK ⟨(E₁.keyGen r₁).2, (E₂.keyGen r₂).2, (E₁.keyGen r₁).1, (E₂.keyGen r₂).1⟩) := rfl

/-- SP 800-227 Section 4.6.1 `Composite.kem.Encaps` matches `Core.qsfHybridKEM.encaps`
(under `toStdEK`, `toStdCT`, and `(ct, k)` ↔ `(k, ct)` swap). -/
theorem qsfHybridKEM_encaps_equiv {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ L K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (pk : HybridPublicKey PK₁ PK₂) (s₁ : S₁) (s₂ : S₂) :
    (Composite.kem (qsfChoice E₁ E₂ combine label)).Encaps (unitParam trivial) (toStdEK pk)
        (s₁, s₂) =
      pure (combine ⟨(E₁.encaps pk.pq s₁).2, (E₂.encaps pk.trad s₂).2,
          (E₁.encaps pk.pq s₁).1, (E₂.encaps pk.trad s₂).1, pk.pq, pk.trad, label⟩,
        toStdCT ⟨(E₁.encaps pk.pq s₁).1, (E₂.encaps pk.trad s₂).1⟩) := rfl

/-- Exact deterministic equivalence between `Core.qsfHybridKEM.decaps` and SP 800-227 Section 4.6.1
`Composite.kem.Decaps`, including explicit short-circuit failure propagation (`none ↔ failure`). -/
theorem qsfHybridKEM_decaps_equiv {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ L K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : QSFInput K₁ K₂ CT₁ CT₂ PK₁ PK₂ L → K) (label : L)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (Composite.kem (qsfChoice E₁ E₂ combine label)).Decaps (unitParam trivial)
        (toStdDK sk) (toStdCT ct) =
      Result.ofOption ((qsfHybridKEM E₁.toCslib E₂.toCslib combine label).decaps sk ct) := by
  simp only [Composite.kem, Composite.Decaps, qsfChoice, qsfHybridKEM, toStdDK, toStdCT,
    ExplicitCoinKEM.toStd, ExplicitCoinKEM.toCslib]
  cases E₁.decaps sk.skPQ ct.pq with
  | none => rfl
  | some ss₁ =>
    cases E₂.decaps sk.skTrad ct.trad <;> rfl

/-- Exact equivalence between `Core.naiveHybridKEM` and SP 800-227 Equation 16
(`Composite.Choice.keysOnly`). -/
theorem naiveHybridKEM_decaps_equiv_keysOnly {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : K₁ → K₂ → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (Composite.kem (Composite.Choice.keysOnly (π₁ := E₁.toStd) (π₂ := E₂.toStd)
        (fun _ => True) (fun _ k₁ k₂ => pure (combine k₁ k₂)))).Decaps (unitParam trivial)
        (toStdDK sk) (toStdCT ct) =
      Result.ofOption ((naiveHybridKEM E₁.toCslib E₂.toCslib combine).decaps sk ct) :=
  qsfHybridKEM_decaps_equiv E₁ E₂ (fun inp => combine inp.ssPQ inp.ssTrad) () sk ct

/-- Exact equivalence between `Frameworks.ckExpandedKEM` (and `Core.xWingHybridKEM`) and
SP 800-227 Section 4.6.1 `Composite.kem` instantiated with a `C2PRI` choice. -/
theorem ckExpandedKEM_decaps_equiv_composite
    {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ L K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : C2PRIInput K₁ K₂ CT₂ PK₂ L → K) (label : L)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (Composite.kem (qsfChoice E₁ E₂ (fun inp => combine inp.toC2PRIInput) label)).Decaps
        (unitParam trivial) (toStdDK sk) (toStdCT ct) =
      Result.ofOption ((ckExpandedKEM E₁.toCslib E₂.toCslib combine label).decaps sk ct) :=
  qsfHybridKEM_decaps_equiv E₁ E₂ (fun inp => combine inp.toC2PRIInput) label sk ct

/-- Exact equivalence between `Core.xWingHybridKEM.decaps` and `Composite.kem.Decaps`. -/
theorem xWingHybridKEM_decaps_equiv_composite
    {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ K : Type}
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : XWingInput K₁ K₂ CT₂ PK₂ → K)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (Composite.kem (qsfChoice E₁ E₂
        (fun inp => combine ⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad⟩) xWingLabel)).Decaps
        (unitParam trivial) (toStdDK sk) (toStdCT ct) =
      Result.ofOption ((xWingHybridKEM E₁.toCslib E₂.toCslib combine).decaps sk ct) :=
  qsfHybridKEM_decaps_equiv E₁ E₂
    (fun inp => combine ⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad⟩) xWingLabel sk ct

/-- Lift any `NominalGroup` (`NominalGroup.lean`) to its ephemeral-static Diffie-Hellman KEM
in `Standards.Sp800227.KEM`. -/
@[reducible] def nominalGroupToStdKEM {Elem Scalar WireElem Seed₂ SS₂ : Type}
    (G : NominalGroup Elem Scalar WireElem Seed₂ SS₂) : Standards.Sp800227.KEM where
  ParamSets := Unit
  EK _ := WireElem
  DK _ := Scalar
  CT _ := WireElem
  K _ := SS₂
  R _ := Seed₂
  S _ := Seed₂
  KeyGen _ r := Result.ofOption ((G.deriveKeyPair r).map fun kp => (kp.ek, kp.dk))
  Encaps _ ek s := Result.ofOption ((G.randomScalar s).bind fun skE =>
    (G.dhSharedSecret ek skE).map fun ssT => (ssT, G.publicKey skE))
  Decaps _ dk c := Result.ofOption (G.dhSharedSecret c dk)

/-- Lift any `ComponentKEM` (using deterministic `deriveKeyPair` and `decaps`) to a
`Standards.Sp800227.KEM` whose `KeyGen` and `Decaps` match `ComponentKEM` directly. -/
@[reducible] def componentKEMToStd {PK SK CT SS Seed : Type}
    (E : ComponentKEM PK SK CT SS Seed) (encapsDet : PK → Unit → Option (CT × SS)) :
    Standards.Sp800227.KEM where
  ParamSets := Unit
  EK _ := PK
  DK _ := SK
  CT _ := CT
  K _ := SS
  R _ := Seed
  S _ := Unit
  KeyGen _ r := Result.ofOption (E.deriveKeyPair r)
  Encaps _ ek s := Result.ofOption ((encapsDet ek s).map Prod.swap)
  Decaps _ dk c := Result.ofOption (E.decaps dk c)

/-- `Composite.Choice` for `UG` (`Frameworks.ugComponentKEM`) over `(kemPQ, groupT)`. -/
@[reducible] def ugChoice {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet : PK₁ → Unit → Option (CT₁ × SS₁))
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (kdf : Dom → K) (label : L) :
    Composite.Choice (componentKEMToStd kemPQ encDet) (nominalGroupToStdKEM groupT) where
  chosen _ := True
  K _ := K
  KeyCombine _ k₁ k₂ c₁ c₂ ek₁ ek₂ := pure (kdf (fmt ⟨k₁, k₂, c₁, c₂, ek₁, ek₂, label⟩))

/-- `Composite.Choice` for `CG` (`Frameworks.cgComponentKEM`) over `(kemPQ, groupT)`. -/
@[reducible] def cgChoice {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet : PK₁ → Unit → Option (CT₁ × SS₁))
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : C2PRIInput SS₁ SS₂ WireElem WireElem L → Dom) (kdf : Dom → K) (label : L) :
    Composite.Choice (componentKEMToStd kemPQ encDet) (nominalGroupToStdKEM groupT) :=
  ugChoice kemPQ encDet groupT (fun inp => fmt inp.toC2PRIInput) kdf label

/-- `Composite.Choice` for `CK` (`Frameworks.ckComponentKEM`) over `(kemPQ, kemTrad)`. -/
@[reducible] def ckChoice {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet₁ : PK₁ → Unit → Option (CT₁ × SS₁))
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂) (encDet₂ : PK₂ → Unit → Option (CT₂ × SS₂))
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (kdf : Dom → K) (label : L) :
    Composite.Choice (componentKEMToStd kemPQ encDet₁) (componentKEMToStd kemTrad encDet₂) where
  chosen _ := True
  K _ := K
  KeyCombine _ k₁ k₂ _ c₂ _ ek₂ := pure (kdf (fmt ⟨k₁, k₂, c₂, ek₂, label⟩))

/-- Exact equivalence of `Frameworks.ugDecapsExpanded` (`ugComponentKEM.decaps`) with
SP 800-227 Section 4.6.1 `Composite.kem.Decaps`. -/
theorem ugComponentKEM_decaps_equiv_composite
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet : PK₁ → Unit → Option (CT₁ × SS₁))
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (kdf : Dom → K) (label : L)
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) :
    (Composite.kem (ugChoice kemPQ encDet groupT fmt kdf label)).Decaps (unitParam trivial)
        (toStdDK sk) (toStdCT ct) =
      Result.ofOption (ugDecapsExpanded kemPQ groupT fmt label kdf sk ct) := by
  simp only [Composite.kem, Composite.Decaps, ugChoice, toStdDK, toStdCT, componentKEMToStd,
    nominalGroupToStdKEM, ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption,
    ugDecapsKDFInput, prepareDecapsG]
  cases kemPQ.decaps sk.skPQ ct.pq with
  | none => rfl
  | some ss₁ =>
    cases groupT.dhSharedSecret ct.trad sk.skTrad <;> rfl

/-- Exact equivalence of `Frameworks.cgDecapsExpanded` (`cgComponentKEM.decaps`) with
SP 800-227 Section 4.6.1 `Composite.kem.Decaps`. -/
theorem cgComponentKEM_decaps_equiv_composite
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet : PK₁ → Unit → Option (CT₁ × SS₁))
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (fmt : C2PRIInput SS₁ SS₂ WireElem WireElem L → Dom) (kdf : Dom → K) (label : L)
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) :
    (Composite.kem (cgChoice kemPQ encDet groupT fmt kdf label)).Decaps (unitParam trivial)
        (toStdDK sk) (toStdCT ct) =
      Result.ofOption (cgDecapsExpanded kemPQ groupT fmt label kdf sk ct) :=
  ugComponentKEM_decaps_equiv_composite kemPQ encDet groupT
    (fun inp => fmt inp.toC2PRIInput) kdf label sk ct

/-- Exact equivalence of `Frameworks.ckDecapsExpanded` (`ckComponentKEM.decaps`) with
SP 800-227 Section 4.6.1 `Composite.kem.Decaps`. -/
theorem ckComponentKEM_decaps_equiv_composite
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ L Dom K : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁) (encDet₁ : PK₁ → Unit → Option (CT₁ × SS₁))
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂) (encDet₂ : PK₂ → Unit → Option (CT₂ × SS₂))
    (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (kdf : Dom → K) (label : L)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (Composite.kem (ckChoice kemPQ encDet₁ kemTrad encDet₂ fmt kdf label)).Decaps
        (unitParam trivial) (toStdDK sk) (toStdCT ct) =
      Result.ofOption (ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ct) := by
  simp only [Composite.kem, Composite.Decaps, ckChoice, toStdDK, toStdCT, componentKEMToStd,
    ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption, ckDecapsKDFInput,
    prepareDecapsK]
  cases kemPQ.decaps sk.skPQ ct.pq with
  | none => rfl
  | some ss₁ =>
    cases kemTrad.decaps sk.skTrad ct.trad <;> rfl

/-- Exact equivalence of wire-byte `Frameworks.ugByteKEM.decaps` on expanded shared-seed keys
and fixed-width concatenated ciphertexts `ctPQ ++ ctTrad` with SP 800-227 Section 4.6.1
`Composite.kem.KeyGen` + `Composite.kem.Decaps`. -/
theorem ugByteKEM_decaps_equiv_composite {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = pqSizes.nCT) (hCTTrad : ctTrad.length = grpSizes.nElem) :
    let C := ugChoice kemPQ encDet groupT encodeUniversalBytes kdf label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption ((ugByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label
        sampleSeed).decaps dk (ctPQ ++ ctTrad)) := by
  dsimp only
  have hdkLen : dk.length = nSeedH := (length_of_prgExpandSeedBytes_eq_some hprg).1
  have hdecCT : decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem (ctPQ ++ ctTrad) =
      some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hCTPQ hCTTrad
  simp only [ugByteKEM, wrapWireByteKEM, hdkLen, ↓reduceIte, hdecCT, Option.bind_some,
    ugComponentKEM, Option.map_map, Function.comp_def, Option.map_id', expandDecapsKeyG, hprg]
  simp only [Composite.KeyGen, Composite.Decaps, ugChoice, componentKEMToStd,
    nominalGroupToStdKEM]
  cases hPQ : kemPQ.deriveKeyPair s₁ with
  | none => rfl
  | some pq =>
    cases hGrp : groupT.deriveKeyPair s₂ with
    | none => rfl
    | some grp =>
      simp only [Option.map_some, Option.bind_some, result_ofOption_some, pure_bind]
      simpa only [Composite.kem, Composite.Decaps, ugChoice, toStdDK, toStdCT, componentKEMToStd,
        nominalGroupToStdKEM] using
        ugComponentKEM_decaps_equiv_composite kemPQ encDet groupT encodeUniversalBytes kdf label
          ⟨pq.2, grp.dk, pq.1, grp.ek⟩ ⟨ctPQ, ctTrad⟩

/-- Exact equivalence of wire-byte `Frameworks.cgByteKEM.decaps` on expanded shared-seed keys
and fixed-width concatenated ciphertexts `ctPQ ++ ctTrad` with SP 800-227 Section 4.6.1
`Composite.kem.KeyGen` + `Composite.kem.Decaps`. -/
theorem cgByteKEM_decaps_equiv_composite {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = pqSizes.nCT) (hCTTrad : ctTrad.length = grpSizes.nElem) :
    let C := cgChoice kemPQ encDet groupT encodeC2PRIBytes kdf label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption ((cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label
        sampleSeed).decaps dk (ctPQ ++ ctTrad)) := by
  dsimp only
  have hdkLen : dk.length = nSeedH := (length_of_prgExpandSeedBytes_eq_some hprg).1
  have hdecCT : decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem (ctPQ ++ ctTrad) =
      some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hCTPQ hCTTrad
  simp only [cgByteKEM, wrapWireByteKEM, hdkLen, ↓reduceIte, hdecCT, Option.bind_some,
    cgComponentKEM, ugComponentKEM, Option.map_map, Function.comp_def, Option.map_id',
    expandDecapsKeyG, hprg]
  simp only [Composite.KeyGen, Composite.Decaps, cgChoice, ugChoice,
    componentKEMToStd, nominalGroupToStdKEM]
  cases hPQ : kemPQ.deriveKeyPair s₁ with
  | none => rfl
  | some pq =>
    cases hGrp : groupT.deriveKeyPair s₂ with
    | none => rfl
    | some grp =>
      simp only [Option.map_some, Option.bind_some, result_ofOption_some, pure_bind]
      simpa only [Composite.kem, Composite.Decaps, cgChoice, ugChoice, toStdDK, toStdCT,
        componentKEMToStd, nominalGroupToStdKEM, cgDecapsExpanded] using
        cgComponentKEM_decaps_equiv_composite kemPQ encDet groupT encodeC2PRIBytes kdf label
          ⟨pq.2, grp.dk, pq.1, grp.ek⟩ ⟨ctPQ, ctTrad⟩

/-- Exact equivalence of wire-byte `Frameworks.ckByteKEM.decaps` on expanded shared-seed keys
and fixed-width concatenated ciphertexts `ctPQ ++ ctTrad` with SP 800-227 Section 4.6.1
`Composite.kem.KeyGen` + `Composite.kem.Decaps`. -/
theorem ckByteKEM_decaps_equiv_composite
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet₁ : List Byte → Unit → Option (List Byte × List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet₂ : List Byte → Unit → Option (List Byte × List Byte))
    (tradSizes : ComponentKEM.ByteSizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : prgExpandSeedBytes nSeedH pqSizes.nSeed tradSizes.nSeed prg dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = pqSizes.nCT) (hCTTrad : ctTrad.length = tradSizes.nCT) :
    let C := ckChoice kemPQ encDet₁ kemTrad encDet₂ encodeC2PRIBytes kdf label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption ((ckByteKEM kemPQ pqSizes kemTrad tradSizes nSeedH prg kdf label
        sampleSeed).decaps dk (ctPQ ++ ctTrad)) := by
  dsimp only
  have hdkLen : dk.length = nSeedH := (length_of_prgExpandSeedBytes_eq_some hprg).1
  have hdecCT : decodeHybridCiphertextBytes pqSizes.nCT tradSizes.nCT (ctPQ ++ ctTrad) =
      some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hCTPQ hCTTrad
  simp only [ckByteKEM, wrapWireByteKEM, hdkLen, ↓reduceIte, hdecCT, Option.bind_some,
    ckComponentKEM, Option.map_map, Function.comp_def, Option.map_id', expandDecapsKeyK, hprg]
  simp only [Composite.KeyGen, Composite.Decaps, ckChoice, componentKEMToStd]
  cases hPQ : kemPQ.deriveKeyPair s₁ with
  | none => rfl
  | some pq =>
    cases hTrad : kemTrad.deriveKeyPair s₂ with
    | none => rfl
    | some trad =>
      simp only [Option.map_some, Option.bind_some, result_ofOption_some, pure_bind]
      simpa only [Composite.kem, Composite.Decaps, ckChoice, toStdDK, toStdCT,
        componentKEMToStd] using
        ckComponentKEM_decaps_equiv_composite kemPQ encDet₁ kemTrad encDet₂ encodeC2PRIBytes kdf
          label ⟨pq.2, trad.2, pq.1, trad.1⟩ ⟨ctPQ, ctTrad⟩

/-! ## Section 5: SP 800-227 Section 4.6.2 / Equation 15 (`KeyCombine`) & SHA3-256 Bridge -/

private theorem bitsLsb_byte_toList (b : Standards.Byte) :
    (Standards.bitsLsb b).toList = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Vector.length_toList] at hi
  simp only [Vector.getElem_toList, Standards.getElem_bitsLsb]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

private theorem bitsMsb_byte_toList (b : Standards.Byte) :
    (Standards.bitsMsb b).toList = [b[7], b[6], b[5], b[4], b[3], b[2], b[1], b[0]] := by
  simp only [Standards.bitsMsb, Vector.toList_reverse, bitsLsb_byte_toList]
  rfl

/-- Unconditional bit-order bridge: `Standards.Sp80056c.regroup` maps MSB-first byte bits to
LSB-first byte bits. -/
theorem regroup_bitsOfBytesMsb (bs : Standards.Bytes) :
    Standards.Sp80056c.regroup (Standards.bitsOfBytesMsb bs) = Standards.bitsOfBytesLsb bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hconsM : Standards.bitsOfBytesMsb (b :: bs) =
        (Standards.bitsMsb b).toList ++ Standards.bitsOfBytesMsb bs := rfl
    have hconsL : Standards.bitsOfBytesLsb (b :: bs) =
        (Standards.bitsLsb b).toList ++ Standards.bitsOfBytesLsb bs := rfl
    rw [hconsM, hconsL, bitsMsb_byte_toList, bitsLsb_byte_toList]
    simp only [List.cons_append, List.nil_append, Standards.Sp80056c.regroup, ih]

/-- Unconditional bit-order bridge: `Standards.Sp80056c.regroup` maps LSB-first byte bits to
MSB-first byte bits. -/
theorem regroup_bitsOfBytesLsb (bs : Standards.Bytes) :
    Standards.Sp80056c.regroup (Standards.bitsOfBytesLsb bs) = Standards.bitsOfBytesMsb bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hconsM : Standards.bitsOfBytesMsb (b :: bs) =
        (Standards.bitsMsb b).toList ++ Standards.bitsOfBytesMsb bs := rfl
    have hconsL : Standards.bitsOfBytesLsb (b :: bs) =
        (Standards.bitsLsb b).toList ++ Standards.bitsOfBytesLsb bs := rfl
    rw [hconsM, hconsL, bitsMsb_byte_toList, bitsLsb_byte_toList]
    simp only [List.cons_append, List.nil_append, Standards.Sp80056c.regroup, ih]

/-- Converting a `regroup`-reversed `(8 * n)`-bit vector via `bytesOfBitsMsb` recovers
`bytesOfBitsLsb` unconditionally. -/
theorem bytesOfBitsMsb_first_regroup {n : Nat} (v : Vector Bool (8 * n)) :
    Standards.bytesOfBitsMsb
        (Standards.first (8 * n) (Standards.Sp80056c.regroup v.toList) (by simp)) =
      Standards.bytesOfBitsLsb v := by
  let bs : Vector Standards.Byte n := Standards.bytesOfBitsLsb v
  have hv : v.toList = Standards.bitsOfBytesLsb bs.toList :=
    (Standards.bitsOfBytesLsb_bytesOfBitsLsb v).symm
  have hfirst : Standards.first (8 * n) (Standards.Sp80056c.regroup v.toList) (by simp) =
      (⟨(Standards.bitsOfBytesMsb bs.toList).toArray, by simp⟩ : Vector Bool (8 * n)) := by
    apply Vector.toList_inj.1
    simp only [Standards.first, hv, regroup_bitsOfBytesLsb, List.take_of_length_le
      (show (Standards.bitsOfBytesMsb bs.toList).length ≤ 8 * n by simp)]
  rw [hfirst]
  exact SpecEquiv.bytesOfBitsMsb_bitsOfBytesMsb bs

/-- Unconditional bridge between `Standards.Sp80056c.SHA3_256.hash` (MSB-first bit strings) and
`Standards.Fips202.SHA3_256` (LSB-first bit strings) on whole bytes. -/
theorem bytesOfBitsMsb_sha3_256_hash_eq_fips202 (bs : Standards.Bytes) :
    Standards.bytesOfBitsMsb
        (Standards.Sp80056c.SHA3_256.hash (Standards.bitsOfBytesMsb bs) (by simp [Standards.Sp80056c.SHA3_256])) =
      Standards.bytesOfBitsLsb (n := 32)
        (Standards.Fips202.SHA3_256 (Standards.bitsOfBytesLsb bs)) := by
  simpa only [Standards.Sp80056c.SHA3_256, Standards.Sp80056c.regrouped, regroup_bitsOfBytesMsb]
    using bytesOfBitsMsb_first_regroup (n := 32)
      (Standards.Fips202.SHA3_256 (Standards.bitsOfBytesLsb bs))

/-- Compositional FIPS 202 SHA3-256 byte-equivalence hypothesis (proved unconditionally in
`SpecEquiv.Fips202Keccak`). -/
def SHA3256BytesEquiv : Prop :=
  ∀ bs : List Byte,
    cslibBytesToStd (Keccak.sha3256 bs) =
      (Standards.bytesOfBitsLsb (n := 32)
        (Standards.Fips202.SHA3_256 (Standards.bitsOfBytesLsb (cslibBytesToStd bs)))).toList

/-- Convert a `List Byte` into SP 800-227 MSB-first `Bits`. -/
def cslibToStdBits (bs : List Byte) : Standards.Bits :=
  Standards.bitsOfBytesMsb (cslibBytesToStd bs)

@[simp] theorem cslibToStdBits_append (xs ys : List Byte) :
    cslibToStdBits (xs ++ ys) = cslibToStdBits xs ++ cslibToStdBits ys := by
  simp only [cslibToStdBits, cslibBytesToStd_append, Standards.bitsOfBytesMsb_append]

private theorem map_bytesOfBitsMsb_keyCombine_sha3_256 (hSha3 : SHA3256BytesEquiv)
    (encode : List Standards.Bits → Standards.Bits)
    (k1 k2 c1 c2 ek1 ek2 sep : Standards.Bits) (bs : List Byte)
    (hpre : encode [k1, k2, c1, c2, ek1, ek2, sep] =
      Standards.bitsOfBytesMsb (cslibBytesToStd bs)) :
    ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 encode
        k1 k2 c1 c2 ek1 ek2 sep) =
      pure (cslibBytesToStd (Keccak.sha3256 bs)) := by
  rw [Standards.Sp800227.KeyCombine]
  dsimp only
  rw [hpre]
  have hlim : ∀ m ∈ Standards.Sp80056c.SHA3_256.limit,
      (Standards.bitsOfBytesMsb (cslibBytesToStd bs)).length ≤ m := by
    simp [Standards.Sp80056c.SHA3_256]
  rw [dite_eq_left hlim]
  exact congrArg (pure : Standards.Bytes → Result Standards.Bytes) <|
    (congrArg Vector.toList
      (bytesOfBitsMsb_sha3_256_hash_eq_fips202 (cslibBytesToStd bs))).trans (hSha3 bs).symm

/-- **SP 800-227 Equation 15 (`KeyCombine`) equivalence for CFRG `UniversalCombiner`
(`Framing.encodeUniversalBytes` + `Keccak.sha3256`)**: on every 7-tuple of byte strings,
`Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 List.flatten` returns the exact 256-bit
digest corresponding to `Keccak.sha3256 (encodeUniversalBytes inp)`. -/
theorem universalCombiner_sha3256_equiv_keyCombine (hSha3 : SHA3256BytesEquiv)
    (inp : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte)) :
    ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 List.flatten
        (cslibToStdBits inp.ssPQ) (cslibToStdBits inp.ssTrad)
        (cslibToStdBits inp.ctPQ) (cslibToStdBits inp.ctTrad)
        (cslibToStdBits inp.pkPQ) (cslibToStdBits inp.pkTrad)
        (cslibToStdBits inp.label)) =
      pure (cslibBytesToStd (Keccak.sha3256 (encodeUniversalBytes inp))) :=
  map_bytesOfBitsMsb_keyCombine_sha3_256 hSha3 List.flatten _ _ _ _ _ _ _
    (encodeUniversalBytes inp) (by
      simp only [encodeUniversalBytes, cslibToStdBits, cslibBytesToStd_append,
        Standards.bitsOfBytesMsb_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc])

/-- 4-byte big-endian length-prefixed bit encoding matching `Core.encodeQSFBytes` on 7-element
byte-aligned bit lists. -/
def qsfLenPrefixedBitEncode : List Standards.Bits → Standards.Bits
  | [k1, k2, c1, c2, ek1, ek2, sep] =>
    let frame (x : Standards.Bits) : Standards.Bits :=
      Standards.bitsOfBytesMsb (Standards.bytesBE (n := 4) (BitVec.ofNat 32 (x.length / 8))).toList
        ++ x
    frame k1 ++ frame k2 ++ frame c1 ++ frame c2 ++ frame ek1 ++ frame ek2 ++ sep
  | xs => xs.flatten

/-- **SP 800-227 Equation 15 (`KeyCombine`) equivalence for `Core.encodeQSFBytes` + `Keccak.sha3256`**
when all six leading fields have byte length `< 2 ^ 32`. -/
theorem qsfBytes_sha3256_equiv_keyCombine (hSha3 : SHA3256BytesEquiv)
    (inp : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte))
    (h1 : inp.ssPQ.length < 256 ^ 4) (h2 : inp.ssTrad.length < 256 ^ 4)
    (h3 : inp.ctPQ.length < 256 ^ 4) (h4 : inp.ctTrad.length < 256 ^ 4)
    (h5 : inp.pkPQ.length < 256 ^ 4) (h6 : inp.pkTrad.length < 256 ^ 4) :
    ∃ out : List Byte,
      encodeQSFBytes inp = some out ∧
      ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
        Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 qsfLenPrefixedBitEncode
          (cslibToStdBits inp.ssPQ) (cslibToStdBits inp.ssTrad)
          (cslibToStdBits inp.ctPQ) (cslibToStdBits inp.ctTrad)
          (cslibToStdBits inp.pkPQ) (cslibToStdBits inp.pkTrad)
          (cslibToStdBits inp.label)) =
        pure (cslibBytesToStd (Keccak.sha3256 out)) := by
  have hi (xs : List Byte) (h : xs.length < 256 ^ 4) :
      i2osp 4 xs.length =
        some (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 xs.length)).toList) :=
    SpecEquiv.i2osp_eq_some_bytesBE h
  have henc : encodeQSFBytes inp = some (
      stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.ssPQ.length)).toList ++ inp.ssPQ ++
      (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.ssTrad.length)).toList ++ inp.ssTrad) ++
      (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.ctPQ.length)).toList ++ inp.ctPQ) ++
      (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.ctTrad.length)).toList ++ inp.ctTrad) ++
      (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.pkPQ.length)).toList ++ inp.pkPQ) ++
      (stdBytesToCslib (Standards.bytesBE (n := 4) (BitVec.ofNat 32 inp.pkTrad.length)).toList ++ inp.pkTrad) ++
      inp.label) := by
    simp only [encodeQSFBytes, hi _ h1, hi _ h2, hi _ h3, hi _ h4, hi _ h5, hi _ h6,
      Option.map_some, Option.bind_some]
  refine ⟨_, henc, ?_⟩
  have hdiv (xs : List Byte) : (Standards.bitsOfBytesMsb (cslibBytesToStd xs)).length / 8 = xs.length := by
    simp only [Standards.length_bitsOfBytesMsb, length_cslibBytesToStd]
    omega
  exact map_bytesOfBitsMsb_keyCombine_sha3_256 hSha3 qsfLenPrefixedBitEncode _ _ _ _ _ _ _ _ (by
    simp only [qsfLenPrefixedBitEncode, cslibToStdBits, hdiv, cslibBytesToStd_append,
      cslibBytesToStd_stdBytesToCslib, Standards.bitsOfBytesMsb_append, List.append_assoc])

/-- Projection encoding matching CFRG `C2PRICombiner` (`encodeC2PRIBytes` / `encodeXWingBytes`):
retains `(K₁, K₂, c₂, ek₂, domain_sep)` and intentionally elides `(c₁, ek₁)`. -/
def c2priBitEncode : List Standards.Bits → Standards.Bits
  | [k1, k2, _c1, c2, _ek1, ek2, sep] => k1 ++ k2 ++ c2 ++ ek2 ++ sep
  | xs => xs.flatten

/-- **SP 800-227 Equation 15 (`KeyCombine`) projected equivalence for CFRG `C2PRICombiner`
(`Framing.encodeC2PRIBytes` + `Keccak.sha3256`)**: for any `(c₁, ek₁)`, evaluating `KeyCombine`
with `SHA3_256` and `c2priBitEncode` matches `Keccak.sha3256 (encodeC2PRIBytes inp)` byte-for-byte. -/
theorem c2priCombiner_sha3256_equiv_keyCombine_projected (hSha3 : SHA3256BytesEquiv)
    (inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (ctPQ pkPQ : List Byte) :
    ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 c2priBitEncode
        (cslibToStdBits inp.ssPQ) (cslibToStdBits inp.ssTrad)
        (cslibToStdBits ctPQ) (cslibToStdBits inp.ctTrad)
        (cslibToStdBits pkPQ) (cslibToStdBits inp.pkTrad)
        (cslibToStdBits inp.label)) =
      pure (cslibBytesToStd (Keccak.sha3256 (encodeC2PRIBytes inp))) :=
  map_bytesOfBitsMsb_keyCombine_sha3_256 hSha3 c2priBitEncode _ _ _ _ _ _ _
    (encodeC2PRIBytes inp) (by
      simp only [c2priBitEncode, encodeC2PRIBytes, cslibToStdBits, cslibBytesToStd_append,
        Standards.bitsOfBytesMsb_append, List.append_assoc])

/-- **X-Wing specialization** (`Core.encodeXWingBytes` + `Keccak.sha3256`): exact byte-for-byte
agreement with `Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 c2priBitEncode` and
domain separator `xWingLabel`. -/
theorem xWing_sha3256_equiv_keyCombine_projected (hSha3 : SHA3256BytesEquiv)
    (xw : XWingInput (List Byte) (List Byte) (List Byte) (List Byte)) (ctPQ pkPQ : List Byte) :
    ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 c2priBitEncode
        (cslibToStdBits xw.ssPQ) (cslibToStdBits xw.ssTrad)
        (cslibToStdBits ctPQ) (cslibToStdBits xw.ctTrad)
        (cslibToStdBits pkPQ) (cslibToStdBits xw.pkTrad)
        (cslibToStdBits xWingLabel)) =
      pure (cslibBytesToStd (Keccak.sha3256 (encodeXWingBytes xw))) := by
  rw [← encodeC2PRIBytes_xWing xw]
  exact c2priCombiner_sha3256_equiv_keyCombine_projected hSha3 xw.toC2PRIInput ctPQ pkPQ

/-- **Structural separation (C2PRI vs SP 800-227 Section 4.6.3 full-binding injectivity)**:
`c2priBitEncode` is not injective in `(c₁, ek₁)`, producing identical `KeyCombine` inputs for
distinct post-quantum ciphertexts and encapsulation keys. By contrast, SP 800-227 Equation 15 +
Section 4.6.3 (`UniversalCombiner`) hashes all seven inputs including `(c₁, ek₁)`. -/
theorem c2priBitEncode_not_injective_in_ctPQ_ekPQ :
    ¬ Function.Injective c2priBitEncode ∧
    c2priBitEncode [[], [], [false], [], [false], [], []] =
      c2priBitEncode [[], [], [true], [], [true], [], []] := by
  refine ⟨fun hinj => ?_, rfl⟩
  have h := hinj (show c2priBitEncode [[], [], [false], [], [false], [], []] =
      c2priBitEncode [[], [], [true], [], [true], [], []] from rfl)
  exact absurd h (by decide)

/-- **Structural separation (CFRG uncountered hash vs SP 800-56C One-Step KDF counter prefix)**:
SP 800-227 Section 4.6.2 remarks that Equation 15 is an instance of SP 800-56C one-step KDF
when `encode` prepends the 4-byte big-endian counter `0x00000001`. CFRG `UniversalCombiner`
(`List.flatten`) omits that 32-bit counter prefix, so the two hash preimages always differ in
length by 32 bits. -/
theorem universalCombiner_ne_oneStepKDM_preimage (xs : List Standards.Bits) :
    xs.flatten ≠ Standards.Sp80056c.bits [0, 0, 0, 1] ++ xs.flatten := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, Standards.Sp80056c.bits, Standards.length_bitsOfBytesMsb,
    List.length_cons, List.length_nil] at hlen
  omega

/-- Direct SP 800-227 Equation 15 (`Composite.Choice.hashed`) equivalence for wire-byte
`Frameworks.ugByteKEM` with `Keccak.sha3256`: when `kemPQ` and `groupT` are viewed over
`Standards.Bytes` (using the built-in `Standards.Sp800227.BitString Bytes` instance),
`Composite.kem (Composite.Choice.hashed ... SHA3_256 List.flatten ...)` decapsulation equals
`ugByteKEM.decaps` byte-for-byte under `SHA3256BytesEquiv`. -/
theorem ugByteKEM_sha3256_decaps_equiv_composite_hashed {Elem Scalar : Type}
    (hSha3 : SHA3256BytesEquiv)
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = pqSizes.nCT) (hCTTrad : ctTrad.length = grpSizes.nElem) :
    let π₁ : Standards.Sp800227.KEM := {
      ParamSets := Unit
      EK := fun _ => Standards.Bytes
      DK := fun _ => List Byte
      CT := fun _ => Standards.Bytes
      K := fun _ => Standards.Bytes
      R := fun _ => List Byte
      S := fun _ => Unit
      KeyGen := fun _ r => Result.ofOption ((kemPQ.deriveKeyPair r).map fun p => (cslibBytesToStd p.1, p.2))
      Encaps := fun _ ek s => Result.ofOption ((encDet (stdBytesToCslib ek) s).map fun p => (cslibBytesToStd p.2, cslibBytesToStd p.1))
      Decaps := fun _ dk c => Result.ofOption ((kemPQ.decaps dk (stdBytesToCslib c)).map cslibBytesToStd)
    }
    let π₂ : Standards.Sp800227.KEM := {
      ParamSets := Unit
      EK := fun _ => Standards.Bytes
      DK := fun _ => Scalar
      CT := fun _ => Standards.Bytes
      K := fun _ => Standards.Bytes
      R := fun _ => List Byte
      S := fun _ => List Byte
      KeyGen := fun _ r => Result.ofOption ((groupT.deriveKeyPair r).map fun kp => (cslibBytesToStd kp.ek, kp.dk))
      Encaps := fun _ ek s => Result.ofOption ((groupT.randomScalar s).bind fun skE =>
        (groupT.dhSharedSecret (stdBytesToCslib ek) skE).map fun ssT =>
          (cslibBytesToStd ssT, cslibBytesToStd (groupT.publicKey skE)))
      Decaps := fun _ dk c => Result.ofOption ((groupT.dhSharedSecret (stdBytesToCslib c) dk).map cslibBytesToStd)
    }
    let C := Composite.Choice.hashed (π₁ := π₁) (π₂ := π₂) (fun _ => True)
      Standards.Sp80056c.SHA3_256 List.flatten (fun _ => cslibToStdBits label)
    ((fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
        (Composite.kem C).Decaps (unitParam trivial) dkFull
          (cslibBytesToStd ctPQ, cslibBytesToStd ctTrad))) =
      Result.ofOption (((ugByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg Keccak.sha3256 label
        sampleSeed).decaps dk (ctPQ ++ ctTrad)).map cslibBytesToStd) := by
  dsimp only
  have hdkLen : dk.length = nSeedH := (length_of_prgExpandSeedBytes_eq_some hprg).1
  have hdecCT : decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem (ctPQ ++ ctTrad) =
      some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hCTPQ hCTTrad
  simp only [ugByteKEM, wrapWireByteKEM, hdkLen, ↓reduceIte, hdecCT, Option.bind_some,
    ugComponentKEM, Option.map_map, Function.comp_def, Option.map_id', expandDecapsKeyG, hprg,
    ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption, ugDecapsKDFInput,
    prepareDecapsG, Composite.KeyGen, Composite.Decaps, Composite.Choice.hashed,
    stdBytesToCslib_cslibBytesToStd]
  cases kemPQ.deriveKeyPair s₁ with
  | none => rfl
  | some pq =>
    cases groupT.deriveKeyPair s₂ with
    | none => rfl
    | some grp =>
      simp only [Option.map_some, Option.bind_some, result_ofOption_some, pure_bind]
      cases kemPQ.decaps pq.2 ctPQ with
      | none => rfl
      | some ss₁ =>
        cases groupT.dhSharedSecret ctTrad grp.dk with
        | none => rfl
        | some ss₂ =>
          simp only [Option.map_some, Option.bind_some, result_ofOption_some, pure_bind]
          simpa only [str, cslibToStdBits, Standards.Sp80056c.bits] using
            universalCombiner_sha3256_equiv_keyCombine hSha3
              ⟨ss₁, ss₂, ctPQ, ctTrad, pq.1, grp.ek, label⟩

/-- Explicit 1-query IND-CCA break against SP 800-227 Equation 16 (`Composite.Choice.keysOnly`)
paired with `Core.addMalleableTag`, connecting `Core.brokenCombinerIndCCAAttack` directly to
`Standards.Sp800227.IND_CCA`. -/
theorem naiveHybridKEM_malleable_breaks_std_ind_cca
    {PK₁ SK₁ CT₁ K₁ R₁ S₁ PK₂ SK₂ CT₂ K₂ R₂ S₂ K : Type}
    [DecidableEq CT₁] [DecidableEq CT₂] [DecidableEq K]
    (E₁ : ExplicitCoinKEM PK₁ SK₁ CT₁ K₁ R₁ S₁) (E₂ : ExplicitCoinKEM PK₂ SK₂ CT₂ K₂ R₂ S₂)
    (combine : K₁ → K₂ → K)
    (r₁ : R₁) (r₂ : R₂) (s₁ : S₁) (s₂ : S₂)
    (h₁ : E₁.decaps (E₁.keyGen r₁).2 (E₁.encaps (E₁.keyGen r₁).1 s₁).1 =
      some (E₁.encaps (E₁.keyGen r₁).1 s₁).2)
    (h₂ : E₂.decaps (E₂.keyGen r₂).2 (E₂.encaps (E₂.keyGen r₂).1 s₂).1 =
      some (E₂.encaps (E₂.keyGen r₂).1 s₂).2)
    {kRand : K}
    (hne : kRand ≠ combine (E₁.encaps (E₁.keyGen r₁).1 s₁).2 (E₂.encaps (E₂.keyGen r₂).1 s₂).2)
    (b : Bool) :
    let E₂m : ExplicitCoinKEM PK₂ SK₂ (MalleableTagCT CT₂) K₂ R₂ S₂ := {
      keyGen := E₂.keyGen
      encaps := fun pk s => let ck := E₂.encaps pk s; (⟨ck.1, false⟩, ck.2)
      decaps := fun sk ct => E₂.decaps sk ct.core
      sampleR := E₂.sampleR
      sampleS := E₂.sampleS
    }
    let C := Composite.kem (Composite.Choice.keysOnly (π₁ := E₁.toStd) (π₂ := E₂m.toStd)
      (fun _ => True) (fun _ k₁ k₂ => pure (combine k₁ k₂)))
    Standards.Sp800227.IND_CCA C (unitParam trivial)
      (fun _ (c₁, c₂) kChal O => do
        let kReal ← O (c₁, ⟨c₂.core, !c₂.tag⟩)
        return decide (kReal ≠ kChal))
      (r₁, r₂) (s₁, s₂) kRand b = pure true := by
  dsimp only
  have hctNe :
      ((E₁.encaps (E₁.keyGen r₁).1 s₁).1, (⟨(E₂.encaps (E₂.keyGen r₂).1 s₂).1, true⟩ : MalleableTagCT CT₂)) ≠
      ((E₁.encaps (E₁.keyGen r₁).1 s₁).1, ⟨(E₂.encaps (E₂.keyGen r₂).1 s₂).1, false⟩) := by
    intro h
    have htag := congrArg (fun p => p.2.tag) h
    exact Bool.noConfusion htag
  simp only [Standards.Sp800227.IND_CCA, Composite.kem, Composite.KeyGen, Composite.Encaps,
    Composite.Decaps, Composite.Choice.keysOnly, ExplicitCoinKEM.toStd, pure_bind,
    Bool.not_false, ite_eq_right hctNe, h₁, h₂, result_ofOption_some]
  cases b <;> simp [hne.symm]

/-! ## Section 6: Concrete CFRG Profiles (`Profiles.lean`) vs SP 800-227 §§4.6.3, 5.1.1, 5.1.3 -/

theorem cslibToStdBits_injective : Function.Injective cslibToStdBits :=
  fun _ _ h => cslibBytesToStd_injective (Standards.bitsOfBytesMsb_inj h)

/-- The three concrete CFRG profile labels (`MLKEM768-P256`, `\.//^\`, `MLKEM1024-P384`) satisfy
SP 800-227 Section 4.6.3 `RecommendedSeparators` (`Nodup`), in addition to `IsSuffixFree`. -/
theorem concreteProfileLabels_satisfy_recommendedSeparators :
    Standards.Sp800227.RecommendedSeparators
      ([ConcreteHybridProfile.mlkem768P256, .mlkem768X25519, .mlkem1024P384].map
        fun p => cslibToStdBits p.label) := by
  simp only [Standards.Sp800227.RecommendedSeparators, List.map_cons, List.map_nil,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true,
    and_true]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact absurd (ConcreteHybridProfile.label_injective (cslibToStdBits_injective h)) (by decide)
    · exact absurd (ConcreteHybridProfile.label_injective (cslibToStdBits_injective h)) (by decide)
  · intro h
    exact absurd (ConcreteHybridProfile.label_injective (cslibToStdBits_injective h)) (by decide)

/-- General bridge: any duplicate-free list of distinct CFRG byte labels satisfies SP 800-227
Section 4.6.3 `RecommendedSeparators`. -/
theorem recommendedSeparators_of_nodup_bytes {labels : List (List Byte)} (h : labels.Nodup) :
    Standards.Sp800227.RecommendedSeparators (labels.map cslibToStdBits) :=
  h.map cslibToStdBits_injective

/-- Exact ML-KEM-768 and ML-KEM-1024 parameter and wire-size agreement between
`CslibFrontier` (`MLKEMAdapter.lean`) and `Standards.Sp800227.ML_KEM` (SP 800-227 Section 5.1.3):
`(k, η₁, η₂, du, dv)`, `Nek` (`1184`, `1568`), `Nct` (`1088`, `1568`), `Nss` (`32`), and `Nseed`
(`64 = 32 + 32`) all match identically, while `MLKEMAdapter` stores the compact 64-byte `(d, z)`
seed as `dk` whereas `Standards.Sp800227.ML_KEM.DK` is the expanded `768 * k + 96`-byte key
(`2400` / `3168` bytes). -/
theorem mlkem_param_sizes_equiv_sp800227 :
    (mlkem768.k = Standards.Fips203.ML_KEM_768.k ∧
      mlkem768.η₁ = Standards.Fips203.ML_KEM_768.η₁ ∧
      mlkem768.η₂ = Standards.Fips203.ML_KEM_768.η₂ ∧
      mlkem768.du = Standards.Fips203.ML_KEM_768.du ∧
      mlkem768.dv = Standards.Fips203.ML_KEM_768.dv ∧
      mlkem768ByteSizes.nEK = 384 * Standards.Fips203.ML_KEM_768.k + 32 ∧
      mlkem768ByteSizes.nCT =
        32 * (Standards.Fips203.ML_KEM_768.du * Standards.Fips203.ML_KEM_768.k +
          Standards.Fips203.ML_KEM_768.dv) ∧
      mlkem768ByteSizes.nSS = 32 ∧
      mlkem768ByteSizes.nSeed = 32 + 32 ∧
      mlkem768ByteSizes.nDK = 64 ∧
      768 * Standards.Fips203.ML_KEM_768.k + 96 = 2400) ∧
    (mlkem1024.k = Standards.Fips203.ML_KEM_1024.k ∧
      mlkem1024.η₁ = Standards.Fips203.ML_KEM_1024.η₁ ∧
      mlkem1024.η₂ = Standards.Fips203.ML_KEM_1024.η₂ ∧
      mlkem1024.du = Standards.Fips203.ML_KEM_1024.du ∧
      mlkem1024.dv = Standards.Fips203.ML_KEM_1024.dv ∧
      mlkem1024ByteSizes.nEK = 384 * Standards.Fips203.ML_KEM_1024.k + 32 ∧
      mlkem1024ByteSizes.nCT =
        32 * (Standards.Fips203.ML_KEM_1024.du * Standards.Fips203.ML_KEM_1024.k +
          Standards.Fips203.ML_KEM_1024.dv) ∧
      mlkem1024ByteSizes.nSS = 32 ∧
      mlkem1024ByteSizes.nSeed = 32 + 32 ∧
      mlkem1024ByteSizes.nDK = 64 ∧
      768 * Standards.Fips203.ML_KEM_1024.k + 96 = 3168) := by
  decide

set_option exponentiation.threshold 512 in
/-- NIST P-256 and P-384 curve parameter and SP 800-227 Section 5.1.1 (`ECDH_KEM` /
`Sp80056a.table24`) membership agreement: primes `p`, subgroup orders `n`, and coordinate/wire
sizes (`32`/`65` and `48`/`97`) match identically, with SP 800-56A security strengths `128` and
`192`. (X25519 is outside SP 800-56A `table24`.) -/
theorem p256_p384_in_sp800227_ecdh_table24 :
    ((⟨.prime Standards.Sp800186.P256.p, Standards.Sp800186.P256⟩, 128) ∈
        Standards.Sp80056a.table24) ∧
    ((⟨.prime Standards.Sp800186.P384.p, Standards.Sp800186.P384⟩, 192) ∈
        Standards.Sp80056a.table24) ∧
    P256.p256P = Standards.Sp800186.P256.p ∧
    P256.p256N = Standards.Sp800186.P256.n ∧
    P384.p384P = Standards.Sp800186.P384.p ∧
    P384.p384N = Standards.Sp800186.P384.n ∧
    p256Sizes = ⟨128, 65, 32⟩ ∧
    p384Sizes = ⟨48, 97, 48⟩ ∧
    x25519Sizes = ⟨32, 32, 32⟩ := by
  refine ⟨by simp [Standards.Sp80056a.table24], by simp [Standards.Sp80056a.table24],
    by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- `Standards.Sp800227.Composite.Choice` backed directly by `Standards.Sp800227.KeyCombine` with
`Standards.Sp80056c.SHA3_256` and `c2priBitEncode`, projecting the 256-bit digest back to
`Standards.Bytes`. -/
@[reducible] def c2priKeyCombineChoice {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (label : List Byte) :
    Composite.Choice (componentKEMToStd kemPQ encDet) (nominalGroupToStdKEM groupT) where
  chosen _ := True
  K _ := Standards.Bytes
  KeyCombine _ k₁ k₂ c₁ c₂ ek₁ ek₂ :=
    (fun v => (Standards.bytesOfBitsMsb v).toList) <$>
      Standards.Sp800227.KeyCombine Standards.Sp80056c.SHA3_256 c2priBitEncode
        (cslibToStdBits k₁) (cslibToStdBits k₂)
        (cslibToStdBits c₁) (cslibToStdBits c₂)
        (cslibToStdBits ek₁) (cslibToStdBits ek₂)
        (cslibToStdBits label)

/-- Shared end-to-end equivalence bridge for all three concrete CFRG `CG` profiles: conditioned on
`SHAKE256` seed expansion and matching component ciphertext lengths, `cgByteKEM.decaps` agrees
byte-for-byte with `Standards.Sp800227.Composite.kem` using `Standards.Sp800227.KeyCombine`
(`SHA3_256`, `c2priBitEncode`). -/
theorem concreteCG_decaps_equiv_composite_keyCombine {Elem Scalar : Type}
    (hSha3 : SHA3256BytesEquiv)
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = pqSizes.nCT) (hCTTrad : ctTrad.length = grpSizes.nElem) :
    let C := c2priKeyCombineChoice kemPQ encDet groupT label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption (((cgByteKEM kemPQ pqSizes groupT grpSizes 32
        (fun s => Keccak.shake256 s (pqSizes.nSeed + grpSizes.nSeed))
        Keccak.sha3256 label sampleSeed).decaps dk (ctPQ ++ ctTrad)).map cslibBytesToStd) := by
  dsimp only
  have hstep := cgByteKEM_decaps_equiv_composite kemPQ encDet pqSizes groupT grpSizes 32
    (fun s => Keccak.shake256 s (pqSizes.nSeed + grpSizes.nSeed)) Keccak.sha3256 label
    sampleSeed hprg hCTPQ hCTTrad
  rw [← result_ofOption_map, ← hstep]
  simp only [Composite.kem, Composite.KeyGen, Composite.Decaps, c2priKeyCombineChoice, cgChoice,
    ugChoice, componentKEMToStd, nominalGroupToStdKEM]
  cases kemPQ.deriveKeyPair s₁ with
  | none => rfl
  | some pq =>
    cases groupT.deriveKeyPair s₂ with
    | none => rfl
    | some grp =>
      simp only [Option.map_some, result_ofOption_some, pure_bind]
      cases hPQDec : kemPQ.decaps pq.2 ctPQ with
      | none => rfl
      | some ss₁ =>
        cases hDH : groupT.dhSharedSecret ctTrad grp.dk with
        | none => rfl
        | some ss₂ =>
          simp only [result_ofOption_some, pure_bind, QSFInput.toC2PRIInput]
          exact c2priCombiner_sha3256_equiv_keyCombine_projected hSha3
            ⟨ss₁, ss₂, ctTrad, grp.ek, label⟩ ctPQ pq.1

/-- **End-to-end concrete profile equivalence for `MLKEM768-P256`** (`Profiles.mlkem768P256KEM`):
wire-byte decapsulation agrees byte-for-byte with `Standards.Sp800227.Composite.kem` +
`Standards.Sp800227.KeyCombine` (`SHA3_256`, `c2priBitEncode`, `mlkem768P256Label`). -/
theorem mlkem768P256_decaps_equiv_composite_keyCombine (hSha3 : SHA3256BytesEquiv)
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : mlkem768P256ExpandSeed dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = 1088) (hCTTrad : ctTrad.length = 65) :
    let C := c2priKeyCombineChoice (mlkem768ComponentKEM expandMatrix) encDet
      p256NominalGroup mlkem768P256Label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption
        (((mlkem768P256KEM expandMatrix).decaps dk (ctPQ ++ ctTrad)).map cslibBytesToStd) :=
  concreteCG_decaps_equiv_composite_keyCombine hSha3 (mlkem768ComponentKEM expandMatrix) encDet
    mlkem768ByteSizes p256NominalGroup p256Sizes mlkem768P256Label (FixedBytes.sampleList 32)
    hprg hCTPQ hCTTrad

/-- **End-to-end concrete profile equivalence for `MLKEM768-X25519` / X-Wing**
(`Profiles.mlkem768X25519KEM`): wire-byte decapsulation agrees byte-for-byte with
`Standards.Sp800227.Composite.kem` + `Standards.Sp800227.KeyCombine`
(`SHA3_256`, `c2priBitEncode`, `xWingLabel`). -/
theorem mlkem768X25519_decaps_equiv_composite_keyCombine (hSha3 : SHA3256BytesEquiv)
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : mlkem768X25519ExpandSeed dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = 1088) (hCTTrad : ctTrad.length = 32) :
    let C := c2priKeyCombineChoice (mlkem768ComponentKEM expandMatrix) encDet
      x25519NominalGroup xWingLabel
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption
        (((mlkem768X25519KEM expandMatrix).decaps dk (ctPQ ++ ctTrad)).map cslibBytesToStd) :=
  concreteCG_decaps_equiv_composite_keyCombine hSha3 (mlkem768ComponentKEM expandMatrix) encDet
    mlkem768ByteSizes x25519NominalGroup x25519Sizes xWingLabel (FixedBytes.sampleList 32)
    hprg hCTPQ hCTTrad

/-- **End-to-end concrete profile equivalence for `MLKEM1024-P384`** (`Profiles.mlkem1024P384KEM`):
wire-byte decapsulation agrees byte-for-byte with `Standards.Sp800227.Composite.kem` +
`Standards.Sp800227.KeyCombine` (`SHA3_256`, `c2priBitEncode`, `mlkem1024P384Label`). -/
theorem mlkem1024P384_decaps_equiv_composite_keyCombine (hSha3 : SHA3256BytesEquiv)
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q))
    (encDet : List Byte → Unit → Option (List Byte × List Byte))
    {dk s₁ s₂ ctPQ ctTrad : List Byte}
    (hprg : mlkem1024P384ExpandSeed dk = some (s₁, s₂))
    (hCTPQ : ctPQ.length = 1568) (hCTTrad : ctTrad.length = 97) :
    let C := c2priKeyCombineChoice (mlkem1024ComponentKEM expandMatrix) encDet
      p384NominalGroup mlkem1024P384Label
    ((Composite.kem C).KeyGen (unitParam trivial) (s₁, s₂) >>= fun (_, dkFull) =>
      (Composite.kem C).Decaps (unitParam trivial) dkFull (ctPQ, ctTrad)) =
      Result.ofOption
        (((mlkem1024P384KEM expandMatrix).decaps dk (ctPQ ++ ctTrad)).map cslibBytesToStd) :=
  concreteCG_decaps_equiv_composite_keyCombine hSha3 (mlkem1024ComponentKEM expandMatrix) encDet
    mlkem1024ByteSizes p384NominalGroup p384Sizes mlkem1024P384Label (FixedBytes.sampleList 32)
    hprg hCTPQ hCTTrad

/-! ## Section 7: Non-Vacuity Witnesses -/

section NonVacuity

private noncomputable def toyKEM : ExplicitCoinKEM Bool Bool Bool Bool Bool Bool where
  keyGen r := (r, r)
  encaps _ s := (s, s)
  decaps _ c := some c
  sampleR := ProbComp.uniform Bool
  sampleS := ProbComp.uniform Bool

private def toySym : ExplicitCoinSym Bool Bool Bool Bool where
  enc k m s := k ^^ m ^^ s
  dec k c := some (k ^^ c)
  sampleS := pure false

private theorem toyKEM_fullR (r : Bool) : r ∈ (ProbComp.eval toyKEM.sampleR).support := by
  simp only [toyKEM, ProbComp.eval_uniform, PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem toyKEM_fullS (s : Bool) : s ∈ (ProbComp.eval toyKEM.sampleS).support :=
  toyKEM_fullR s

/-- Non-vacuity witness for `kem_correct_iff_std_correctness`, `kemdem_correct_iff_figure7`,
`qsfHybridKEM_decaps_equiv`, `naiveHybridKEM_decaps_equiv_keysOnly`, and
`ind_cca_challenge_resubmit_design_diff`. -/
example :
    toyKEM.toCslib.Correct ∧
    (∀ r s, Standards.Sp800227.correctness toyKEM.toStd () r s = pure (s, s)) ∧
    Standards.Sp800227.Figure7.run toyKEM.toStd () toySym.toStd true false true false = pure true ∧
    (Composite.kem (qsfChoice toyKEM toyKEM (fun inp => inp.ssPQ ^^ inp.ssTrad) ())).Decaps
        (unitParam trivial) (toStdDK ⟨false, true, false, true⟩) (toStdCT ⟨true, false⟩) =
      Result.ofOption
        ((qsfHybridKEM toyKEM.toCslib toyKEM.toCslib (fun inp => inp.ssPQ ^^ inp.ssTrad) ()).decaps
          ⟨false, true, false, true⟩ ⟨true, false⟩) ∧
    (Composite.kem (Composite.Choice.keysOnly (π₁ := toyKEM.toStd) (π₂ := toyKEM.toStd)
        (fun _ => True) (fun _ k₁ k₂ => pure (k₁ ^^ k₂)))).Decaps
        (unitParam trivial) (toStdDK ⟨false, true, false, true⟩) (toStdCT ⟨true, false⟩) =
      pure true ∧
    (let E₂m : ExplicitCoinKEM Bool Bool (MalleableTagCT Bool) Bool Bool Bool := {
        keyGen := toyKEM.keyGen
        encaps := fun pk s => let ck := toyKEM.encaps pk s; (⟨ck.1, false⟩, ck.2)
        decaps := fun sk ct => toyKEM.decaps sk ct.core
        sampleR := toyKEM.sampleR
        sampleS := toyKEM.sampleS
      }
      let C := Composite.kem (Composite.Choice.keysOnly (π₁ := toyKEM.toStd) (π₂ := E₂m.toStd)
        (fun _ => True) (fun _ k₁ k₂ => pure (k₁ ^^ k₂)))
      Standards.Sp800227.IND_CCA C (unitParam trivial)
        (fun _ (c₁, c₂) kChal O => do
          let kReal ← O (c₁, ⟨c₂.core, !c₂.tag⟩)
          return decide (kReal ≠ kChal))
        (false, false) (true, false) false true = pure true) := by
  have hStd : ∀ r s, Standards.Sp800227.correctness toyKEM.toStd () r s = pure (s, s) := by
    intro r s
    rfl
  exact ⟨(kem_correct_iff_std_correctness toyKEM toyKEM_fullR toyKEM_fullS).mpr hStd,
    hStd, rfl,
    qsfHybridKEM_decaps_equiv toyKEM toyKEM (fun inp => inp.ssPQ ^^ inp.ssTrad) () _ _,
    rfl,
    naiveHybridKEM_malleable_breaks_std_ind_cca toyKEM toyKEM (· ^^ ·)
      false false true false rfl rfl (by decide) true⟩

/-- Non-vacuity witness for `concreteProfileLabels_satisfy_recommendedSeparators`,
`mlkem_param_sizes_equiv_sp800227`, `p256_p384_in_sp800227_ecdh_table24`,
`c2priBitEncode_not_injective_in_ctPQ_ekPQ`, and `universalCombiner_ne_oneStepKDM_preimage`. -/
example :
    Standards.Sp800227.RecommendedSeparators
      ([ConcreteHybridProfile.mlkem768P256, .mlkem768X25519, .mlkem1024P384].map
        fun p => cslibToStdBits p.label) ∧
    ¬ Function.Injective c2priBitEncode ∧
    ([cslibToStdBits xWingLabel].flatten ≠
      Standards.Sp80056c.bits [0, 0, 0, 1] ++ [cslibToStdBits xWingLabel].flatten) ∧
    (mlkem768P256ExpandSeed (List.replicate 32 0x00)).isSome ∧
    (mlkem768X25519ExpandSeed (List.replicate 32 0x00)).isSome ∧
    (mlkem1024P384ExpandSeed (List.replicate 32 0x00)).isSome := by
  refine ⟨concreteProfileLabels_satisfy_recommendedSeparators,
    c2priBitEncode_not_injective_in_ctPQ_ekPQ.1,
    universalCombiner_ne_oneStepKDM_preimage _,
    ?_, ?_, ?_⟩ <;>
  · rw [Option.isSome_iff_ne_none]
    simp [mlkem768P256ExpandSeed, mlkem768X25519ExpandSeed, mlkem1024P384ExpandSeed]

/-- Non-vacuity witness for `bytesOfBitsMsb_sha3_256_hash_eq_fips202` and `regroup_bitsOfBytesMsb`
on `xWingLabel`. -/
example :
    Standards.Sp80056c.regroup (cslibToStdBits xWingLabel) =
      Standards.bitsOfBytesLsb (cslibBytesToStd xWingLabel) ∧
    Standards.bytesOfBitsMsb
        (Standards.Sp80056c.SHA3_256.hash (cslibToStdBits xWingLabel)
          (by simp [Standards.Sp80056c.SHA3_256])) =
      Standards.bytesOfBitsLsb
        (Standards.Fips202.SHA3_256 (Standards.bitsOfBytesLsb (cslibBytesToStd xWingLabel))) :=
  ⟨regroup_bitsOfBytesMsb _, bytesOfBitsMsb_sha3_256_hash_eq_fips202 _⟩

end NonVacuity

end SpecEquiv.Sp800227HybridKems
