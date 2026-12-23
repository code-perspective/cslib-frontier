/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Languages.Probabilistic.UntilBad.PlantedQuery
import CslibFrontier.Tactic.UniformRelabel

/-!
# Pre-Compromise and Idealized Offline-Oracle Security of OPAQUE

This module proves the unconditional pre-compromise hiding, independent per-user secret isolation,
and idealized input-less offline-oracle bounds of the OPAQUE-3DH protocol
([BourdrezKrawczykLewiWood2025], Sections 1, 5.2.1, 6.2.1, and 10.11; background in
[JareckiKrawczykXu2018], locator not verified), directly consuming the merged RFC 9497 OPRF
uniformity and obliviousness theorems (`RFC9497.blind_uniform_nonzero` and
`RFC9497.blind_distrib_eq_of_ne_zero`):

1. **Pre-compromise password hiding (`registrationRequestLaw_uniform_nonzero`,
   `registrationRequestLaw_distrib_eq_of_ne_zero`, `ke1Law_uniform_nonzero`,
   `ke1Law_distrib_eq_of_ne_zero`):** under uniform unit blinding scalar `r ← (ZMod q)ˣ`, uniform
   client nonce, and uniform ephemeral scalar `x_c ← (ZMod q)ˣ`, both `RegistrationRequest` and
   `KE1` are statistically independent of the client's password `pw` whenever `p.oprfH1 pw ≠ 0`.
2. **Coordinate independence of independent per-user secrets (`cross_user_compromise_isolation`):**
   when per-user `(oprfKey, envNonce)` pairs are drawn independently and uniformly as a function
   `CredId → UserSecrets q Nonce`, any view of a subset `S` of users (`uid₂ ∉ S`) is statistically
   independent of user `uid₂`'s `(oprfKey, envNonce)` and pushed-forward `RegistrationRecord`.
3. **Idealized input-less offline-oracle dictionary bounds
   (`opaque_idealOfflineOracle_dictionary_bound`, `opaque_idealOfflineOracle_recovery_bound`):**
   an idealized intermediate step modeling adaptive `Q`-query black-box access to
   `offlineVerifyRecord` without giving the adversary `regOut.record`, proving a `Q / |D|` hit
   bound (and `(Q + 1) / |D|` recovery bound with an additional unverified final guess) via
   `ProbOracleComp.toOuterMeasure_bad_le_sum_planted`.

## Scope

Pre-compromise hiding (`registrationRequestLaw_*`, `ke1Law_*`) and coordinate independence
(`cross_user_compromise_isolation`) are unconditional information-theoretic theorems; the
idealized offline-oracle bounds (`opaque_idealOfflineOracle_dictionary_bound`,
`opaque_idealOfflineOracle_recovery_bound`) are exact black-box query bounds conditioned on
finite-dictionary envelope-tag collision-freeness (`Set.InjOn` of `expectedEnvelopeTag` on `D`):
* `opaque_idealOfflineOracle_dictionary_bound` and `opaque_idealOfflineOracle_recovery_bound` are
  idealized input-less oracle steps (fixing arbitrary constants `(oprfKey, envNonce)`, giving the
  adversary black-box access only to `offlineVerifyRecord` without exposing `regOut.record`, and
  requiring `expectedEnvelopeTag` to be injective on the finite dictionary `D`, which is
  satisfiable by compressing MACs (when `|D| ≤ |Tag|`) without global MAC injectivity). Full
  computational / random-oracle-model salted post-compromise security against adversaries inspecting
  raw compromised records remains open (`#18437`).
* `cross_user_compromise_isolation` proves coordinate independence for independently sampled
  per-user `(oprfKey, envNonce)` pairs rather than analyzing `ServerSetup.oprfSeed` derivation; in
  RFC 9807's single-seed deployment (`oprf_seed`, Section 10.11, "Password Salt and Storage
  Implications"), compromising `oprf_seed` compromises all derived per-user OPRF keys.
* Computational PRF/ROM reductions for KDF/MAC/3DH remain outside this module.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law`: honest client first-message distributions.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.UserSecrets`: per-user `(oprfKey, envNonce)` secret pair.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineSpec`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineOracle`: idealized black-box offline verification
  oracle interface.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw_distrib_eq_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law_distrib_eq_of_ne_zero`: exact uniformity and
  unconditional password hiding of `RegistrationRequest` and `KE1`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.cross_user_compromise_isolation`: coordinate independence for
  independently sampled per-user `(oprfKey, envNonce)` secrets.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_idealOfflineOracle_dictionary_bound`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_idealOfflineOracle_recovery_bound`: idealized
  input-less black-box offline-oracle `Q / |D|` and `(Q + 1) / |D|` dictionary bounds.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Sections 1, 5.2.1, 6.2.1, and 10.11.
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

open Cslib.Crypto.Protocols.OPRF
open Cslib.Probability
open scoped ENNReal

section PreCompromise

variable {q : ℕ} {G PW CredId Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-! ### Pre-compromise password hiding of `RegistrationRequest` and `KE1` -/

/-- Distribution of `createRegistrationRequest p pw r` under a uniform unit blind
`r ← (ZMod q)ˣ`. -/
@[expose] noncomputable def registrationRequestLaw [NeZero q] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    PMF (Option (RegistrationRequest G)) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).map (createRegistrationRequest p pw)

/-- Distribution of the wire message `KE1` emitted by `generateKE1` under independent uniform
blinding unit `r ← (ZMod q)ˣ`, uniform `clientNonce ← Nonce`, and uniform ephemeral key scalar
`clientEphSk ← (ZMod q)ˣ`. -/
@[expose] noncomputable def ke1Law [NeZero q] [DecidableEq G] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    PMF (Option (KE1 G Nonce)) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
    (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun clientEphSk =>
        (generateKE1 p pw r clientNonce clientEphSk).map KE1Result.ke1

/-- **Exact uniformity of `RegistrationRequest` over `G \ {0}`:** directly consuming
`RFC9497.blind_uniform_nonzero`, when `Fintype.card G = q` (`q` prime) and `p.oprfH1 pw ≠ 0`,
`registrationRequestLaw p pw` is uniform over nonzero group elements wrapped in `some`. -/
theorem registrationRequestLaw_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    {pw : PW} (hpw : p.oprfH1 pw ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨p.oprfH1 pw, hpw⟩⟩
    registrationRequestLaw p pw =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y => some ⟨y.val⟩ := by
  intro _
  have hcomp : createRegistrationRequest p pw =
      Option.map RegistrationRequest.mk ∘ RFC9497.blind p.oprfH1 pw := rfl
  rw [registrationRequestLaw, hcomp, ← PMF.map_comp,
    RFC9497.blind_uniform_nonzero hcard p.oprfH1 hpw, PMF.map_comp]
  rfl

/-- **Pre-compromise registration password hiding ([BourdrezKrawczykLewiWood2025], Section 10.11):**
directly consuming `RFC9497.blind_distrib_eq_of_ne_zero`, any two passwords `pw₁, pw₂` with
`p.oprfH1 pw₁ ≠ 0` and `p.oprfH1 pw₂ ≠ 0` induce identical `RegistrationRequest` distributions. -/
theorem registrationRequestLaw_distrib_eq_of_ne_zero [Fact q.Prime] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (hg : Function.Surjective fun c : ZMod q => c • p.envelope.generator)
    {pw₁ pw₂ : PW} (hpw₁ : p.oprfH1 pw₁ ≠ 0) (hpw₂ : p.oprfH1 pw₂ ≠ 0) :
    registrationRequestLaw p pw₁ = registrationRequestLaw p pw₂ := by
  have hcomp (pw : PW) : createRegistrationRequest p pw =
      Option.map RegistrationRequest.mk ∘ RFC9497.blind p.oprfH1 pw := rfl
  rw [registrationRequestLaw, registrationRequestLaw, hcomp pw₁, hcomp pw₂,
    ← PMF.map_comp, ← PMF.map_comp,
    RFC9497.blind_distrib_eq_of_ne_zero hg p.oprfH1 hpw₁ hpw₂]

private theorem ke1Law_eq_bind [NeZero q] [DecidableEq G] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    ke1Law p pw =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map (RFC9497.blind p.oprfH1 pw)).bind fun b? =>
        (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
          (PMF.uniformOfFintype (ZMod q)ˣ).map fun clientEphSk =>
            b?.map fun b => ⟨⟨b⟩, ⟨clientNonce, clientEphSk • p.envelope.generator⟩⟩ := by
  simp only [ke1Law, PMF.bind_map, generateKE1, Option.map_map]
  rfl

/-- **Exact uniformity of `KE1` over `(G \ {0}) × Nonce × (G \ {0})`:** directly via
`RFC9497.blind_uniform_nonzero` and prime-order scalar-action bijectivity, whenever
`p.oprfH1 pw ≠ 0` and `p.envelope.generator ≠ 0`, `ke1Law p pw` is distributed as three independent
uniform draws `(blinded, clientNonce, clientEphPk)` on `(G \ {0}) × Nonce × (G \ {0})`. -/
theorem ke1Law_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype Nonce] [Nonempty Nonce]
    (hcard : Fintype.card G = q) (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    {pw : PW} (hpw : p.oprfH1 pw ≠ 0) (hg : p.envelope.generator ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨p.envelope.generator, hg⟩⟩
    ke1Law p pw =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).bind fun y₁ =>
        (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
          (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y₂ =>
            some ⟨⟨y₁.val⟩, ⟨clientNonce, y₂.val⟩⟩ := by
  intro _
  let eG : (ZMod q)ˣ ≃ {y : G // y ≠ 0} :=
    Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hcard hg)
  rw [ke1Law_eq_bind, RFC9497.blind_uniform_nonzero hcard p.oprfH1 hpw, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun y₁ =>
    congrArg (PMF.bind _) (funext fun clientNonce => ?_))
  relabel_uniform eG with clientEphSk

/-- **Pre-compromise `KE1` password hiding ([BourdrezKrawczykLewiWood2025], Sections 6.2.1 and
10.11):** directly consuming `RFC9497.blind_distrib_eq_of_ne_zero`, any two passwords `pw₁, pw₂`
with nonzero `p.oprfH1 pw₁` and `p.oprfH1 pw₂` induce the exact same `KE1` distribution under
uniform `r, clientEphSk ← (ZMod q)ˣ` and `clientNonce ← Nonce`. -/
theorem ke1Law_distrib_eq_of_ne_zero [Fact q.Prime] [DecidableEq G]
    [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (hg : Function.Surjective fun c : ZMod q => c • p.envelope.generator)
    {pw₁ pw₂ : PW} (hpw₁ : p.oprfH1 pw₁ ≠ 0) (hpw₂ : p.oprfH1 pw₂ ≠ 0) :
    ke1Law p pw₁ = ke1Law p pw₂ := by
  rw [ke1Law_eq_bind, ke1Law_eq_bind, RFC9497.blind_distrib_eq_of_ne_zero hg p.oprfH1 hpw₁ hpw₂]

end PreCompromise

/-! ### Independent per-user secret isolation (RFC 9807, Section 10.11) -/

section CrossUserIsolation

/-- Per-user independent secret material: unit OPRF key `oprfKey : (ZMod q)ˣ` and envelope salt
`envNonce : Nonce`. -/
@[ext] structure UserSecrets (q : ℕ) (Nonce : Type) where
  /-- Per-user nonzero OPRF key scalar. -/
  oprfKey : (ZMod q)ˣ
  /-- Per-user random envelope nonce. -/
  envNonce : Nonce
  deriving DecidableEq

instance {q : ℕ} {Nonce : Type} [NeZero q] [Fintype Nonce] : Fintype (UserSecrets q Nonce) :=
  Fintype.ofEquiv ((ZMod q)ˣ × Nonce)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun u => (u.oprfKey, u.envNonce),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance {q : ℕ} {Nonce : Type} [Nonempty Nonce] : Nonempty (UserSecrets q Nonce) :=
  ⟨⟨1, Classical.arbitrary Nonce⟩⟩

/-- **Coordinate independence for independently sampled per-user `(oprfKey, envNonce)` secrets
(motivation in [BourdrezKrawczykLewiWood2025], Section 10.11, "Password Salt and Storage
Implications"):** when per-user `(oprfKey, envNonce)` pairs are drawn independently and uniformly as
`f : CredId → UserSecrets q Nonce`, any function `compromisedView` of `f` restricted to a subset
`S : Finset CredId` with `uid₂ ∉ S` is statistically independent of user `uid₂`'s uniform draw
`s₂ = f uid₂` and its pushed-forward `idealRegistrationOutput` record. This is a pure
coordinate-independence lemma on independent per-user secrets (it does not model `ServerSetup`'s
single-seed `oprf_seed` derivation; per RFC 9807, Section 10.11, compromising a shared `oprf_seed`
compromises every user's derived OPRF key). -/
theorem cross_user_compromise_isolation {q : ℕ} {G PW CredId Nonce Mask Key Tag Id View : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [NeZero q] [Fintype CredId] [DecidableEq CredId] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (serverPk : G) (serverId? : Option Id) (clientIdOf : CredId → Option Id) (pwOf : CredId → PW)
    (S : Finset CredId) {uid₂ : CredId} (hnotmem : uid₂ ∉ S)
    (compromisedView : ({u : CredId // u ∈ S} → UserSecrets q Nonce) → View) :
    (PMF.uniformOfFintype (CredId → UserSecrets q Nonce)).map (fun f =>
        let s₂ := f uid₂
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => f u.val), s₂, reg₂.record)) =
      ((PMF.uniformOfFintype ({u : CredId // u ∈ S} → UserSecrets q Nonce)).map
          compromisedView).bind fun view =>
        (PMF.uniformOfFintype (UserSecrets q Nonce)).map fun s₂ =>
          let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
            serverId? (clientIdOf uid₂) s₂.envNonce
          (view, s₂, reg₂.record) := by
  let emb : Option {u : CredId // u ∈ S} ↪ CredId :=
    ⟨fun o => match o with | none => uid₂ | some u => u.val, by
      intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some u =>
          dsimp only at h
          exact absurd (h ▸ u.property) hnotmem
      | some u =>
        cases b with
        | none =>
          dsimp only at h
          exact absurd (h.symm ▸ u.property) hnotmem
        | some v =>
          dsimp only at h
          exact congrArg some (Subtype.ext h)⟩
  let e : ({u : CredId // u ∈ S} → UserSecrets q Nonce) × UserSecrets q Nonce ≃
      (Option {u : CredId // u ∈ S} → UserSecrets q Nonce) := {
    toFun := fun pair o => match o with | none => pair.2 | some u => pair.1 u
    invFun := fun g => (fun u => g (some u), g none)
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun g => funext fun o => by cases o <;> rfl
  }
  have hcomp :
      (fun f : CredId → UserSecrets q Nonce =>
        let s₂ := f uid₂
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => f u.val), s₂, reg₂.record)) =
      (fun g : Option {u : CredId // u ∈ S} → UserSecrets q Nonce =>
        let s₂ := g none
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => g (some u)), s₂, reg₂.record)) ∘ (fun f i => f (emb i)) := by
    funext f
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding emb,
    ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.uniformOfFintype_prod,
    PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]

end CrossUserIsolation

/-! ### Idealized input-less offline-oracle dictionary-guessing bounds (`Q / |D|`) -/

section OfflineDictionary

variable {PW : Type}

/-- Oracle specification for idealized black-box offline password verification: each query supplies
a candidate password `pwGuess : PW` and receives a Boolean verdict. -/
abbrev offlineSpec (PW : Type) : PW → Type := fun _ => Bool

/-- Stateful offline verification oracle wrapping a deterministic verifier `verify : PW → Bool`
while recording in its Boolean state whether any query has succeeded. -/
@[expose] noncomputable def offlineOracle (verify : PW → Bool) (g : PW) (hit : Bool) :
    PMF (Bool × Bool) :=
  let ok := verify g
  PMF.pure (ok, hit || ok)

private theorem uniform_offlineOracle_hit_le {Tag α : Type}
    (D : Finset PW) (hD : D.Nonempty) (tagOf : PW → Tag) (hInj : Set.InjOn tagOf (D : Set PW))
    (verifyOf : PW → PW → Bool)
    (hfalse : ∀ pw ∈ D, ∀ g, tagOf g ≠ tagOf pw → verifyOf pw g = false)
    (A : ProbOracleComp (offlineSpec PW) α) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      (ProbOracleComp.runWith (offlineOracle (verifyOf pw)) A false).map Prod.snd) true ≤
      (Q : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  classical
  let d₀ : PW := hD.choose
  let runOf (pw : PW) := ProbOracleComp.runWith (offlineOracle (verifyOf pw)) A false
  let sim : (g : PW) → StateT Unit PMF Bool := fun _ _ => PMF.pure (false, ())
  let μ (j : ℕ) := ProbOracleComp.runWith
    (ProbOracleComp.plantedHandler sim (fun _ => true) id d₀ (fun _ => false))
    A (ProbOracleComp.PlantedOracleState.init j d₀ ())
  let win (x : α × ProbOracleComp.PlantedOracleState PW Unit) (pw : PW) : ℝ≥0∞ :=
    PMF.pure (x.2.planted.hasCaptured && decide (tagOf x.2.planted.candidate = tagOf pw)) true
  have hpwLe (pw : PW) (hpw : pw ∈ D) :
      ((runOf pw).map Prod.snd) true ≤ ∑ j ∈ Finset.range Q, ∑' x, μ j x * win x pw := by
    have hmap : ((runOf pw).map Prod.snd) true = (runOf pw).toOuterMeasure {x | x.2 = true} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      exact tsum_congr fun x => by by_cases hx : x.2 = true <;> simp [hx]
    rw [hmap]
    simpa only [PMF.bind_apply, win] using ProbOracleComp.toOuterMeasure_bad_le_sum_planted
      (badHandler := offlineOracle (verifyOf pw)) (bad := fun b => b = true)
      (embed := fun _ : Unit => false) (hembed := fun _ => by simp)
      sim (fun g _ => decide (tagOf g = tagOf pw)) id d₀ (fun _ => false)
      (fun c _ => decide (tagOf c = tagOf pw))
      (fun g _ hbad => by
        simp [offlineOracle, sim, hfalse pw hpw g (of_decide_eq_false hbad)])
      (fun _ _ h => h) hQ ()
  rw [PMF.bind_apply]
  calc
    ∑' pw, PMF.uniformOfFinset D hD pw * ((runOf pw).map Prod.snd) true
      ≤ ∑' pw, PMF.uniformOfFinset D hD pw * ∑ j ∈ Finset.range Q, ∑' x, μ j x * win x pw :=
        tsum_le_tsum fun pw => by
          by_cases hpw : pw ∈ D
          · exact mul_le_mul_of_nonneg_left (hpwLe pw hpw) zero_le
          · simp [PMF.uniformOfFinset_apply, hpw]
    _ = ∑ j ∈ Finset.range Q, ∑' x, μ j x * ∑' pw, PMF.uniformOfFinset D hD pw * win x pw := by
        simp_rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun x => tsum_congr fun pw => by ring
    _ ≤ ∑ j ∈ Finset.range Q, ∑' x, μ j x * (D.card : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => tsum_le_tsum fun x =>
          mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hex : ∃ pw₀ ∈ D, tagOf x.2.planted.candidate = tagOf pw₀
        · obtain ⟨pw₀, hpw₀, htag₀⟩ := hex
          rw [tsum_eq_single pw₀ fun pw hne => by
            by_cases hmem : pw ∈ D
            · simp [win, htag₀, show tagOf pw₀ ≠ tagOf pw from fun h => hne (hInj hmem hpw₀ h.symm)]
            · simp [PMF.uniformOfFinset_apply, hmem]]
          exact (mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le).trans
            (by simp [PMF.uniformOfFinset_apply, hpw₀])
        · push Not at hex
          have hzero (pw : PW) : PMF.uniformOfFinset D hD pw * win x pw = 0 := by
            by_cases hmem : pw ∈ D
            · simp [win, hex pw hmem]
            · simp [PMF.uniformOfFinset_apply, hmem]
          simp_rw [hzero]
          simp
    _ = (Q : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
        simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]

/-- **Idealized input-less offline-oracle dictionary-guessing step (`Q / |D|`, an idealized step
toward [BourdrezKrawczykLewiWood2025], Sections 1 and 10.11, not a computational/ROM salted
post-compromise security proof):** for fixed `(oprfKey, envNonce)` and an input-less adaptive
probabilistic adversary `A : ProbOracleComp (offlineSpec PW) α` making at most `Q` black-box
queries (`A.IsQueryBounded Q`, private coins free) to `offlineVerifyRecord` without receiving
`regOut.record`, when `pw` is drawn uniformly from a nonempty finite dictionary `D` on which
`expectedEnvelopeTag` is collision-free (`Set.InjOn` on `D`, requiring neither global MAC
injectivity nor collision-freeness outside `D`), the probability of `offlineVerifyRecord`
returning `true` on any query is at most `Q / |D|`. Full computational/ROM post-compromise
resistance against adversaries inspecting raw compromised records remains open (`#18437`). -/
theorem opaque_idealOfflineOracle_dictionary_bound {q : ℕ}
    {G CredId Nonce Mask Key Tag Id α : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (oprfKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (D : Finset PW) (hD : D.Nonempty)
    (hTagInj : Set.InjOn
      (fun pw => expectedEnvelopeTag p.envelope
        (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
        serverPk envNonce serverId? clientId?)
      (D : Set PW))
    (A : ProbOracleComp (offlineSpec PW) α) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
        A false).map Prod.snd) true ≤ (Q : ℝ≥0∞) / (D.card : ℝ≥0∞) :=
  uniform_offlineOracle_hit_le D hD
    (fun pw => expectedEnvelopeTag p.envelope
      (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
      serverPk envNonce serverId? clientId?)
    hTagInj
    (fun pw => offlineVerifyRecord p oprfKey serverPk
      (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
      serverId? clientId?)
    (fun pw _ g hne => offlineVerifyRecord_eq_false_of_expectedTag_ne p oprfKey pw g serverPk
      serverId? clientId? envNonce hne)
    A hQ

private theorem runWith_offlineOracle_true {α : Type} (verify : PW → Bool)
    (A : ProbOracleComp (offlineSpec PW) α) :
    (ProbOracleComp.runWith (offlineOracle verify) A true).map Prod.snd = PMF.pure true := by
  induction A using ProbOracleComp.induction with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind, ih, PMF.bind_const]
  | query_bind g cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, offlineOracle,
      Bool.true_or, PMF.pure_bind, ih]

private theorem runWith_offlineOracle_recovery_le {Tag : Type} [DecidableEq PW] [DecidableEq Tag]
    (tagOf : PW → Tag) {pw : PW}
    {verify : PW → Bool} (hfalse : ∀ g, tagOf g ≠ tagOf pw → verify g = false)
    (A : ProbOracleComp (offlineSpec PW) PW) :
    ((ProbOracleComp.runWith (offlineOracle verify) A false).map fun r =>
        r.2 || decide (r.1 = pw)) true ≤
      ((ProbOracleComp.runWith (offlineOracle fun g => decide (tagOf g = tagOf pw))
        (A >>= fun pwOut => ProbOracleComp.query pwOut) false).map Prod.snd) true := by
  induction A using ProbOracleComp.induction with
  | pure pwOut =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Bool.false_or, pure_bind,
      ProbOracleComp.runWith_query, offlineOracle]
    by_cases hEq : pwOut = pw
    · subst hEq
      simp
    · simp [hEq]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, bind_assoc, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i) zero_le
  | query_bind g cont ih =>
    rw [bind_assoc, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
    simp only [offlineOracle, PMF.pure_bind]
    by_cases hgt : tagOf g = tagOf pw
    · simp only [hgt, decide_true, Bool.false_or, runWith_offlineOracle_true, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
    · simp only [hfalse g hgt, decide_eq_false hgt, Bool.false_or]
      exact ih false

/-- **Idealized input-less offline-oracle password-recovery step (`(Q + 1) / |D|`, an idealized
step toward [BourdrezKrawczykLewiWood2025], Sections 1 and 10.11, not a computational/ROM salted
post-compromise security proof):** in the same input-less black-box `offlineVerifyRecord` oracle
model as `opaque_idealOfflineOracle_dictionary_bound`, assuming `expectedEnvelopeTag` is
collision-free on the finite dictionary `D` (`Set.InjOn` on `D`), allowing an additional
unverified final password output `pwOut` after at most `Q` oracle checks yields probability at most
`(Q + 1) / |D|` of either `offlineVerifyRecord` returning `true` in a check or outputting
`pwOut = pw`. Full computational/ROM post-compromise resistance against adversaries inspecting raw
compromised records remains open (`#18437`). -/
theorem opaque_idealOfflineOracle_recovery_bound {q : ℕ}
    {G CredId Nonce Mask Key Tag Id : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [DecidableEq PW] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (oprfKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (D : Finset PW) (hD : D.Nonempty)
    (hTagInj : Set.InjOn
      (fun pw => expectedEnvelopeTag p.envelope
        (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
        serverPk envNonce serverId? clientId?)
      (D : Set PW))
    (A : ProbOracleComp (offlineSpec PW) PW) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
        A false).map fun r => r.2 || decide (r.1 = pw)) true ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  let tagFn (pw : PW) : Tag := expectedEnvelopeTag p.envelope
    (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw)))
    serverPk envNonce serverId? clientId?
  let A' : ProbOracleComp (offlineSpec PW) Bool := A >>= fun pwOut => ProbOracleComp.query pwOut
  have hQ' : A'.IsQueryBounded (Q + 1) :=
    hQ.bind fun pwOut =>
      OracleComp.IsCostBounded.liftBind (Sum.inr pwOut) Pure.pure 0 (fun b => .pure b 0)
  refine le_trans ?_ (uniform_offlineOracle_hit_le D hD tagFn hTagInj
    (fun pw g => decide (tagFn g = tagFn pw)) (fun _ _ _ hne => decide_eq_false hne) A' hQ')
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun pw => mul_le_mul_of_nonneg_left
    (runWith_offlineOracle_recovery_le tagFn (fun g hne =>
      offlineVerifyRecord_eq_false_of_expectedTag_ne p oprfKey pw g serverPk serverId? clientId?
        envNonce hne) A)
    zero_le

end OfflineDictionary

end Cslib.Crypto.Protocols.PAKE.OPAQUE
