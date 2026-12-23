/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Foundations for extended-nonce AEAD via subkey derivation

This module supplies the core definitions and shared lemmas for subkey-derivation nonce extension
over `Cslib.Crypto.NonceCipher`, leaving direct Turing-machine encodings and strict oracle-PPT
certificates to `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime` (while importing
`Cslib.Crypto.NonceCipher` from `CslibFrontier.Crypto.Computational.Encryption.NonceBased`):

1. **Concrete CPA and INT-CTXT advantages (`NonceCipher.cpaAdvantage`,
   `NonceCipher.intCtxtAdvantage`)** over the canonical typed CPA and single-forgery Attack Game
   9.3 experiments imported from `CslibFrontier.Crypto.Computational.Encryption.NonceBased`.
2. **Subkey-derivation nonce extension (`validNoncePair`, `extendNonceCipher`,
   `correct_extendNonceCipher`)**: derives `k' = kdf k n₁` and invokes `E` with `(k', n₂)`,
   preserving decryption correctness unconditionally.
3. **Adaptive distinct-prefix budgets (`PrefixBudgeted`)**: a pathwise inductive predicate bounding
   the number `q₁` of distinct prefixes `n₁` touched across oracle queries and terminal output,
   with constructors for query-bounded programs (`of_isQueryBounded`, `of_isQueryBounded_succ`) and
   fixed prefix sets (`of_queriesSatisfy_finset`, quantifying over reachable outputs in
   `OracleComp.support prog`).
4. **Discovery-order prefix slot lookup (`lookupSlot`)** and shared internal query-bound and
   simulation-transport helpers (`NonceExtension.Internal`).

## Main definitions

* `Cslib.Crypto.NonceCipher.cpaAdvantage`, `Cslib.Crypto.NonceCipher.intCtxtAdvantage`: concrete
  CPA and nonce-based ciphertext-integrity advantages.
* `Cslib.Crypto.Protocols.AEAD.validNoncePair`,
  `Cslib.Crypto.Protocols.AEAD.extendNonceCipher`: subkey-derivation nonce-extension construction.
* `Cslib.Crypto.Protocols.AEAD.cpaQueryPrefix`, `Cslib.Crypto.Protocols.AEAD.encQueryPrefix`,
  `Cslib.Crypto.Protocols.AEAD.forgeryPrefix`, `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted`:
  prefix extractors and adaptive distinct-prefix budget predicate.
* `Cslib.Crypto.Protocols.AEAD.lookupSlot`: discovery-order prefix slot lookup.

## Main results

* `Cslib.Crypto.Protocols.AEAD.correct_extendNonceCipher`: `extendNonceCipher` preserves
  decryption correctness.
* `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.mono`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.unsee`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded_succ`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_queriesSatisfy_finset`: monotonicity and
  constructors for `PrefixBudgeted`.
* `Cslib.Crypto.Protocols.AEAD.lookupSlot_lt`, `Cslib.Crypto.Protocols.AEAD.lookupSlot_inj`,
  `Cslib.Crypto.Protocols.AEAD.lookupSlot_snd_eq_lookup`,
  `Cslib.Crypto.Protocols.AEAD.lookupSlot_map_snd`: discovery-order slot invariants.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed pp. 201–202) and Section 9.5 (associated-data syntax,
  Definition 9.7, Attack Game 9.3, and Definition 9.8, printed pp. 378–379).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal

/-! ### 1. Concrete CPA and INT-CTXT advantages -/

namespace NonceCipher

section ConcreteGames

variable {K M D C N : Type}

/-- Concrete left-or-right chosen-plaintext distinguishing advantage of `adversary` against `E`
under key sampler `sampleKey`. -/
@[expose] noncomputable def cpaAdvantage [DecidableEq N] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary false))
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary true))

/-- Concrete nonce-based ciphertext-integrity forgery probability of `adversary` against `E`. -/
@[expose] noncomputable def intCtxtAdvantage [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ℝ≥0 :=
  Game.succProbability (ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary))

end ConcreteGames

end NonceCipher

/-! ### 2. Subkey-derivation nonce extension and adaptive distinct-prefix budgets -/

namespace Protocols.AEAD

section Construction

variable {K K' M D C N₁ N₂ : Type}

/-- Product nonce-validity predicate `validN₁ n.1 && validN₂ n.2` on split nonces `N₁ × N₂`. -/
@[expose] def validNoncePair (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n : N₁ × N₂) : Bool :=
  validN₁ n.1 && validN₂ n.2

/-- Evaluating `validNoncePair` on a pair `(n₁, n₂)`. -/
@[simp, scoped grind =]
theorem validNoncePair_apply (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n₁ : N₁) (n₂ : N₂) :
    validNoncePair validN₁ validN₂ (n₁, n₂) = (validN₁ n₁ && validN₂ n₂) := rfl

/-- Generic subkey-derivation nonce extension: derive a per-prefix subkey `kdf k n₁` and invoke
`E` with nonce suffix `n₂` (`(K, N₁ × N₂) ↦ E(kdf K N₁, M, D, N₂)`). -/
@[expose] def extendNonceCipher (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂) :
    NonceCipher K M D C (N₁ × N₂) where
  encrypt k m d n := E.encrypt (kdf k n.1) m d n.2
  decrypt k c d n := E.decrypt (kdf k n.1) c d n.2

/-- Encryption under `extendNonceCipher` derives the subkey from `n₁` and calls `E.encrypt`. -/
@[simp, scoped grind =]
theorem extendNonceCipher_encrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).encrypt k m d (n₁, n₂) = E.encrypt (kdf k n₁) m d n₂ := rfl

/-- Decryption under `extendNonceCipher` derives the subkey from `n₁` and calls `E.decrypt`. -/
@[simp, scoped grind =]
theorem extendNonceCipher_decrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (c : C) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).decrypt k c d (n₁, n₂) = E.decrypt (kdf k n₁) c d n₂ := rfl

/-- Subkey-derivation nonce extension preserves perfect decryption correctness unconditionally. -/
theorem correct_extendNonceCipher {kdf : K → N₁ → K'} {E : NonceCipher K' M D C N₂}
    (hE : E.Correct) : (extendNonceCipher kdf E).Correct :=
  fun k m d ⟨n₁, n₂⟩ => hE (kdf k n₁) m d n₂

/-- Extract the prefix `n₁` from an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
@[expose] def cpaQueryPrefix (q : MessagePair M × D × (N₁ × N₂)) : N₁ :=
  match q with
  | (_, _, (n₁, _)) => n₁

/-- Evaluating `cpaQueryPrefix` on `(pair, d, (n₁, n₂))`. -/
@[simp, scoped grind =]
theorem cpaQueryPrefix_apply (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    cpaQueryPrefix (pair, d, (n₁, n₂)) = n₁ := rfl

/-- Extract the prefix `n₁` from an extended-nonce INT-CTXT encryption query. -/
@[expose] def encQueryPrefix (q : NonceCipher.EncQuery M D (N₁ × N₂)) : N₁ := q.nonce.1

/-- Evaluating `encQueryPrefix` on `⟨m, d, (n₁, n₂)⟩`. -/
@[simp, scoped grind =]
theorem encQueryPrefix_apply (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    encQueryPrefix ⟨m, d, (n₁, n₂)⟩ = n₁ := rfl

/-- Extract the prefix `n₁` from an optional candidate forgery. -/
@[expose] def forgeryPrefix (opt : Option (NonceCipher.Forgery C D (N₁ × N₂))) : Option N₁ :=
  opt.map fun f => f.nonce.1

/-- An absent forgery (`none`) carries no prefix. -/
@[simp, scoped grind =]
theorem forgeryPrefix_none :
    forgeryPrefix (C := C) (D := D) (N₁ := N₁) (N₂ := N₂) none = none := rfl

/-- A candidate forgery `some f` carries prefix `some f.nonce.1`. -/
@[simp, scoped grind =]
theorem forgeryPrefix_some (f : NonceCipher.Forgery C D (N₁ × N₂)) :
    forgeryPrefix (some f) = some f.nonce.1 := rfl

end Construction

section PrefixBudget

/-- Pathwise adaptive distinct-prefix budget: along every execution path (under arbitrary oracle
replies and private coin draws), `prog` touches at most `budget` distinct prefixes outside `seen`
across all oracle queries (via `prefixOf`) and its terminal output (via `outPrefix`). -/
inductive PrefixBudgeted {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) :
    List N₁ → ℕ → ProbOracleComp spec α → Prop where
  /-- A terminal output with no prefix, or an already-seen prefix, consumes zero budget. -/
  | pureSeen {a : α} {seen : List N₁} {budget : ℕ}
      (h : ∀ p, outPrefix a = some p → p ∈ seen) :
      PrefixBudgeted prefixOf outPrefix seen budget (pure a)
  /-- A terminal output introducing a fresh prefix consumes one unit of budget. -/
  | pureFresh {a : α} {seen : List N₁} {budget : ℕ} :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (pure a)
  /-- Private randomness preserves the seen prefixes and remaining distinct-prefix budget. -/
  | sample {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
  /-- Querying an already-seen prefix consumes zero additional budget. -/
  | querySeen {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (hmem : prefixOf q ∈ seen)
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget (ProbOracleComp.query q >>= cont)
  /-- Querying a (possibly fresh) prefix records it in `seen` and consumes one unit of budget. -/
  | queryFresh {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix (prefixOf q :: seen) budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (ProbOracleComp.query q >>= cont)

/-- Weakening a `PrefixBudgeted` witness to a larger budget or superset of seen prefixes. -/
theorem PrefixBudgeted.mono {N₁ Q α : Type} {spec : Q → Type}
    {prefixOf : Q → N₁} {outPrefix : α → Option N₁}
    {seen seen' : List N₁} {b b' : ℕ} {prog : ProbOracleComp spec α}
    (h : PrefixBudgeted prefixOf outPrefix seen b prog)
    (hsub : ∀ p ∈ seen, p ∈ seen') (hle : b ≤ b') :
    PrefixBudgeted prefixOf outPrefix seen' b' prog := by
  induction h generalizing seen' b' with
  | pureSeen ha => exact .pureSeen fun p hp => hsub p (ha p hp)
  | pureFresh => exact (Nat.exists_eq_succ_of_ne_zero (n := b') (by omega)).choose_spec ▸ .pureFresh
  | sample _ ih => exact .sample fun r => ih r hsub hle
  | querySeen hmem _ ih => exact .querySeen (hsub _ hmem) fun r => ih r hsub hle
  | queryFresh _ ih =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := b') (by omega)
    exact .queryFresh fun r => ih r (fun p hp =>
      (List.mem_cons.mp hp).elim (· ▸ .head _) (.tail _ <| hsub p ·)) (Nat.le_of_succ_le_succ hle)

/-- Dropping a single seen prefix `p` from a `PrefixBudgeted` witness increases the remaining
distinct-prefix budget by at most `1`. -/
theorem PrefixBudgeted.unsee {N₁ Q α : Type} {spec : Q → Type}
    {prefixOf : Q → N₁} {outPrefix : α → Option N₁} {p : N₁}
    {seen₁ : List N₁} {budget : ℕ} {prog : ProbOracleComp spec α}
    (h : PrefixBudgeted prefixOf outPrefix seen₁ budget prog) :
    ∀ {seen₂ : List N₁}, (∀ x ∈ seen₁, x = p ∨ x ∈ seen₂) →
      PrefixBudgeted prefixOf outPrefix seen₂ (budget + 1) prog := by
  induction h with
  | @pureSeen a s b ha =>
    intro seen₂ _
    classical
    by_cases hmem : ∀ x, outPrefix a = some x → x ∈ seen₂
    · exact .pureSeen hmem
    · exact .pureFresh
  | pureFresh =>
    intro seen₂ _
    exact .pureFresh
  | sample _ ih =>
    intro seen₂ hsub
    exact .sample fun r => ih r hsub
  | @querySeen q cont s b hmem hcont ih =>
    intro seen₂ hsub
    classical
    by_cases hm : prefixOf q ∈ seen₂
    · exact .querySeen hm fun r => ih r hsub
    · rcases hsub (prefixOf q) hmem with hp | hm'
      · exact .queryFresh fun r =>
          (hcont r).mono (fun x hx => by
            rcases hsub x hx with rfl | hx'
            · exact hp ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ hx') le_rfl
      · exact absurd hm' hm
  | @queryFresh q cont s b _ ih =>
    intro seen₂ hsub
    exact .queryFresh fun r =>
      ih r fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · exact (hsub x hx').imp_right (List.mem_cons_of_mem _)

/-- Prepending any private `ProbComp` sample preserves `PrefixBudgeted`. -/
theorem PrefixBudgeted.sample_bind {N₁ Q α β : Type} {spec : Q → Type}
    {prefixOf : Q → N₁} {outPrefix : α → Option N₁} {seen : List N₁} {budget : ℕ}
    (p : ProbComp β) {cont : β → ProbOracleComp spec α}
    (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
    PrefixBudgeted prefixOf outPrefix seen budget (ProbOracleComp.sample p >>= cont) := by
  induction p with
  | pure b => exact h b
  | liftBind k f ih => exact PrefixBudgeted.sample ih

private theorem PrefixBudgeted.of_isQueryBounded_aux {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) {q d : ℕ} {prog : ProbOracleComp spec α}
    (hpure : ∀ (a : α) (seen : List N₁) (b : ℕ),
      PrefixBudgeted prefixOf outPrefix seen (b + d) (pure a : ProbOracleComp spec α))
    (hq : prog.IsQueryBounded q) (seen : List N₁) :
    PrefixBudgeted prefixOf outPrefix seen (q + d) prog := by
  induction hq generalizing seen with
  | pure a _ => exact hpure a seen _
  | liftBind req _ _ _ ih =>
    cases req with
    | inl _ =>
      rw [← ProbOracleComp.sample_unifFin]
      simpa only [Sum.elim_inl, add_zero] using PrefixBudgeted.sample fun r => ih r seen
    | inr req' =>
      simpa only [ProbOracleComp.query, Sum.elim_inr, Nat.add_right_comm] using
        PrefixBudgeted.queryFresh (prefixOf := prefixOf) (outPrefix := outPrefix) (q := req')
          fun r => ih r (prefixOf req' :: seen)

/-- Every `q`-query-bounded program with `outPrefix = fun _ => none` touches at most `q` distinct
prefixes. -/
theorem PrefixBudgeted.of_isQueryBounded {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) {q : ℕ} {prog : ProbOracleComp spec α} (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf (fun _ => none) [] q prog :=
  PrefixBudgeted.of_isQueryBounded_aux (d := 0) prefixOf (fun _ => none)
    (fun _ _ _ => .pureSeen fun _ h => nomatch h) hq []

/-- Every `q`-query-bounded program with an arbitrary output-prefix extractor touches at most
`q + 1` distinct prefixes in total (across queries and output). -/
theorem PrefixBudgeted.of_isQueryBounded_succ {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) {q : ℕ} {prog : ProbOracleComp spec α}
    (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf outPrefix [] (q + 1) prog :=
  PrefixBudgeted.of_isQueryBounded_aux prefixOf outPrefix (fun _ _ _ => .pureFresh) hq []

/-- Any program whose queries and reachable terminal outputs (`a ∈ OracleComp.support prog`) draw
prefixes from a finite set `S : Finset N₁` satisfies `PrefixBudgeted` with budget `S.card`,
regardless of how many total queries it makes (including `S.card = 1` for arbitrary-query
single-prefix CPA and INT-CTXT adversaries). -/
theorem PrefixBudgeted.of_queriesSatisfy_finset {N₁ Q α : Type}
    {spec : Q → Type} (prefixOf : Q → N₁) (outPrefix : α → Option N₁) (S : Finset N₁)
    {prog : ProbOracleComp spec α}
    (hq : prog.QueriesSatisfy fun q => prefixOf q ∈ S)
    (hout : ∀ a ∈ OracleComp.support prog, ∀ p, outPrefix a = some p → p ∈ S) :
    PrefixBudgeted prefixOf outPrefix [] S.card prog := by
  classical
  have hgen (seen : List N₁) :
      PrefixBudgeted prefixOf outPrefix seen (S.filter (· ∉ seen)).card prog := by
    induction prog using ProbOracleComp.induction generalizing seen with
    | pure a =>
      by_cases hex : ∃ p, outPrefix a = some p ∧ p ∉ seen
      · obtain ⟨p, hp, hnot⟩ := hex
        exact Finset.card_erase_add_one (s := S.filter (· ∉ seen))
          (Finset.mem_filter.mpr ⟨hout a rfl p hp, hnot⟩) ▸ .pureFresh
      · exact .pureSeen fun p hp => Classical.byContradiction fun hnot => hex ⟨p, hp, hnot⟩
    | sample_bind _ _ ih =>
      rw [ProbOracleComp.sample_unifFin] at hq
      exact .sample fun r => ih r ((OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2 r)
        (fun a ha => hout a (OracleComp.mem_supportWith_bind_iff.mpr
          ⟨r, by simp [ProbOracleComp.sample_unifFin], ha⟩)) seen
    | query_bind req' _ ih =>
      obtain ⟨hreq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      have hout' (r : spec req') a ha :=
        hout a (OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp [ProbOracleComp.query], ha⟩)
      by_cases hmem : prefixOf req' ∈ seen
      · exact .querySeen hmem fun r => ih r (hcont r) (hout' r) seen
      · exact ((Finset.ext fun x => by grind : S.filter (· ∉ prefixOf req' :: seen) =
            (S.filter (· ∉ seen)).erase (prefixOf req')) ▸
            Finset.card_erase_add_one (s := S.filter (· ∉ seen))
              (Finset.mem_filter.mpr ⟨hreq, hmem⟩)) ▸
          .queryFresh fun r => ih r (hcont r) (hout' r) (prefixOf req' :: seen)
  simpa only [List.not_mem_nil, not_false_eq_true, Finset.filter_true] using hgen []

end PrefixBudget

/-! ### 3. Discovery-order slot lookup -/

section PrefixSlots

/-- Look up `n₁` in a discovery-order association list `slots : List (N₁ × V)` (where each newly
discovered prefix is prepended), returning `(idx, v)` with immutable discovery index
`idx < slots.length`. -/
@[expose] def lookupSlot {N₁ V : Type} [DecidableEq N₁] :
    List (N₁ × V) → N₁ → Option (ℕ × V)
  | [], _ => none
  | (p, v) :: tl, n₁ => if n₁ == p then some (tl.length, v) else lookupSlot tl n₁

/-- Looking up any prefix in the empty slot list returns `none`. -/
@[simp, scoped grind =]
theorem lookupSlot_nil {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) :
    lookupSlot ([] : List (N₁ × V)) n₁ = none := rfl

/-- Looking up the newly prepended prefix returns slot index `tl.length` and its stored value. -/
@[simp, scoped grind =]
theorem lookupSlot_cons_self {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((n₁, v) :: tl) n₁ = some (tl.length, v) := by
  simp [lookupSlot]

/-- Prepending a distinct prefix leaves `lookupSlot` unchanged. -/
@[scoped grind =]
theorem lookupSlot_cons_ne {N₁ V : Type} [DecidableEq N₁] {p n₁ : N₁} (h : n₁ ≠ p) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((p, v) :: tl) n₁ = lookupSlot tl n₁ := by
  simp [lookupSlot, beq_eq_false_iff_ne.mpr h]

/-- Every discovery slot index returned by `lookupSlot` is strictly less than `slots.length`. -/
theorem lookupSlot_lt {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ}
    {v : V} (h : lookupSlot slots n₁ = some (idx, v)) : idx < slots.length := by
  induction slots with
  | nil => cases h
  | cons hd tl ih =>
    simp only [lookupSlot] at h
    split_ifs at h
    · exact (Prod.mk.inj (Option.some.inj h)).1 ▸ Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih h)

/-- Discovery slot indices uniquely determine both the prefix and its stored value. -/
theorem lookupSlot_inj {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ n₂ : N₁}
    {idx : ℕ} {v₁ v₂ : V}
    (h₁ : lookupSlot slots n₁ = some (idx, v₁)) (h₂ : lookupSlot slots n₂ = some (idx, v₂)) :
    n₁ = n₂ ∧ v₁ = v₂ := by
  induction slots with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [lookupSlot] at h₁ h₂
    split_ifs at h₁ h₂
    · simp_all
    · exact absurd (lookupSlot_lt h₂) (by simp_all)
    · exact absurd (lookupSlot_lt h₁) (by simp_all)
    · exact ih h₁ h₂

/-- Projecting the value from `lookupSlot` agrees with `List.lookup`. -/
@[scoped grind =]
theorem lookupSlot_snd_eq_lookup {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V)) (n₁ : N₁) :
    (lookupSlot slots n₁).map Prod.snd = slots.lookup n₁ := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.lookup_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

/-- Mapping the stored values of an association list commutes with `lookupSlot`. -/
theorem lookupSlot_map_snd {N₁ V W : Type} [DecidableEq N₁] (f : V → W) (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, f p.2)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, f r.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, lookupSlot, List.length_map]
    split_ifs <;> simp [ih]

end PrefixSlots

/-! ### 4. Shared internal helpers for `CPA`, `IntCtxt`, and `PolyTime` -/

namespace NonceExtension.Internal

/-- A key found by `List.lookup` belongs to the first-projection list `l.map Prod.fst`. -/
private theorem mem_fst_of_lookup_eq_some {α β : Type} [DecidableEq α]
    {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : a ∈ l.map Prod.fst := by
  obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨(a, b), by simp [hlist], rfl⟩

/-- A prefix found by `lookupSlot` belongs to `slots.map Prod.fst`. -/
theorem mem_fst_of_lookupSlot_eq_some {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ} {v : V}
    (h : lookupSlot slots n₁ = some (idx, v)) : n₁ ∈ slots.map Prod.fst :=
  mem_fst_of_lookup_eq_some ((lookupSlot_snd_eq_lookup slots n₁).symm.trans (congrArg _ h))

/-- Any prefix occurring in `slots.map Prod.fst` is found by `List.lookup`. -/
theorem lookup_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    slots.lookup n₁ ≠ none := fun hnone => by
  obtain ⟨⟨_, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact absurd (List.lookup_eq_none_iff.mp hnone _ hm) (by simp)

/-- Any prefix occurring in `slots.map Prod.fst` is found by `lookupSlot`. -/
theorem lookupSlot_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    lookupSlot slots n₁ ≠ none := fun hnone =>
  lookup_ne_none_of_mem_fst h ((lookupSlot_snd_eq_lookup slots n₁).symm.trans (congrArg _ hnone))

/-- Prepending a previously absent prefix `p` preserves existing `lookupSlot` entries. -/
theorem lookupSlot_cons_of_none {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {p n₁ : N₁} {idx : ℕ} {v w : V}
    (hp : lookupSlot slots p = none) (hn : lookupSlot slots n₁ = some (idx, v)) :
    lookupSlot ((p, w) :: slots) n₁ = some (idx, v) := by
  rw [lookupSlot_cons_ne (fun heq => by subst heq; exact nomatch hp.symm.trans hn), hn]

/-- Filling `none` entries of `slots` with `kStar` commutes with `lookupSlot`. -/
theorem lookupSlot_map_getD {N₁ K' : Type} [DecidableEq N₁] (slots : List (N₁ × Option K'))
    (kStar : K') (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, p.2.getD kStar)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, r.2.getD kStar) :=
  lookupSlot_map_snd (fun o => o.getD kStar) slots n₁

/-- Prepending `(n₁, o₀)` preserves the slot-`j` `none`-marker invariant when
`o₀ = none ↔ slots.length = j`. -/
theorem lookupSlot_cons_none_iff {N₁ K' : Type} [DecidableEq N₁]
    {slots : List (N₁ × Option K')} {j : ℕ} {n₁ : N₁} {o₀ : Option K'}
    (hnone : ∀ p i o, lookupSlot slots p = some (i, o) → (o = none ↔ i = j))
    (hnew : o₀ = none ↔ slots.length = j) :
    ∀ p i o, lookupSlot ((n₁, o₀) :: slots) p = some (i, o) → (o = none ↔ i = j) := by
  intro p i o hm
  by_cases hp : p = n₁
  · subst hp
    simp only [lookupSlot_cons_self, Option.some.injEq, Prod.mk.injEq] at hm
    exact hm.1 ▸ hm.2 ▸ hnew
  · exact hnone p i o (lookupSlot_cons_ne hp o₀ slots ▸ hm)

/-- Prepending `(n₁, g n₁)` preserves cache agreement with a deterministic function `g`. -/
theorem lookup_cons_eq_g {N₁ K' : Type} [DecidableEq N₁] {cache : List (N₁ × K')} {g : N₁ → K'}
    {n₁ : N₁} (hinv : ∀ x y, cache.lookup x = some y → y = g x) :
    ∀ x y, ((n₁, g n₁) :: cache).lookup x = some y → y = g x := by
  intro x y hxy
  by_cases hxn : x = n₁
  · subst hxn
    simpa only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, eq_comm] using hxy
  · exact hinv x y (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr hxn] using hxy)

/-- Unfolding `StateT.run` of `OracleComp.interpret` on a private uniform coin draw. -/
private theorem run_interpret_sample_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run s =
    ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont r)).run s := by
  rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

/-- Unfolding `StateT.run` of `OracleComp.interpret` on an external oracle query. -/
private theorem run_interpret_query_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (q : Q₁) (cont : spec₁ q → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.query q >>= cont)).run s =
    h q s >>= fun res =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont res.1)).run res.2 := by
  rw [OracleComp.interpret_bind]
  simp only [ProbOracleComp.query, OracleComp.interpret_query, StateT.run_bind]
  rfl

/-- Interpreting a stateful `ProbOracleComp` run under a deterministic oracle equals `runWith`. -/
theorem eval_run_interpret_deterministic {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (g : (q : Q₂) → spec₂ q)
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (A : ProbOracleComp spec₁ α) (s : S) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (g q))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h) A).run s) =
    ProbOracleComp.runWith
      (fun q st => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q' => PMF.pure (g q')) (h q st)) A s := by
  rw [← OracleComp.evalWith_eq_interpret, ProbOracleComp.evalWith_run_interpret]
  simp only [OracleComp.evalWith_eq_interpret]
  rfl

/-- Shared query-budget induction for caching KDF reductions (`kdfCPAReduction` and
`kdfIntCtxtReduction`): if a stateful handler queries the PRF oracle only on cache misses for
`prefixOf q` (and prepends `(prefixOf q, k')` to the cache) while latching `okOf = false` on
inadmissible queries, then any `PrefixBudgeted` adversary induces at most `budget` PRF queries. -/
theorem isQueryBounded_kdfLoop {N₁ K' Q α β St : Type} [DecidableEq N₁] {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁)
    (okOf : St → Bool) (cacheOf : St → List (N₁ × K'))
    (guard : Q → St → Bool)
    (onHit : (q : Q) → St → K' → spec q × St)
    (onMiss : (q : Q) → St → K' → spec q × St)
    (onFail : (q : Q) → St → spec q × St)
    (handler : (q : Q) → StateT St (ProbOracleComp (fun _ : N₁ => K')) (spec q))
    (finish : α → St → ProbOracleComp (fun _ : N₁ => K') β)
    (hHandler : ∀ q st, handler q st =
      if guard q st then
        match (cacheOf st).lookup (prefixOf q) with
        | some k' => pure (onHit q st k')
        | none => onMiss q st <$> ProbOracleComp.query (spec := fun _ : N₁ => K') (prefixOf q)
      else pure (onFail q st))
    (hGuardOk : ∀ q st, guard q st = true → okOf st = true)
    (hHitCache : ∀ q st k', cacheOf (onHit q st k').2 = cacheOf st)
    (hMissCache : ∀ q st k', cacheOf (onMiss q st k').2 = (prefixOf q, k') :: cacheOf st)
    (hFailOk : ∀ q st, okOf (onFail q st).2 = false)
    (hFinishSeen : ∀ a st (seen : List N₁) budget,
      (∀ p, outPrefix a = some p → p ∈ seen) →
      (okOf st = true → ∀ p ∈ seen, p ∈ (cacheOf st).map Prod.fst) →
      (finish a st).IsQueryBounded budget)
    (hFinishFresh : ∀ a st budget, (finish a st).IsQueryBounded (budget + 1))
    {seen : List N₁} {budget : ℕ} {prog : ProbOracleComp spec α}
    (hbud : PrefixBudgeted prefixOf outPrefix seen budget prog)
    (st : St) (hinv : okOf st = true → ∀ p ∈ seen, p ∈ (cacheOf st).map Prod.fst) :
    (((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) handler)
      prog).run st) >>= fun (a, st') => finish a st').IsQueryBounded budget := by
  induction hbud generalizing st with
  | pureSeen ha =>
    simpa only [OracleComp.interpret_pure, StateT.run_pure, pure_bind] using
      hFinishSeen _ st _ _ ha hinv
  | pureFresh =>
    simpa only [OracleComp.interpret_pure, StateT.run_pure, pure_bind] using hFinishFresh _ st _
  | sample _ ih =>
    rw [run_interpret_sample_bind, bind_assoc]
    exact ProbOracleComp.isCostBounded_sample_bind fun r => ih r st hinv
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    rw [run_interpret_query_bind, bind_assoc, hHandler]
    split_ifs with hcond
    · rcases hlook : (cacheOf st).lookup (prefixOf q) with _ | k'
      · exact absurd hlook (lookup_ne_none_of_mem_fst (hinv (hGuardOk q st hcond) _ hmem))
      · simpa only [pure_bind] using
          ih _ _ fun _ p hp => (hHitCache q st k').symm ▸ hinv (hGuardOk q st hcond) p hp
    · simpa only [pure_bind] using ih _ _ fun h => Bool.noConfusion (hFailOk q st ▸ h)
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    rw [run_interpret_query_bind, bind_assoc, hHandler]
    split_ifs with hcond
    · have hok := hGuardOk q st hcond
      rcases hlook : (cacheOf st).lookup (prefixOf q) with _ | k'
      · rw [map_eq_bind_pure_comp, bind_assoc, Nat.add_comm _ 1]
        exact (ProbOracleComp.IsQueryBounded.query _).bind fun k' => by
          simpa only [Function.comp_apply, pure_bind] using ih _ _ fun _ p hp =>
            (hMissCache q st k').symm ▸
              (List.mem_cons.mp hp).elim (· ▸ .head _) (.tail _ <| hinv hok p ·)
      · simpa only [pure_bind] using (ih _ _ fun _ p hp => (hHitCache q st k').symm ▸
          (List.mem_cons.mp hp).elim (· ▸ mem_fst_of_lookup_eq_some hlook) (hinv hok p)).mono
          (Nat.le_succ _)
    · simpa only [pure_bind] using
        (ih _ _ fun h => Bool.noConfusion (hFailOk q st ▸ h)).mono (Nat.le_succ _)

/-- Shared one-query step bound for discovery-slot handlers (`hybridCPAHandler` and
`slotIntCtxtHandler`). -/
theorem isQueryBounded_slotHandler_step {N₁ K' Q₂ R₂ α : Type} [DecidableEq N₁]
    (cond : Bool) (slots : List (N₁ × Option K')) (n₁ : N₁) (j : ℕ)
    (q₂ : Q₂) (sampleKey' : ProbComp K')
    (fQuery : R₂ → α) (fHit : ℕ → K' → α) (fNewQuery : R₂ → α) (fNewSample : K' → α) (fFail : α) :
    (if cond then
      match lookupSlot slots n₁ with
      | some (idx, some k') => pure (fHit idx k')
      | some (_, none) =>
        fQuery <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) q₂
      | none =>
        if slots.length = j then
          fNewQuery <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) q₂
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          return fNewSample k'
    else pure fFail).IsQueryBounded 1 := by
  cases cond
  · exact .pure _ 1
  · simp only [↓reduceIte]
    rcases lookupSlot slots n₁ with _ | ⟨_, _ | _⟩
    · split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q₂)
      · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q₂)
    · exact .pure _ 1

/-- Specification of a lazy-sampling discovery-slot oracle parameterized by query prefix
extraction, cache projection, admissibility guard, and hit/miss/fail transitions. -/
structure LazySlotSpec (N₁ K' Q R St : Type) where
  /-- Prefix extracted from each query. -/
  prefixOf : Q → N₁
  /-- Discovery-order cache stored in the oracle state. -/
  cacheOf : St → List (N₁ × K')
  /-- Query admissibility guard. -/
  guard : Q → St → Bool
  /-- Transition on an admissible cache hit at discovery index `idx` with subkey `k'`. -/
  onHit : Q → St → ℕ → K' → R × St
  /-- Transition on an admissible cache miss at discovery index `idx` with fresh subkey `k'`. -/
  onMiss : Q → St → ℕ → K' → R × St
  /-- Transition on an inadmissible query. -/
  onFail : Q → St → R × St
  /-- Cache hits leave `cacheOf` unchanged. -/
  hHitCache : ∀ q st idx k', cacheOf (onHit q st idx k').2 = cacheOf st
  /-- Cache misses prepend `(prefixOf q, k')` to `cacheOf`. -/
  hMissCache : ∀ q st idx k', cacheOf (onMiss q st idx k').2 = (prefixOf q, k') :: cacheOf st
  /-- Inadmissible queries leave `cacheOf` unchanged. -/
  hFailCache : ∀ q st, cacheOf (onFail q st).2 = cacheOf st

/-- Generic lazy-sampling discovery-slot oracle derived from a `LazySlotSpec`. -/
noncomputable def LazySlotSpec.oracle {N₁ K' Q R St : Type} [DecidableEq N₁]
    (L : LazySlotSpec N₁ K' Q R St) (keyLaw : PMF K') (q : Q) : StateT St PMF R
  | st =>
    if L.guard q st then
      match lookupSlot (L.cacheOf st) (L.prefixOf q) with
      | some (idx, k') => PMF.pure (L.onHit q st idx k')
      | none => keyLaw.map (L.onMiss q st (L.cacheOf st).length)
    else
      PMF.pure (L.onFail q st)

/-- Pre-sampled slot-`j` oracle matching `L.oracle` except that the first fresh prefix at discovery
index `j` deterministically installs the pre-sampled key `kStar`. -/
noncomputable def LazySlotSpec.preKeyOracle {N₁ K' Q R St : Type} [DecidableEq N₁]
    (L : LazySlotSpec N₁ K' Q R St) (keyLaw : PMF K') (j : ℕ) (kStar : K') (q : Q) :
    StateT St PMF R
  | st =>
    if L.guard q st then
      match lookupSlot (L.cacheOf st) (L.prefixOf q) with
      | some (idx, k') => PMF.pure (L.onHit q st idx k')
      | none =>
        let idx := (L.cacheOf st).length
        if idx = j then PMF.pure (L.onMiss q st j kStar)
        else keyLaw.map (L.onMiss q st idx)
    else
      PMF.pure (L.onFail q st)

/-- Specification of a caching KDF reduction handler (`kdfCPAHandler` or `kdfIntCtxtHandler`)
querying an external PRF oracle at most once per distinct prefix. -/
structure KdfHandlerSpec (N₁ K' Q R St : Type) [DecidableEq N₁] where
  /-- Prefix extracted from each query. -/
  prefixOf : Q → N₁
  /-- Admissibility flag stored in the reduction state. -/
  okOf : St → Bool
  /-- Memoized prefix-to-subkey cache stored in the reduction state. -/
  cacheOf : St → List (N₁ × K')
  /-- Query admissibility guard. -/
  guard : Q → St → Bool
  /-- Transition on an admissible cache hit. -/
  onHit : Q → St → K' → R × St
  /-- Transition on an admissible cache miss after querying the PRF oracle. -/
  onMiss : Q → St → K' → R × St
  /-- Transition on an inadmissible query. -/
  onFail : Q → St → R × St
  /-- Stateful reduction handler. -/
  handler : Q → StateT St (ProbOracleComp (fun _ : N₁ => K')) R
  /-- Definitional decomposition of `handler` into guard, cache lookup, and PRF query. -/
  hHandler : ∀ q st, handler q st =
    if guard q st then
      match (cacheOf st).lookup (prefixOf q) with
      | some k' => pure (onHit q st k')
      | none => onMiss q st <$> ProbOracleComp.query (spec := fun _ : N₁ => K') (prefixOf q)
    else pure (onFail q st)
  /-- Admissible queries require `okOf st = true`. -/
  hGuardOk : ∀ q st, guard q st = true → okOf st = true
  /-- Cache hits leave `cacheOf` unchanged. -/
  hHitCache : ∀ q st k', cacheOf (onHit q st k').2 = cacheOf st
  /-- Cache misses prepend `(prefixOf q, k')` to `cacheOf`. -/
  hMissCache : ∀ q st k', cacheOf (onMiss q st k').2 = (prefixOf q, k') :: cacheOf st
  /-- Inadmissible queries leave `cacheOf` unchanged. -/
  hFailCache : ∀ q st, cacheOf (onFail q st).2 = cacheOf st
  /-- Inadmissible queries latch `okOf` to `false`. -/
  hFailOk : ∀ q st, okOf (onFail q st).2 = false

/-- Specification of a discovery-slot single-user reduction handler (`hybridCPAHandler` or
`slotIntCtxtHandler`) delegating slot `j` to an external single-user oracle. -/
structure SlotHandlerSpec (N₁ K' Q₁ R₁ Q₂ R₂ St₁ : Type) [DecidableEq N₁]
    (sampleKey' : ProbComp K') (j : ℕ) where
  /-- Prefix extracted from each extended-nonce query. -/
  prefixOf : Q₁ → N₁
  /-- Single-user query projected from each extended-nonce query. -/
  queryOf : Q₁ → Q₂
  /-- Discovery-order slot list stored in the reduction state (`none` marks slot `j`). -/
  slotsOf : St₁ → List (N₁ × Option K')
  /-- Query admissibility guard. -/
  guard : Q₁ → St₁ → Bool
  /-- Transition on a cached local-key hit. -/
  onHit : Q₁ → St₁ → ℕ → K' → R₁ × St₁
  /-- Transition on an already-opened slot-`j` external query reply. -/
  onSlotQuery : Q₁ → St₁ → R₂ → R₁ × St₁
  /-- Transition on a newly opened slot-`j` external query reply. -/
  onNewQuery : Q₁ → St₁ → R₂ → R₁ × St₁
  /-- Transition on a newly discovered non-`j` prefix with freshly sampled local key `k'`. -/
  onNewSample : Q₁ → St₁ → K' → R₁ × St₁
  /-- Transition on an inadmissible query. -/
  onFail : Q₁ → St₁ → R₁ × St₁
  /-- Stateful slot-reduction handler. -/
  handler : Q₁ → StateT St₁ (ProbOracleComp (fun _ : Q₂ => R₂)) R₁
  /-- Definitional decomposition of `handler` into guard, slot lookup, and external query/sample. -/
  hHandler : ∀ q st, handler q st =
    if guard q st then
      match lookupSlot (slotsOf st) (prefixOf q) with
      | some (idx, some k') => pure (onHit q st idx k')
      | some (_, none) =>
        onSlotQuery q st <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) (queryOf q)
      | none =>
        if (slotsOf st).length = j then
          onNewQuery q st <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) (queryOf q)
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          return onNewSample q st k'
    else pure (onFail q st)

/-- Query-budget bound for a `KdfHandlerSpec` reduction run on a `PrefixBudgeted` program. -/
theorem KdfHandlerSpec.isQueryBounded {N₁ K' Q R α β St : Type} [DecidableEq N₁]
    (H : KdfHandlerSpec N₁ K' Q R St) (outPrefix : α → Option N₁)
    (finish : α → St → ProbOracleComp (fun _ : N₁ => K') β)
    (hFinishSeen : ∀ a st (seen : List N₁) budget,
      (∀ p, outPrefix a = some p → p ∈ seen) →
      (H.okOf st = true → ∀ p ∈ seen, p ∈ (H.cacheOf st).map Prod.fst) →
      (finish a st).IsQueryBounded budget)
    (hFinishFresh : ∀ a st budget, (finish a st).IsQueryBounded (budget + 1))
    {budget : ℕ} {prog : ProbOracleComp (fun _ : Q => R) α}
    (hbud : PrefixBudgeted H.prefixOf outPrefix [] budget prog) (st₀ : St) :
    (((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) H.handler)
      prog).run st₀) >>= fun (a, st') => finish a st').IsQueryBounded budget :=
  isQueryBounded_kdfLoop H.prefixOf outPrefix H.okOf H.cacheOf H.guard H.onHit H.onMiss H.onFail
    H.handler finish H.hHandler H.hGuardOk H.hHitCache H.hMissCache H.hFailOk hFinishSeen
    hFinishFresh hbud st₀ (by simp)

/-- Query preservation for a `SlotHandlerSpec` reduction run: each query triggers at most one
external single-user oracle query. -/
theorem SlotHandlerSpec.isQueryBounded_run {N₁ K' Q₁ R₁ Q₂ R₂ α β St₁ : Type} [DecidableEq N₁]
    {sampleKey' : ProbComp K'} {j : ℕ} (S : SlotHandlerSpec N₁ K' Q₁ R₁ Q₂ R₂ St₁ sampleKey' j)
    (finish : α → St₁ → β) {Q : ℕ} {prog : ProbOracleComp (fun _ : Q₁ => R₁) α}
    (hQ : prog.IsQueryBounded Q) (st₀ : St₁) :
    (((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) S.handler)
      prog).run st₀) >>= fun (a, st) => pure (finish a st)).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q st => ?_)
    hQ st₀).bind_pure
  rw [StateT.run, S.hHandler]
  exact isQueryBounded_slotHandler_step (S.guard q st) (S.slotsOf st) (S.prefixOf q) j
    (S.queryOf q) sampleKey' _ _ _ _ _

section KdfDeterministic

variable {N₁ K' Q R St S₀ : Type} [DecidableEq N₁]
  (H : KdfHandlerSpec N₁ K' Q R St) (g : N₁ → K') (proj : St → S₀)
  (targetOracle : Q → StateT S₀ PMF R)
  (hMissProj : ∀ q st k',
    ((H.onMiss q st k').1, proj (H.onMiss q st k').2) =
      ((H.onHit q st k').1, proj (H.onHit q st k').2))
  (hTargetHit : ∀ q st, H.guard q st = true →
    targetOracle q (proj st) = PMF.pure ((H.onHit q st (g (H.prefixOf q))).1,
      proj (H.onHit q st (g (H.prefixOf q))).2))
  (hTargetFail : ∀ q st, H.guard q st = false →
    targetOracle q (proj st) = PMF.pure ((H.onFail q st).1, proj (H.onFail q st).2))

include hMissProj hTargetHit hTargetFail

/-- Single-step cache-agreement preservation and state-projection simulation for a `KdfHandlerSpec`
under a deterministic PRF `g`. -/
private theorem kdfHandler_step_inv (q : Q) (st : St)
    (hinv : ∀ x y, (H.cacheOf st).lookup x = some y → y = g x) :
    let step := OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (g x)) (H.handler q st)
    (∀ a st', (a, st') ∈ step.support → ∀ x y, (H.cacheOf st').lookup x = some y → y = g x) ∧
    step.map (fun (a, st') => (a, proj st')) = targetOracle q (proj st) := by
  dsimp only
  rw [H.hHandler]
  cases hcond : H.guard q st
  · simpa [OracleComp.interpret_pure, pmf_norm, hTargetFail q st hcond, Prod.ext_iff,
      H.hFailCache] using hinv
  · simp only [↓reduceIte, hTargetHit q st hcond]
    cases hlook : (H.cacheOf st).lookup (H.prefixOf q)
    · simpa [OracleComp.interpret_map, ProbOracleComp.interpret_query, pmf_norm, Prod.ext_iff,
        H.hMissCache, hMissProj] using lookup_cons_eq_g hinv
    · simpa [hinv _ _ hlook, OracleComp.interpret_pure, pmf_norm, Prod.ext_iff,
        H.hHitCache] using hinv

/-- Shared deterministic-oracle evaluation for caching KDF reductions (`kdfCPAReduction` and
`kdfIntCtxtReduction`): interpreting a `KdfHandlerSpec` and terminal finisher under a deterministic
PRF `g` equals running `targetOracle` and applying `targetFinish`. -/
theorem eval_run_kdfLoop_eq {α β : Type}
    (finish : α → St → ProbOracleComp (fun _ : N₁ => K') β) (targetFinish : α → S₀ → β)
    (hFinish : ∀ a st, (∀ x y, (H.cacheOf st).lookup x = some y → y = g x) →
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (g x))
        (finish a st) = PMF.pure (targetFinish a (proj st)))
    (prog : ProbOracleComp (fun _ : Q => R) α) (st₀ : St) (hInitCache : H.cacheOf st₀ = []) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (g x))
      (((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) H.handler)
        prog).run st₀) >>= fun (a, st) => finish a st) =
    (ProbOracleComp.runWith targetOracle prog (proj st₀)).map fun (a, s) => targetFinish a s := by
  let inv : St → Prop := fun st => ∀ x y, (H.cacheOf st).lookup x = some y → y = g x
  let step := fun q st => OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (g x)) (H.handler q st)
  have hstep := kdfHandler_step_inv H g proj targetOracle hMissProj hTargetHit hTargetFail
  simp only [OracleComp.interpret_bind, Probability.PMF.monad_bind_eq_bind,
    eval_run_interpret_deterministic]
  rw [← ProbOracleComp.runWith_map_state_of_invariant step targetOracle proj inv
    (fun q st h => (hstep q st h).1) (fun q st h => (hstep q st h).2) prog st₀
    (fun _ _ h => nomatch (hInitCache ▸ h)), PMF.map, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, st⟩ hmem =>
    hFinish a st (ProbOracleComp.runWith_invariant step inv (fun q st h => (hstep q st h).1)
      prog st₀ (fun _ _ h => nomatch (hInitCache ▸ h)) a st hmem)

end KdfDeterministic

section PreKeyBridge

variable {N₁ K' Q R α β St : Type} [DecidableEq N₁]
  (L : LazySlotSpec N₁ K' Q R St) (keyLaw : PMF K') (j : ℕ) (lazyFinish : α → St → PMF β)

/-- Prepending `(p, k')` preserves agreement of slot `j`'s stored key with `kStar`. -/
private theorem lookupSlot_cons_slot_key {cache : List (N₁ × K')} {p : N₁} {k' kStar : K'}
    (hhead : cache.length = j → k' = kStar)
    (htail : ∀ x y, lookupSlot cache x = some (j, y) → y = kStar) :
    ∀ x y, lookupSlot ((p, k') :: cache) x = some (j, y) → y = kStar := by
  intro x y hxy
  by_cases hx : x = p
  · subst hx
    simp only [lookupSlot_cons_self, Option.some.injEq, Prod.mk.injEq] at hxy
    exact hxy.2 ▸ hhead hxy.1
  · exact htail x y (lookupSlot_cons_ne hx k' cache ▸ hxy)

/-- Once more than `j` distinct prefixes have been discovered (with `kStar` stored at slot `j`),
`L.preKeyOracle` and `L.oracle` induce identical output distributions. -/
private theorem runWith_preKey_eq_lazy_of_gt (kStar : K') (preFinish : α → St → PMF β)
    (hFinishGt : ∀ a st, j < (L.cacheOf st).length →
      (∀ x y, lookupSlot (L.cacheOf st) x = some (j, y) → y = kStar) →
      preFinish a st = lazyFinish a st)
    (prog : ProbOracleComp (fun _ : Q => R) α) (st : St) (hgt : j < (L.cacheOf st).length)
    (hk : ∀ x y, lookupSlot (L.cacheOf st) x = some (j, y) → y = kStar) :
    (ProbOracleComp.runWith (L.preKeyOracle keyLaw j kStar) prog st).bind
      (fun (a, st') => preFinish a st') =
    (ProbOracleComp.runWith (L.oracle keyLaw) prog st).bind
      (fun (a, st') => lazyFinish a st') := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => simpa only [runWith_norm, pmf_norm] using hFinishGt a st hgt hk
  | sample_bind _ _ ih =>
    simpa only [runWith_norm, pmf_norm] using congrArg (PMF.bind _) (funext fun r => ih r st hgt hk)
  | query_bind q _ ih =>
    simp only [runWith_norm, pmf_norm, LazySlotSpec.preKeyOracle, LazySlotSpec.oracle]
    cases L.guard q st
    · simpa only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] using
        ih _ _ (L.hFailCache q st ▸ hgt) (L.hFailCache q st ▸ hk)
    · simp only [↓reduceIte]
      rcases lookupSlot (L.cacheOf st) (L.prefixOf q) with _ | ⟨idx, k'⟩
      · simp only [Nat.ne_of_gt hgt, ↓reduceIte, PMF.bind_map, Function.comp_def]
        exact congrArg (PMF.bind keyLaw) (funext fun k' =>
          ih _ _ (L.hMissCache q st _ k' ▸ Nat.lt_succ_of_lt hgt)
            (L.hMissCache q st _ k' ▸
              lookupSlot_cons_slot_key j (fun h => absurd h (Nat.ne_of_gt hgt)) hk))
      · simpa only [PMF.pure_bind] using
          ih _ _ (L.hHitCache q st idx k' ▸ hgt) (L.hHitCache q st idx k' ▸ hk)

/-- Pre-sampling slot `j`'s key from `keyLaw` and running `L.preKeyOracle` matches lazy sampling
with `L.oracle` whenever at most `j` prefixes have been discovered so far. -/
theorem bind_runWith_preKey_eq_lazy (preFinish : K' → α → St → PMF β)
    (hFinishGt : ∀ kStar a st, j < (L.cacheOf st).length →
      (∀ x y, lookupSlot (L.cacheOf st) x = some (j, y) → y = kStar) →
      preFinish kStar a st = lazyFinish a st)
    (hFinishLe : ∀ a st, (L.cacheOf st).length ≤ j →
      (keyLaw.bind fun kStar => preFinish kStar a st) = lazyFinish a st)
    (prog : ProbOracleComp (fun _ : Q => R) α) (st : St) (hle : (L.cacheOf st).length ≤ j) :
    (keyLaw.bind fun kStar =>
      (ProbOracleComp.runWith (L.preKeyOracle keyLaw j kStar) prog st).bind
        fun (a, st') => preFinish kStar a st') =
    (ProbOracleComp.runWith (L.oracle keyLaw) prog st).bind
      fun (a, st') => lazyFinish a st' := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => simpa only [runWith_norm, pmf_norm] using hFinishLe a st hle
  | sample_bind _ _ ih =>
    simp only [runWith_norm, pmf_norm]
    pmf_swap with r
    exact ih r st hle
  | query_bind q _ ih =>
    simp only [runWith_norm, pmf_norm, LazySlotSpec.preKeyOracle, LazySlotSpec.oracle]
    cases L.guard q st
    · simpa only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] using
        ih _ _ (L.hFailCache q st ▸ hle)
    · simp only [↓reduceIte]
      rcases lookupSlot (L.cacheOf st) (L.prefixOf q) with _ | ⟨idx, k'⟩
      · by_cases heq : (L.cacheOf st).length = j
        · simp only [heq, ↓reduceIte, pmf_norm]
          exact congrArg (PMF.bind keyLaw) (funext fun kStar =>
            runWith_preKey_eq_lazy_of_gt L keyLaw j lazyFinish kStar (preFinish kStar)
              (hFinishGt kStar) _ _ (L.hMissCache q st j kStar ▸ by simp [heq])
              (L.hMissCache q st j kStar ▸ lookupSlot_cons_slot_key j (fun _ => rfl)
                fun _ _ h => absurd (lookupSlot_lt h) (by omega)))
        · simp only [heq, ↓reduceIte, pmf_norm]
          rw [PMF.bind_comm]
          exact congrArg (PMF.bind keyLaw) (funext fun k' =>
            ih _ _ (L.hMissCache q st _ k' ▸ Nat.lt_of_le_of_ne hle heq))
      · simpa only [PMF.pure_bind] using ih _ _ (L.hHitCache q st idx k' ▸ hle)

end PreKeyBridge

section SlotListCoupling

variable {N₁ K' α β : Type} [DecidableEq N₁] {j : ℕ} {slots : List (N₁ × Option K')}
  {lift : N₁ → α → β} {singleList : List α} {extList : List β}

/-- Slot-`j` list coupling invariant: every entry `x ∈ singleList` recorded by the single-user
oracle belongs to the unique prefix `n₁` at discovery slot `j`
(`lookupSlot slots n₁ = some (j, none)`) and lifts via `lift n₁ x` into `extList`. -/
def SlotListCoupled (j : ℕ) (slots : List (N₁ × Option K')) (lift : N₁ → α → β)
    (singleList : List α) (extList : List β) : Prop :=
  ∀ x ∈ singleList, ∃ n₁, lookupSlot slots n₁ = some (j, none) ∧ lift n₁ x ∈ extList

/-- Empty single-user and extended lists satisfy `SlotListCoupled` trivially. -/
theorem SlotListCoupled.nil (j : ℕ) (lift : N₁ → α → β) :
    SlotListCoupled (K' := K') j [] lift [] [] :=
  fun _ h => nomatch h

/-- If prefix `n₁` already occupies slot `j` and `lift n₁ x` is absent from `extList`, then `x` is
absent from `singleList`. -/
theorem SlotListCoupled.not_mem_of_lookupSlot
    (h : SlotListCoupled j slots lift singleList extList)
    {n₁ : N₁} {x : α} (hlook : lookupSlot slots n₁ = some (j, none))
    (hnot : lift n₁ x ∉ extList) : x ∉ singleList := fun hm =>
  let ⟨_, hn₁', hmem⟩ := h x hm
  hnot ((lookupSlot_inj hlook hn₁').1 ▸ hmem)

/-- Before slot `j` has been assigned (`slots.length = j`), `singleList` contains no elements. -/
theorem SlotListCoupled.not_mem_of_length_eq
    (h : SlotListCoupled j slots lift singleList extList)
    (hlen : slots.length = j) (x : α) : x ∉ singleList := fun hm =>
  let ⟨_, hn₁', _⟩ := h x hm
  Nat.lt_irrefl _ (hlen.symm ▸ lookupSlot_lt hn₁')

/-- Prepending an arbitrary entry to `extList` preserves `SlotListCoupled`. -/
theorem SlotListCoupled.cons_ext (h : SlotListCoupled j slots lift singleList extList) (y : β) :
    SlotListCoupled j slots lift singleList (y :: extList) := fun z hz =>
  let ⟨n₁, h₁, h₂⟩ := h z hz
  ⟨n₁, h₁, .tail _ h₂⟩

/-- Prepending `(x, lift n₁ x)` to `(singleList, extList)` preserves `SlotListCoupled` when `n₁`
occupies slot `j`. -/
theorem SlotListCoupled.cons_both (h : SlotListCoupled j slots lift singleList extList)
    {n₁ : N₁} (hlook : lookupSlot slots n₁ = some (j, none)) (x : α) :
    SlotListCoupled j slots lift (x :: singleList) (lift n₁ x :: extList) := fun z hz =>
  (List.mem_cons.mp hz).elim (· ▸ ⟨n₁, hlook, .head _⟩) fun ht =>
    let ⟨n₁', h₁, h₂⟩ := h z ht
    ⟨n₁', h₁, .tail _ h₂⟩

/-- Prepending a fresh non-target slot `(n₁, w)` and an entry `y` to `extList` preserves
`SlotListCoupled`. -/
theorem SlotListCoupled.cons_slot_other (h : SlotListCoupled j slots lift singleList extList)
    {n₁ : N₁} (hnone : lookupSlot slots n₁ = none) (w : Option K') (y : β) :
    SlotListCoupled j ((n₁, w) :: slots) lift singleList (y :: extList) := fun z hz =>
  let ⟨n₁', h₁, h₂⟩ := h z hz
  ⟨n₁', lookupSlot_cons_of_none hnone h₁, .tail _ h₂⟩

/-- Opening slot `j` with fresh prefix `n₁` (`slots.length = j`) and prepending `(x, lift n₁ x)`
preserves `SlotListCoupled`. -/
theorem SlotListCoupled.cons_slot_target (h : SlotListCoupled j slots lift singleList extList)
    {n₁ : N₁} (hnone : lookupSlot slots n₁ = none) (hlen : slots.length = j) (x : α) :
    SlotListCoupled j ((n₁, none) :: slots) lift (x :: singleList) (lift n₁ x :: extList) :=
  fun z hz =>
    (List.mem_cons.mp hz).elim (· ▸ ⟨n₁, hlen ▸ lookupSlot_cons_self n₁ none slots, .head _⟩)
      fun ht =>
        let ⟨n₁', h₁, h₂⟩ := h z ht
        ⟨n₁', lookupSlot_cons_of_none hnone h₁, .tail _ h₂⟩

end SlotListCoupling

section SlotReductionPerKey

variable {N₁ K' Q₁ R₁ Q₂ R₂ St₁ St₂ StPre : Type} [DecidableEq N₁]
  {j : ℕ} {sampleKey' : ProbComp K'}
  (S : SlotHandlerSpec N₁ K' Q₁ R₁ Q₂ R₂ St₁ sampleKey' j)
  (L : LazySlotSpec N₁ K' Q₁ R₁ StPre) (kStar : K') (fill : St₁ → StPre)
  (Inv : St₁ → St₂ → Prop) (oSingle : Q₂ → StateT St₂ PMF R₂)
  (hPrefix : L.prefixOf = S.prefixOf)
  (hFillGuard : ∀ q s₁, L.guard q (fill s₁) = S.guard q s₁)
  (hFillCache : ∀ s₁, L.cacheOf (fill s₁) = (S.slotsOf s₁).map fun p => (p.1, p.2.getD kStar))
  (hHit : ∀ q s₁ s₂ idx k', Inv s₁ s₂ → S.guard q s₁ = true →
    lookupSlot (S.slotsOf s₁) (S.prefixOf q) = some (idx, some k') → idx ≠ j →
    Inv (S.onHit q s₁ idx k').2 s₂ ∧ S.slotsOf (S.onHit q s₁ idx k').2 = S.slotsOf s₁ ∧
    ((S.onHit q s₁ idx k').1, fill (S.onHit q s₁ idx k').2) = L.onHit q (fill s₁) idx k')
  (hSlot : ∀ q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
    lookupSlot (S.slotsOf s₁) (S.prefixOf q) = some (j, none) →
    ∃ r s₂', oSingle (S.queryOf q) s₂ = PMF.pure (r, s₂') ∧
      Inv (S.onSlotQuery q s₁ r).2 s₂' ∧ S.slotsOf (S.onSlotQuery q s₁ r).2 = S.slotsOf s₁ ∧
      ((S.onSlotQuery q s₁ r).1, fill (S.onSlotQuery q s₁ r).2) = L.onHit q (fill s₁) j kStar)
  (hNewQuery : ∀ q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
    lookupSlot (S.slotsOf s₁) (S.prefixOf q) = none → (S.slotsOf s₁).length = j →
    ∃ r s₂', oSingle (S.queryOf q) s₂ = PMF.pure (r, s₂') ∧
      Inv (S.onNewQuery q s₁ r).2 s₂' ∧
      S.slotsOf (S.onNewQuery q s₁ r).2 = (S.prefixOf q, none) :: S.slotsOf s₁ ∧
      ((S.onNewQuery q s₁ r).1, fill (S.onNewQuery q s₁ r).2) = L.onMiss q (fill s₁) j kStar)
  (hNewSample : ∀ q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
    lookupSlot (S.slotsOf s₁) (S.prefixOf q) = none → (S.slotsOf s₁).length ≠ j →
    ∀ k', Inv (S.onNewSample q s₁ k').2 s₂ ∧
      S.slotsOf (S.onNewSample q s₁ k').2 = (S.prefixOf q, some k') :: S.slotsOf s₁ ∧
      ((S.onNewSample q s₁ k').1, fill (S.onNewSample q s₁ k').2) =
        L.onMiss q (fill s₁) (S.slotsOf s₁).length k')
  (hFail : ∀ q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = false →
    Inv (S.onFail q s₁).2 s₂ ∧ S.slotsOf (S.onFail q s₁).2 = S.slotsOf s₁ ∧
    ((S.onFail q s₁).1, fill (S.onFail q s₁).2) = L.onFail q (fill s₁))

include hPrefix hFillGuard hFillCache hHit hSlot hNewQuery hNewSample hFail

/-- Single-step coupling preservation and projection to `L.preKeyOracle` for a `SlotHandlerSpec`.
-/
private theorem slotHandler_step_sim (q : Q₁) (s₁ : St₁) (s₂ : St₂) (hInv : Inv s₁ s₂)
    (hNone : ∀ n idx o, lookupSlot (S.slotsOf s₁) n = some (idx, o) → (o = none ↔ idx = j)) :
    let joint := (ProbOracleComp.runWith oSingle (S.handler q s₁) s₂).map
      fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
    (∀ a s', (a, s') ∈ joint.support →
      Inv s'.1 s'.2 ∧
      ∀ n idx o, lookupSlot (S.slotsOf s'.1) n = some (idx, o) → (o = none ↔ idx = j)) ∧
    joint.map (fun (a, s') => (a, fill s'.1)) =
      L.preKeyOracle (ProbComp.eval sampleKey') j kStar q (fill s₁) := by
  dsimp only [LazySlotSpec.preKeyOracle]
  rw [S.hHandler, hPrefix, hFillGuard, hFillCache, lookupSlot_map_getD]
  cases hcond : S.guard q s₁
  · obtain ⟨hI, hS, hP⟩ := hFail q s₁ s₂ hInv hcond
    simpa [runWith_norm, pmf_norm, hI, hS, hP] using hNone
  · simp only [↓reduceIte]
    rcases hlook : lookupSlot (S.slotsOf s₁) (S.prefixOf q) with _ | ⟨idx, _ | k'⟩
    · simp only [Option.map_none, List.length_map]
      by_cases hlen : (S.slotsOf s₁).length = j
      · obtain ⟨r, s₂', hSingle, hI, hS, hP⟩ := hNewQuery q s₁ s₂ hInv hcond hlook hlen
        simpa [hlen, runWith_norm, pmf_norm, hSingle, hI, hS, hP] using
          lookupSlot_cons_none_iff hNone (by simp [hlen])
      · have hNS := hNewSample q s₁ s₂ hInv hcond hlook hlen
        simp only [hlen, ↓reduceIte, runWith_norm, pmf_norm]
        refine ⟨fun _ _ hmem => ?_,
          congrArg (PMF.bind _) (funext fun k' => congrArg PMF.pure (hNS k').2.2)⟩
        supp_cases hmem with ⟨k', _, rfl, rfl⟩
        exact ⟨(hNS k').1, (hNS k').2.1 ▸ lookupSlot_cons_none_iff hNone (by simp [hlen])⟩
    · obtain rfl := (hNone _ idx none hlook).mp rfl
      obtain ⟨r, s₂', hSingle, hI, hS, hP⟩ := hSlot q s₁ s₂ hInv hcond hlook
      simpa [runWith_norm, pmf_norm, hSingle, hI, hS, hP] using hNone
    · obtain ⟨hI, hS, hP⟩ := hHit q s₁ s₂ idx k' hInv hcond hlook
        fun h => nomatch (hNone _ idx (some k') hlook).mpr h
      simpa [runWith_norm, pmf_norm, hI, hS, hP] using hNone

/-- Per-key coupling bridge equating a `SlotHandlerSpec` reduction run against single-user oracle
`oSingle` to `L.preKeyOracle` (shared by `hybridCPAReduction` and `slotIntCtxtReduction`). -/
theorem runWith_slotReduction_eq {α β γ : Type}
    (finishSingle : α → St₁ → γ) (winSingle : γ → St₂ → β) (winPre : α → StPre → β)
    (hWin : ∀ a s₁ s₂, Inv s₁ s₂ →
      (∀ n idx o, lookupSlot (S.slotsOf s₁) n = some (idx, o) → (o = none ↔ idx = j)) →
      winSingle (finishSingle a s₁) s₂ = winPre a (fill s₁))
    (prog : ProbOracleComp (fun _ : Q₁ => R₁) α) (s₁₀ : St₁) (s₂₀ : St₂)
    (hInitInv : Inv s₁₀ s₂₀) (hInitSlots : S.slotsOf s₁₀ = []) :
    (ProbOracleComp.runWith oSingle
      (((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) S.handler)
        prog).run s₁₀) >>= fun (a, st) => pure (finishSingle a st))
      s₂₀).map (fun (c, s₂) => winSingle c s₂) =
    (ProbOracleComp.runWith (L.preKeyOracle (ProbComp.eval sampleKey') j kStar) prog
      (fill s₁₀)).map fun (a, sp) => winPre a sp := by
  let joint (q : Q₁) (s : St₁ × St₂) :=
    (ProbOracleComp.runWith oSingle (S.handler q s.1) s.2).map fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)
  let fullInv (s : St₁ × St₂) : Prop :=
    Inv s.1 s.2 ∧ ∀ n idx o, lookupSlot (S.slotsOf s.1) n = some (idx, o) → (o = none ↔ idx = j)
  have hstep := slotHandler_step_sim S L kStar fill Inv oSingle hPrefix hFillGuard hFillCache hHit
    hSlot hNewQuery hNewSample hFail
  simp only [runWith_norm, pmf_norm]
  rw [← ProbOracleComp.runWith_map_state_of_invariant joint
    (L.preKeyOracle (ProbComp.eval sampleKey') j kStar) (fun s => fill s.1) fullInv
    (fun q s hs => (hstep q s.1 s.2 hs.1 hs.2).1) (fun q s hs => (hstep q s.1 s.2 hs.1 hs.2).2)
    prog (s₁₀, s₂₀) ⟨hInitInv, fun _ _ _ h => nomatch (hInitSlots ▸ h)⟩, PMF.map, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s₁, s₂⟩ hmem =>
    let hc := ProbOracleComp.runWith_invariant joint fullInv
      (fun q s hs => (hstep q s.1 s.2 hs.1 hs.2).1) prog (s₁₀, s₂₀)
      ⟨hInitInv, fun _ _ _ h => nomatch (hInitSlots ▸ h)⟩ a (s₁, s₂) hmem
    congrArg PMF.pure (hWin a s₁ s₂ hc.1 hc.2)

end SlotReductionPerKey

/-- Key-averaged coupling bridge equating a `SlotHandlerSpec` reduction run against a random
single-user key `sampleKey'` to a lazy `LazySlotSpec` oracle run (shared by `hybridCPAReduction`
and `slotIntCtxtReduction`). -/
theorem bind_runWith_slotReduction_eq_lazy {N₁ K' Q₁ R₁ Q₂ R₂ α β γ St₁ St₂ StPre : Type}
    [DecidableEq N₁] {j : ℕ} {sampleKey' : ProbComp K'}
    (S : SlotHandlerSpec N₁ K' Q₁ R₁ Q₂ R₂ St₁ sampleKey' j)
    (L : LazySlotSpec N₁ K' Q₁ R₁ StPre) (fill : K' → St₁ → StPre)
    (Inv : St₁ → St₂ → Prop) (oSingle : K' → Q₂ → StateT St₂ PMF R₂)
    (hPrefix : L.prefixOf = S.prefixOf)
    (hFillGuard : ∀ kStar q s₁, L.guard q (fill kStar s₁) = S.guard q s₁)
    (hFillCache : ∀ kStar s₁,
      L.cacheOf (fill kStar s₁) = (S.slotsOf s₁).map fun p => (p.1, p.2.getD kStar))
    (hHit : ∀ kStar q s₁ s₂ idx k', Inv s₁ s₂ → S.guard q s₁ = true →
      lookupSlot (S.slotsOf s₁) (S.prefixOf q) = some (idx, some k') → idx ≠ j →
      Inv (S.onHit q s₁ idx k').2 s₂ ∧ S.slotsOf (S.onHit q s₁ idx k').2 = S.slotsOf s₁ ∧
      ((S.onHit q s₁ idx k').1, fill kStar (S.onHit q s₁ idx k').2) =
        L.onHit q (fill kStar s₁) idx k')
    (hSlot : ∀ kStar q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
      lookupSlot (S.slotsOf s₁) (S.prefixOf q) = some (j, none) →
      ∃ r s₂', oSingle kStar (S.queryOf q) s₂ = PMF.pure (r, s₂') ∧
        Inv (S.onSlotQuery q s₁ r).2 s₂' ∧ S.slotsOf (S.onSlotQuery q s₁ r).2 = S.slotsOf s₁ ∧
        ((S.onSlotQuery q s₁ r).1, fill kStar (S.onSlotQuery q s₁ r).2) =
          L.onHit q (fill kStar s₁) j kStar)
    (hNewQuery : ∀ kStar q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
      lookupSlot (S.slotsOf s₁) (S.prefixOf q) = none → (S.slotsOf s₁).length = j →
      ∃ r s₂', oSingle kStar (S.queryOf q) s₂ = PMF.pure (r, s₂') ∧
        Inv (S.onNewQuery q s₁ r).2 s₂' ∧
        S.slotsOf (S.onNewQuery q s₁ r).2 = (S.prefixOf q, none) :: S.slotsOf s₁ ∧
        ((S.onNewQuery q s₁ r).1, fill kStar (S.onNewQuery q s₁ r).2) =
          L.onMiss q (fill kStar s₁) j kStar)
    (hNewSample : ∀ kStar q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = true →
      lookupSlot (S.slotsOf s₁) (S.prefixOf q) = none → (S.slotsOf s₁).length ≠ j →
      ∀ k', Inv (S.onNewSample q s₁ k').2 s₂ ∧
        S.slotsOf (S.onNewSample q s₁ k').2 = (S.prefixOf q, some k') :: S.slotsOf s₁ ∧
        ((S.onNewSample q s₁ k').1, fill kStar (S.onNewSample q s₁ k').2) =
          L.onMiss q (fill kStar s₁) (S.slotsOf s₁).length k')
    (hFail : ∀ kStar q s₁ s₂, Inv s₁ s₂ → S.guard q s₁ = false →
      Inv (S.onFail q s₁).2 s₂ ∧ S.slotsOf (S.onFail q s₁).2 = S.slotsOf s₁ ∧
      ((S.onFail q s₁).1, fill kStar (S.onFail q s₁).2) = L.onFail q (fill kStar s₁))
    (finishSingle : α → St₁ → γ) (winSingle : K' → γ → St₂ → β) (winPre : K' → α → StPre → β)
    (lazyFinish : α → StPre → PMF β)
    (hWin : ∀ kStar a s₁ s₂, Inv s₁ s₂ →
      (∀ n idx o, lookupSlot (S.slotsOf s₁) n = some (idx, o) → (o = none ↔ idx = j)) →
      winSingle kStar (finishSingle a s₁) s₂ = winPre kStar a (fill kStar s₁))
    (hFinishGt : ∀ kStar a st, j < (L.cacheOf st).length →
      (∀ x y, lookupSlot (L.cacheOf st) x = some (j, y) → y = kStar) →
      PMF.pure (winPre kStar a st) = lazyFinish a st)
    (hFinishLe : ∀ a st, (L.cacheOf st).length ≤ j →
      ((ProbComp.eval sampleKey').bind fun kStar => PMF.pure (winPre kStar a st)) = lazyFinish a st)
    (prog : ProbOracleComp (fun _ : Q₁ => R₁) α) (s₁₀ : St₁) (s₂₀ : St₂) (sp₀ : StPre)
    (hInitInv : Inv s₁₀ s₂₀) (hInitSlots : S.slotsOf s₁₀ = [])
    (hFillInit : ∀ kStar, fill kStar s₁₀ = sp₀) (hInitCache : L.cacheOf sp₀ = []) :
    ((ProbComp.eval sampleKey').bind fun kStar =>
      (ProbOracleComp.runWith (oSingle kStar)
        (((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) S.handler)
          prog).run s₁₀) >>= fun (a, st) => pure (finishSingle a st))
        s₂₀).map (fun (c, s₂) => winSingle kStar c s₂)) =
    (ProbOracleComp.runWith (L.oracle (ProbComp.eval sampleKey')) prog sp₀).bind
      fun (a, sp) => lazyFinish a sp := by
  have hperKey (kStar : K') := runWith_slotReduction_eq S L kStar (fill kStar) Inv (oSingle kStar)
    hPrefix (hFillGuard kStar) (hFillCache kStar) (hHit kStar) (hSlot kStar)
    (hNewQuery kStar) (hNewSample kStar) (hFail kStar) finishSingle (winSingle kStar)
    (winPre kStar) (hWin kStar) prog s₁₀ s₂₀ hInitInv hInitSlots
  simp_rw [hperKey, hFillInit, PMF.map]
  exact bind_runWith_preKey_eq_lazy L (ProbComp.eval sampleKey') j lazyFinish
    (fun kStar a st => PMF.pure (winPre kStar a st)) hFinishGt hFinishLe prog sp₀
    (by simp [hInitCache])

section LazyKdfBridge

variable {N₁ K' Q R α β γ St : Type} [DecidableEq N₁]
  (L : LazySlotSpec N₁ K' Q R St) (H : KdfHandlerSpec N₁ K' Q R St)
  (keyLaw : PMF K') (memOracle : N₁ → StateT (List (N₁ × K')) PMF K')
  (lazyFinish : α → St → PMF γ) (kdfFinish : α → St → ProbOracleComp (fun _ : N₁ => K') β)
  (proj : γ → β) (suppPred : γ → Prop) (q₁ : ℕ)
  (hPrefix : L.prefixOf = H.prefixOf) (hCache : L.cacheOf = H.cacheOf)
  (hGuard : L.guard = H.guard) (hFail : L.onFail = H.onFail)
  (hMemNone : ∀ cache n₁, cache.lookup n₁ = none →
    memOracle n₁ cache = keyLaw.bind fun k' => PMF.pure (k', (n₁, k') :: cache))
  (hHitEq : ∀ q st idx k', H.guard q st = true → idx < q₁ →
    L.onHit q st idx k' = H.onHit q st k')
  (hMissEq : ∀ q st k', H.guard q st = true → (H.cacheOf st).length < q₁ →
    L.onMiss q st (H.cacheOf st).length k' = H.onMiss q st k')

include hPrefix hCache hGuard hFail hMemNone hHitEq hMissEq

/-- Single-query step equivalence between `L.oracle` and a `KdfHandlerSpec` paired with a
memoizing oracle `memOracle`. -/
private theorem eval_lazy_step_eq_kdf (q : Q) (cont : R → ProbOracleComp (fun _ : Q => R) α)
    (st : St)
    (hFailStep :
      let r := H.onFail q st
      let μ := (ProbOracleComp.runWith (L.oracle keyLaw) (cont r.1) r.2).bind
        fun (a, s) => lazyFinish a s
      μ.map proj =
        ((ProbOracleComp.runWith
          (fun q' (s : St × List (N₁ × K')) =>
            (ProbOracleComp.runWith memOracle (H.handler q' s.1) s.2).map
              fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
          (cont r.1) (r.2, H.cacheOf r.2)).bind fun (a, s₁, c) =>
            (ProbOracleComp.runWith memOracle (kdfFinish a s₁) c).map Prod.fst) ∧
      ∀ x ∈ μ.support, suppPred x)
    (hHitStep : ∀ idx k', H.okOf st = true →
      lookupSlot (H.cacheOf st) (H.prefixOf q) = some (idx, k') →
      let r := H.onHit q st k'
      let μ := (ProbOracleComp.runWith (L.oracle keyLaw) (cont r.1) r.2).bind
        fun (a, s) => lazyFinish a s
      μ.map proj =
        ((ProbOracleComp.runWith
          (fun q' (s : St × List (N₁ × K')) =>
            (ProbOracleComp.runWith memOracle (H.handler q' s.1) s.2).map
              fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
          (cont r.1) (r.2, H.cacheOf r.2)).bind fun (a, s₁, c) =>
            (ProbOracleComp.runWith memOracle (kdfFinish a s₁) c).map Prod.fst) ∧
      ∀ x ∈ μ.support, suppPred x)
    (hMissStep : ∀ k', H.okOf st = true →
      lookupSlot (H.cacheOf st) (H.prefixOf q) = none →
      let r := H.onMiss q st k'
      let μ := (ProbOracleComp.runWith (L.oracle keyLaw) (cont r.1) r.2).bind
        fun (a, s) => lazyFinish a s
      μ.map proj =
        ((ProbOracleComp.runWith
          (fun q' (s : St × List (N₁ × K')) =>
            (ProbOracleComp.runWith memOracle (H.handler q' s.1) s.2).map
              fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
          (cont r.1) (r.2, H.cacheOf r.2)).bind fun (a, s₁, c) =>
            (ProbOracleComp.runWith memOracle (kdfFinish a s₁) c).map Prod.fst) ∧
      ∀ x ∈ μ.support, suppPred x)
    (hboundHit : H.okOf st = true → (H.cacheOf st).length ≤ q₁)
    (hboundMiss : H.okOf st = true → lookupSlot (H.cacheOf st) (H.prefixOf q) = none →
      (H.cacheOf st).length < q₁) :
    let μ := (ProbOracleComp.runWith (L.oracle keyLaw) (ProbOracleComp.query q >>= cont) st).bind
      fun (a, st') => lazyFinish a st'
    μ.map proj =
      ((ProbOracleComp.runWith
        (fun q' (s : St × List (N₁ × K')) =>
          (ProbOracleComp.runWith memOracle (H.handler q' s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        (ProbOracleComp.query q >>= cont) (st, H.cacheOf st)).bind fun (a, s₁, c) =>
          (ProbOracleComp.runWith memOracle (kdfFinish a s₁) c).map Prod.fst) ∧
    ∀ x ∈ μ.support, suppPred x := by
  dsimp only
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind, PMF.bind_bind,
    LazySlotSpec.oracle, hPrefix, hCache, hGuard, hFail, H.hHandler q st]
  cases hcond : H.guard q st
  · simpa only [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind, ← H.hFailCache q st] using hFailStep
  · have hok := H.hGuardOk q st hcond
    simp only [hcond, ↓reduceIte, ← lookupSlot_snd_eq_lookup (H.cacheOf st) (H.prefixOf q)]
    rcases hlook : lookupSlot (H.cacheOf st) (H.prefixOf q) with _ | ⟨idx, k'⟩
    · have hlt := hboundMiss hok hlook
      simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        hMemNone _ _ ((lookupSlot_snd_eq_lookup _ _).symm.trans (congrArg _ hlook)),
        pmf_norm, Prod.map_apply, id_eq]
      exact ⟨congrArg (PMF.bind keyLaw) (funext fun k' => by
          rw [hMissEq q st k' hcond hlt, ← PMF.map_bind, ← H.hMissCache q st k']
          exact (hMissStep k' hok hlook).1),
        fun x hmem =>
          let ⟨k', _, hk'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
          (hMissStep k' hok hlook).2 x (hMissEq q st k' hcond hlt ▸ hk')⟩
    · have hidx := (lookupSlot_lt hlook).trans_le (hboundHit hok)
      simpa only [Option.map_some, hHitEq q st idx k' hcond hidx, ProbOracleComp.runWith_pure,
        PMF.pure_map, PMF.pure_bind, ← H.hHitCache q st k'] using hHitStep idx k' hok hlook

/-- Inductive budget-tracked version of `eval_lazy_eq_kdfLoop` over `PrefixBudgeted`. -/
private theorem eval_lazy_eq_kdfLoop_aux (outPrefix : α → Option N₁)
    (hFinish : ∀ a st,
      (H.okOf st = true → (H.cacheOf st).length ≤ q₁) →
      (∀ p, outPrefix a = some p → H.okOf st = true → lookupSlot (H.cacheOf st) p = none →
        (H.cacheOf st).length < q₁) →
      (lazyFinish a st).map proj =
        (ProbOracleComp.runWith memOracle (kdfFinish a st) (H.cacheOf st)).map Prod.fst ∧
      ∀ x ∈ (lazyFinish a st).support, suppPred x)
    {seen : List N₁} {budget : ℕ} {prog : ProbOracleComp (fun _ : Q => R) α}
    (hbud : PrefixBudgeted H.prefixOf outPrefix seen budget prog) (st : St)
    (hinv : H.okOf st = true →
      (∀ p ∈ seen, p ∈ (H.cacheOf st).map Prod.fst) ∧ (H.cacheOf st).length + budget ≤ q₁) :
    let μ := (ProbOracleComp.runWith (L.oracle keyLaw) prog st).bind fun (a, st') =>
      lazyFinish a st'
    μ.map proj =
      ((ProbOracleComp.runWith
        (fun q' (s : St × List (N₁ × K')) =>
          (ProbOracleComp.runWith memOracle (H.handler q' s.1) s.2).map
            fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
        prog (st, H.cacheOf st)).bind fun (a, s₁, c) =>
          (ProbOracleComp.runWith memOracle (kdfFinish a s₁) c).map Prod.fst) ∧
    ∀ x ∈ μ.support, suppPred x := by
  have stepEq := eval_lazy_step_eq_kdf L H keyLaw memOracle lazyFinish kdfFinish proj suppPred q₁
    hPrefix hCache hGuard hFail hMemNone hHitEq hMissEq
  induction hbud generalizing st with
  | pureSeen ha =>
    simpa only [runWith_norm, pmf_norm] using
      hFinish _ st (fun hok => Nat.le_of_add_right_le (hinv hok).2) fun p hp hok hnone =>
        absurd hnone (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 p (ha p hp)))
  | pureFresh =>
    simpa only [runWith_norm, pmf_norm] using
      hFinish _ st (fun hok => Nat.le_of_add_right_le (hinv hok).2)
        fun _ _ hok _ => Nat.lt_of_add_right_lt (Nat.lt_of_succ_le (hinv hok).2)
  | sample _ ih =>
    dsimp only
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_bind,
      PMF.map_bind, PMF.bind_bind]
    exact ⟨congrArg (PMF.bind _) (funext fun r => (ih r st hinv).1), fun x hmem =>
      let ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      (ih r st hinv).2 x hr⟩
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    exact stepEq q _ st (ih _ _ fun h => Bool.noConfusion (H.hFailOk q st ▸ h))
      (fun _ k' hok _ => ih _ _ fun _ => (H.hHitCache q st k').symm ▸ hinv hok)
      (fun _ hok hn => absurd hn (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 _ hmem)))
      (fun hok => Nat.le_of_add_right_le (hinv hok).2)
      (fun hok hn => absurd hn (lookupSlot_ne_none_of_mem_fst ((hinv hok).1 _ hmem)))
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    exact stepEq q _ st (ih _ _ fun h => Bool.noConfusion (H.hFailOk q st ▸ h))
      (fun _ k' hok hl => ih _ _ fun _ =>
        ⟨fun p hp => (H.hHitCache q st k').symm ▸
          (List.mem_cons.mp hp).elim (· ▸ mem_fst_of_lookupSlot_eq_some hl) ((hinv hok).1 p),
          (H.hHitCache q st k').symm ▸ Nat.le_trans (Nat.le_succ _) (hinv hok).2⟩)
      (fun k' hok _ => ih _ _ fun _ =>
        ⟨fun p hp => (H.hMissCache q st k').symm ▸
          (List.mem_cons.mp hp).elim (· ▸ .head _) (.tail _ <| (hinv hok).1 p ·),
          by simpa only [H.hMissCache, List.length_cons, Nat.add_right_comm, Nat.add_assoc]
            using (hinv hok).2⟩)
      (fun hok => Nat.le_of_add_right_le (hinv hok).2)
      (fun hok _ => Nat.lt_of_add_right_lt (Nat.lt_of_succ_le (hinv hok).2))

/-- Shared ideal-PRF equivalence for `PrefixBudgeted` adversaries: running `L.oracle` and
`lazyFinish` matches running the `KdfHandlerSpec` reduction against a memoizing oracle `memOracle`,
while certifying `suppPred` across the lazy output support. -/
theorem eval_lazy_eq_kdfLoop (outPrefix : α → Option N₁)
    (hFinish : ∀ a st,
      (H.okOf st = true → (H.cacheOf st).length ≤ q₁) →
      (∀ p, outPrefix a = some p → H.okOf st = true → lookupSlot (H.cacheOf st) p = none →
        (H.cacheOf st).length < q₁) →
      (lazyFinish a st).map proj =
        (ProbOracleComp.runWith memOracle (kdfFinish a st) (H.cacheOf st)).map Prod.fst ∧
      ∀ x ∈ (lazyFinish a st).support, suppPred x)
    {prog : ProbOracleComp (fun _ : Q => R) α}
    (hbud : PrefixBudgeted H.prefixOf outPrefix [] q₁ prog)
    (st₀ : St) (hInitCache : H.cacheOf st₀ = []) :
    let μ := (ProbOracleComp.runWith (L.oracle keyLaw) prog st₀).bind fun (a, st') =>
      lazyFinish a st'
    μ.map proj =
      (ProbOracleComp.runWith memOracle
        (((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) H.handler)
          prog).run st₀) >>= fun (a, st') => kdfFinish a st') []).map Prod.fst ∧
    ∀ x ∈ μ.support, suppPred x := by
  obtain ⟨heq, hsupp⟩ := eval_lazy_eq_kdfLoop_aux L H keyLaw memOracle lazyFinish
    kdfFinish proj suppPred q₁ hPrefix hCache hGuard hFail hMemNone hHitEq hMissEq outPrefix
    hFinish hbud st₀ (fun _ => ⟨by simp, by simp [hInitCache]⟩)
  refine ⟨heq.trans ?_, hsupp⟩
  simp only [runWith_norm, pmf_norm, hInitCache]
  rfl

end LazyKdfBridge

end NonceExtension.Internal

end Protocols.AEAD

end Cslib.Crypto
