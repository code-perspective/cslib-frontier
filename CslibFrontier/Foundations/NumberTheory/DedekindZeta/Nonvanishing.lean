/-
Copyright (c) 2026 Abdulrahman Diaa, Axiom Math, The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Axiom Math, The FLT Project
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.HolomorphicContinuation
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.ThreeFourOne

/-!
# Unconditional non-vanishing of `dedekindZeta` on `Re(s) = 1`

Composes the Hecke meromorphic continuation
`Cslib.ForMathlib.NumberTheory.DedekindZeta.zetaContinuation` with the conditional `3-4-1`
boundary non-vanishing lemma
`Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_extension_ne_zero_of_re_eq_one` to
establish unconditional non-vanishing on the entire line `Re(s) = 1`, together with the genuine
simple pole (nonzero residue `NumberField.dedekindZeta_residue K`) at `s = 1`
([Landau1903], Part II, Introduction, fact 2, p. 666).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_continuation_ne_zero_of_re_eq_one`:
  any function holomorphic on `{1}ᶜ` agreeing with `NumberField.dedekindZeta K` on `1 < z.re`
  satisfies `f s ≠ 0` whenever `s.re = 1` and `s ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.exists_zetaContinuation_ne_zero_of_re_eq_one`:
  unconditional existence of the meromorphic continuation `f` of `NumberField.dedekindZeta K`
  with `(s - 1) * f s` agreeing away from `1` with an entire `g` satisfying
  `g 1 = (NumberField.dedekindZeta_residue K : ℂ) ≠ 0`, `f s ≠ 0` everywhere on
  `{s | s.re = 1 ∧ s ≠ 1}`, non-vanishing on a punctured neighborhood of `1`, and a genuine pole
  (`¬ ContinuousAt f 1`) at `s = 1`.

## References

* E. Landau, *Neuer Beweis des Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56
  (1903), 645–670 (`[Landau1903]`, Part II, Introduction, fact 2, p. 666 / PDF p. 23).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Filter Topology NumberField

/-- Any extension `f : ℂ → ℂ` of `NumberField.dedekindZeta K` from `{z | 1 < z.re}` that is
complex differentiable on `{1}ᶜ` has no zeros on `{s | s.re = 1 ∧ s ≠ 1}`. -/
theorem dedekindZeta_continuation_ne_zero_of_re_eq_one
    (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hf_eq : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z)
    {s : ℂ} (hs_re : s.re = 1) (hs_ne : s ≠ 1) :
    f s ≠ 0 := by
  have h2s_ne : 2 * s - 1 ≠ 1 := by
    intro h
    apply hs_ne
    linear_combination (1 / 2 : ℂ) * h
  exact dedekindZeta_extension_ne_zero_of_re_eq_one K hf_eq hs_re
    (hf_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hs_ne))
    (hf_diff.differentiableAt (isOpen_compl_singleton.mem_nhds h2s_ne)).continuousAt

/-- **Unconditional non-vanishing of the Dedekind zeta function on `Re(s) = 1`**
([Landau1903], Part II, Introduction, fact 2, p. 666): there exists a meromorphic continuation
`f : ℂ → ℂ` of `NumberField.dedekindZeta K`, holomorphic on `{1}ᶜ` and meromorphic at `s = 1`,
such that:
1. `(s - 1) * f s` agrees away from `1` with an entire function `g` satisfying
   `g 1 = (dedekindZeta_residue K : ℂ) ≠ 0`;
2. `f s = dedekindZeta K s` for all `1 < s.re`;
3. `f s ≠ 0` for all `s` with `s.re = 1` and `s ≠ 1`;
4. `f` is nonzero on a punctured neighborhood of `1` and has a genuine pole (`¬ ContinuousAt f 1`)
   at `s = 1`. -/
theorem exists_zetaContinuation_ne_zero_of_re_eq_one
    (K : Type*) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      MeromorphicAt f 1 ∧
      (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ s ≠ 1, (s - 1) * f s = g s) ∧
        g 1 = (dedekindZeta_residue K : ℂ) ∧ g 1 ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
      (∀ s : ℂ, s.re = 1 → s ≠ 1 → f s ≠ 0) ∧
      (∀ᶠ s in 𝓝[≠] (1 : ℂ), f s ≠ 0) ∧
      ¬ ContinuousAt f 1 := by
  obtain ⟨f, hf_diff, hf_mero, ⟨g, hg_diff, hg_eq⟩, hf_eq⟩ := zetaContinuation K
  have hg1 : g 1 = (dedekindZeta_residue K : ℂ) := by
    have hmap : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ (1 : ℝ) + x) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using by simpa using hx
    have hlim_rhs : Tendsto (fun x : ℝ ↦ g (1 + (x : ℂ))) (𝓝[>] 0)
        (𝓝 (dedekindZeta_residue K : ℂ)) := by
      refine ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : (1 : ℂ) + (x : ℂ) ≠ 1 := by
        simpa [Complex.ext_iff] using ne_of_gt hx
      have hre : 1 < ((1 : ℂ) + (x : ℂ)).re := by simpa using hx
      simp [← hg_eq _ hne, hf_eq _ hre]
    have hlim_lhs : Tendsto (fun x : ℝ ↦ g (1 + (x : ℂ))) (𝓝[>] 0) (𝓝 (g 1)) := by
      have hc : Continuous (fun x : ℝ ↦ g (1 + (x : ℂ))) :=
        hg_diff.continuous.comp (by fun_prop)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hg1_ne : g 1 ≠ 0 := by
    rw [hg1]
    exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have hev_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), f s ≠ 0 := by
    have hg_ne : ∀ᶠ s in 𝓝 (1 : ℂ), g s ≠ 0 :=
      (hg_diff.continuous.continuousAt (x := 1)).eventually_ne hg1_ne
    filter_upwards [hg_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hgs hsne
    intro hfs
    apply hgs
    rw [← hg_eq s hsne, hfs, mul_zero]
  have hnot_cont : ¬ ContinuousAt f 1 := by
    intro hcont
    have hlim0 : Tendsto (fun s : ℂ ↦ (s - 1) * f s) (𝓝[≠] 1) (𝓝 0) := by
      have hsub : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using
          ((continuous_sub_right (1 : ℂ)).continuousAt (x := (1 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using hsub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hlimg : Tendsto (fun s : ℂ ↦ (s - 1) * f s) (𝓝[≠] 1) (𝓝 (g 1)) :=
      (hg_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hg_eq s hs).symm)
    exact hg1_ne (tendsto_nhds_unique hlimg hlim0)
  refine ⟨f, hf_diff, hf_mero, ⟨g, hg_diff, hg_eq, hg1, hg1_ne⟩, hf_eq, ?_, hev_ne, hnot_cont⟩
  intro s hs_re hs_ne
  exact dedekindZeta_continuation_ne_zero_of_re_eq_one K hf_diff hf_eq hs_re hs_ne

private example :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = dedekindZeta ℚ s) ∧
      (∀ s : ℂ, s.re = 1 → s ≠ 1 → f s ≠ 0) ∧
      ¬ ContinuousAt f 1 := by
  obtain ⟨f, hf_diff, _, _, hf_eq, hf_ne, _, hnot_cont⟩ :=
    exists_zetaContinuation_ne_zero_of_re_eq_one ℚ
  exact ⟨f, hf_diff, hf_eq, hf_ne, hnot_cont⟩

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
