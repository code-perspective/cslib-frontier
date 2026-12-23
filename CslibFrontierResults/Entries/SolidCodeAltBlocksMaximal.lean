/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximal

/-!
# Collected results: non-extendable solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`
-/

register_result "non-extendable-solid-codes-two-or-four-blocks" where
  title := "Non-extendable solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺ are of type O, FF, II, IF or FI"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.8",
      locator := "Section 11, p. 593" }
  ]
  theorems := [
    Cslib.Language.maximal_isSolid_twoOrFourBlocks_iff
  ]
  corollaries := [
    Cslib.Language.solidityConditionAt_one_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21379 at commit \
    407de9ceb0 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    592–594 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21379#issuecomment-7997463857; agent \
    review, not human review."
  scope := "For distinct letters `a`, `b` (the source's `0`, `1`) of an arbitrary alphabet and \
    `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` (`twoOrFourBlocks`): `C` is a solid code that is not a proper subset \
    of a solid code `C' ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` (Mathlib's `Maximal` for the predicate \
    `IsSolid D ∧ D ⊆ twoOrFourBlocks a b`) iff there are `f`, `g` as in Lemma 11.1 (positive \
    on the `N_k = blockShapes a b C k`, satisfying `Sol(N, f, g)`, and giving the only word of \
    `C` of each shape in `N_k`) such that `(N, f, g)` is of one of the five types `O`, `FF`, \
    `II`, `IF`, `FI` printed on p. 593 (`NonExtendableType.Holds`). Both directions are \
    proved. The type conditions do not repeat `Sol(N, f, g)`, which the source also lists in \
    types `FF`, `II`, `IF`, `FI`, because it is already part of `f`, `g` being as in Lemma \
    11.1. The chapter credits Theorem 11.8 to its reference [55] and gives no proof; the proof \
    here is original, and [55] was not consulted. The corollary (not stated in the source) \
    rewrites `Sol` at `k = 1` as `y₂ < f(x) ∨ x₁ < g(y)` for all `x, y ∈ N₁`. Not formalized: \
    Theorem 11.9 (maximal solid codes over `X`, pp. 593–594) and Theorem 11.10 (p. 594)."
