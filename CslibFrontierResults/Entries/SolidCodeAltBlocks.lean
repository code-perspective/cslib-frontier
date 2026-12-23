/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidAltBlocks

/-!
# Collected results: solid codes in `0⁺X*1⁺` and the solidity condition
-/

register_result "solid-codes-in-zero-plus-x-star-one-plus" where
  title := "Solid codes in 0⁺X*1⁺ are described by the solidity condition Sol(N, f, g)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Solidity condition Sol(N, f, g) and Lemma 11.1",
      locator := "Section 11, p. 592" }
  ]
  theorems := [
    Cslib.Language.IsSolid.exists_solidityCondition,
    Cslib.Language.isSolid_setOf_altBlockWord
  ]
  corollaries := [
    Cslib.Language.isSolid_iff_exists_solidityConditionAt,
    Cslib.Language.IsSolid.subsingleton_inter_posPowWrap
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21368 at commit \
    84fab20333 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    592 and 593 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21368#issuecomment-7996337495; delta \
    re-check by claude-source-21368-delta at commit a585c2cb74 after review changes (a ≠ b \
    dropped from the forward direction): \
    https://github.com/cslib-community/cslib-frontier/pull/21368#issuecomment-7997832862; agent \
    review, not human review."
  scope := "For letters `a`, `b` (the source's `0`, `1`) of an arbitrary alphabet, defines the \
    sets `N_k` of `2k`-tuples of positive integers whose block shape `0⁺1^x₁0^x₂⋯0^x₂ₖ1⁺` meets a \
    language `C` (`blockShapes`) and the solidity condition `Sol(N, f, g)` (`SolidityConditionAt` \
    for one `k`, `SolidityCondition` for all `k`), as printed on p. 592. Proves both parts of \
    Lemma 11.1: (forward) every solid code `C` has `f`, `g` positive on `N_k` with `Sol(N, f, g)` \
    and `C ∩ 0⁺1^x₁⋯0^x₂ₖ1⁺ = {0^f(x) 1^x₁ ⋯ 0^x₂ₖ 1^g(x)}` for all `x ∈ N_k`; (converse) if the \
    `N_k` consist of positive tuples and `f`, `g` are positive and satisfy Sol at `k`, the \
    codewords `{0^f(x) 1^x₁ ⋯ 0^x₂ₖ 1^g(x) | x ∈ N_k}` form a solid code. The chapter credits \
    Lemma 11.1 to its reference [55] and gives no proof; the proofs here are original, and [55] \
    was not consulted. Generalizations: the forward part does not assume `C ⊆ 0⁺X*1⁺`, `X = {0, \
    1}` or `a ≠ b`; the converse assumes `a ≠ b` and holds for every `k` (also `k = 0` and empty \
    `N_k`) and uses Sol only at `k`. The corollaries are not from the source: a language all of \
    whose words have the shape of a positive `2k`-tuple for one fixed `k` is solid iff such `f`, \
    `g` exist (combining both parts), and a solid code has at most one word of `a⁺ w b⁺` for any \
    word `w` (the uniqueness step). As the source remarks, Sol does not control different `k`, so \
    no characterization of all solid codes in `0⁺X*1⁺` is claimed. Theorem 11.8 is the entry \
    `non-extendable-solid-codes-two-or-four-blocks`. Not formalized: Theorems 11.9–11.11."
