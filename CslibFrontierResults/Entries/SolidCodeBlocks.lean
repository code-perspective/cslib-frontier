/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidBlocks

/-!
# Collected results: solid codes inside `a⁺b⁺`
-/

register_result "solid-codes-in-a-plus-b-plus" where
  title := "A solid code contains at most one word of a⁺b⁺"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark following Lemma 11.1 (case k = 0)",
      locator := "Section 11, p. 592" }
  ]
  theorems := [
    Cslib.Language.IsSolid.subsingleton_inter_posPowAppend
  ]
  corollaries := [
    Cslib.Language.isSolid_singleton_replicate_append_replicate,
    Cslib.Language.isSolid_iff_subsingleton_of_subset_posPowAppend
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-solid-codes-in-a-plus-b-plus at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957786947; \
    agent review, not human review."
  scope := "For letters `a`, `b` of an arbitrary alphabet, proves that a solid code \
    (`IsSolid`: no empty word, infix-free, overlap-free) contains at most one word \
    `a^m b^n` with `m, n ≥ 1`. This is the bound `|C ∩ 0⁺1⁺| ≤ 1` that the remark following \
    Lemma 11.1 states for the case `k = 0` (over the alphabet `{0, 1}`); the remark states only \
    this bound. The corollaries are not taken from the source: for `a ≠ b`, that `{a^m b^n}` \
    is a solid code, and hence the reverse implication of the characterization (a language \
    inside `a⁺b⁺` is a solid code iff it has at most one element), are elementary consequences \
    of the definition, since `a^m b^n` has no nonempty proper border. The printed converse part \
    of Lemma 11.1 is for positive `k` and is not used. The general Lemma 11.1 is the entry \
    `solid-codes-in-zero-plus-x-star-one-plus`, and Theorem 11.8 is the entry \
    `non-extendable-solid-codes-two-or-four-blocks`; Theorems 11.9–11.11 are not formalized."
