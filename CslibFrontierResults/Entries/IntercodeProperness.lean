/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.IntercodeProperness

/-!
# Collected results: properness in the intercode hierarchy (Fig. 6.2)
-/

register_result "intercode-hierarchy-properness" where
  title := "Strict edges of the intercode hierarchy: inter_n ⊊ inter_{n+1}, \
    (m+1)-inter_n ⊊ m-inter_n for m ≤ 2n, (m+1)-inter ⊊ m-inter, inter ⊊ m-inter"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "the properness of 𝓛_inter_n ⊆ 𝓛_inter_{n+1} stated after (C_inter_n), and the \
        strict hierarchy drawn in Fig. 6.2",
      locator := "Vol. 1, Ch. 8, §6, pp. 554–556" }
  ]
  theorems := [
    Cslib.Language.isIntercode_succ_linearIntercodeWitness,
    Cslib.Language.not_isIntercode_linearIntercodeWitness,
    Cslib.Language.isMIntercodeOfIndex_cyclicIntercodeWitness,
    Cslib.Language.not_isMIntercodeOfIndex_cyclicIntercodeWitness,
    Cslib.Language.isMIntercode_cyclicIntercodeWitness,
    Cslib.Language.not_isMIntercode_cyclicIntercodeWitness,
    Cslib.Language.not_isIntercode_cyclicIntercodeWitness
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21374 at commit \
    a4c39492a7 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    534–536 and 554–557 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21374#issuecomment-7996989430; agent \
    review, not human review."
  scope := "Binary witnesses over any two distinct letters a, b; the witness families are \
    original to this formalization (the chapter credits Fig. 6.2 to [65] and gives no \
    witnesses). Letters i ∈ ℕ are encoded as the blocks a bⁱ⁺¹ a (blockWord). \
    linearIntercodeWitness a b n, the encodings of the words [i, i + 1] with i ≤ 2n, is an \
    intercode of index n + 1 and not of index n, for every n (so 𝓛_inter_n ⊊ 𝓛_inter_{n+1} and \
    𝓛_inter_n ⊊ 𝓛_inter). cyclicIntercodeWitness a b (m + 1), the encodings of \
    [i, (i + 1) mod (m + 1)] with i ≤ m, is an m-intercode of index n for m ≤ 2n but not an \
    (m + 1)-intercode of any index n, and it is not an intercode of any index; this gives the \
    row edges 𝓛_(m+1)-inter_n ⊊ 𝓛_m-inter_n for m ≤ 2n (Fig. 6.2 draws rows from m = 2; \
    m ∈ {0, 1} are additions) (including \
    𝓛_inter_n = 𝓛_(2n+1)-inter_n ⊊ 𝓛_2n-inter_n), the top edges 𝓛_(m+1)-inter ⊊ 𝓛_m-inter, \
    and 𝓛_inter ⊊ 𝓛_m-inter for every m. Not covered: the column edges \
    𝓛_m-inter_n ⊊ 𝓛_m-inter_{n+1} and 𝓛_m-inter_n ⊊ 𝓛_m-inter for 2 ≤ m ≤ 2n (for m ≥ 2n + 1 \
    they follow from the linear witnesses and the collapse at m = 2n + 1); a violation of \
    C_inter_n among the two-letter encoded words is a chain, and a chain of 2n + 1 words with \
    at most 2n distinct words can be pumped, so these witnesses cannot separate them."

register_result "intercodes-bifix-uniformly-synchronous" where
  title := "Intercodes of index n are exactly the bifix codes that are uniformly synchronous with \
    delay n"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "the inclusion 𝓛_inter ⊆ 𝓛_b ∩ 𝓛_unif-synch ∩ Q, with 𝓛_unif-synch from \
        Definition 4.2 for the noiseless channel and η = *",
      locator := "Vol. 1, Ch. 8, §4, pp. 535–536, and §6, pp. 554–555" }
  ]
  theorems := [
    Cslib.Language.isIntercode_iff_isBiprefix_isUniformlySynchronous,
    Cslib.Language.exists_isIntercode_iff
  ]
  corollaries := [
    Cslib.Language.IsBiprefix.isIntercode_of_isUniformlySynchronous
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21374 at commit \
    a4c39492a7 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    534–536 and 554–557 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21374#issuecomment-7996989430; agent \
    review, not human review."
  scope := "IsUniformlySynchronous K n is Definition 4.2 for the noiseless channel and η = * \
    (u w v ∈ K* with w a product of n codewords implies u w, w v ∈ K*), as the chapter \
    specializes it on p. 536. Proved: IsIntercode n K holds iff [] ∉ K, K is bifix and K is \
    uniformly synchronous with delay n; hence 𝓛_inter = 𝓛_b ∩ 𝓛_unif-synch ∩ Q. The direction \
    from intercodes is the inclusion stated on pp. 554–555; the converse is not in the chapter. \
    The chapter states on p. 555 that 𝓛_inter is a proper subclass of \
    𝓛_b ∩ 𝓛_unif-synch ∩ Q; for this definition of uniform synchronization the two classes are \
    equal, so that properness claim does not hold."
