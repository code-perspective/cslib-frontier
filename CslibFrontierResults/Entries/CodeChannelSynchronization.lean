/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronization

/-!
# Collected results: synchronization and decoding over a channel
-/

register_result "channel-synchronization-decodability" where
  title := "Uniform synchronization and right decodability over a channel (η = *); \
    {0001, 01011} is not uniformly synchronous for δ(1, 5)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 4.2–4.4 (η = *), Remark 4.1 (η = *, time-independent \
        channels), Theorem 4.4 (η = *), Example 4.2 (noiseless delay 1 and \
        non-synchronization for δ(1, 5))",
      locator := "Section 4, pp. 535–539" }
  ]
  theorems := [
    Cslib.Language.Channel.IsUniformlySynchronous.isRightDecodable,
    Cslib.Language.Channel.not_isUniformlySynchronous_deletion_example42,
    Cslib.Language.Channel.IsRightDecodable.isAdmissibleFor
  ]
  corollaries := [
    Cslib.Language.Channel.isUniformlySynchronous_noiseless_iff,
    Cslib.Language.Channel.isSynchronizingPair_noiseless_iff,
    Cslib.Language.Channel.isRightDecodable_noiseless_iff,
    Cslib.Language.Channel.isUniformlySynchronous_noiseless_example42,
    Cslib.Language.Channel.isAdmissibleFor_noiseless_iff,
    Cslib.Language.Channel.IgnoresTime.isAdmissibleFor_iff,
    Cslib.Language.Channel.ignoresTime_deletion,
    Cslib.Language.Channel.ignoresTime_noiseless
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21314 at commit \
    79fccb17de against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    522–523 and 535–539 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21314#issuecomment-7996351151; agent \
    review, not human review."
  scope := "On the channel model of p-channels-error-correcting-codes (finite and right-infinite \
    word schemata), defines for finite messages (η = *) and arbitrary channels: admissibility of \
    a finite output factorization for a finite input factorization (Definition 3.2 together with \
    the output condition), uniform (γ, *)-synchronization with delay n (Definition 4.2), \
    (γ, *)-synchronizing pairs (Definition 4.3) and right (γ, *)-decodability with delay d \
    (Definition 4.4). Unlike Definition 3.2, admissible factorizations may have empty factors, \
    since Definitions 4.2–4.4 apply admissibility to (u)(w')(v) with u, v possibly λ; [Inhabited \
    α] is inherited from Channel.IsAdmissible. A delay is any n for which the \
    property holds, not necessarily the least; over a channel the property at one delay need \
    not carry over to larger delays (pp. 535 and 538). The standing assumptions \
    that γ is a P-channel and K is (γ, *)-correcting are hypotheses where used, not part of the \
    definitions. For the noiseless channel the three notions are the existing noiseless ones \
    (uniformly-synchronous-codes, finite-deciphering-delay-omega-codes), as pp. 536 and 539 \
    state. Theorem 4.4 (η = *) is proved over any channel from (γ, *)-correction alone. Remark \
    4.1 is proved for channels whose relation ignores the times of instances, such as δ(m, l) \
    and the noiseless channel; the source gives no proof, and for time-dependent channels the \
    admissibility of Definition 3.2 refers to all times at which the output is received, which \
    the hypotheses of Definition 4.4 do not control. Example 4.2, with δ(m, l) from \
    deletion-channel-correcting-examples: {0001, 01011} is uniformly synchronous with delay 1 \
    for the noiseless channel and, for δ(1, 5), not uniformly (γ, *)-synchronous with any delay; \
    the source's witness u x v = (0011)(0111)ⁿ is checked, and that x v = (1011)ⁿ1 is not an \
    output on any message, which the source asserts without proof, is proved by an original \
    argument counting ones and deleted positions. Not formalized: \
    η ≠ * (in particular Example 4.3, which uses η = ω), Theorem 4.3 over a channel, and the \
    claim of Example 4.2 that {0001, 01011} is (δ(1, 5), *)-correcting."
