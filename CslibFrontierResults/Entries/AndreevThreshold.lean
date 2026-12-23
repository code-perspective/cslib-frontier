/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevApproxMajority
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevAverage
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSharp
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSignCoherent
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTruncatedCircuit
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocks
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocksLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevWindowed

/-!
# Collected results: original depth-two weighted threshold circuit bounds for Andreev's function

Registers the library-original depth-two weighted threshold (`THR ∘ THR`) upper and lower bounds
for `Boolean.andreev b m` (`original := true`, `sources := []`), including the retired
`AndreevThresholdAbstract` headlines and subsequent sign-coherent, sharper-quadratic, truncated,
and two-block bounds.
-/

register_result "andreev-depth-two-threshold-quadratic-upper-bound" where
  title := "Exact quadratic depth-two weighted threshold circuits for Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_computes_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.computes_andreevCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.depth_andreevCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_andreevCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.lines_andreevCircuit_bottom_or_top
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original explicit construction for all b, m : ℕ on n = 2^b + b * m bits: \
    andreevCircuit b m is a depth-two weighted threshold circuit (depthTwo, depth ≤ 2) computing \
    Boolean.andreev b m on every input with 2 * 4^b + b * m * 2^b bottom gates (total size \
    2 * 4^b + b * m * 2^b + 1, giving (3/4) n^2 + 1 at balance 2^b = b * m) and active wire \
    count at most (2 * 4^b + b * m * 2^b) * (n + 1). Bottom gates read only original inputs via \
    injective wire maps with integer weights in {-2, -1, 0, 1, 2} and integer thresholds; the top \
    gate reads only bottom gates via an injective wire map with odd integer weights of absolute \
    value at most 2 * n - 1 and an integer threshold. Nonuniform, explicit finite bounds; improves \
    Kane–Williams (2016, Theorem 1.2) O(n^3 / log n) background bound without claiming a cited \
    endpoint."

register_result "andreev-depth-two-threshold-windowed-average-upper-bound" where
  title := "Windowed average-case depth-two weighted threshold circuit upper bounds for Andreev's \
    function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevWindowedCircuit_self_ne_le,
    Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevWindowedCircuit_eq_andreev_ge,
    Cslib.Circuits.Boolean.WeightedThreshold.card_eval_andreevWindowedCircuit_eq_andreev_ge_sqrt,
    Cslib.Circuits.Boolean.WeightedThreshold.two_pow_mul_le_card_andreevSubcubeEval_eq_andreev
  ]
  corollaries := [
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevWindowedCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.depth_andreevWindowedCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_andreevWindowedCircuit_le
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original windowed depth-two weighted threshold circuit upper bounds for \
    Boolean.andreev b m on n = 2^b + b * m bits. For r ≤ b and window half-width B, \
    andreevWindowedCircuit b m r B has depth ≤ 2, 4 * 2^r * B + 1 gates, and at most \
    (4 * 2^r * B) * (n + 1) active wires. Whenever 0 < b, 0 < m, 0 ≤ t, and 3 * t + 1/2 ≤ B: \
    at r = b, it disagrees with andreev b m on at most 2^b * (2 * 2^n) * (exp(-2 t^2 / 2^b) + \
    exp(-2 t^2 / (b * m))) inputs (yielding O(n^(3/2) √log(n/δ)) gates for 1 - δ agreement); \
    for r < b, it agrees with andreev b m on at least 2^n * (1/2 + 1 / (2 √(2 * 2^(b - r)))) \
    minus the corresponding 2^r-scaled Hoeffding tail (and the exact central-binomial agreement \
    bound). Nonuniform explicit finite bounds under uniform input measure."

register_result "andreev-depth-two-threshold-average-lower-bound" where
  title := "Average-case and exact depth-two weighted threshold gate and wire lower bounds for \
    Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_card_eval_eq_andreev_ge_of_le_eps,
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_card_eval_eq_andreev_ge_of_le_two_pow,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_card_eval_eq_andreev_ge_of_le_two_pow,
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_computes_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_computes_andreev
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original explicit finite gate and active-wire lower bounds for arbitrary \
    real-weight depth-two threshold circuits (c.depth ≤ 2) agreeing with Boolean.andreev b m on \
    at least a 1/2 + ε fraction of n = 2^b + b * m bit inputs, for 0 < m and \
    3 (b + 2) / √(2^b) ≤ ε: m * 2^b * ε^2 ≤ 36 (b + 2 + log(c.size + 1)) * c.size * √n and \
    m * √m * 2^b * ε^2 ≤ 36 (b + 2 + log(c.wireCount + 1)) * c.wireCount; when additionally \
    m ≤ 2^b and ε ≤ 1, the logarithmic resource factor is removed with constant 144 (b + 2) \
    (giving Ω(ε^2 n^(3/2) / log^2 n) gates and Ω(ε^2 n^(5/2) / log^(5/2) n) active wires at \
    balance). Also includes exact computation specializations (Computes, ε = 1/2). Uses repaired \
    Kane–Williams (2016) restriction lemmas as background; the fixed-weight threshold-shift \
    counting and ε^2 Cauchy–Schwarz improvement are library-original."

register_result "andreev-depth-two-threshold-approx-majority-lower-bound" where
  title := "Gate, wire, and top fan-in lower bounds for approximate majorities and majority votes \
    of depth-two threshold circuits on Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_approxMajority_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_approxMajority_andreev_of_le_two_pow,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_approxMajority_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_approxMajority_andreev_of_le_two_pow,
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_majorityVote_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.size_ge_of_majorityVote_andreev_of_le_two_pow,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_majorityVote_andreev,
    Cslib.Circuits.Boolean.WeightedThreshold.wireCount_ge_of_majorityVote_andreev_of_le_two_pow
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original explicit finite lower bounds for families C : Fin t → Circuit \
    signature (2^b + b * m) 1 of depth-≤ 2 arbitrary-real-weight threshold circuits with each \
    member bounded by s gates or s active wires. If on every input at least t (1/2 + ε) members \
    output andreev b m (with 0 < m, 0 < t, 3(b + 2)/√(2^b) ≤ ε), averaging transfers the \
    AndreevLowerBound ε^2 gate and wire bounds directly to s. For strict majority votes \
    (t < 2 * #{i | (C i).eval interpretation w 0 = andreev b m w} on every input, with \
    3(b + 2)/√(2^b) ≤ 1 / (2 t) and m ≤ 2^b), m * 2^b ≤ 576 (b + 2) * t^2 * s * √n and \
    m * √m * 2^b ≤ 576 (b + 2) * t^2 * s (giving top fan-in t = Ω(n^(3/4) / (log n · √s)) at \
    balance). Modeled by pointwise correctness counts rather than as a depth-three circuit; \
    subcircuits need not share gates and the top gate is not counted in s."

register_result "andreev-depth-two-threshold-sharp-upper-bound" where
  title := "Exact (5/16 + o(1)) n^2 sign-coherent depth-two threshold circuits for Andreev's \
    function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.computes_andreevSharpCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.depth_andreevSharpCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit_of_balanced,
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit_floor_le,
    Cslib.Circuits.Boolean.WeightedThreshold.isSignCoherent_andreevSharpBottomOp,
    Cslib.Circuits.Boolean.WeightedThreshold.abs_weight_andreevSharpCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.abs_threshold_andreevSharpCircuit_le
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original explicit depth-two weighted threshold circuit andreevSharpCircuit b m \
    in the depthTwoInputs model (top gate reads both bottom gates and original inputs, depth ≤ 2) \
    computing Boolean.andreev b m for all b, m : ℕ on n = 2^b + b * m bits. With N = 2^b and \
    α = ⌊(m - 1) / 2⌋, total size is N(N - 1)/2 + b N(m + α)/2 + 2(N - 1) + 2 α b + 3 b m + \
    ⌈b m / 2⌉ + 1, yielding exact identity 16 * size = 5 n^2 - 4 n b + 48 n - 32 b - 16 at \
    balance 2^b = b * m and 16 * size ≤ 5 (n + b)^2 + 52 (n + b) + 24 at floor balance \
    m = ⌊2^b / b⌋ (b ≥ 1). Every bottom gate is sign-coherent with {0, 1} block weights, and all \
    weights and thresholds of the circuit are integers satisfying 27 |w|, 27 |θ| ≤ 2 n^3 + \
    54 (n + 1)(n + 4). Nonuniform."

open Cslib.Circuits.Boolean in
register_result "andreev-depth-two-threshold-truncated-upper-bound" where
  title := "Sign-coherent truncated depth-two threshold circuits for Andreev's function via \
    orthogonal odd errors"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    WeightedThreshold.card_eval_andreevTruncatedCircuit_ne_andreev_le,
    WeightedThreshold.size_andreevTruncatedCircuit_le_of_balanced,
    WeightedThreshold.half_add_mul_le_card_eval_andreevTruncatedCircuit_eq_andreev,
    WeightedThreshold.andreevTruncatedCircuit_part_two_of_balanced,
    WeightedThreshold.size_andreevTruncatedCircuit,
    WeightedThreshold.depth_andreevTruncatedCircuit_le,
    WeightedThreshold.isSignCoherent_andreevTruncatedBottomOp
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original sign-coherent depthTwoInputs circuit family \
    andreevTruncatedCircuit b m r R (depth ≤ 2, 4 (2^r - 1)(R + 1) + 1 gates for r ≤ b) for \
    Boolean.andreev b m on n = 2^b + b * m bits, using reflected truncated staircases and \
    orthogonality of odd truncation errors. Part 1: for any δ > 0, at r = b with radius \
    andreevTruncationRadius b m b δ, the circuit errs on at most a δ fraction of inputs; at \
    balance b * m = 2^b and 0 < δ ≤ 1/2 it has at most 64 n √(n log(1/δ)) gates. Part 2: for \
    r < b, ε > 0, and 32 ε^2 * 2^b ≤ 2^r, it agrees with andreev b m on at least a 1/2 + ε \
    fraction of inputs; at balance and 1/√(2^b) ≤ ε ≤ 1/8 with r = andreevVoteLevel b ε, it uses \
    at most 2600 ε^2 n √(n log(1/ε)) gates and 5300 ε^2 n^2 √(n log(1/ε)) active wires. \
    Nonuniform explicit finite bounds under uniform input measure."

register_result "andreev-depth-two-threshold-sign-coherent-lower-bound" where
  title := "Near-quadratic Ω(n^2 / log^3 n) gate lower bound for sign-coherent depth-two \
    threshold circuits computing Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.pow_mul_andreevCubeSplitBound_le,
    Cslib.Circuits.Boolean.WeightedThreshold.mul_andreevCubeSplitBound_le,
    Cslib.Circuits.Boolean.WeightedThreshold.min_le_card_outputBottomGates,
    Cslib.Circuits.Boolean.WeightedThreshold.le_card_outputBottomGates_of_balanced,
    Cslib.Circuits.Boolean.WeightedThreshold.pow_mul_andreevCubeSplitBound_le_of_depthTwoInputs,
    Cslib.Circuits.Boolean.WeightedThreshold.le_of_balanced_of_depthTwoInputs
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original exact-computation lower bound for depth-≤ 2 arbitrary-real-weight \
    threshold circuits computing Boolean.andreev b m whose output bottom gates \
    (outputBottomGates c 0, or all G bottom gates of a depthTwoInputs circuit) satisfy \
    IsSignCoherent (andreevBlockVar b m): inside each address block, a bottom gate's input \
    weights are all ≥ 0 or all ≤ 0 (table-bit weights unrestricted). Proves m^b D_0 ≤ \
    (m^b - (m - 1)^b) G and m D_0 ≤ b G with D_0 = max 0 (2^b - b - 1 - log_2(G + 1)) / \
    (b + log_2(G + 1)), hence G ≥ min (2^(2b)) (m (2^b - 3b - 1) / (3 b^2)) for 0 < b, and at \
    balance b * m = 2^b, G ≥ 2^b (2^b - 3b - 1) / (3 b^3) = Ω(n^2 / log^3 n) (non-trivial for \
    b ≥ 4). \
    Restricted to sign-coherent bottom gates; makes no super-n^(3/2) claim for general \
    non-sign-coherent depth-two threshold circuits."

register_result "andreev-two-blocks-sign-coherent-upper-bound" where
  title := "Linear-size sign-coherent depth-two threshold circuit for two-block Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.computes_andreevTwoBlocksCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.size_andreevTwoBlocksCircuit,
    Cslib.Circuits.Boolean.WeightedThreshold.depth_andreevTwoBlocksCircuit_le,
    Cslib.Circuits.Boolean.WeightedThreshold.isSignCoherent_andreevTwoBlocksBottomOp
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original explicit depthTwoInputs circuit andreevTwoBlocksCircuit m (depth ≤ 2) \
    computing Boolean.andreev 2 m on all 4 + 2 m inputs for every m : ℕ, with 4 ⌈m / 2⌉ + m \
    bottom gates (total size 4 * ((m + 1) / 2) + m + 1) and integer weights throughout. Every \
    bottom gate gives every bit of each address block constant weight 0 or 1, hence is \
    sign-coherent. Matches the accompanying m - 1 sign-coherent lower bound up to a constant \
    factor for b = 2."

register_result "andreev-two-blocks-sign-coherent-lower-bound" where
  title := "Linear gate lower bound for sign-coherent depth-two threshold circuits on two-block \
    Andreev's function"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.sub_one_le_card_outputBottomGates_andreev_two,
    Cslib.Circuits.Boolean.WeightedThreshold.sub_one_le_of_depthTwoInputs_andreev_two
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent statement and definition \
    check (0 human reviews) by sc-rev-2 on 2026-12-11 at commit 654940697d in \
    https://github.com/cslib-community/cslib-frontier/pull/14985#issuecomment-7632200560."
  scope := "Library-original exact-computation lower bound for b = 2 address blocks: every \
    depth-≤ 2 real-weight threshold circuit computing Boolean.andreev 2 m whose output bottom \
    gates are sign-coherent (IsSignCoherent (andreevBlockVar 2 m) on outputBottomGates c 0, or \
    on all G bottom gates of a depthTwoInputs circuit) has at least m - 1 bottom gates. \
    Restricted to sign-coherent bottom gates and b = 2."
