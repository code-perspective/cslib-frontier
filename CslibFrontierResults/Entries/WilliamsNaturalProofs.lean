/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth

/-!
# Williams's unavoidable constructivity equivalences and depth-preserving BFNW `CAPP` transfers
-/

register_result "williams-unavoidable-constructivity" where
  title := "Williams: NEXP ⊄ P/poly is equivalent to a P/O(log N)-constructive useful property"
  topic := "meta-complexity"
  sources := [
    { paper := Williams2016,
      theorem := "Theorem 1.1",
      locator := "arXiv:1212.1891v3 (July 21, 2015), pp. 2, 11, 16; Footnote 10, p. 9" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log,
    Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn,
    Cslib.Circuits.Boolean.exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn,
    Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log
  ]
  corollaries := [
    Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log,
    Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log_of_generator,
    Cslib.Circuits.Boolean.exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn
  ]
  review := .recorded
  scope := "Instantiates Williams (2016) Theorem 1.1 for nonuniform De Morgan P/poly on encBits \
    with native MultiTapeTM P/O(log N) constructivity (exact advice length c * (Nat.log 2 N + 1) \
    in truth-table length N = 2^n, plus P/1 when EXP ⊄ P/poly). Uses NaturalProof.IsUseful \
    (almost-everywhere exclusion of every P/poly language, Footnote 10) with infinitely-often \
    nonemptiness; this is equivalent to i.o.-usefulness in the existential ↔ characterization, \
    while the standalone converse takes the stronger a.e.-exclusion hypothesis. Corollaries pair \
    constructivity with the Razborov–Rudich barrier so largeness must fail under cryptographic \
    assumptions."

register_result "williams-low-depth-constructivity" where
  title := "Williams: NEXP ⊄ 𝒞 is equivalent to a P/O(log N)-constructive useful property for \
    TC⁰, NCᵏ, NC/poly, and ACC⁰"
  topic := "meta-complexity"
  sources := [
    { paper := Williams2016,
      theorem := "Theorem 1.1",
      locator := "arXiv:1212.1891v3 (July 21, 2015), pp. 2, 11, 16; Footnote 10, p. 9" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log,
    Cslib.Circuits.Boolean.not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log,
    Cslib.Circuits.Boolean.not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log,
    Cslib.Circuits.Boolean.not_NEXP_subset_ACC0_iff_exists_useful_PWithAdvice_log
  ]
  corollaries := [
    Cslib.Circuits.Boolean.exists_useful_ACC0_PWithAdvice_log_unconditional,
    Cslib.Circuits.Boolean.exists_useful_PPoly_PWithAdvice_linear_unconditional
  ]
  review := .recorded
  scope := "Extends the Williams (2016) Theorem 1.1 equivalence to TC⁰, NCᵏ (all k : ℕ), \
    ⋃ k, NC k, and ACC⁰ via a generic PPoly-collapsing CircuitClassExhaustion bridge, using \
    NaturalProof.IsUseful (a.e.-exclusion) and native MultiTapeTM P/O(log N) constructivity. \
    Corollaries give an unconditional ACC⁰-useful P/O(log N)-constructive witness via \
    NEXP ⊄ ACC⁰ and an unconditional P/poly-useful property with N bits of advice, so at that \
    advice length the existence of a useful property says nothing about NEXP ⊄ P/poly; advice \
    lengths between O(log N) and N are not addressed."

register_result "depth-preserving-bfnw-capp" where
  title := "Depth-preserving zero-advice BFNW hardness-to-CAPP transfers for P/poly, TC⁰, and NCᵏ"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := BabaiFortnowNisanWigderson1993,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly,
    Cslib.Complexity.hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0,
    Cslib.Complexity.hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC
  ]
  review := .recorded
  scope := "Formalizes the Babai–Fortnow–Nisan–Wigderson (1993) P/poly hardness-to-CAPP transfer \
    and extends it in a depth-preserving manner to De Morgan NCᵏ (k ≥ 1) and polynomial-fan-in \
    TC⁰ (constant depth, polynomial gate count, and polynomial per-gate fan-in over \
    Unbounded.extSignature with majority): EXP ⊄ 𝒞 implies zero-advice deterministic \
    ±1/12-CAPP on native MultiTapeTM where, for all class parameters (d, and Δ or c_d) and root \
    r ≥ 1, there is a single estimator running in time O(2 ^ Nat.nthRoot r m) on all admitted \
    circuits at all sufficiently large input arities (∀ᶠ m in atTop) and succeeding within ±1/12 \
    at infinitely many input arities (∃ᶠ m in atTop), via a four-stage basis-parametric \
    reconstruction (Nisan–Wigderson hybrid, Yao XOR with abstract Impagliazzo hard-core boosting, \
    Hadamard self-correction, and char-2 Lagrange interpolation with Adleman majority)."
