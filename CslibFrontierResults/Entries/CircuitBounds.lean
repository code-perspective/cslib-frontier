/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.FiniteVariable
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.AndLowerBound
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.DisjCompLowerBounds
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.CountingInvariance
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
import CslibFrontier.Computability.Circuit.Formula.ThresholdAdversaryExact
import CslibFrontier.Computability.Circuit.Fusion.SparseNegationFusion
import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Measurement
import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness
import CslibFrontier.Computability.Circuit.Quantum.IQP.NoisyFourierCeiling
import CslibFrontier.Computability.Circuit.SpanProgram.EqualityLifting
import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound

/-!
# Collected results: circuit complexity, span programs, and quantum simulation bounds

Registry entries for the cited circuit complexity, descriptive complexity, adversary, monotone
span program, and quantum simulation results in `Computability/Circuit`.
-/

register_result "nisan-free-constants-formula-abp-lower-bound" where
  title := "Nisan: free-constants non-commutative formula compilation and sharpened ABP/formula \
    lower bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative, theorem := unverified, locator := unverified },
    { paper := Saptharishi2026Survey,
      theorem := "Chapter chap:evalDim (The Partial Derivative Matrix), Theorem \
        thm:nis-noncomm-abp and unnumbered theorem for Doub_d / Pal_d (homogeneous ABP rank \
        lower bound only; does not cover det/perm weak equivalence or free-constants formula \
        compilation)",
      locator := "GitHub rev af95c539, chap_PDM.tex (SHA-256 ea707ee0), L35–L40 & L70–L81" }
  ]
  theorems := [
    Cslib.Circuits.Formula.exists_labelledBP_of_leafSize,
    Cslib.Circuits.Formula.two_pow_le_leafSize_add_one_of_weaklyEquivalent,
    Cslib.Circuits.Formula.pow_add_one_le_leafSize_palindrome,
    Cslib.Circuits.Formula.pow_add_one_le_leafSize_doubled
  ]
  corollaries := [
    Cslib.BranchingPrograms.LabelledBP.rank_nisanMatrix_value_add_two_le,
    Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_leafSize_add_one
  ]
  review := .recorded
  scope := "Over any commutative semiring K, every non-commutative arithmetic formula F (folding \
    arbitrary scalar constants into affine edge labels and counting only variable leaves via \
    Formula.leafSize) compiles to a general non-commutative ABP of at most max 1 F.leafSize + 1 \
    vertices. Over any field K, interior-node rank sharpening rank M_{k,m} + 2 ≤ s yields \
    2^n ≤ F.leafSize + 1 for every formula weakly equivalent to noncommPermanent K n or \
    cayleyDeterminant K n, and n^m + 1 ≤ F.leafSize for palindrome K (Fin n) m and doubled K \
    (Fin n) m (n, m ≥ 1). Complements nisan-noncommutative-formula-abp and \
    nisan-noncommutative-determinant-permanent (which count constant leaves as well). Kept at \
    .recorded because Saptharishi2026Survey chap_PDM.tex only covers the homogeneous ABP rank \
    bound for Doub_d / Pal_d, while Nisan1991NonCommutative (covering det/perm weak equivalence \
    and formula compilation) is paywalled/uninspected."

register_result "finite-variable-fo-dag-circuit-compilation" where
  title := "Variable-count-aware DAG compilation of FO^v and FO^v[arb] into constant-depth \
    unbounded fan-in circuits"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Section 6.2 Theorem 6.4 and Proposition 6.6",
      locator := "author-hosted fmt.pdf, printed pp. 92–93 (PDF pp. 104–105)" },
    { paper := Immerman1999,
      theorem := "Section 5.2 Remark 5.7 and Section 5.4 Theorem 5.22",
      locator := "author-hosted ch5.pdf, printed p. 97 (PDF p. 9) and p. 108 (PDF p. 20)" },
    { paper := Rossman2008,
      theorem := "Section 1.2 Proposition 1.3",
      locator := "author-hosted STOC 2008 PDF (k-clique-stoc.pdf), p. 3" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_realize_structure,
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_sum_arb,
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_graphExpansion_computes
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_computes_clique
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 3 theorems, 1 corollary, and \
    FO/circuit compilation definitions for faithfulness. Verified Libkin2004 \
    (https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf, SHA-256 dac2cdd4073f0232) at §6.2 Thm. \
    6.4 & Prop. 6.6 (pp. 92–93 / PDF pp. 104–105), Immerman1999 \
    (https://people.cs.umass.edu/~immerman/book/ch5.pdf, SHA-256 a694f03703436889) at §5.2 \
    Remark 5.7 & §5.4 Thm. 5.22 (pp. 97, 108 / PDF pp. 9, 20), and Rossman2008 \
    (https://users.cs.duke.edu/~br148/k-clique-stoc.pdf, SHA-256 fbf172ba30beffa1) at §1.2 \
    Prop. 1.3 (p. 3). Moved paywalled BarringtonImmermanStraubing1990 credit to scope."
  scope := "Intermediate compilation step supplying the variable-exponent circuit upper bound for \
    rossman-fo-arb-strict-variable-hierarchy. Every v-variable first-order formula φ (including \
    arbitrary built-in numerical relations over a sum language or GraphExpansion) compiles to an \
    unbounded fan-in DAG circuit (Circuit Unbounded.signature) of size at most 2 * formulaSize φ \
    * n^v, AND/OR gate count at most formulaSize φ * n^v, unweighted depth at most formulaDepth \
    φ, and AND/OR depth at most andOrDepth φ (independent of n). Nonuniform in n. Historical \
    FO = AC⁰ characterization due to Barrington–Immerman–Straubing (1990, JCSS, paywalled)."

register_result "rossman-fo-arb-strict-variable-hierarchy" where
  title := "Rossman: k-clique is undefinable in FO^v[arb] for 4v < k + 1, separating the \
    finite-variable hierarchy with arbitrary numerical predicates"
  topic := "descriptive complexity"
  sources := [
    { paper := Rossman2008,
      theorem := "Section 1.1 Theorem 1.2 and Section 1.2 Proposition 1.3, Corollaries 1.4–1.5",
      locator := "author-hosted STOC 2008 PDF (k-clique-stoc.pdf), pp. 2–3" },
    { paper := Immerman1999,
      theorem := "Section 5.2 Remark 5.7 and Section 5.4 Theorem 5.22",
      locator := "author-hosted ch5.pdf, printed p. 97 (PDF p. 9) and p. 108 (PDF p. 20)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.RossmanClique.clique_not_foVarDefinable_arb,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset_four_mul,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_strict_hierarchy
  ]
  corollaries := [
    Cslib.Circuits.Boolean.RossmanClique.hasClique_foVarDefinableArb,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 3 theorems, 2 corollaries, and \
    FO(arb) variable-hierarchy definitions for faithfulness. Verified Rossman2008 \
    (https://users.cs.duke.edu/~br148/k-clique-stoc.pdf, SHA-256 fbf172ba30beffa1) at §1.1 Thm. \
    1.2 (p. 2) and §1.2 Prop. 1.3 & Cors. 1.4–1.5 with arbitrary-numerical-predicates remark \
    (pp. 2–3), and Immerman1999 (https://people.cs.umass.edu/~immerman/book/ch5.pdf, SHA-256 \
    a694f03703436889) at §5.2 Remark 5.7 & §5.4 Thm. 5.22 (pp. 97, 108)."
  scope := "Unconditional. For 3 ≤ k and 4 * v < k + 1, HasClique k is not definable in \
    FO^v[arb] (FOVarDefinableArb v, allowing arbitrary n-dependent numerical structures on Fin n), \
    whereas HasClique k lies in FO^k[arb]. Consequently FO^v[arb] ⊂ FO^{max 3 (4 * v)}[arb] for \
    all v (FO^v[arb] ⊂ FO^{4 * v}[arb] for v ≥ 1), so the FO^v[arb] hierarchy does not collapse. \
    Proved by pairing rossman-clique-constant-depth-size-lower-bound with \
    finite-variable-fo-dag-circuit-compilation."

register_result "symmetric-group-small-index-alt-support" where
  title := "Small-index Alt-support theorem for subgroups of symmetric groups"
  topic := "circuit complexity"
  sources := [
    { paper := DixonMortimer1996, theorem := unverified, locator := unverified },
    { paper := AndersonDawar2017,
      theorem := "Theorem 4 (rigid-circuit support, for comparison)",
      locator := "Theory of Computing Systems 60 (2017), §3.2" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SymmetricCircuit.exists_altSupport_of_index_lt_choose
  ]
  review := .recorded
  scope := "Named group-theoretic support step for \
    anderson-dawar-symmetric-threshold-counting-invariance. For 13 * r ≤ n and any subgroup \
    H ≤ Equiv.Perm (Fin n) with H.index < Nat.choose n r, there exists a subset Δ : Finset \
    (Fin n) with Δ.card < r such that H contains every even permutation fixing Δ pointwise. \
    Anderson and Dawar bound support for rigid symmetric circuits using the maximum gate orbit \
    size. Their support condition includes odd permutations too."

register_result "anderson-dawar-symmetric-threshold-counting-invariance" where
  title := "Bijective pebble-game invariance for symmetric threshold circuits with small \
    Alt-supports"
  topic := "circuit complexity"
  sources := [
    { paper := AndersonDawar2017,
      theorem := "Theorems 4 and 6 (support and counting logic, for comparison)",
      locator := "Theory of Computing Systems 60 (2017), §3.2 and §5, pp. 547–548" },
    { paper := Hella1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_bijPebbleWinsForever,
    Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_size_lt_choose
  ]
  review := .recorded
  scope := "For one symmetric relational threshold circuit C of arbitrary depth on Fin n, \
    assume Duplicator wins the infinite w-pebble bijective game from the empty position on \
    L-structures A and B on Fin n, with 2 * k ≤ w. Then C.eval A = C.eval B if every gate has \
    an Alt-support of size ≤ k and 2 * k + 3 ≤ n, or if C.size < Nat.choose n (k + 1) and \
    13 * (k + 1) ≤ n. Every even permutation fixing a gate's Alt-support pointwise must lift \
    to some automorphism fixing the gate. Uniqueness is unnecessary. The equivalence in \
    Anderson and Dawar between orbit-polynomial families of symmetric majority circuits and \
    bounded-variable infinitary counting logic is outside this result."

register_result "hastad-ac0-exponential-parity-correlation" where
  title := "Håstad: exponential parity correlation bounds for AC⁰ circuits, formulas, and \
    bounded-width DNFs and CNFs"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Section 12.3 Theorem 12.3 and Section 12.3.2 Theorem 12.12 (Håstad 1986)",
      locator := "author draft bool-V7.pdf, printed p. 338 (PDF p. 345) and pp. 342–343 \
        (PDF pp. 349–350)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le,
    Cslib.Circuits.Boolean.Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_dnf_mul_parity_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_cnf_mul_parity_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked both theorems and all 3 corollaries in \
    ParityCorrelation.lean for faithfulness and non-vacuity. Verified Jukna2012 \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef12631c393e1) at §12.3 Thm. \
    12.3 (p. 338 / PDF p. 345) and §12.3.2 Thm. 12.12 (pp. 342–343 / PDF pp. 349–350). Moved \
    paywalled primary credit Hastad1986 (STOC 1986 / MIT Press 1987) to scope; Lean proves the \
    1/d-exponent correlation bound directly via the switching lemma rather than Jukna's \
    Klivans–Vadhan majority-amplification reduction."
  scope := "Unconditional. Lifts the single-switching lemma (Hastad.Sharp) to parity correlation \
    bounds on unbounded fan-in Boolean circuits (Circuit Unbounded.signature) of AND/OR depth d \
    ≥ 1 (negations free): |𝔼[signVal (C x) * signVal (parity n x)]| ≤ 2 * C.size / 2^(n^(1/d)/17) \
    for n ≥ 34^d, and eventually ≤ 2^(-n^(1/d)/34) for every polynomial-size depth-d family. \
    Explicit constants are formalization-specific; optimal 1/(d-1) exponent is in \
    hastad-tal-multi-switching-fourier-tail-and-fooling. Originating result due to Håstad \
    (1986, STOC 1986 / MIT Press 1987, paywalled); verified against Jukna (2012, bool-V7.pdf) \
    Theorem 12.12 (whose proof uses Klivans–Vadhan majority amplification rather than direct \
    switching-lemma correlation)."

register_result "hastad-tal-multi-switching-fourier-tail-and-fooling" where
  title := "Håstad–Tal: multi-switching lemma, optimal-exponent AC⁰ parity correlation and \
    Fourier tails, and linear-depth-exponent k-wise independent fooling"
  topic := "circuit complexity"
  sources := [
    { paper := Tal2017,
      theorem := "Theorem 1, Lemma 15, Theorems 16, 18, 20, 21, 40, Corollary 41, Lemma 45, and \
        Theorem 46",
      locator := "LIPIcs 79 (CCC 2017), pp. 15:2, 15:8–15:10, 15:18, and 15:23–15:25" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.card_filter_not_multiShallow_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_hastad2014,
    Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal,
    Cslib.Circuits.Boolean.Unbounded.fools_ac0_of_isKWiseIndependent_linearExp,
    Cslib.Circuits.Boolean.Unbounded.isSandwiched_ac0_linearExp
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 5 theorems in \
    MultiSwitchingHastadTal.lean for faithfulness and non-vacuity. Verified Tal2017 against \
    LIPIcs PDF (https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/\
    LIPIcs.CCC.2017.15/LIPIcs.CCC.2017.15.pdf, SHA-256 448e26b94641d8fd): §1.1 Thm. 1 \
    (p. 15:2), §3 Lemma 15 & Thms. 16, 18 (pp. 15:8–15:9; parity correlation follows at k = n, \
    cf. §1 p. 15:2), §4.1 Thms. 20–21 (pp. 15:9–15:10), §7.2 Thm. 40 & Cor. 41 (p. 15:18), and \
    App. B Lemma 45 & Thm. 46 (pp. 15:23–15:25, μ-dependent one-sided approximator f'_ℓ ≤ F ∨ \
    E_ν; isSandwiched_ac0_linearExp follows via Bazzi LP duality, cf. App. C p. 15:26 for DNFs). \
    Moved paywalled/unreachable originating credits (Braverman2010, LinialMansourNisan1993, \
    Hastad1986) to scope."
  scope := "Unconditional. Formalizes whole-term 8k-alphabet multi-switching (with (a - 1)-round \
    common tree depth (a - 1) * (m + k - 1)) for families of width-k DNFs and deduces \
    optimal-exponent AC⁰ parity correlation (≤ d / 2^r under 68 * (340 * max 1 ⌈log₂ M⌉)^(d-1) * \
    max 1 r ≤ n) and high-degree L² Fourier tail bounds (≤ 2 * d / 2^r under \
    272 * (340 * max 1 ⌈log₂ M⌉)^(d-1) * max 1 r ≤ t + 1) by AND/OR depth d ≥ 1, plus linear-in-d \
    exponent k-wise independent fooling ((65536 * q)^(4 * d + 14) for depth ≤ d, size ≤ 2^q, \
    fan-in ≤ 2^q - 1) and matching sandwiching polynomials. Numerical constants (32k+1, 68, 272, \
    340, 65536) are explicit formalization bounds rather than tightest literature constants. \
    Originating credits (paywalled/unreachable): Håstad (1986/2014), Linial–Mansour–Nisan \
    (1993), and Braverman (2010)."

register_result "hoyer-lee-spalek-exact-adversary-threshold-majority" where
  title := "Exact nonnegative and negative-weight spectral adversary values for threshold and \
    majority functions"
  topic := "query complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Quantum.spectralAdversary_threshold_eq,
    Cslib.Quantum.generalAdversary_threshold_eq,
    Cslib.Quantum.generalAdversary_majority_sq_eq
  ]
  corollaries := [
    Cslib.Quantum.opNorm_le_sqrt_mul_maxDiffNorm_of_threshold,
    Cslib.Quantum.generalAdversary_threshold_sq_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Reclassified as library-original (keeping the \
    registry slug stable) after inspecting HoyerLeeSpalek2007 \
    (https://arxiv.org/pdf/quant-ph/0611054v2.pdf, SHA-256 8c705081dc3243ba; defines ADV/ADV± \
    at §1.1 Defs. 1–2, p. 3, and proves formula lower bounds at §4 Thm. 7, but does not state \
    exact threshold/majority values) and Jukna2012 \
    (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef12631c393e1; proves \
    Khrapchenko's bound Thm. 6.31, printed p. 178 / PDF p. 185, without defining ADV±). Checked \
    all 3 theorems, 2 corollaries, and spectralAdversary/generalAdversary definitions for \
    soundness and non-vacuity."
  scope := "Library-original exact evaluation of the Høyer–Lee–Špalek nonnegative and \
    negative-weight adversary bounds (HoyerLeeSpalek2007, arXiv:quant-ph/0611054v2 §1.1 Defs. \
    1–2 & §4 Thm. 7; cf. Khrapchenko's threshold formula bound in Jukna2012 Thm. 6.31). \
    Unconditional: for every 1 ≤ k ≤ n, spectralAdversary (threshold n k) = generalAdversary \
    (threshold n k) = √(k * (n + 1 - k)), and for every n, generalAdversary (majority n) ^ 2 \
    = ((n + 1) ^ 2 / 4 : ℕ), over all signed adversary matrices. Upper bound uses \
    tensor-product unit embeddings and polynomial integration on [0, 1]; lower bound is \
    witnessed by the adjacent-layer Hamming-1 incidence matrix."

register_result "sparse-negation-boundary-cover-and-fusion-clique-lower-bound" where
  title := "Amano–Maruoka / Sung–Tanaka boundary cover and shared-bottom-negation Wigderson \
    fusion clique lower bound"
  topic := "circuit complexity"
  sources := [
    { paper := SungTanaka2003, theorem := unverified, locator := unverified },
    { paper := AmanoMaruoka2005, theorem := unverified, locator := unverified },
    { paper := GuoMalkinOliveiraRosen2015, theorem := unverified, locator := unverified },
    { paper := AlonBoppana1987, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Fusion.exists_monotone_boundary_cover_of_notCount,
    Cslib.Circuits.Fusion.sparseNeg_pairCover_and_kwDepth_le,
    Cslib.Circuits.Fusion.two_pow_lt_size_sparseNeg_clique_separates
  ]
  review := .recorded
  scope := "Unconditional, proved without real or complex numbers. Any De Morgan circuit with t \
    internal NOT gates decomposes into 2^(t+1) - 1 monotone circuits of nonincreasing binary \
    cost and depth covering all comparable boundary pairs (first 2^t - 1 covering downward \
    drops). A monotone circuit of AND cost A and depth D on N positive inputs plus w shared \
    bottom-layer negated inputs (sparseNegSources) computing a monotone function compiles to a \
    monotone circuit and pair cover of cost ≤ 2^w * A and monotone formula depth ≤ w + D; any \
    such circuit separating k-cliques from (k - 1)-colourable graphs (2^40 ≤ n, √n < k ≤ √n + 2, \
    w ≤ n^(1/4) / 4) has size > 2^(n^(1/4) / 4 - 1)."

register_result "gottesman-knill-clifford-tableau-soundness" where
  title := "Gottesman–Knill: Heisenberg-picture CHP stabilizer–destabilizer tableau soundness on \
    Clifford quantum circuits"
  topic := "quantum complexity"
  sources := [
    { paper := Gottesman1998,
      theorem := "Section 2 eqs. (1)–(6), Section 3 eqs. (7)–(9) and Table 1, Section 5, and \
        Section 8 Theorem 1",
      locator := "arXiv:quant-ph/9807006v1, pp. 3–5, 8–10, and 19" },
    { paper := AaronsonGottesman2004,
      theorem := "Section II Theorem 1 and Section III tableau, rowsum, and Proposition 3",
      locator := "arXiv:quant-ph/0406196v5 (18 Jun 2008), pp. 3–5" }
  ]
  theorems := [
    Cslib.Quantum.GottesmanKnill.conj_toMatrix_opsToCircuit,
    Cslib.Quantum.GottesmanKnill.clifford_circuit_tableau_soundness
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked conj_toMatrix_opsToCircuit, \
    clifford_circuit_tableau_soundness, PauliRow, Tableau.IsValid, and TableauStabilizes for \
    faithfulness and non-vacuity. Verified Gottesman1998 (arXiv:quant-ph/9807006v1, \
    https://arxiv.org/pdf/quant-ph/9807006.pdf, SHA-256 4c5f0b3c818cb85f) at §2 eqs. (1)–(6) \
    (pp. 3–4), §3 eqs. (7)–(9) & Table 1 (pp. 4–5), §5 (pp. 8–10), and §8 Thm. 1 (p. 19), and \
    AaronsonGottesman2004 (arXiv:quant-ph/0406196v5, https://arxiv.org/pdf/quant-ph/0406196.pdf, \
    SHA-256 ef9e472536b380b6) at §II Thm. 1 (p. 3) and §III tableau/rowsum/Prop. 3 (pp. 4–5)."
  scope := "Unitary soundness step feeding gottesman-knill-chp-born-rule-simulation. Proves \
    lossless compilation between List (CliffordOp n) and canonical Cslib.Quantum.Circuit over \
    cliffordGateSet = {H, S, CNOT, X, Y, Z, CZ, SWAP}, exact matrix faithfulness of PauliRow \
    and rowsum, and Heisenberg conjugation soundness U * p.toMatrix * star U = \
    (applyOpRow op p).toMatrix for all 8 Clifford generators and arbitrary Clifford circuits."

register_result "gottesman-knill-chp-born-rule-simulation" where
  title := "Gottesman–Knill / Aaronson–Gottesman: exact computable CHP Born-rule simulation, \
    dyadic outcome probabilities, and T|+⟩ non-Clifford impossibility"
  topic := "quantum complexity"
  sources := [
    { paper := Gottesman1998,
      theorem := "Section 7 eqs. (35)–(36) and measurement rules, and Section 8 Theorem 1 \
        (algebraic simulation half, without classical TM runtime bound) with non-universality \
        remark",
      locator := "arXiv:quant-ph/9807006v1, pp. 14–15 and 19" },
    { paper := AaronsonGottesman2004,
      theorem := "Section II Theorem 1 and Section III CHP measurement rules, Proposition 3, \
        and stabilizer inner-product formula",
      locator := "arXiv:quant-ph/0406196v5 (18 Jun 2008), pp. 3–5" }
  ]
  theorems := [
    Cslib.Quantum.GottesmanKnill.gottesman_knill_single_qubit_simulation,
    Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_exact,
    Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_dyadic,
    Cslib.Quantum.GottesmanKnill.tPlus_not_clifford_preparable
  ]
  corollaries := [
    Cslib.Quantum.GottesmanKnill.gottesman_knill_circuit_measure_eq,
    Cslib.Quantum.GottesmanKnill.tPlus_marginal_not_clifford_preparable
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 4 theorems, 2 corollaries, and \
    singleMeasureProb/multiMeasureAux/tableauOutcomeProb/tPlusCircuit definitions for \
    faithfulness and non-vacuity. Verified Gottesman1998 (arXiv:quant-ph/9807006v1, \
    https://arxiv.org/pdf/quant-ph/9807006.pdf, SHA-256 4c5f0b3c818cb85f) at §7 eqs. (35)–(36) \
    & measurement rules (pp. 14–15) and §8 Thm. 1 & π/8-gate non-universality remark (p. 19), \
    and AaronsonGottesman2004 (arXiv:quant-ph/0406196v5, \
    https://arxiv.org/pdf/quant-ph/0406196.pdf, SHA-256 ef9e472536b380b6) at §II Thm. 1 (p. 3) \
    and §III deterministic/random measurement rules, Prop. 3, and 2^(-s/2) inner-product \
    formula (pp. 4–5)."
  scope := "Algebraic/simulation half of Gottesman–Knill on canonical pure-unitary \
    Cslib.Quantum.Circuit initialized on computational basis states |x⟩ with a final \
    computational-basis measurement (no classical Turing-machine runtime bound is claimed). \
    Proves the single-qubit measurement dichotomy (deterministic {0, 1} vs uniform 1/2), exact \
    computable multi-qubit Born-rule simulation via tableauOutcomeProb, the dyadic outcome law \
    measureProb (C.run x) {y} ∈ {0} ∪ {2^(-r) | r ≤ n}, and impossibility of preparing T|+⟩ or \
    realizing its X-basis marginal (2 + √2) / 4 with any Clifford circuit."

register_result "bremner-montanaro-shepherd-noisy-iqp-low-degree-ceiling" where
  title := "Bremner–Montanaro–Shepherd: Walsh–Fourier damping and low-degree PMF approximation \
    ceilings for noisy quantum circuits"
  topic := "quantum complexity"
  sources := [
    { paper := BremnerMontanaroShepherd2017,
      theorem := "Section 1.1 Theorem 4 (analytic Fourier-truncation half, without classical TM \
        runtime bound) and Section 3–3.1 Fourier damping and L1 truncation analysis",
      locator := "arXiv:1610.01808v4 (21 Apr 2017), p. 4 and pp. 12–13" },
    { paper := ODonnell2014,
      theorem := "Section 1.4 Proposition 1.8 and Parseval's Theorem, and Section 2.4 \
        Definition 2.46 and Proposition 2.47",
      locator := "arXiv:2105.10386v1, p. 25 and p. 55" }
  ]
  theorems := [
    Cslib.Quantum.IQP.depolLayerDensity_fourierCoeff_eq_damped,
    Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_dist_le,
    Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_closeTo,
    Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le_eps,
    Cslib.Quantum.IQP.noisyCircuit_lowDegree_pmf_closeTo
  ]
  corollaries := [
    Cslib.Quantum.IQP.noiseOp_lowDegree_l2_tail_le,
    Cslib.Quantum.IQP.noiseOp_lowDegree_l1_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 5 theorems, 2 corollaries, and \
    noisyReadoutPMF/fullNoisyOutputPMF/depolLayerDensity definitions for faithfulness and \
    non-vacuity. Verified BremnerMontanaroShepherd2017 (arXiv:1610.01808v4, \
    https://arxiv.org/pdf/1610.01808.pdf, SHA-256 2d707caf2a429be9) at §1.1 Thm. 4 (p. 4) and \
    §3–3.1 Fourier damping and Parseval L1 truncation (pp. 12–13), and ODonnell2014 \
    (arXiv:2105.10386v1, https://arxiv.org/pdf/2105.10386.pdf, SHA-256 624b33577351086b) at \
    §1.4 Prop. 1.8 & Parseval (p. 25) and §2.4 Def. 2.46 & Prop. 2.47 (p. 55)."
  scope := "Analytic approximation ceilings (no classical Turing-machine sampler runtime bound is \
    claimed). Under independent single-qubit depolarizing readout noise γ ∈ [0, 1], Fourier \
    coefficients damp by (1 - γ)^#S; under collision bound ∑ p(x)² ≤ B * 2^(-n) (or ensemble \
    average), simplex-projecting the degree-k Fourier truncation via \
    Cslib.Probability.PMF.projectToPMF achieves statistical distance ≤ (√B / 2) * (1 - γ)^(k + 1) \
    and CloseTo ε for B ≤ 4 and k ≥ ln(1 / ε) / γ. The all-layer bound takes the pre-readout \
    noisyCircuitBodyDensity collision probability as input."

register_result "gal-razborov-monotone-span-program-rank-bounds" where
  title := "Gál–Karchmer–Wigderson–Razborov: monotone span program rank characterization, \
    connectivity separation from monotone formulas, and submodular 4N witness-rank ceiling"
  topic := "circuit complexity"
  sources := [
    { paper := Gal2001, theorem := unverified, locator := unverified },
    { paper := KarchmerWigderson1993, theorem := unverified, locator := unverified },
    { paper := KarchmerWigderson1990, theorem := unverified, locator := unverified },
    { paper := Razborov1990, theorem := unverified, locator := unverified },
    { paper := Razborov1992Submodular, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.MonotoneSpanProgram.exists_gal_partition,
    Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_gal_partition,
    Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice,
    Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_formula,
    Cslib.Circuits.MonotoneSpanProgram.exists_stConnectivity_msp_and_formula_lower_bound,
    Cslib.Circuits.MonotoneSpanProgram.rank_le_four_mul_card_mul_sup_witnessSlice
  ]
  corollaries := [
    Cslib.Circuits.MonotoneSpanProgram.submodular_le_two_mul_sum_literals,
    Cslib.Circuits.MonotoneSpanProgram.rank_witnessMatrix_submodular
  ]
  review := .recorded
  scope := "Unconditional, over every field F. Formalizes Gál's two-way rank-partition \
    characterization and Hadamard-rank criterion for monotone span programs, compilation of \
    monotone formulas rejecting 0^n into monotone span programs of size ≤ leafSize, an \
    edgeCount n-row incidence monotone span program for undirected stConnectivity paired with \
    the super-polynomial monotone formula lower bound, and Razborov's 4N upper bound on the \
    two-sided witness-matrix rank ratio via an ℕ-valued submodular complexity measure ceiling."

register_result "alman-chattopadhyay-williams-and-sparsity-lower-bound" where
  title := "Alman–Chattopadhyay–Williams: basis-independent AND_m sparsity–degree–error lower bound"
  topic := "circuit complexity"
  sources := [
    { paper := AlmanChattopadhyayWilliams2025, theorem := "Theorems 3 and 16",
      locator := "LIPIcs ITCS 2025 vol. 325, Art. 3, pp. 3:4, 3:9" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_andBool
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_sparsity_degree_error_tradeoff,
    Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_degree_error_lb
  ]
  review := .recorded
  scope := "Over every commutative ring R and every distinct Boolean basis a ≠ b : R (encoding \
    false ↦ a, true ↦ b), for every real d and every e > 0, there exists c ≥ 1 such that for all \
    sufficiently large m, andBool m has no R-probabilistic polynomial simultaneously achieving \
    sparsity ≤ 2^(d * m / c), degree ≤ m / c, and worst-case error ≤ 2^(-e * m / c). Also \
    records the finite tradeoff and unbounded-sparsity degree lower bound for D < m."

register_result "alman-chattopadhyay-williams-disj-comp-sparsity-lower-bounds" where
  title := "Alman–Chattopadhyay–Williams: degree-free DISJ_n and COMP_n sparsity–error lower bounds"
  topic := "circuit complexity"
  sources := [
    { paper := AlmanChattopadhyayWilliams2025, theorem := "Theorems 4 and 5",
      locator := "LIPIcs ITCS 2025 vol. 325, Art. 3, p. 3:4" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_disjBool,
    Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_compBool
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool_sparsity_error_tradeoff
  ]
  review := .recorded
  scope := "Over every commutative ring R with Boolean basis {0, b} (0 representing false and \
    any nonzero b ≠ 0 representing true), for every scaling function f : ℝ → ℝ, every real d, and \
    every e > 0, there exists c ≥ 1 such that for all sufficiently large n, neither disjBool n nor \
    compBool n admits an R-probabilistic polynomial (of arbitrary degree) simultaneously achieving \
    sparsity ≤ f c * 2^(d * n / c) and worst-case error ≤ f c / 2^(e * n / c). Also records the \
    finite DISJ_n sparsity–error tradeoff for 1 ≤ r ≤ k ≤ n."

register_result "all-field-equality-lifting-monotone-span-program-gen" where
  title := "All-field equality-gadget rank lifting and 2^((1/2) n^(1/4)) monotone span program \
    lower bound for GEN_n"
  topic := "circuit complexity"
  sources := [
    { paper := Gal2001, theorem := unverified, locator := unverified },
    { paper := Bennett1989, theorem := unverified, locator := unverified },
    { paper := Cook1974, theorem := unverified, locator := unverified },
    { paper := Nordstrom2015Survey,
      theorem := "Section 4.3 Theorem 4.8 (Cook pyramid black-pebbling lower bound ingredient \
        only; does not cover span programs or equality lifting)",
      locator := "PebblingSurveyTMP.pdf (25 Mar 2015, SHA-256 9fe79725), §4.3 p. 17" }
  ]
  theorems := [
    Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_ge,
    Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_le,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen,
    Cslib.Circuits.MonotoneSpanProgram.exists_exp_monotoneSpanProgram_lowerBound_gen
  ]
  corollaries := [
    Cslib.Circuits.MonotoneSpanProgram.three_mul_four_pow_le_four_mul_size_of_separates_gen,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_two_mul_sub_three_le_size_gen,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen_equiv
  ]
  review := .recorded
  scope := "Unconditional, over every field K (including finite fields and characteristic 2). \
    Establishes orthogonal-idempotent rank lower and upper bounds for equality-lifted matrices \
    whenever (t : K) ≠ 0, pairs Boolean Möbius inversion with a Bennett reversible-pebbling \
    Nullstellensatz dual on the height-h pyramid (using Cook's pyramid lower bound, Nordström \
    Theorem 4.8) and Gál's Hadamard-rank criterion to prove \
    2^((1/2) * n^(1/4)) ≤ P.size for every monotone span program separating GenReachable n at \
    every n ≥ 6561. Kept at .recorded because Nordstrom2015Survey only covers the pyramid \
    pebbling ingredient (Theorem 4.8, p. 17), while the core all-field Nullstellensatz-to-MSP \
    lifting framework (Robere–Pitassi–Rossman–Cook 2016, Pitassi–Robere 2018) and paywalled \
    Gal2001 / Bennett1989 / Cook1974 were not inspected."
