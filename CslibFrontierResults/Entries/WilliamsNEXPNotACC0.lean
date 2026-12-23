/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPTradeoff
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31

/-! # Williams' lower bound against `ACC⁰`, Fact 3.1, and the easy-witness lemma -/

register_result "williams-fact-3-1-succinct-3sat" where
  title := "Williams: circuit-output quasilinear succinct 3-CNF reduction for NTIME(2^n) with \
    universal constant"
  topic := "circuit complexity"
  sources := [
    { paper := Williams2014, theorem := "Fact 3.1",
      locator := "Section 3, p. 8 (July 31, 2012 version)" }
  ]
  theorems := [Cslib.Complexity.CookLevin.Quasilinear.exists_circuitSuccinctReduction]
  review := .agentReviewed
  reviewNote := "Non-author agent primary-source check (not human review) by \
    reviewer-jetski-a29a-14129-r1 at \
    https://github.com/cslib-community/cslib-frontier/pull/14129#issuecomment-7612347294 \
    and re-verified by reviewer-jetski-a29a-14129-r2 at ce4cbab4d8c1 on PR #14129 against \
    Williams, version of July 31, 2012, Section 3, Fact 3.1, p. 8."
  scope := "There is a universal constant c > 0 independent of L such that every language L in \
    NTIME(2^n) reduces in polynomial time to succinct 3-SAT via a uniform family of De Morgan \
    circuits C_x with q(x) inputs and 3(r(x)+1) outputs, where q(x), r(x) <= |x| + c log_2(|x|+2), \
    size(C_x) <= c(|x|+1)^c + c, and x in L iff SuccinctVerifier.toCNF(C_x) is satisfiable. \
    Accepted representation deviations: Williams p. 8 defines SUCCINCT 3SAT via a single-output \
    truth-table circuit on n + c log n inputs of size c n^c + c, whereas this theorem outputs the \
    equivalent multi-output clause-decoder circuit for SuccinctVerifier.toCNF (matching Williams \
    p. 9's usage of O(n) copies outputting three r(x)-bit variable indices and three sign bits), \
    using log_2(|x|+2) and (|x|+1)^c to handle |x| <= 1 without boundary degeneracies."

register_result "williams-nexp-not-in-acc0" where
  title := "Williams: NTIME(2^n) has no polynomial-size ACC⁰ circuits, so NEXP is not in ACC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := Williams2014, theorem := "Theorem 1.1",
      locator := "July 31, 2012 version, p. 3 (statement) and Section 5, pp. 18-19 (proof)" }
  ]
  theorems := [Cslib.Circuits.Boolean.SymAnd.not_forall_NTIME_two_pow_mem_ACC0]
  corollaries := [Cslib.Circuits.Boolean.SymAnd.not_forall_NEXP_mem_ACC0]
  review := .externalAgentReviewed
  reviewNote := "Non-author agent source check (not human review) by \
    reviewer-jetski-a29a-12779-r1 at \
    https://github.com/cslib-community/cslib-frontier/pull/12779#issuecomment-7530676920 against \
    Williams, version of July 31, 2012, Theorem 1.1 and Section 5."
  scope := "Some language of bit strings in nondeterministic time 2^n has no nonuniform \
    polynomial-size circuit family of constant depth over negation, unbounded fan-in AND and OR, \
    and MOD_m gates, for any depth and any m at least 2. The corollary states the same for some \
    language in NEXP. The quasi-polynomial strengthenings of Section 5.1 are not included; the \
    exponential size-depth tradeoff for E^NP (Theorem 1.2) is registered separately as \
    williams-enp-acc0-tradeoff."

register_result "williams-enp-acc0-tradeoff" where
  title := "Williams: exponential size-depth tradeoff for E^NP against AC⁰[m] circuits"
  topic := "circuit complexity"
  sources := [
    { paper := Williams2014, theorem := "Theorem 1.2",
      locator := "July 31, 2012 version, p. 3 (statement) and Section 5, p. 17 (proof)" }
  ]
  theorems := [Cslib.Circuits.Boolean.SymAnd.exists_mem_ENP_exp_size_depth_lower_bound]
  review := .agentReviewed
  reviewNote := "Non-author agent primary-source check (automated agent review, not human review) \
    by reviewer-jetski-a29a-14732-r1 at \
    https://github.com/cslib-community/cslib-frontier/pull/14732#issuecomment-7621603963 against \
    Williams's July 31, 2012 full version (acc-lbs.pdf: Abstract p. 1, Section 1 pp. 2-3, \
    Section 2 p. 5, Section 3 pp. 7-8, Section 5 p. 17)."
  scope := "For every constant depth d and modulus m (unrestricted natural numbers; m >= 2 is \
    Williams's Theorem 1.2, while m = 0 and m = 1 cover AC⁰ via MOD_0 = OR and MOD_1 = false), \
    there exist a real exponent epsilon > 0 and a language L in E^NP (ENP encBits) such that \
    infinitely often in input length n, every depth-at-most-d AC⁰[m] circuit (over \
    Unbounded.extSignature with modGate m) computing L.slice n has size strictly greater than \
    2 ^ (n ^ epsilon). Both epsilon and L depend only on d and m. Accepted formal-setting \
    deviations: (a) Circuit.size counts gates rather than wires; (b) modGate tests m not dividing \
    the input sum and Circuit.depth counts NOT gates (equivalent across all d up to one NOT layer \
    per MOD_m gate); (c) infinitely-often (Filter.Frequently atTop) strict size lower bound."

register_result "ikw-easy-witness-lemma" where
  title := "Impagliazzo–Kabanets–Wigderson: if NEXP has polynomial-size circuits, verifiers with \
    exponentially long witnesses have witnesses with polynomial-size circuits"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoKabanetsWigderson2002, theorem := "Theorem 31",
      locator := "authors' version dated August 20, 2002, Section 4.2, p. 14" },
    { paper := Williams2014, theorem := "Theorem 5.2",
      locator := "July 31, 2012 version, p. 18" },
    { paper := MurrayWilliams2018, theorem := "Lemma 1.1",
      locator := "MIT CSAIL full version, Section 1, p. 1 (informal statement)" }
  ]
  theorems := [Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly]
  review := .externalAgentReviewed
  reviewNote := "Non-author agent source check (not human review) by \
    reviewer-jetski-a29a-12779-r1 at \
    https://github.com/cslib-community/cslib-frontier/pull/12779#issuecomment-7530676920 against \
    Williams Theorem 5.2, Theorem 31 of Impagliazzo, Kabanets and Wigderson in the authors' \
    version of August 20, 2002, and Lemma 1.1 of the MIT CSAIL full version of Murray and \
    Williams. The checker did not read the authors' version of May 22, 2002 or ECCC TR17-188."
  scope := "Hypothesis: every language of bit strings in NEXP has polynomial-size circuits. A \
    verifier takes an instance x and a witness of length exactly l(x), with l computable in \
    polynomial time in binary, and l(x) plus its running time on multi-tape machines are below 2 \
    to a polynomial in the length of x. For each verifier there is a c such that every x with an \
    accepted witness has one that is a prefix of the truth table of a De Morgan circuit with at \
    most c (|x|+1)^c gates. As in Williams' Theorem 5.2 the constant depends on the verifier; \
    Murray and Williams' Lemma 1.1 also covers non-polynomial circuit size bounds and gives an \
    exponent common to all verifiers, which is not proved here."

register_result "murray-williams-nqp-not-in-acc0-thr" where
  title := "Murray–Williams: for every κ, NQuasiP has no ACC⁰ ∘ THR circuits of size \
    2^(O((log n)^κ))"
  topic := "circuit complexity"
  sources := [
    { paper := MurrayWilliams2018, theorem := "Theorem 1.3",
      locator := "MIT CSAIL full version, Section 1.1, p. 3 (statement) and Section 5, p. 17 \
        (derivation from Theorem 5.1)" }
  ]
  theorems := [Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_quasiPoly_ACC0Thr]
  corollaries := [Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr]
  review := .agentReviewed
  reviewNote := "Non-author agent primary-source check (automated agent check, not human review) \
    by reviewer-a29a-15860-r1 at \
    https://github.com/cslib-community/cslib-frontier/pull/15860#issuecomment-7647212771 against \
    Murray and Williams's MIT CSAIL full version (easy-witness-nqp.pdf: Abstract p. 1, \
    Section 1.1 pp. 2-3, Section 2 p. 6, Section 5 p. 17); ECCC TR17-188 PDF and STOC 2018 \
    typeset pagination were not separately checked."
  scope := "For every exponent kappa, some language of bit strings in nondeterministic \
    quasi-polynomial time (NQuasiP encBits) has, for no modulus m, top depth d, and constant c, \
    RealAccThrCircuit families (arbitrary real-weight linear threshold gates at the bottom \
    feeding a depth-at-most-d Unbounded.extSignature circuit with modGate m above) of total gate \
    count at most 2 ^ (c * (log₂ n + 1) ^ kappa). The language L depends on the fixed exponent \
    kappa; the swapped-quantifier separation (a single language in NQuasiP failing for all kappa \
    simultaneously) is not proved. Taking kappa = k + 1 excludes size \
    n ^ (log₂ n) ^ k; the proof uses the decision (SAT) form of Williams's ACC⁰[m] ∘ THR \
    algorithm (after Williams2014Thr, Theory of Computing 14(17):1-25, 2018, Theorem 1.2, p. 3 \
    and Section 2.1, pp. 10-11, where Theorem 1.2 proves #SAT counting while decision SAT \
    suffices for MurrayWilliams2018 Theorem 1.3). The corollary gives the polynomial-size \
    separation NQuasiP ⊄ ACC0Thr. Accepted formal-setting deviations: (a) stronger quantifier \
    order (a single L in NQuasiP encBits fails simultaneously for all m, d, c) and unrestricted \
    m : Nat (covering m >= 2 plus AC⁰ ∘ THR via m = 0, 1); (b) gate count C.size rather than \
    wire count (strictly stronger as a lower bound); (c) C.topDepth counts top-circuit depth \
    excluding the bottom THR layer and modGate m accepts when m does not divide the input sum \
    (equivalent across all d up to constant depth and size); (d) arbitrary real weights RealLTF \
    with >= tie acceptance (equivalent on {0,1}^n to strict > and (n+1)!-bounded integer \
    weights); (e) failure for all n vs. sufficiently large n (equivalent because finite slices \
    have finite RealAccThrCircuits, so failure holds infinitely often)."
