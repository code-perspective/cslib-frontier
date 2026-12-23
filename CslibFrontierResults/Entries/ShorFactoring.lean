/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Quantum.Shor
import CslibFrontier.Algorithms.Quantum.ShorDecision

/-!
# Collected results: Shor's factoring algorithm
-/

register_result "shor-factoring" where
  title := "Shor's theorem: factoring with bounded error by a uniform quantum circuit family"
  topic := "quantum complexity"
  sources := [
    { paper := Shor1997,
      theorem := "§5 Prime factorization (no numbered theorem): polynomial-time quantum \
        factoring with bounded error, via order finding (pp. 16–19) and Miller's reduction \
        (pp. 15–16); claim stated in the abstract",
      locator := "arXiv:quant-ph/9508027v2 (1996-01-25), §5 pp. 15–19; abstract p. 1; \
        uniformity of gate arrays §2 p. 8" }
  ]
  theorems := [
    Cslib.Quantum.exists_uniformCircuitFamily_factor
  ]
  review := .agentReviewed
  reviewNote := "Agent primary-source review on 2026-12-22 (agent review, not human review), in \
    a separate context from the author, of exists_uniformCircuitFamily_factor on branch \
    feat/shor-factoring (PR 20819) against Shor1997 arXiv:quant-ph/9508027v2 \
    (https://arxiv.org/pdf/quant-ph/9508027v2, 1996-01-25, 28 pp., SHA-256 96ba03bb…58838): \
    abstract p. 1, §2 uniformity p. 8, §4 QFT and Coppersmith approximation pp. 13–15, §5 Prime \
    factorization pp. 15–19 (no numbered theorem). Opened UniformCircuitFamily, \
    GateCode.WellFormed, Circuit.ofCodes, Circuit.run, measureProb, inputState, readBit, \
    lsbValue, ComputableInPolyTime and Nat.properDivisors. Checked the gate set and uniformity, \
    the Born-rule success probability ≥ 2/3 against Shor's per-trial bounds and O(log log r) \
    repetitions, the output (a divisor 1 < d < N on the first |x| qubits, read least \
    significant bit first), every composite N including even N and prime powers, and padded \
    inputs. #print axioms gives only propext, Classical.choice and Quot.sound. The published \
    SIAM J. Comput. 26(5) pagination and KitaevShenVyalyi2002 §13.5 (AMS GSM 47, the source of \
    the phase-estimation circuit) were not inspected."
  scope := "UniformCircuitFamily over the gate set {H, NOT, CNOT, Toffoli}, generated in \
    polynomial time from the unary input length. For every input x : List Bool with \
    lsbValue x = N composite (1 < N, N not prime), measuring the circuit's output on |x 0…0⟩ \
    gives, with probability at least 2/3, first |x| bits whose least-significant-bit-first value \
    is a divisor of N other than 1 and N. Deviations from Shor1997: a single nontrivial divisor \
    rather than a full factorization; Kitaev's phase estimation (KitaevShenVyalyi2002 §13.5) \
    with the phase gate S, compiled exactly by Aharonov's real encoding into \
    {H, NOT, CNOT, Toffoli} on one extra qubit, instead of Shor's QFT with approximated \
    rotations (no gate-approximation cost); the polynomial bound on circuit size is existential, \
    not explicit; inputs are LSB-first numerals and may carry trailing false padding; the \
    classical post-processing (continued fractions, gcd, integer roots for prime powers) runs \
    inside the circuit via Bennett's reversible simulation; repetitions are 24 n parallel \
    blocks with constant success probability 2/3. The BQP decision version is the entry \
    shor-factoring-bqp; discrete logarithms are not formalized here."

register_result "shor-factoring-bqp" where
  title := "Factoring as a decision problem is in BQP"
  topic := "quantum complexity"
  sources := [
    { paper := Shor1997,
      theorem := "§5 Prime factorization (no numbered theorem): polynomial-time quantum \
        factoring with small probability of error, via order finding (pp. 16–19) and Miller's \
        reduction (pp. 15–16); claim in the abstract p. 1 and §1 p. 4; BQP named in §2 p. 5 as \
        the class of functions computable in quantum polynomial time with a small probability of \
        error. The decision version (a prime factor at most k) is the standard corollary, not \
        stated in the source",
      locator := "arXiv:quant-ph/9508027v2 (1996-01-25), abstract p. 1; §1 p. 4; §2 pp. 5, 8 \
        (BQP, uniformity of gate arrays); §5 pp. 15–19" }
  ]
  theorems := [
    Cslib.Complexity.FACTORING_mem_BQP
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check on 2026-12-23 by the Claude agent \
    source-check-21291 (agent review, not human review), in a separate context from the author, \
    of FACTORING_mem_BQP at commit 3463526b55 of PR 21291 (issue 20506) against Shor1997 \
    arXiv:quant-ph/9508027v2 (https://arxiv.org/pdf/quant-ph/9508027v2, 1996-01-25, 28 pp., \
    SHA-256 96ba03bb…58838): abstract p. 1, §1 p. 4, §2 pp. 5–8 (BQP as a class of functions, \
    Born rule, uniformity of gate arrays), §5 Prime factorization pp. 15–19 (no numbered \
    theorem; the words decision and language do not occur, so the decision version is a \
    corollary). Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21291#issuecomment-7996303845. Opened \
    FactorBoundInstance, encFactorBoundInstance, encProd, encNat, delimit, FACTORING, BQP, \
    UniformCircuitFamily, acceptProb, GateCode.WellFormed, Circuit.ofCodes, inputState, \
    measureProb, ComputableInPolyTime, factorOk, searchProb, AdaptiveSearch.Valid and the \
    statements of mem_BQP_of_adaptiveSearch and exists_uniformCircuitFamily_factor_pow. Checked \
    the gate set and uniformity, Born-rule probabilities, bounded error 2/3, the binary encoding \
    (its words equal delimit N.bits ++ k.bits, checked by rfl), that 'N has a prime factor at \
    most k' is a faithful decision version of factoring, and all (N, k) including N = 0 (member \
    iff k ≥ 2), N = 1, k ≤ 1, primes, prime powers and even N. It also re-checked the changes \
    since an earlier check on 2026-12-23 of instances ℕ × ℕ: the same encoded words, FACTORING \
    exposed with the same body, and mem_BQP_of_adaptiveSearch without a Decoder hypothesis. \
    #print axioms gives only propext, Classical.choice and Quot.sound. The SIAM J. Comput. 26(5) \
    pagination and the proof of mem_BQP_of_adaptiveSearch were not inspected."
  scope := "FACTORING is the set of FactorBoundInstance values (N, k) such that some prime p \
    divides N and p ≤ k; every prime divides 0, so (0, k) is a member exactly when k ≥ 2. It is \
    in BQP over encFactorBoundInstance (N in binary, least significant bit first and framed, then \
    k in binary; words outside the image of the encoding are unconstrained): one \
    UniformCircuitFamily over {H, NOT, CNOT, Toffoli}, generated in polynomial time from the \
    unary input length, accepts members with probability at least 2/3 and others with \
    probability at most 1/3. Deviations from Shor1997: the source gives factoring as a search \
    problem with a small probability of error, and the decision version is its standard \
    corollary; the search-to-decision equivalence is not formalized. The circuit factors N \
    completely by 2n + 2 adaptive rounds of the search of shor-factoring with error \
    (1/3)^(n + 2) each (mem_BQP_of_adaptiveSearch), measurements deferred and all classical \
    processing inside the circuit; numbers the search does not split are 1 or prime (or 0 when \
    N = 0), so no primality test is used. The polynomial bound on circuit size is existential. \
    Discrete logarithms are not formalized here."
