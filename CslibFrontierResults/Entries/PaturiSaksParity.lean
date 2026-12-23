/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.GoldenRatioParity

/-!
# Collected results: Paturi–Saks golden-ratio threshold circuits for parity
-/

register_result "paturi-saks-golden-ratio-parity" where
  title := "Paturi–Saks all-depth golden-ratio threshold circuits for parity"
  topic := "circuit complexity"
  sources := [
    { paper := PaturiSaks1994,
      theorem := "Theorem 1",
      locator := "Information and Computation 112(2):257–272 (1994), Section 3, Theorem 1, \
        p. 260 (proof pp. 261–262)" },
    { paper := PaturiSaks1990,
      theorem := "Theorem 1",
      locator := "FOCS 1990, pp. 397–404, Section 2, Theorem 1, p. 399" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit,
    Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit
  ]
  corollaries := [
    Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR source check against Paturi–Saks (1994) §3 \
    Theorem 1 (pp. 260–262) and Paturi–Saks (1990) §2 Theorem 1 (p. 399); not human review."
  scope := "For every depth D ≥ 2, constructs a depth-D threshold circuit computing parity m with \
    exact Fibonacci wire excess exponent 1 / (F_{D+1} - 1) (where F_k = Nat.fib k and \
    1 / (F_{D+1} - 1) ≤ 4 * Real.goldenRatio ^ (-D) via inv_fib_sub_one_le_goldenRatio_pow). In \
    unweighted Threshold.signature (m ≥ 1, Layer-0 input negations only), proves \
    depthWith thresholdCost ≤ D, unweighted depth ≤ D + 1, \
    totalFanIn ≤ 67 * D * m ^ (1 + 1 / (F_{D+1} - 1)), and size ≤ totalFanIn. In \
    WeightedThreshold.signature (all m : ℕ, compiling Layer-0 negations into ±1 per-slot weights \
    and integer thresholds t with |t| ≤ arity + 1), proves exact depth ≤ D, both totalFanIn and \
    active wireCount ≤ 66 * D * m ^ (1 + 1 / (F_{D+1} - 1)), and size ≤ totalFanIn + 2. \
    Deviations from Paturi–Saks Theorem 1: holds for all D ≥ 2 without a D = O(log log m) cutoff; \
    uses unweighted / ±1 per-slot weights with integer thresholds under ≥ threshold (note that \
    duplicated parallel wire slots merge to aggregated lineWeight = 2 in wireCount) rather than \
    O(log m)-bit integer weights under strict > 0 with a constant-1 source; retains an explicit \
    linear factor in D (67 * D / 66 * D) rather than absorbing it into O(·); and bounds \
    size ≤ totalFanIn (Threshold) or size ≤ totalFanIn + 2 (WeightedThreshold) rather than \
    proving an O(m) node bound. \
    Matching superlinear wire lower bounds are due to Impagliazzo, Paturi, and Saks \
    (ImpagliazzoPaturiSaks1997)."
