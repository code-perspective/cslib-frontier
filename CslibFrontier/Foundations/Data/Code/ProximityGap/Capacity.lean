/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.BundleIOPPSoundness
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.CritesStewart
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.MDSThreshold
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldAlgebra
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldObstruction

/-!
# Capacity-Approaching Proximity Gaps, Field-Size Thresholds, and IOPP Round-by-Round Soundness

Umbrella module re-exporting the unconditional proximity-gap dichotomy and capacity-regime IOPP
round-by-round soundness theory complementing `FoldedRSProximityGaps` and `ProximityGap`:

* `CritesStewart`: Crites–Stewart (CRYPTO 2026 / ePrint 2025/2046) out-of-domain `(X - β)`
  quotient reduction showing line CA and WHIR MCA with small error imply classical Reed–Solomon
  list decoding, DEEP-FRI list-decodability refutation, arbitrarily-large-field superpolynomial
  CA/MCA error lower bounds via BKR06, all-characteristic error-probability-1 affine lines, and
  a single-line CA-consequent vs. MCA-bad-set witness.
* `ListDecoding`: Guruswami–Wang affine-subspace trapping and `O(1/ε²)` weighted list-size bounds up
  to capacity `1 - ρ - ε` for Folded Reed–Solomon (`foldedRS`, all characteristics) and univariate
  multiplicity codes (`multiplicityCode`, `char = 0 ∨ k ≤ char`).
* `SubfieldAlgebra` & `SubfieldObstruction`: linearized subspace-polynomial algebra, unconditional
  refutation of polynomial-field plain Reed–Solomon proximity gaps past the Johnson bound on both
  additive (`𝔽_q`) and multiplicative (`𝔽_q*`) domains (refuting BCIKS20 Conjecture 8.4), base-field
  (`d = 1`) failure strictly below the Johnson bound, field-independent superpolynomial list-size
  explosion, and small-characteristic multiplicity-code collapse.
* `MDSThreshold`: universal multivariate polynomial-map proximity-gap upper bound
  `d_u * C(n, a) / Q`, exact MDS overlap-variance Paley–Zygmund lower bound, exact capacity
  field-size threshold `Q = Θ(C(n, k + 1))`, fixed-far-basepoint lower bound, and polynomial-field
  (`Q ≥ n^3`) breakdown near capacity.
* `BundleIOPPSoundness`: capacity-regime round-by-round soundness building blocks for `m`-ary
  bundle-preserving FRI (exact weight-averaging pullback, zero-loss RBR step, exact consistency-tree
  query identity, and telescoping zero-drift / quasilinear-drift error sums), 4-stage STIR
  iterations (capacity OOD collapse, multipoint quotient pullback, shift query bound, degree
  correction), and WHIR constrained multilinear sumcheck (exact MLE fold decomposition and
  `p`-independent multi-constraint RBR lifting).
-/
