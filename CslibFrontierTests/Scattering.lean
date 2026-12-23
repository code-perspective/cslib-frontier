/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.Scattering
import CslibFrontier.Languages.Electrical.ScatteringMargins

/-!
# Exact two-port scattering cascades and interval-arithmetic margin regressions

Tests exact Gaussian-rational cascades (`star`, `ABCD`, `T`, non-commutativity, de-embedding) and
`decide +kernel` margin verdicts (`pass`, `fail`, `undecided`, `beyond`, precision dependence,
lossless boundary, one-port, and asymmetric zero-diagonal boundary).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Scattering

/-! ### Exact cascades over the Gaussian rationals -/

section ExactCascade

open Cslib.Electrical TwoPort

private abbrev QI := QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

private structure Point where
  freq : ℚ
  S : Matrix (Fin 2) (Fin 2) QI

private def padA : List Point := [
  ⟨100000000, !![⟨-0.000020, 0.000403⟩, ⟨0.707920, -0.001429⟩;
      ⟨0.707920, -0.001429⟩, ⟨-0.000020, 0.000403⟩]⟩,
  ⟨1000000000, !![⟨0.000018, 0.004033⟩, ⟨0.707763, -0.014293⟩;
      ⟨0.707763, -0.014293⟩, ⟨0.000018, 0.004033⟩]⟩,
  ⟨3000000000, !![⟨0.000319, 0.012081⟩, ⟨0.706493, -0.042849⟩;
      ⟨0.706493, -0.042849⟩, ⟨0.000319, 0.012081⟩]⟩,
  ⟨6000000000, !![⟨0.001324, 0.024015⟩, ⟨0.702214, -0.085501⟩;
      ⟨0.702214, -0.085501⟩, ⟨0.001324, 0.024015⟩]⟩]

private def padB : List Point := [
  ⟨100000000, !![⟨-0.000050, 0.000751⟩, ⟨0.501221, -0.001609⟩;
      ⟨0.501221, -0.001609⟩, ⟨-0.000049, 0.001692⟩]⟩,
  ⟨1000000000, !![⟨0.000134, 0.007512⟩, ⟨0.500884, -0.016093⟩;
      ⟨0.500884, -0.016093⟩, ⟨0.000238, 0.016922⟩]⟩,
  ⟨3000000000, !![⟨0.001612, 0.022413⟩, ⟨0.498168, -0.048133⟩;
      ⟨0.498168, -0.048133⟩, ⟨0.002554, 0.050645⟩]⟩,
  ⟨6000000000, !![⟨0.006495, 0.044001⟩, ⟨0.489104, -0.095273⟩;
      ⟨0.489104, -0.095273⟩, ⟨0.010276, 0.100453⟩]⟩]

private def cascadeAgrees (p q : Point) : Bool :=
  p.freq == q.freq && p.S 1 0 != 0 && q.S 1 0 != 0 && 1 - p.S 1 1 * q.S 0 0 != 0 &&
    decide (star p.S q.S = ofABCD 50 (toABCD 50 p.S * toABCD 50 q.S)) &&
    decide (star p.S q.S = ofTransfer (toTransfer p.S * toTransfer q.S))

example : padA.length = padB.length ∧ (padA.zip padB).all (fun pq => cascadeAgrees pq.1 pq.2) := by
  decide +kernel

example : star (padA[1]'(by decide)).S (padB[1]'(by decide)).S ≠
    star (padB[1]'(by decide)).S (padA[1]'(by decide)).S := by decide +kernel

example : deembed (padA[0]'(by decide)).S (terminate (padA[0]'(by decide)).S ⟨0.2, 0.1⟩) =
    ⟨0.2, 0.1⟩ := by decide +kernel

end ExactCascade

/-! ### Interval-arithmetic gain and reciprocity margins -/

section Margins

open Cslib.Electrical Matrix

private def dbDisks (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    Matrix (Fin 2) (Fin 2) RatDisk := P.map fun e => dbDisk p e.1 e.2

private def maDisks (p : Precision) (P : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) :
    Matrix (Fin 2) (Fin 2) RatDisk := P.map fun e => maDisk p e.1 e.2

private def padPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-25, 120), (-60206 / 10000, -30); (-60206 / 10000, -30), (-25, 115)]
private def skirtPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-1 / 2, 10), (-1, 80); (-1, 80), (-1 / 2, 10)]
private def nearPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(-30188 / 10000, 40), (-3, -50); (-3, -50), (-30188 / 10000, 40)]
private def losslessPoint : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  !![(3 / 5, 30), (4 / 5, 120); (4 / 5, -240), (3 / 5, 30)]
private def coarse : Precision := ⟨6, 10 ^ 6, by decide, by decide⟩
private def asymDisks : Matrix (Fin 2) (Fin 2) RatDisk :=
  !![⟨1, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩]

-- Single-value bounds, pass/fail/undecided verdicts, precision dependence, and asymmetric boundary.
example : |(angleDisk Precision.default 60).center.re - 1 / 2| +
      (angleDisk Precision.default 60).radius ≤ 1 / 10 ^ 19 ∧
    1 / 2 - 1 / 10 ^ 5 ≤ (dbMagnitude Precision.default (-60206 / 10000)).lo ∧
    (dbMagnitude Precision.default (-60206 / 10000)).hi ≤ 1 / 2 + 1 / 10 ^ 5 := by
  decide +kernel

example : gainLeMargin GainOracle.twoPort 1 (dbDisks .default padPoint) = .pass ∧
    reciprocityReport (1 / 10 ^ 9) (dbDisks .default padPoint) = [] ∧
    reciprocityReport 0 (dbDisks .default padPoint) = [⟨0, 1, .undecided⟩] ∧
    gainLeMargin GainOracle.twoPort 1 (dbDisks .default skirtPoint) = .fail [1, 0] ∧
    (gainLeMargin GainOracle.twoPort 1 (dbDisks .default nearPoint)).isFail = true ∧
    gainLeMargin GainOracle.twoPort 1 (dbDisks coarse nearPoint) = .undecided := by
  decide +kernel

example : gainLeMargin GainOracle.twoPort 1 (maDisks .default losslessPoint) = .undecided ∧
    gainLeMargin GainOracle.twoPort (1001 / 1000) (maDisks .default losslessPoint) = .pass ∧
    gainGeMargin GainOracle.twoPort (999 / 1000) (maDisks .default losslessPoint) = .pass ∧
    reciprocityReport (1 / 10 ^ 15) (maDisks .default losslessPoint) = [] ∧
    gainLeMargin GainOracle.onePort 1 (!![dbDisk .default (-1 / 10) 170]) = .pass ∧
    gainLeMargin GainOracle.onePort 1 (!![dbDisk .default (1 / 10) 170]) = .fail [1] := by
  decide +kernel

example : gainLeMargin GainOracle.twoPort 1 asymDisks = .fail [⟨1 / 2, 0⟩, 1] ∧
    reciprocityPair 0 asymDisks 0 1 = .beyond := by
  decide +kernel

end Margins

end CslibFrontierTests.Scattering
