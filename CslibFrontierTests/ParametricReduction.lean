/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.ParametricReduction

/-!
# A 45-unknown active ladder with four symbolic capacitors, through the reduced pencil

Client of `CslibFrontier.Languages.Electrical.ParametricReduction`. The synthetic circuit
`ladderText` (normalized values: ohms and farads of order one) is a source with a `1 Ω` output
resistance, a resistive T-pad, a unity-gain Sallen–Key low-pass (`C1` feedback, `C2` to ground,
the op-amp a VCVS of gain `10⁴` with a `0.01 Ω` output resistance), a second T-pad, a second
Sallen–Key stage (`C3`, `C4`), and two more T-pads into a `1 Ω` load. Its modified nodal
equations have `N = 45` unknowns (18 nodes, 27 branches); the four capacitances are symbols.

* `ladder_check`: the reduced certificate is accepted. Its 41 constant rows (all but the four
  capacitor rows) are eliminated through sparse `LU` factors and sparse solutions `X`, `W`; the
  Schur complement `S` is `4 × 4`; the witnesses `den` and `adj` of `S adj = den I` have 16 and
  104 terms.
* `ladder_transferFunction`: for every rational `(C1, C2, C3, C4)`, every checked realization of
  the netlist at those values has the transfer function `numer / den` wherever `den ≠ 0`.
* `ladder_stopband`: for every capacitor vector within `1 %` of `(2, 1/2, 2, 1/2)` (real values)
  and every `ω ≥ 3`, the pencil is invertible and `|H (i ω)| < 6.01 · 10⁻⁵`, from an accepted
  `BoxGain.boxCheck` of `toParPoly den` and `toParPoly numer` (one cell, one band piece).
  Numerically (untrusted) the worst corner gives `5.0005 · 10⁻⁵` at `ω = 3`.

## Kernel cost against the dense check

Measured with `/usr/bin/time` on `lake env lean` (12 threads, 14 GiB cap; wall time and peak
resident memory, one run each on a shared machine), on files with the same netlist and parse: the
parse alone takes 1.7 s / 2.0 GB; adding `ladder_check` gives 6.5 s / 2.7 GB, so the reduced check
costs about 5 s and 0.7 GB; this whole file takes 8.1 s / 2.7 GB. In an earlier run, on an older
toolchain and with a slower `SymPoly.normalize`, the parse and the check of the dense `ParamCert`
of the same netlist (the full `45 × 45` symbolic adjugate: 16 + 17 338 terms, from the same kind of
generator, needing `maxHeartbeats 0` to elaborate) took 149.4 s / 15.1 GB, at the memory cap.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ParametricReduction

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly
open Cslib.LinearAlgebra.BoxGain Mathlib.Tactic.Matrix

/-- The parameter vector with the values `l` (`0` beyond). -/
abbrev vals (l : List ℚ) : ℕ → ℚ := fun k => l.getD k 0

/-- The synthetic active ladder, with the four capacitances symbolic. -/
def ladderText : String := "Synthetic active ladder: T-pads and two Sallen-Key stages
V1 in 0 ac 1
RS in n1 1
R1 n1 n2 1
R2 n2 0 2
R3 n2 n3 1
R4 n3 a1 1
R5 a1 b1 1
C1 a1 o1 {C1}
C2 b1 0 {C2}
E1 x1 0 b1 o1 10000
R6 x1 o1 0.01
R7 o1 n4 1
R8 n4 0 2
R9 n4 n5 1
R10 n5 a2 1
R11 a2 b2 1
C3 a2 o2 {C3}
C4 b2 0 {C4}
E2 x2 0 b2 o2 10000
R12 x2 o2 0.01
R13 o2 n6 1
R14 n6 0 2
R15 n6 n7 1
R16 n7 n8 1
R17 n8 0 2
R18 n8 out 1
RL out 0 1
.probe v out
.end
"

/-- The reading of `ladderText`: `C1`, …, `C4` are the parameters `0`, …, `3`. -/
abbrev ladderParsed : ParsedParamNetlist where
  parsed := {
    netlist := { nodes := 18, inputs := 1
                 branches := [
      ⟨1, 0, .voltageSource 0 (some 0)⟩,
      ⟨1, 2, .resistor 1⟩,
      ⟨2, 3, .resistor 1⟩,
      ⟨3, 0, .resistor 2⟩,
      ⟨3, 4, .resistor 1⟩,
      ⟨4, 5, .resistor 1⟩,
      ⟨5, 6, .resistor 1⟩,
      ⟨5, 7, .capacitor 1⟩,
      ⟨6, 0, .capacitor 1⟩,
      ⟨8, 0, .vcvs 10000 6 7⟩,
      ⟨8, 7, .resistor (1/100 : ℚ)⟩,
      ⟨7, 9, .resistor 1⟩,
      ⟨9, 0, .resistor 2⟩,
      ⟨9, 10, .resistor 1⟩,
      ⟨10, 11, .resistor 1⟩,
      ⟨11, 12, .resistor 1⟩,
      ⟨11, 13, .capacitor 1⟩,
      ⟨12, 0, .capacitor 1⟩,
      ⟨14, 0, .vcvs 10000 12 13⟩,
      ⟨14, 13, .resistor (1/100 : ℚ)⟩,
      ⟨13, 15, .resistor 1⟩,
      ⟨15, 0, .resistor 2⟩,
      ⟨15, 16, .resistor 1⟩,
      ⟨16, 17, .resistor 1⟩,
      ⟨17, 0, .resistor 2⟩,
      ⟨17, 18, .resistor 1⟩,
      ⟨18, 0, .resistor 1⟩] }
    probes := [.voltage 18 0]
    nodeNames := ["in".toList, "n1".toList, "n2".toList, "n3".toList, "a1".toList, "b1".toList,
        "o1".toList, "x1".toList, "n4".toList, "n5".toList, "a2".toList, "b2".toList, "o2".toList,
        "x2".toList, "n6".toList, "n7".toList, "n8".toList, "out".toList]
    branchNames := ["V1".toList, "RS".toList, "R1".toList, "R2".toList, "R3".toList, "R4".toList,
        "R5".toList, "C1".toList, "C2".toList, "E1".toList, "R6".toList, "R7".toList, "R8".toList,
        "R9".toList, "R10".toList, "R11".toList, "C3".toList, "C4".toList, "E2".toList,
        "R12".toList, "R13".toList, "R14".toList, "R15".toList, "R16".toList, "R17".toList,
        "R18".toList, "RL".toList] }
  paramNames := ["c1".toList, "c2".toList, "c3".toList, "c4".toList]
  params := [none, none, none, none, none, none, none, some 0, some 1, none, none, none, none, none,
      none, none, some 2, some 3, none, none, none, none, none, none, none, none, none]

theorem ladderText_parse : parseParam ladderText = .ok ladderParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The parametric netlist of `ladderText`. -/
abbrev ladder : ParamNetlist := ladderParsed.toParamNetlist

/-- The reduced certificate (from an untrusted exact generator). -/
def ladderCert : ReducedParamCert where
  k := 4
  rows := [25, 26, 34, 35, 0, 5, 7, 11, 13, 18, 21, 30, 39, 42, 1, 17, 19, 20, 2, 22, 44, 43, 16,
      41, 3, 23, 15, 40, 14, 38, 27, 36, 4, 24, 6, 28, 29, 8, 31, 9, 32, 10, 12, 33, 37]
  cols := [13, 28, 33, 37, 18, 26, 27, 35, 36, 0, 21, 30, 39, 42, 19, 44, 1, 20, 2, 22, 17, 43, 16,
      41, 3, 23, 15, 40, 14, 38, 5, 11, 24, 4, 25, 7, 6, 29, 8, 31, 9, 32, 34, 10, 12]
  L := [
    [(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)],
    [(10, 1)],
    [(11, 1)],
    [(5, (-1)), (10, (-1)), (12, 1)],
    [(12, (-1)), (13, 1)],
    [(6, (1/2 : ℚ)), (13, (-1/2 : ℚ)), (14, 1)],
    [(14, (-1)), (15, 1)],
    [(11, 1), (16, 1)],
    [(16, (-1)), (17, 1)],
    [(9, (1/2 : ℚ)), (17, (1/2 : ℚ)), (18, 1)],
    [(18, 1), (19, 1)],
    [(15, (-1/2 : ℚ)), (20, 1)],
    [(20, (-2)), (21, 1)],
    [(19, (1/2 : ℚ)), (22, 1)],
    [(22, 2), (23, 1)],
    [(8, (1/2 : ℚ)), (23, (1/3 : ℚ)), (24, 1)],
    [(24, (6/5 : ℚ)), (25, 1)],
    [(26, 1)],
    [(27, 1)],
    [(21, (-1/3 : ℚ)), (28, 1)],
    [(26, (-1/10000 : ℚ)), (28, 1), (29, 1)],
    [(30, 1)],
    [(31, 1)],
    [(32, 1)],
    [(7, (1/2 : ℚ)), (33, 1)],
    [(34, 1)],
    [(35, 1)],
    [(36, 1)],
    [(37, 1)],
    [(25, (5/11 : ℚ)), (38, 1)],
    [(27, (-1/10000 : ℚ)), (39, 1)],
    [(40, 1)]]
  U := [
    [(0, 1), (10, 1)],
    [(1, 1), (28, (-1))],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 2), (14, (-1))],
    [(7, 2), (34, (-1))],
    [(8, 2), (24, (-1))],
    [(9, 2), (18, (-1))],
    [(10, (-1)), (13, 1)],
    [(11, 1), (17, (-1))],
    [(12, 1), (13, 1)],
    [(13, 2), (14, 1)],
    [(14, 1), (15, 1)],
    [(15, 2), (20, 1)],
    [(16, (-1)), (17, 1)],
    [(17, 2), (18, (-1))],
    [(18, 1), (19, (-1))],
    [(19, 2), (22, (-1))],
    [(20, (1/2 : ℚ)), (21, 1)],
    [(21, 3), (29, 1)],
    [(22, (1/2 : ℚ)), (23, (-1))],
    [(23, 3), (24, (-1))],
    [(24, (5/6 : ℚ)), (25, (-1))],
    [(25, (11/5 : ℚ)), (40, (-1))],
    [(26, (-10000)), (31, 1), (32, 10000)],
    [(27, (-10000)), (40, 10000)],
    [(28, 1), (29, (1/3 : ℚ)), (30, 1)],
    [(29, (-4/3 : ℚ)), (30, (-1)), (31, (1/10000 : ℚ)), (32, 1)],
    [(30, (-1)), (33, 1)],
    [(31, (-1)), (32, 1)],
    [(32, (-1)), (33, 1), (34, 1)],
    [(33, (-1)), (34, (1/2 : ℚ)), (35, 1)],
    [(34, (-1)), (35, 1), (36, 1)],
    [(35, (-1)), (37, 1)],
    [(36, (-1)), (37, 1), (39, 1)],
    [(37, (-1)), (38, 1)],
    [(38, (-1)), (40, (5/11 : ℚ))],
    [(39, (-1)), (40, 1)],
    [(40, 1)]]
  X := [
    [(0, (-4200950033/17600000000 : ℚ)), (1, (-1000001/8000000 : ℚ)), (2, (-60011/160000 : ℚ)), (3,
        (44428873/176000000 : ℚ))],
    [(0, (16601390033/8800000000 : ℚ)), (1, (-2999999/4000000 : ℚ)), (2, (260011/80000 : ℚ)), (3,
        (-221668873/88000000 : ℚ))],
    [(1, 1)],
    [(2, (-1))],
    [(3, 1)],
    [],
    [(0, (-4200950033/17600000000 : ℚ)), (1, (-1000001/8000000 : ℚ)), (2, (-60011/160000 : ℚ)), (3,
        (44428873/176000000 : ℚ))],
    [(0, (-210011/220000 : ℚ)), (2, (-3/2 : ℚ)), (3, (2221/2200 : ℚ))],
    [(0, (-3/11 : ℚ)), (3, (3/1100 : ℚ))],
    [(0, (-1/11 : ℚ)), (3, (1/1100 : ℚ))],
    [(0, (4200950033/17600000000 : ℚ)), (1, (1000001/8000000 : ℚ)), (2, (60011/160000 : ℚ)), (3,
        (-44428873/176000000 : ℚ))],
    [(0, (-1/11 : ℚ)), (3, (1/1100 : ℚ))],
    [(0, (-4200950033/17600000000 : ℚ)), (1, (-1000001/8000000 : ℚ)), (2, (-60011/160000 : ℚ)), (3,
        (44428873/176000000 : ℚ))],
    [(0, (4200950033/17600000000 : ℚ)), (1, (1000001/8000000 : ℚ)), (2, (60011/160000 : ℚ)), (3,
        (-44428873/176000000 : ℚ))],
    [(0, (-4200950033/8800000000 : ℚ)), (1, (-1000001/4000000 : ℚ)), (2, (-60011/80000 : ℚ)), (3,
        (44428873/88000000 : ℚ))],
    [(0, (4200950033/8800000000 : ℚ)), (1, (1000001/4000000 : ℚ)), (2, (60011/80000 : ℚ)), (3,
        (-44428873/88000000 : ℚ))],
    [(0, (-1/11 : ℚ)), (3, (1/1100 : ℚ))],
    [(0, (-1/11 : ℚ)), (3, (1/1100 : ℚ))],
    [(0, (-2/11 : ℚ)), (3, (1/550 : ℚ))],
    [(0, (-2/11 : ℚ)), (3, (1/550 : ℚ))],
    [(0, (-4200950033/4400000000 : ℚ)), (1, (-1000001/2000000 : ℚ)), (2, (-60011/40000 : ℚ)), (3,
        (44428873/44000000 : ℚ))],
    [(0, (4200950033/8800000000 : ℚ)), (1, (1000001/4000000 : ℚ)), (2, (60011/80000 : ℚ)), (3,
        (-44428873/88000000 : ℚ))],
    [(0, (-4/11 : ℚ)), (3, (1/275 : ℚ))],
    [(0, (-2/11 : ℚ)), (3, (1/550 : ℚ))],
    [(0, (-6/11 : ℚ)), (3, (3/550 : ℚ))],
    [(0, (-5/11 : ℚ)), (3, (1/220 : ℚ))],
    [(0, (-7301060033/2200000000 : ℚ)), (1, (-1/1000000 : ℚ)), (2, (-110011/20000 : ℚ)), (3,
        (88738873/22000000 : ℚ))],
    [(0, (-10001/10000 : ℚ)), (3, (1/100 : ℚ))],
    [(0, (16601390033/8800000000 : ℚ)), (1, (-2999999/4000000 : ℚ)), (2, (260011/80000 : ℚ)), (3,
        (-221668873/88000000 : ℚ))],
    [(0, (-12602850099/8800000000 : ℚ)), (1, (-3000003/4000000 : ℚ)), (2, (-180033/80000 : ℚ)), (3,
        (133286619/88000000 : ℚ))],
    [(0, (-310011/220000 : ℚ)), (1, 1), (2, (-5/2 : ℚ)), (3, (4431/2200 : ℚ))],
    [(0, (-730033/220000 : ℚ)), (1, (-1/100 : ℚ)), (2, (-11/2 : ℚ)), (3, (8873/2200 : ℚ))],
    [(0, (-730033/220000 : ℚ)), (2, (-11/2 : ℚ)), (3, (8873/2200 : ℚ))],
    [(0, (-310011/220000 : ℚ)), (2, (-5/2 : ℚ)), (3, (4431/2200 : ℚ))],
    [(0, (-210011/110000 : ℚ)), (2, (-3)), (3, (2221/1100 : ℚ))],
    [(0, (-5/11 : ℚ)), (2, (-1)), (3, (221/220 : ℚ))],
    [(0, (-160011/110000 : ℚ)), (2, (-2)), (3, (279/275 : ℚ))],
    [(0, (-5/11 : ℚ)), (2, (-1)), (3, (221/220 : ℚ))],
    [(0, (-5/11 : ℚ)), (3, (221/220 : ℚ))],
    [(0, (-10001/10000 : ℚ)), (2, (-1)), (3, (1/100 : ℚ))],
    [(0, (-1)), (3, (1/100 : ℚ))]]
  W := [
    [(0, (-5/16 : ℚ))],
    [(0, (1/8 : ℚ))],
    [],
    [],
    [],
    [(0, 1)],
    [(0, (3/16 : ℚ))],
    [],
    [],
    [],
    [(0, (5/16 : ℚ))],
    [],
    [(0, (11/16 : ℚ))],
    [(0, (5/16 : ℚ))],
    [(0, (3/8 : ℚ))],
    [(0, (1/8 : ℚ))],
    [],
    [],
    [],
    [],
    [(0, (1/4 : ℚ))],
    [(0, (1/8 : ℚ))],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0, (1/8 : ℚ))],
    [(0, (1/8 : ℚ))],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  den := [⟨[], (-6601325266521/17600000000000 : ℚ)⟩, ⟨[0, 0, 0, 0, 1, 2, 3, 4],
      (-264053769737569/88000000000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 3],
      (-5324342137/17600000000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 4], (-72614683542339/17600000000000 : ℚ)⟩,
      ⟨[0, 0, 0, 1, 3, 4], (-1210123213/4000000000000 : ℚ)⟩, ⟨[0, 0, 0, 2, 3, 4],
      (-3520712236023/880000000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (-360072767313/320000000000 : ℚ)⟩, ⟨[0, 0,
      1, 3], (-122003/4000000000000 : ℚ)⟩, ⟨[0, 0, 1, 4], (-3658967523/8800000000000 : ℚ)⟩, ⟨[0, 0,
      2, 3], (-8873891731/22000000000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (-4840972448841/880000000000 : ℚ)⟩,
      ⟨[0, 0, 3, 4], (-3520712236023/3520000000000 : ℚ)⟩, ⟨[0, 1], (-996700113/8800000000000 : ℚ)⟩,
      ⟨[0, 2], (-6601325266521/4400000000000 : ℚ)⟩, ⟨[0, 3], (-8873891731/88000000000000 : ℚ)⟩, ⟨[0,
      4], (-4840972448841/3520000000000 : ℚ)⟩]
  adj := [
    [[⟨[], (-662999779/880000000 : ℚ)⟩, ⟨[0, 0, 0, 2, 3, 4], (-1/100000000 : ℚ)⟩, ⟨[0, 0, 3, 4],
        (2999999/400000000 : ℚ)⟩, ⟨[0, 2], (221/220000000 : ℚ)⟩], [⟨[], (-221/220 : ℚ)⟩, ⟨[0, 0, 0,
        1, 3, 4], (3000003/400000000 : ℚ)⟩, ⟨[0, 0, 3, 4], (1/100 : ℚ)⟩, ⟨[0, 1],
        (-663000663/880000000 : ℚ)⟩], [⟨[], (-8873891731/8800000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 4],
        (-33003359/800000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (-5324342137/1760000000 : ℚ)⟩, ⟨[0, 0, 1, 4],
        (-1663/400000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (-2200221/40000000 : ℚ)⟩, ⟨[0, 1],
        (-122003/400000000 : ℚ)⟩, ⟨[0, 2], (-8873891731/2200000000 : ℚ)⟩, ⟨[0, 4],
        (-2200221/160000000 : ℚ)⟩], [⟨[], (-486248841/352000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 3],
        (-5324342137/1760000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (-7293742339/1760000000 : ℚ)⟩, ⟨[0, 0, 1, 3],
        (-122003/400000000 : ℚ)⟩, ⟨[0, 0, 2, 3], (-8873891731/2200000000 : ℚ)⟩, ⟨[0, 1],
        (-367523/880000000 : ℚ)⟩, ⟨[0, 2], (-486248841/88000000 : ℚ)⟩, ⟨[0, 3],
        (-8873891731/8800000000 : ℚ)⟩]],
    [[⟨[], (-132019860663/176000000000 : ℚ)⟩, ⟨[0, 0, 0, 2, 3, 4],
        (-880177618961/220000000000 : ℚ)⟩, ⟨[0, 0, 2, 3], (-88738873/220000000000 : ℚ)⟩, ⟨[0, 0, 2,
        4], (-22004410221/4000000000 : ℚ)⟩, ⟨[0, 0, 3, 4], (-2200311868961/880000000000 : ℚ)⟩, ⟨[0,
        2], (-66013230663/44000000000 : ℚ)⟩, ⟨[0, 3], (-221668873/880000000000 : ℚ)⟩, ⟨[0, 4],
        (-572081662431/176000000000 : ℚ)⟩], [⟨[], (-2200221/4400000 : ℚ)⟩, ⟨[0, 0, 0, 1, 3, 4],
        (-2199959833117/880000000000 : ℚ)⟩, ⟨[0, 0, 1, 3], (-221633381/880000000000 : ℚ)⟩, ⟨[0, 0,
        1, 4], (-571984852707/176000000000 : ℚ)⟩, ⟨[0, 0, 3, 4], (-1760179/880000 : ℚ)⟩, ⟨[0, 1],
        (-131993458011/176000000000 : ℚ)⟩, ⟨[0, 3], (-4431/22000000 : ℚ)⟩, ⟨[0, 4],
        (-2200221/880000 : ℚ)⟩], [⟨[], (22004410221/88000000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 4],
        (66013230663/88000000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (66013230663/88000000000 : ℚ)⟩, ⟨[0, 0, 1,
        4], (6600663/88000000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (22004410221/22000000000 : ℚ)⟩, ⟨[0, 1],
        (6600663/88000000000 : ℚ)⟩, ⟨[0, 2], (22004410221/22000000000 : ℚ)⟩, ⟨[0, 4],
        (22004410221/88000000000 : ℚ)⟩], [⟨[], (22004410221/88000000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 3],
        (30003030003/40000000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (66013230663/88000000000 : ℚ)⟩, ⟨[0, 0, 1,
        3], (3000003/40000000000 : ℚ)⟩, ⟨[0, 0, 2, 3], (10001010001/10000000000 : ℚ)⟩, ⟨[0, 1],
        (6600663/88000000000 : ℚ)⟩, ⟨[0, 2], (22004410221/22000000000 : ℚ)⟩, ⟨[0, 3],
        (10001010001/40000000000 : ℚ)⟩]],
    [[⟨[0, 0, 0, 2, 3, 4], (1/1000000000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (2200221/2200000000000 : ℚ)⟩, ⟨[0,
        0, 3, 4], (-2999999/4000000000000 : ℚ)⟩, ⟨[0, 4], (-6600660799779/8800000000000 : ℚ)⟩],
        [⟨[0, 0, 0, 1, 3, 4], (-3000003/4000000000000 : ℚ)⟩, ⟨[0, 0, 1, 4],
        (-6600669600663/8800000000000 : ℚ)⟩, ⟨[0, 0, 3, 4], (-1/1000000 : ℚ)⟩, ⟨[0, 4],
        (-2200221/2200000 : ℚ)⟩], [⟨[0, 0, 0, 1, 2, 4], (-13202670335031/4400000000000 : ℚ)⟩, ⟨[0,
        0, 1, 4], (-24202431/80000000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (-4400884244421/1100000000000 : ℚ)⟩,
        ⟨[0, 4], (-4400884244421/4400000000000 : ℚ)⟩], [⟨[], (6601325266521/17600000000000 : ℚ)⟩,
        ⟨[0, 0, 0, 1, 2, 3], (5324342137/17600000000000 : ℚ)⟩, ⟨[0, 0, 1, 2],
        (360072767313/320000000000 : ℚ)⟩, ⟨[0, 0, 1, 3], (122003/4000000000000 : ℚ)⟩, ⟨[0, 0, 2, 3],
        (8873891731/22000000000000 : ℚ)⟩, ⟨[0, 1], (996700113/8800000000000 : ℚ)⟩, ⟨[0, 2],
        (6601325266521/4400000000000 : ℚ)⟩, ⟨[0, 3], (8873891731/88000000000000 : ℚ)⟩]],
    [[⟨[], (-2999999/8800000 : ℚ)⟩, ⟨[0, 0, 0, 2, 3, 4], (-10001/10000000000 : ℚ)⟩, ⟨[0, 0, 2, 3],
        (-1/10000000000 : ℚ)⟩, ⟨[0, 0, 3, 4], (30002989999/40000000000 : ℚ)⟩, ⟨[0, 2],
        (1/2200000 : ℚ)⟩, ⟨[0, 3], (2999999/40000000000 : ℚ)⟩], [⟨[], (-5/11 : ℚ)⟩, ⟨[0, 0, 0, 1, 3,
        4], (30003030003/40000000000 : ℚ)⟩, ⟨[0, 0, 1, 3], (3000003/40000000000 : ℚ)⟩, ⟨[0, 0, 3,
        4], (10001/10000 : ℚ)⟩, ⟨[0, 1], (-3000003/8800000 : ℚ)⟩, ⟨[0, 3], (1/10000 : ℚ)⟩], [⟨[],
        (-730106313311/880000000000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 4], (-330066593359/80000000000 : ℚ)⟩,
        ⟨[0, 0, 1, 2], (-438064372013/176000000000 : ℚ)⟩, ⟨[0, 0, 1, 4],
        (-16631663/40000000000 : ℚ)⟩, ⟨[0, 0, 2, 4], (-22004410221/4000000000 : ℚ)⟩, ⟨[0, 1],
        (-10030453/40000000000 : ℚ)⟩, ⟨[0, 2], (-730106313311/220000000000 : ℚ)⟩, ⟨[0, 4],
        (-22004410221/16000000000 : ℚ)⟩], [⟨[], (-2200221/3520000 : ℚ)⟩, ⟨[0, 0, 0, 1, 2, 3],
        (-547489705779/220000000000 : ℚ)⟩, ⟨[0, 0, 1, 2], (-33003359/17600000 : ℚ)⟩, ⟨[0, 0, 1, 3],
        (-1002879/4000000000 : ℚ)⟩, ⟨[0, 0, 2, 3], (-182496325289/55000000000 : ℚ)⟩, ⟨[0, 1],
        (-1663/8800000 : ℚ)⟩, ⟨[0, 2], (-2200221/880000 : ℚ)⟩, ⟨[0, 3],
        (-182496325289/220000000000 : ℚ)⟩]]]

theorem ladder_check : ladderCert.check ladder = true := by decide +kernel

/-- **The ladder's transfer function at every rational capacitor vector.** Every checked
realization of `ladderText` at `(C1, C2, C3, C4)` has, from the source to the output, the
transfer function `numer / den` at every `s ∈ ℂ` with `den (s, C) ≠ 0`. -/
theorem ladder_transferFunction (C : List ℚ) {d : SparseDecouplingCert}
    {e : SparseRealizationCert}
    (hd : d.check (ladder.inst (vals C)).size (ladder.inst (vals C)).eSparse
      (ladder.inst (vals C)).fSparse = true)
    (he : e.check d (ladder.inst (vals C)).size (ladder.inst (vals C)).eSparse
      (ladder.inst (vals C)).fSparse (ladder.inst (vals C)).gSparse = true)
    {s : ℂ} (hs : eval (ParamNetlist.pt s fun k => (vals C k : ℂ)) ladderCert.den ≠ 0) :
    ((ladder.inst (vals C)).sparseRealization d e ladderParsed.parsed.probes).transferFunction s
      (0 : Fin 1) (0 : Fin 1) =
      eval (ParamNetlist.pt s fun k => (vals C k : ℂ))
          (ladderCert.numer ladder ladderParsed.parsed.probes 0 0) /
        eval (ParamNetlist.pt s fun k => (vals C k : ℂ)) ladderCert.den :=
  ladderCert.sparseRealization_transferFunction_eq ladder_check (vals C) hd he
    ladderParsed.parsed.probes hs ⟨0, by decide⟩ ⟨0, by decide⟩

/-- The capacitor box: each capacitance within `1 %` of `(2, 1/2, 2, 1/2)`. -/
def ladderBox : BoxSpec where
  m := 4
  at0 := [(99/50 : ℚ), (99/200 : ℚ), (99/50 : ℚ), (99/200 : ℚ)]
  at1 := [(101/50 : ℚ), (101/200 : ℚ), (101/50 : ℚ), (101/200 : ℚ)]
  vars := [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]

def ladderWeights : List Weights := [
  { x := [(2063/500 : ℚ), (121/400000 : ℚ), (4501/1000 : ℚ), (1699/5000000 : ℚ), (4501/500 : ℚ),
      (4951/100 : ℚ), (363/100000 : ℚ), (1871/500000 : ℚ), (549/2000000000 : ℚ), (1013/100 : ℚ),
      108, (1021/125000 : ℚ), (557/5 : ℚ), (1021/125000 : ℚ), 243, (3751/10000 : ℚ)],
    y := [(1841/2000000000000000 : ℚ), (767/2500000000000000 : ℚ), (1023/10000000000 : ℚ),
        (767/2500000000000000 : ℚ), (1023/10000000000000000 : ℚ), (3409/100000000000 : ℚ),
        (1023/10000000000 : ℚ), (3409/100000000000 : ℚ), (71/6250 : ℚ)] }]

def ladderTree : BoxTree (List PieceCert) := .leaf [
    { lo := 9, hi := none, ref := 0, lam := [(749/500000 : ℚ), (289/250000 : ℚ),
        (5293/10000000 : ℚ), (1/1000000000000 : ℚ)], mu := [(9/2500000000 : ℚ),
        (4277/50000000000000000 : ℚ), (9/2500000000 : ℚ), (1/1000000000000 : ℚ)],
        beta := [(3453/1000000000000 : ℚ), (179/62500000000 : ℚ), (3453/1000000000000 : ℚ),
        (179/62500000000 : ℚ)], kap := [(409/20000 : ℚ), (419/20000 : ℚ), (2051/100000 : ℚ),
        (421/20000 : ℚ)],
      kapY := [(537/2500000000 : ℚ), (891/5000000000 : ℚ), (537/2500000000 : ℚ),
          (891/5000000000 : ℚ)], eps := [0, 0, 0, 0], mode := [.lowerBound, .lowerBound,
          .lowerBound, .lowerBound] }]

theorem ladder_boxCheck : boxCheck ladderBox (toParPoly ladderCert.den)
    (toParPoly (ladderCert.numer ladder ladderParsed.parsed.probes 0 0)) 277000000 9
    ladderWeights ladderTree = true := by
  decide +kernel

/-- **The stop band over the capacitor box.** For every point `t` of the unit box (the
capacitances `ladderBox.val t`, within `1 %` of `(2, 1/2, 2, 1/2)`) and every `ω` with `ω² ≥ 9`,
the symbolic pencil at `(i ω, ladderBox.val t)` is invertible and the gain from the source to the
output is below `6.01 · 10⁻⁵`: `277 · 10⁶ |H|² < 1`. -/
theorem ladder_stopband {t : ℕ → ℝ} (ht : ∀ i < ladderBox.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ}
    (hω : (9 : ℝ) ≤ ω ^ 2) :
    IsUnit (evalRows (ParamNetlist.pt ((ω : ℂ) * Complex.I) fun j => (ladderBox.val t j : ℂ))
        ladder.netlist.size ladder.netlist.size ladder.pencilRows) ∧
      ((277000000 : ℚ) : ℝ) * Complex.normSq
        (ladder.acResponse ladderParsed.parsed.probes
          (ParamNetlist.pt ((ω : ℂ) * Complex.I) fun j => (ladderBox.val t j : ℂ))
          ⟨0, by decide⟩ ⟨0, by decide⟩) < 1 :=
  ladderCert.normSq_lt_of_boxCheck ladder_check ladderParsed.parsed.probes ⟨0, by decide⟩
    ⟨0, by decide⟩ ladder_boxCheck ht (by exact_mod_cast hω)

end CslibFrontierTests.ParametricReduction
