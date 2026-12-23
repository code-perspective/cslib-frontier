/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Single-state (`Small`, deg 32) and two-state (`Fast`, deg 9) `Keccak-p[800, 12]` MitM circuits

Formalizes both meet-in-the-middle algebraic constraint systems for `Keccak-p[800, 12]`
([NISTFIPS202], Sections 3.1--3.3) implemented in `vole-mole-rs` ([VoleMoleRs2026],
`src/circuit/keccak800.rs`, `small.rs`, `fast.rs`):

* **`Small` (`s7`, `4 + 3 + 5` rounds, max degree `32`)**: commits one `100`-byte state `s7`
  (`4` forward rounds deg `16`, `3` backward rounds deg `27`, `5` output rounds deg `32`).
* **`Fast` (`s5, s9`, `3 + 2 | 2 + 2 | 3` rounds, max degree `9`, output degree `8`)**: commits
  two `100`-byte states `s5, s9` (segment 0: `3` forward deg `8` vs. `2` backward deg `9`;
  segment 1: `2` forward deg `4` vs. `2` backward deg `9`; output: `3` forward deg `8`).

Lane rotation offsets and round constants are derived directly from
`Cslib.Crypto.Keccak.rotationOffset` and `Cslib.Crypto.Keccak.roundConstants`. Round layers are
polymorphic over `[CommRing R]`, instantiating to `ZMod 2`, any characteristic-2 commutative ring
without zero divisors (in particular any characteristic-2 field), and `MvPolynomial σ R`.

## Main definitions

* `KState`, `KPlane`, `KCoord`, `keccakIdx`, `keccakUnidx`, `keccakIdxEquiv`, `rhoOffset`,
  `keccakRCWords`, `keccakRC`: state array, parity plane, FIPS 202 flat indexing bijection, and
  `Keccak-p[800, 12]` constants.
* `colParity`, `theta`, `thetaStep`, `thetaPow31`, `thetaInv`, `rhoPi`, `rhoPiInv`, `thetaRhoPi`,
  `thetaRhoPiInv`, `chiRow`, `chiInvRow`, `chi`, `chiInv`, `iota`, `keccakRound`,
  `keccakRoundInv`: forward and inverse round layers.
* `forward4`, `backward3`, `middle3`, `forward5`, `keccakP800`, `meetResidual`, `forward5Prefix`,
  `forward3`, `backward2At`, `middle2From5`, `forward3From9`, `meetFast0`, `meetFast1`,
  `mapKState`, `StateDegLe`: `Small` (`s7`) and `Fast` (`s5, s9`) meet-in-the-middle
  decompositions, prefix output, and degree predicate.

## Main results

* `rhoPiInv_rhoPi`, `rhoPi_rhoPiInv`, `thetaInv_theta`, `theta_thetaInv`,
  `thetaRhoPiInv_thetaRhoPi`, `thetaRhoPi_thetaRhoPiInv`, `iota_involutive`: exact invertibility
  over any characteristic-2 ring.
* `chiRow_left_inv`, `chiRow_right_inv`, `chiInv_chi`, `chi_chiInv`, `keccakRoundInv_keccakRound`,
  `keccakRound_keccakRoundInv`, `keccakP800_bijective`: exact round and 12-round bijectivity over
  `ZMod 2`.
* `meetConstraint_iff_s7_eq`, `keccak_mitm_s7_iff`, `keccak_mitm_s7_unique`,
  `keccak_mitm_s7_prefix_iff`, `keccak_mitm_of_bitConstraints`: `Small` (`s7`) meet-in-the-middle
  soundness, completeness, witness uniqueness, and lifting over characteristic-2 integral domains.
* `keccak_mitm_fast_iff`, `meetFast0_totalDegree_le_9`, `meetFast1_totalDegree_le_9`,
  `forward3From9_totalDegree_le_8`: `Fast` (`s5, s9`) exact equivalence and degree bounds (`≤ 9`,
  output `≤ 8`).
* `forward4_lin_totalDegree_le_16`, `backward3_totalDegree_le_27`,
  `meetResidual_totalDegree_le_27`, `forward5_totalDegree_le_32`: `Small` total-degree bounds over
  any commutative ring `R`.

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Sections 3.1--3.3.
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [C. Patton, S. Schlesinger, and T. Zhang, *vole-mole-rs*][VoleMoleRs2026],
  `src/circuit/keccak800.rs`, `src/circuit/keccak800/small.rs`, `src/circuit/keccak800/fast.rs`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm

open MvPolynomial
open scoped Fin.CommRing

/-! ### State coordinates and `Keccak-p[800, 12]` constants -/

/-- A `Keccak-p[800]` state `a x y z` over `R` (`5 × 5 × 32 = 800` wires). -/
abbrev KState (R : Type*) := Fin 5 → Fin 5 → Fin 32 → R

/-- A `5 × 32` `Keccak-p[800]` column-parity plane `p x z` over `R`. -/
abbrev KPlane (R : Type*) := Fin 5 → Fin 32 → R

/-- A 3D bit coordinate `(x, y, z)` in the `5 × 5 × 32` `Keccak-p[800]` state array. -/
structure KCoord where
  /-- Column coordinate `x ∈ Fin 5`. -/
  x : Fin 5
  /-- Row coordinate `y ∈ Fin 5`. -/
  y : Fin 5
  /-- Lane bit coordinate `z ∈ Fin 32`. -/
  z : Fin 32
  deriving DecidableEq

/-- Flat FIPS 202 bit index `32 * (5 * y + x) + z` for a 32-bit-lane state. -/
@[expose] def keccakIdx (x y : Fin 5) (z : Fin 32) : Fin 800 :=
  ⟨32 * (5 * y.val + x.val) + z.val, by omega⟩

/-- Decode a flat bit index `i < 800` into its 3D coordinate `KCoord`. -/
@[expose] def keccakUnidx (i : Fin 800) : KCoord :=
  ⟨⟨(i.val / 32) % 5, by omega⟩, ⟨(i.val / 32) / 5, by omega⟩, ⟨i.val % 32, by omega⟩⟩

/-- `keccakIdx` and `keccakUnidx` form a bijection `KCoord ≃ Fin 800`. -/
@[expose] def keccakIdxEquiv : KCoord ≃ Fin 800 where
  toFun p := keccakIdx p.x p.y p.z
  invFun := keccakUnidx
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => by
    simp only [keccakIdx, keccakUnidx, KCoord.mk.injEq, Fin.mk.injEq]
    omega
  right_inv := fun ⟨_, _⟩ => by
    simp only [keccakIdx, keccakUnidx, Fin.mk.injEq]
    omega

/-- Round-trip: decoding `keccakIdx x y z` recovers `⟨x, y, z⟩`. -/
@[simp, scoped grind =] theorem keccakUnidx_keccakIdx (x y : Fin 5) (z : Fin 32) :
    keccakUnidx (keccakIdx x y z) = ⟨x, y, z⟩ :=
  keccakIdxEquiv.left_inv ⟨x, y, z⟩

/-- Round-trip: encoding `keccakUnidx i` recovers `i`. -/
@[simp, scoped grind =] theorem keccakIdx_keccakUnidx (i : Fin 800) :
    keccakIdx (keccakUnidx i).x (keccakUnidx i).y (keccakUnidx i).z = i :=
  keccakIdxEquiv.right_inv i

/-- Lane rotation offsets modulo `32`, from `Cslib.Crypto.Keccak.rotationOffset`. -/
@[expose] def rhoOffset (x y : Fin 5) : Fin 32 :=
  ⟨Cslib.Crypto.Keccak.rotationOffset x y % 32, Nat.mod_lt _ (by decide)⟩

/-- Low 32-bit `Keccak-p[800, 12]` round constants (`ir = 10..21`), from `Keccak.roundConstants`. -/
@[expose] def keccakRCWords (r : Fin 12) : ℕ :=
  (Cslib.Crypto.Keccak.roundConstants.getD (r.val + 10) 0).toNat % 2 ^ 32

/-- Bit-level round constants for `Keccak-p[800, 12]`. -/
@[expose] def keccakRC (r : Fin 12) (z : Fin 32) : Bool := (keccakRCWords r).testBit z.val

/-! ### Polymorphic `Keccak-p[800]` layer definitions -/

/-- Combined `π ∘ ρ` bit permutation on a 32-bit-lane Keccak state. -/
def rhoPi {R : Type*} (a : KState R) : KState R :=
  fun x y z => a (x + 3 * y) x (z - rhoOffset (x + 3 * y) x)

/-- Inverse `ρ⁻¹ ∘ π⁻¹` bit permutation on a 32-bit-lane Keccak state. -/
def rhoPiInv {R : Type*} (b : KState R) : KState R :=
  fun sx sy sz => b sy (2 * (sx - sy)) (sz + rhoOffset sx sy)

/-- Pointwise specification of `rhoPi`. -/
theorem rhoPi_apply {R : Type*} (a : KState R) (x y : Fin 5) (z : Fin 32) :
    rhoPi a x y z = a (x + 3 * y) x (z - rhoOffset (x + 3 * y) x) := by rfl

/-- Pointwise specification of `rhoPiInv`. -/
theorem rhoPiInv_apply {R : Type*} (b : KState R) (sx sy : Fin 5) (sz : Fin 32) :
    rhoPiInv b sx sy sz = b sy (2 * (sx - sy)) (sz + rhoOffset sx sy) := by rfl

section Layers
variable {R : Type*} [CommRing R]

/-- Column parity plane `C[x, z] = ∑_y a[x, y, z]` used by `theta` and `thetaInv`. -/
def colParity (a : KState R) : KPlane R :=
  fun x z => a x 0 z + a x 1 z + a x 2 z + a x 3 z + a x 4 z

private def thetaDelta (c : KPlane R) : KPlane R := fun x z => c (x - 1) z + c (x + 1) (z - 1)

/-- Forward `θ` linear diffusion step on a `Keccak-p[800]` state. -/
def theta (a : KState R) : KState R := fun x y z => a x y z + thetaDelta (colParity a) x z

/-- Single Frobenius-doubling step `p ↦ (1 + D^s) p` used in `thetaPow31`. -/
def thetaStep (s : ℕ) (p : KPlane R) : KPlane R :=
  fun x z => p x z + p (x - (s : Fin 5)) z + p (x + (s : Fin 5)) (z - (s : Fin 32))

/-- Five-stage Frobenius-doubling product `(1 + D)^31` on a `Keccak-p[800]` parity plane. -/
def thetaPow31 (c : KPlane R) : KPlane R :=
  thetaStep 16 (thetaStep 8 (thetaStep 4 (thetaStep 2 (thetaStep 1 c))))

private def thetaInvQ (p : KPlane R) : KPlane R := fun x z => p x z + p (x + 1) z + p (x + 4) z

/-- Inverse `θ⁻¹` diffusion step via Frobenius doubling and `Q(X) = 1 + X + X^4`. -/
def thetaInv (a : KState R) : KState R :=
  let c := colParity a
  let c0 := thetaInvQ (thetaPow31 c)
  fun x y z => a x y z + (c x z + c0 x z)

/-- Full forward linear layer `π ∘ ρ ∘ θ`. -/
def thetaRhoPi (a : KState R) : KState R := rhoPi (theta a)

/-- Full inverse linear layer `θ⁻¹ ∘ ρ⁻¹ ∘ π⁻¹`. -/
def thetaRhoPiInv (b : KState R) : KState R := thetaInv (rhoPiInv b)

/-- 5-bit row `χ` map (degree 2): `a_x + (a_{x+1} + 1) * a_{x+2}`. -/
def chiRow (a : Fin 5 → R) (x : Fin 5) : R := a x + (a (x + 1) + 1) * a (x + 2)

/-- 5-bit row `χ⁻¹` map (degree 3): `a_x + (a_{x+1} + 1) * (a_{x+2} + (a_{x+3} + 1) * a_{x+4})`. -/
def chiInvRow (a : Fin 5 → R) (x : Fin 5) : R :=
  a x + (a (x + 1) + 1) * (a (x + 2) + (a (x + 3) + 1) * a (x + 4))

/-- State-wide `χ` layer applied independently to all `5 × 32 = 160` rows. -/
def chi (a : KState R) : KState R := fun x y z => chiRow (fun x' => a x' y z) x

/-- State-wide `χ⁻¹` layer. -/
def chiInv (a : KState R) : KState R := fun x y z => chiInvRow (fun x' => a x' y z) x

/-- Round-constant addition `ι` on lane `(0, 0)`. -/
def iota (rc : Fin 32 → Bool) (a : KState R) : KState R := fun x y z =>
  if x = 0 ∧ y = 0 ∧ rc z then a x y z + 1 else a x y z

/-- One forward `Keccak-p[800]` round `R_r = ι_r ∘ χ ∘ π ∘ ρ ∘ θ`. -/
def keccakRound (rc : Fin 32 → Bool) (a : KState R) : KState R := iota rc (chi (thetaRhoPi a))

private def iotaChiInv (rc : Fin 32 → Bool) (a : KState R) : KState R := chiInv (iota rc a)

/-- One full inverse round `R_r⁻¹ = (π ∘ ρ ∘ θ)⁻¹ ∘ χ⁻¹ ∘ ι_r`. -/
def keccakRoundInv (rc : Fin 32 → Bool) (a : KState R) : KState R :=
  thetaRhoPiInv (iotaChiInv rc a)

/-- Four forward rounds `R_0..R_3` (degree `≤ 16`). -/
def forward4 (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) : KState R :=
  keccakRound (rc 3) (keccakRound (rc 2) (keccakRound (rc 1) (keccakRound (rc 0) s0)))

/-- Three backward rounds from `s7` ending before `χ` of round 4 (degree `≤ 27`). -/
def backward3 (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R) : KState R :=
  iotaChiInv (rc 4) (keccakRoundInv (rc 5) (keccakRoundInv (rc 6) s7))

/-- Middle three forward rounds `R_4..R_6` taking `s4` to `s7`. -/
def middle3 (rc : Fin 12 → Fin 32 → Bool) (s4 : KState R) : KState R :=
  keccakRound (rc 6) (keccakRound (rc 5) (keccakRound (rc 4) s4))

/-- Five forward rounds `R_7..R_11` (degree `≤ 32`). -/
def forward5 (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R) : KState R :=
  keccakRound (rc 11) (keccakRound (rc 10) (keccakRound (rc 9)
    (keccakRound (rc 8) (keccakRound (rc 7) s7))))

/-- Full 12-round `Keccak-p[800, 12]` permutation. -/
def keccakP800 (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) : KState R :=
  forward5 rc (middle3 rc (forward4 rc s0))

/-- Meet-in-the-middle residual `thetaRhoPi (forward4 rc s0) + backward3 rc s7` (degree `≤ 27`). -/
def meetResidual (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState R) : KState R :=
  fun x y z => thetaRhoPi (forward4 rc s0) x y z + backward3 rc s7 x y z

/-- Truncated output: the first `nOut` bits (in `keccakIdx` order) of `forward5 rc s7`. -/
@[expose] def forward5Prefix (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R)
    {nOut : ℕ} (hn : nOut ≤ 800) (i : Fin nOut) : R :=
  let p := keccakUnidx ⟨i.val, i.isLt.trans_le hn⟩
  forward5 rc s7 p.x p.y p.z

/-! #### `Fast` (`s5, s9`, degree `9` / output degree `8`) meet-in-the-middle split -/

/-- Three forward rounds `R_0..R_2` (degree `≤ 8`) for the `Fast` (`s5, s9`) split. -/
def forward3 (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) : KState R :=
  keccakRound (rc 2) (keccakRound (rc 1) (keccakRound (rc 0) s0))

/-- Two backward rounds ending before `χ` of round `r0` (degree `≤ 9`): `ι⁻¹ ∘ χ⁻¹` of `r0` after
full inverse round `r1`. -/
def backward2At (rc0 rc1 : Fin 32 → Bool) (sNext : KState R) : KState R :=
  iotaChiInv rc0 (keccakRoundInv rc1 sNext)

/-- Two forward rounds `R_5..R_6` (degree `≤ 4`) starting from `s5`. -/
def middle2From5 (rc : Fin 12 → Fin 32 → Bool) (s5 : KState R) : KState R :=
  keccakRound (rc 6) (keccakRound (rc 5) s5)

/-- Three final forward rounds `R_9..R_11` (degree `≤ 8`) starting from `s9`. -/
def forward3From9 (rc : Fin 12 → Fin 32 → Bool) (s9 : KState R) : KState R :=
  keccakRound (rc 11) (keccakRound (rc 10) (keccakRound (rc 9) s9))

/-- `Fast` segment-0 meet residual `thetaRhoPi (forward3 rc s0) + backward2At (rc 3) (rc 4) s5`
(degree `≤ 9`). -/
def meetFast0 (rc : Fin 12 → Fin 32 → Bool) (s0 s5 : KState R) : KState R :=
  fun x y z => thetaRhoPi (forward3 rc s0) x y z + backward2At (rc 3) (rc 4) s5 x y z

/-- `Fast` segment-1 meet residual
`thetaRhoPi (middle2From5 rc s5) + backward2At (rc 7) (rc 8) s9` (degree `≤ 9`). -/
def meetFast1 (rc : Fin 12 → Fin 32 → Bool) (s5 s9 : KState R) : KState R :=
  fun x y z => thetaRhoPi (middle2From5 rc s5) x y z + backward2At (rc 7) (rc 8) s9 x y z

/-! #### Public equation lemmas for external `module` clients -/

/-- Pointwise specification of `colParity`. -/
theorem colParity_apply (a : KState R) (x : Fin 5) (z : Fin 32) :
    colParity a x z = a x 0 z + a x 1 z + a x 2 z + a x 3 z + a x 4 z := by rfl

/-- Pointwise specification of `theta`. -/
theorem theta_apply (a : KState R) (x y : Fin 5) (z : Fin 32) :
    theta a x y z = a x y z + (colParity a (x - 1) z + colParity a (x + 1) (z - 1)) := by rfl

/-- Pointwise specification of `thetaStep`. -/
theorem thetaStep_apply (s : ℕ) (p : KPlane R) (x : Fin 5) (z : Fin 32) :
    thetaStep s p x z =
      p x z + p (x - (s : Fin 5)) z + p (x + (s : Fin 5)) (z - (s : Fin 32)) := by rfl

/-- Unfolding equation for `thetaPow31`. -/
theorem thetaPow31_def (c : KPlane R) :
    thetaPow31 c =
      thetaStep 16 (thetaStep 8 (thetaStep 4 (thetaStep 2 (thetaStep 1 c)))) := by rfl

/-- Pointwise specification of `thetaInv`. -/
theorem thetaInv_apply (a : KState R) (x y : Fin 5) (z : Fin 32) :
    thetaInv a x y z =
      let c := colParity a
      let p := thetaPow31 c
      a x y z + (c x z + (p x z + p (x + 1) z + p (x + 4) z)) := by rfl

/-- Unfolding equation for `thetaRhoPi`. -/
theorem thetaRhoPi_def (a : KState R) : thetaRhoPi a = rhoPi (theta a) := by rfl

/-- Pointwise specification of `thetaRhoPi`. -/
theorem thetaRhoPi_apply (a : KState R) (x y : Fin 5) (z : Fin 32) :
    thetaRhoPi a x y z =
      let sx := x + 3 * y
      let sz := z - rhoOffset sx x
      a sx x sz + (colParity a (sx - 1) sz + colParity a (sx + 1) (sz - 1)) := by rfl

/-- Unfolding equation for `thetaRhoPiInv`. -/
theorem thetaRhoPiInv_def (b : KState R) : thetaRhoPiInv b = thetaInv (rhoPiInv b) := by rfl

/-- Pointwise specification of `thetaRhoPiInv`. -/
theorem thetaRhoPiInv_apply (b : KState R) (x y : Fin 5) (z : Fin 32) :
    thetaRhoPiInv b x y z =
      let a := rhoPiInv b
      let c := colParity a
      let p := thetaPow31 c
      a x y z + (c x z + (p x z + p (x + 1) z + p (x + 4) z)) := by rfl

/-- Pointwise specification of `chiRow`. -/
theorem chiRow_apply (a : Fin 5 → R) (x : Fin 5) :
    chiRow a x = a x + (a (x + 1) + 1) * a (x + 2) := by rfl

/-- Pointwise specification of `chiInvRow`. -/
theorem chiInvRow_apply (a : Fin 5 → R) (x : Fin 5) :
    chiInvRow a x =
      a x + (a (x + 1) + 1) * (a (x + 2) + (a (x + 3) + 1) * a (x + 4)) := by rfl

/-- Pointwise specification of `chi`. -/
theorem chi_apply (a : KState R) (x y : Fin 5) (z : Fin 32) :
    chi a x y z = a x y z + (a (x + 1) y z + 1) * a (x + 2) y z := by rfl

/-- Pointwise specification of `chiInv`. -/
theorem chiInv_apply (a : KState R) (x y : Fin 5) (z : Fin 32) :
    chiInv a x y z =
      a x y z + (a (x + 1) y z + 1) *
        (a (x + 2) y z + (a (x + 3) y z + 1) * a (x + 4) y z) := by rfl

/-- Pointwise specification of `iota`. -/
theorem iota_apply (rc : Fin 32 → Bool) (a : KState R) (x y : Fin 5) (z : Fin 32) :
    iota rc a x y z = if x = 0 ∧ y = 0 ∧ rc z then a x y z + 1 else a x y z := by rfl

/-- Unfolding equation for `keccakRound`. -/
theorem keccakRound_def (rc : Fin 32 → Bool) (a : KState R) :
    keccakRound rc a = iota rc (chi (thetaRhoPi a)) := by rfl

/-- Unfolding equation for `keccakRoundInv`. -/
theorem keccakRoundInv_def (rc : Fin 32 → Bool) (a : KState R) :
    keccakRoundInv rc a = thetaRhoPiInv (chiInv (iota rc a)) := by rfl

/-- Unfolding equation for `forward4`. -/
theorem forward4_def (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) :
    forward4 rc s0 =
      keccakRound (rc 3) (keccakRound (rc 2)
        (keccakRound (rc 1) (keccakRound (rc 0) s0))) := by rfl

/-- Unfolding equation for `backward3`. -/
theorem backward3_def (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R) :
    backward3 rc s7 =
      chiInv (iota (rc 4) (thetaRhoPiInv (chiInv (iota (rc 5)
        (thetaRhoPiInv (chiInv (iota (rc 6) s7))))))) := by rfl

/-- Unfolding equation for `middle3`. -/
theorem middle3_def (rc : Fin 12 → Fin 32 → Bool) (s4 : KState R) :
    middle3 rc s4 =
      keccakRound (rc 6) (keccakRound (rc 5) (keccakRound (rc 4) s4)) := by rfl

/-- Unfolding equation for `forward5`. -/
theorem forward5_def (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R) :
    forward5 rc s7 =
      keccakRound (rc 11) (keccakRound (rc 10) (keccakRound (rc 9)
        (keccakRound (rc 8) (keccakRound (rc 7) s7)))) := by rfl

/-- Unfolding equation for `keccakP800`. -/
theorem keccakP800_def (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) :
    keccakP800 rc s0 = forward5 rc (middle3 rc (forward4 rc s0)) := by rfl

/-- Pointwise specification of `meetResidual`. -/
theorem meetResidual_apply (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState R)
    (x y : Fin 5) (z : Fin 32) :
    meetResidual rc s0 s7 x y z =
      thetaRhoPi (forward4 rc s0) x y z + backward3 rc s7 x y z := by rfl

/-- Unfolding equation for `forward3`. -/
theorem forward3_def (rc : Fin 12 → Fin 32 → Bool) (s0 : KState R) :
    forward3 rc s0 =
      keccakRound (rc 2) (keccakRound (rc 1) (keccakRound (rc 0) s0)) := by rfl

/-- Unfolding equation for `backward2At`. -/
theorem backward2At_def (rc0 rc1 : Fin 32 → Bool) (sNext : KState R) :
    backward2At rc0 rc1 sNext = chiInv (iota rc0 (thetaRhoPiInv (chiInv (iota rc1 sNext)))) := by
  rfl

/-- Unfolding equation for `middle2From5`. -/
theorem middle2From5_def (rc : Fin 12 → Fin 32 → Bool) (s5 : KState R) :
    middle2From5 rc s5 = keccakRound (rc 6) (keccakRound (rc 5) s5) := by rfl

/-- Unfolding equation for `forward3From9`. -/
theorem forward3From9_def (rc : Fin 12 → Fin 32 → Bool) (s9 : KState R) :
    forward3From9 rc s9 =
      keccakRound (rc 11) (keccakRound (rc 10) (keccakRound (rc 9) s9)) := by rfl

/-- Pointwise specification of `meetFast0`. -/
theorem meetFast0_apply (rc : Fin 12 → Fin 32 → Bool) (s0 s5 : KState R)
    (x y : Fin 5) (z : Fin 32) :
    meetFast0 rc s0 s5 x y z =
      thetaRhoPi (forward3 rc s0) x y z + backward2At (rc 3) (rc 4) s5 x y z := by rfl

/-- Pointwise specification of `meetFast1`. -/
theorem meetFast1_apply (rc : Fin 12 → Fin 32 → Bool) (s5 s9 : KState R)
    (x y : Fin 5) (z : Fin 32) :
    meetFast1 rc s5 s9 x y z =
      thetaRhoPi (middle2From5 rc s5) x y z + backward2At (rc 7) (rc 8) s9 x y z := by rfl
end Layers

/-- Apply a function pointwise to a `KState`. -/
@[expose] def mapKState {A B : Type*} (f : A → B) (a : KState A) : KState B :=
  fun x y z => f (a x y z)

/-! ### Exact bijection proofs for `θ`, `π ∘ ρ`, `ι`, and `χ` -/

/-- `rhoPiInv` is a left inverse of `rhoPi`. -/
theorem rhoPiInv_rhoPi {R : Type*} (a : KState R) : rhoPiInv (rhoPi a) = a := by
  funext sx sy sz
  simp only [rhoPiInv, rhoPi]
  rw [show sy + 3 * (2 * (sx - sy)) = sx by fin_cases sx <;> fin_cases sy <;> rfl,
    add_sub_cancel_right]

/-- `rhoPiInv` is a right inverse of `rhoPi`. -/
theorem rhoPi_rhoPiInv {R : Type*} (b : KState R) : rhoPi (rhoPiInv b) = b := by
  funext x y z
  simp only [rhoPi, rhoPiInv]
  rw [show 2 * (x + 3 * y - x) = y by fin_cases x <;> fin_cases y <;> rfl, sub_add_cancel]

private lemma colParity_add_plane {R : Type*} [CommRing R] [CharP R 2]
    (a : KState R) (d : KPlane R) :
    colParity (fun x y z => a x y z + d x z) = fun x z => colParity a x z + d x z :=
  funext fun x => funext fun z => by
    simp only [colParity]
    calc _ = (a x 0 z + a x 1 z + a x 2 z + a x 3 z + a x 4 z + d x z) + 2 * (2 * d x z) := by ring
      _ = _ := by rw [CharTwo.two_eq_zero (R := R), zero_mul, add_zero]

private lemma thetaStep_comp_self {R : Type*} [CommRing R] [CharP R 2]
    (s : ℕ) (p : KPlane R) : thetaStep s (thetaStep s p) = thetaStep (2 * s) p :=
  funext fun x => funext fun z => by
    simp only [thetaStep]
    rw [sub_sub x (s : Fin 5) s, add_assoc x (s : Fin 5) s, sub_sub z (s : Fin 32) s,
      sub_add_cancel, add_sub_cancel_right, ← two_mul (s : Fin 5), ← two_mul (s : Fin 32),
      show (2 : Fin 5) * s = ((2 * s : ℕ) : Fin 5) by rw [Nat.cast_mul, Nat.cast_ofNat],
      show (2 : Fin 32) * s = ((2 * s : ℕ) : Fin 32) by rw [Nat.cast_mul, Nat.cast_ofNat]]
    calc _ = (p x z + p (x - ↑(2 * s)) z + p (x + ↑(2 * s)) (z - ↑(2 * s))) +
            2 * (p (x - ↑s) z + p (x + ↑s) (z - ↑s) + p x (z - ↑s)) := by ring
      _ = _ := by rw [CharTwo.two_eq_zero (R := R), zero_mul, add_zero]

private lemma thetaInvQ_thetaPow31_step1 {R : Type*} [CommRing R] [CharP R 2] (c : KPlane R) :
    thetaInvQ (thetaPow31 (thetaStep 1 c)) = c := by
  have hp31 : thetaPow31 (thetaStep 1 c) = thetaStep 32 c := by
    unfold thetaPow31
    rw [thetaStep_comp_self 1, show 2 * 1 = 2 from rfl, thetaStep_comp_self 2,
      show 2 * 2 = 4 from rfl, thetaStep_comp_self 4, show 2 * 4 = 8 from rfl,
      thetaStep_comp_self 8, show 2 * 8 = 16 from rfl, thetaStep_comp_self 16]
  rw [hp31]
  funext x z
  simp only [thetaInvQ, thetaStep]
  rw [show z - ((32 : ℕ) : Fin 32) = z from sub_zero z,
    show x - ((32 : ℕ) : Fin 5) = x + 3 by fin_cases x <;> rfl,
    show x + ((32 : ℕ) : Fin 5) = x + 2 by fin_cases x <;> rfl,
    show x + 1 - ((32 : ℕ) : Fin 5) = x + 4 by fin_cases x <;> rfl,
    show x + 1 + ((32 : ℕ) : Fin 5) = x + 3 by fin_cases x <;> rfl,
    show x + 4 - ((32 : ℕ) : Fin 5) = x + 2 by fin_cases x <;> rfl,
    show x + 4 + ((32 : ℕ) : Fin 5) = x + 1 by fin_cases x <;> rfl]
  calc _ = c x z + 2 * (c (x + 1) z + c (x + 2) z + c (x + 3) z + c (x + 4) z) := by ring
    _ = c x z := by rw [CharTwo.two_eq_zero (R := R), zero_mul, add_zero]

private lemma thetaStep_comm {R : Type*} [CommRing R] (s t : ℕ) (p : KPlane R) :
    thetaStep s (thetaStep t p) = thetaStep t (thetaStep s p) :=
  funext fun x => funext fun z => by
    simp only [thetaStep]
    rw [sub_right_comm x (s : Fin 5) (t : Fin 5), sub_add_eq_add_sub x (s : Fin 5) (t : Fin 5),
      add_sub_right_comm x (s : Fin 5) (t : Fin 5), add_right_comm x (s : Fin 5) (t : Fin 5),
      sub_right_comm z (s : Fin 32) (t : Fin 32)]
    ring

/-- `thetaInv` is a left inverse of `theta` over any characteristic-2 ring. -/
theorem thetaInv_theta {R : Type*} [CommRing R] [CharP R 2] (a : KState R) :
    thetaInv (theta a) = a := by
  have hcol : colParity (theta a) = thetaStep 1 (colParity a) := by
    unfold theta
    rw [colParity_add_plane]
    exact funext fun _ => funext fun _ => by
      simp only [thetaDelta, thetaStep, Nat.cast_one, add_assoc]
  funext x y z
  simp only [thetaInv, hcol, thetaInvQ_thetaPow31_step1, theta, thetaStep, thetaDelta, Nat.cast_one]
  calc _ = a x y z + 2 * (colParity a x z + colParity a (x - 1) z +
            colParity a (x + 1) (z - 1)) := by ring
    _ = a x y z := by rw [CharTwo.two_eq_zero (R := R), zero_mul, add_zero]

/-- `thetaInv` is a right inverse of `theta` over any characteristic-2 ring. -/
theorem theta_thetaInv {R : Type*} [CommRing R] [CharP R 2] (a : KState R) :
    theta (thetaInv a) = a := by
  let c := colParity a
  let c0 := thetaInvQ (thetaPow31 c)
  have hpar : colParity (thetaInv a) = c0 := by
    change colParity (fun x y z => a x y z + (c x z + c0 x z)) = c0
    rw [colParity_add_plane]
    exact funext fun x => funext fun z => by
      change c x z + (c x z + c0 x z) = c0 x z
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hT1 : thetaStep 1 c0 = c := by
    have hQ : thetaStep 1 (thetaInvQ (thetaPow31 c)) = thetaInvQ (thetaStep 1 (thetaPow31 c)) :=
      funext fun x => funext fun _ => by
        simp only [thetaStep, thetaInvQ, Nat.cast_one]
        rw [sub_add_eq_add_sub x 1 1, sub_add_eq_add_sub x 1 4, add_right_comm x 1 4]
        ring
    change thetaStep 1 (thetaInvQ (thetaPow31 c)) = c
    rw [hQ, thetaPow31, thetaStep_comm 1 16, thetaStep_comm 1 8, thetaStep_comm 1 4,
      thetaStep_comm 1 2]
    exact thetaInvQ_thetaPow31_step1 c
  funext x y z
  have h := congrFun (congrFun hT1 x) z
  simp only [thetaStep, Nat.cast_one] at h
  simp only [theta, hpar, thetaDelta]
  calc a x y z + (c x z + c0 x z) + (c0 (x - 1) z + c0 (x + 1) (z - 1))
      = a x y z + (c x z + (c0 x z + c0 (x - 1) z + c0 (x + 1) (z - 1))) := by ring
    _ = a x y z + (c x z + c x z) := by rw [h]
    _ = a x y z := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Full 800-bit linear layer left inverse: `thetaRhoPiInv (thetaRhoPi a) = a`. -/
theorem thetaRhoPiInv_thetaRhoPi {R : Type*} [CommRing R] [CharP R 2] (a : KState R) :
    thetaRhoPiInv (thetaRhoPi a) = a := by
  simp only [thetaRhoPiInv, thetaRhoPi, rhoPiInv_rhoPi, thetaInv_theta]

/-- Full 800-bit linear layer right inverse: `thetaRhoPi (thetaRhoPiInv b) = b`. -/
theorem thetaRhoPi_thetaRhoPiInv {R : Type*} [CommRing R] [CharP R 2] (b : KState R) :
    thetaRhoPi (thetaRhoPiInv b) = b := by
  simp only [thetaRhoPi, thetaRhoPiInv, theta_thetaInv, rhoPi_rhoPiInv]

/-- `ι` is an involution over any characteristic-2 ring. -/
theorem iota_involutive {R : Type*} [CommRing R] [CharP R 2]
    (rc : Fin 32 → Bool) (a : KState R) : iota rc (iota rc a) = a :=
  funext fun _ => funext fun _ => funext fun _ => by
    simp only [iota]
    split_ifs <;> [rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl]

/-- 5-bit row `χ⁻¹ ∘ χ = id` over `ZMod 2`. -/
theorem chiRow_left_inv (a : Fin 5 → ZMod 2) : chiInvRow (chiRow a) = a := by
  revert a
  decide

/-- 5-bit row `χ ∘ χ⁻¹ = id` over `ZMod 2`. -/
theorem chiRow_right_inv (a : Fin 5 → ZMod 2) : chiRow (chiInvRow a) = a := by
  revert a
  decide

/-- State-wide `χ⁻¹ ∘ χ = id` over `ZMod 2`. -/
theorem chiInv_chi (a : KState (ZMod 2)) : chiInv (chi a) = a :=
  funext fun x => funext fun y => funext fun z => congrFun (chiRow_left_inv (fun x' => a x' y z)) x

/-- State-wide `χ ∘ χ⁻¹ = id` over `ZMod 2`. -/
theorem chi_chiInv (a : KState (ZMod 2)) : chi (chiInv a) = a :=
  funext fun x => funext fun y => funext fun z => congrFun (chiRow_right_inv (fun x' => a x' y z)) x

private lemma iotaChiInv_left (rc : Fin 32 → Bool) (a : KState (ZMod 2)) :
    iotaChiInv rc (iota rc (chi a)) = a := by
  simp only [iotaChiInv, iota_involutive, chiInv_chi]

private lemma iotaChiInv_right (rc : Fin 32 → Bool) (a : KState (ZMod 2)) :
    iota rc (chi (iotaChiInv rc a)) = a := by
  simp only [iotaChiInv, chi_chiInv, iota_involutive]

/-- Full round left inverse `R_r⁻¹(R_r(a)) = a` over `ZMod 2`. -/
theorem keccakRoundInv_keccakRound (rc : Fin 32 → Bool) (a : KState (ZMod 2)) :
    keccakRoundInv rc (keccakRound rc a) = a := by
  simp only [keccakRoundInv, keccakRound, iotaChiInv_left, thetaRhoPiInv_thetaRhoPi]

/-- Full round right inverse `R_r(R_r⁻¹(a)) = a` over `ZMod 2`. -/
theorem keccakRound_keccakRoundInv (rc : Fin 32 → Bool) (a : KState (ZMod 2)) :
    keccakRound rc (keccakRoundInv rc a) = a := by
  simp only [keccakRound, keccakRoundInv, thetaRhoPi_thetaRhoPiInv, iotaChiInv_right]

/-- Full 12-round `Keccak-p[800, 12]` permutation is bijective over `ZMod 2`. -/
theorem keccakP800_bijective (rc : Fin 12 → Fin 32 → Bool) :
    Function.Bijective (keccakP800 (R := ZMod 2) rc) := by
  have hbij : ∀ i : Fin 12, Function.Bijective (keccakRound (R := ZMod 2) (rc i)) := fun i =>
    Function.bijective_iff_has_inverse.mpr
      ⟨keccakRoundInv (rc i), keccakRoundInv_keccakRound (rc i), keccakRound_keccakRoundInv (rc i)⟩
  change Function.Bijective
    (keccakRound (rc 11) ∘ keccakRound (rc 10) ∘ keccakRound (rc 9) ∘ keccakRound (rc 8) ∘
      keccakRound (rc 7) ∘ keccakRound (rc 6) ∘ keccakRound (rc 5) ∘ keccakRound (rc 4) ∘
      keccakRound (rc 3) ∘ keccakRound (rc 2) ∘ keccakRound (rc 1) ∘ keccakRound (rc 0))
  exact (hbij 11).comp ((hbij 10).comp ((hbij 9).comp ((hbij 8).comp ((hbij 7).comp ((hbij 6).comp
    ((hbij 5).comp ((hbij 4).comp ((hbij 3).comp ((hbij 2).comp ((hbij 1).comp (hbij 0)))))))))))

/-! ### Exact single-state `s7` meet-in-the-middle equivalence -/

/-- Meet-in-the-middle uniqueness: the 800 degree-27 constraints before `χ` of round 4 vanish iff
`s7 = middle3 rc (forward4 rc s0)`. -/
theorem meetConstraint_iff_s7_eq (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState (ZMod 2)) :
    (∀ x y z, meetResidual rc s0 s7 x y z = 0) ↔ s7 = middle3 rc (forward4 rc s0) := by
  have hres : (∀ x y z, meetResidual rc s0 s7 x y z = 0) ↔
      thetaRhoPi (forward4 rc s0) = backward3 rc s7 :=
    ⟨fun h => funext fun x => funext fun y => funext fun z => CharTwo.add_eq_zero.mp (h x y z),
     fun h x y z => CharTwo.add_eq_zero.mpr (congrFun (congrFun (congrFun h x) y) z)⟩
  rw [hres]
  refine ⟨fun h => ?_, ?_⟩
  · have h4 : keccakRound (rc 4) (forward4 rc s0) =
        keccakRoundInv (rc 5) (keccakRoundInv (rc 6) s7) := by
      unfold keccakRound
      rw [h, backward3, iotaChiInv_right]
    unfold middle3
    rw [h4, keccakRound_keccakRoundInv, keccakRound_keccakRoundInv]
  · rintro rfl
    simp only [backward3, middle3, keccakRoundInv_keccakRound]
    simp only [keccakRound, iotaChiInv_left]

/-- State-level form of `meetConstraint_iff_s7_eq`: `meetResidual rc s0 s7 = 0` iff
`s7 = middle3 rc (forward4 rc s0)`. -/
theorem meetResidual_eq_zero_iff (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState (ZMod 2)) :
    meetResidual rc s0 s7 = 0 ↔ s7 = middle3 rc (forward4 rc s0) := by
  rw [← meetConstraint_iff_s7_eq]
  exact ⟨fun h x y z => congrFun (congrFun (congrFun h x) y) z,
    fun h => funext fun x => funext fun y => funext fun z => h x y z⟩

/-- Full single-state `s7` `Keccak-p[800, 12]` equivalence. -/
theorem keccak_mitm_s7_iff (rc : Fin 12 → Fin 32 → Bool) (s0 s12 : KState (ZMod 2)) :
    (∃ s7 : KState (ZMod 2),
      (∀ x y z, meetResidual rc s0 s7 x y z = 0) ∧ forward5 rc s7 = s12) ↔
    s12 = keccakP800 rc s0 :=
  ⟨fun ⟨s7, hm, ho⟩ => ((meetConstraint_iff_s7_eq rc s0 s7).mp hm ▸ ho).symm,
   fun h => ⟨middle3 rc (forward4 rc s0), (meetConstraint_iff_s7_eq rc s0 _).mpr rfl, h.symm⟩⟩

/-- The committed intermediate state `s7` is unique (zero spurious witnesses). -/
theorem keccak_mitm_s7_unique (rc : Fin 12 → Fin 32 → Bool) (s0 : KState (ZMod 2)) :
    ∃! s7 : KState (ZMod 2), ∀ x y z, meetResidual rc s0 s7 x y z = 0 :=
  ⟨middle3 rc (forward4 rc s0), (meetConstraint_iff_s7_eq rc s0 _).mpr rfl,
   fun s7 h => (meetConstraint_iff_s7_eq rc s0 s7).mp h⟩

/-- Truncated `nOut`-bit output equivalence (`nOut ≤ 800`, covering `192`, `256`, and `360`). -/
theorem keccak_mitm_s7_prefix_iff (rc : Fin 12 → Fin 32 → Bool)
    {nOut : ℕ} (hn : nOut ≤ 800) (s0 : KState (ZMod 2)) (out : Fin nOut → ZMod 2) :
    (∃ s7 : KState (ZMod 2),
      (∀ x y z, meetResidual rc s0 s7 x y z = 0) ∧
      ∀ i : Fin nOut, forward5Prefix rc s7 hn i = out i) ↔
    ∀ i : Fin nOut,
      let p := keccakUnidx ⟨i.val, i.isLt.trans_le hn⟩
      out i = keccakP800 rc s0 p.x p.y p.z :=
  ⟨fun ⟨s7, hm, ho⟩ i => ((meetConstraint_iff_s7_eq rc s0 s7).mp hm ▸ ho i).symm,
   fun h => ⟨middle3 rc (forward4 rc s0), (meetConstraint_iff_s7_eq rc s0 _).mpr rfl,
     fun i => (h i).symm⟩⟩

/-! ### Ring-homomorphism functoriality and characteristic-2 lifting -/

section Functoriality
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

private lemma mapKState_thetaRhoPi (a : KState R) :
    mapKState f (thetaRhoPi a) = thetaRhoPi (mapKState f a) :=
  funext fun _ => funext fun _ => funext fun _ => by
    simp only [mapKState, thetaRhoPi, rhoPi, theta, thetaDelta, colParity, map_add]

private lemma mapKState_keccakRound (rc : Fin 32 → Bool) (a : KState R) :
    mapKState f (keccakRound rc a) = keccakRound rc (mapKState f a) := by
  have h1 := mapKState_thetaRhoPi f a
  exact funext fun _ => funext fun _ => funext fun _ => by
    simp only [mapKState, keccakRound, iota, chi, chiRow]
    split_ifs <;>
      simp only [map_add, map_mul, map_one, ← congrFun (congrFun (congrFun h1 _) _) _, mapKState]

private lemma mapKState_iotaChiInv (rc : Fin 32 → Bool) (a : KState R) :
    mapKState f (iotaChiInv rc a) = iotaChiInv rc (mapKState f a) := by
  have hi : mapKState f (iota rc a) = iota rc (mapKState f a) :=
    funext fun _ => funext fun _ => funext fun _ => by
      simp only [mapKState, iota]
      split_ifs <;> simp only [map_add, map_one]
  exact funext fun _ => funext fun _ => funext fun _ => by
    simp only [mapKState, iotaChiInv, chiInv, chiInvRow, map_add, map_mul, map_one,
      ← congrFun (congrFun (congrFun hi _) _) _]

private lemma mapKState_keccakRoundInv (rc : Fin 32 → Bool) (a : KState R) :
    mapKState f (keccakRoundInv rc a) = keccakRoundInv rc (mapKState f a) := by
  have hstep (s : ℕ) (p : KPlane R) :
      (fun x z => f (thetaStep s p x z)) = thetaStep s (fun x z => f (p x z)) :=
    funext fun _ => funext fun _ => by simp only [thetaStep, map_add]
  have hlin (b : KState R) : mapKState f (thetaRhoPiInv b) = thetaRhoPiInv (mapKState f b) := by
    have hcp : (fun x z => f (colParity (rhoPiInv b) x z)) =
        colParity (rhoPiInv (mapKState f b)) :=
      funext fun _ => funext fun _ => by simp only [mapKState, colParity, rhoPiInv, map_add]
    have hp31 : (fun x z => f (thetaPow31 (colParity (rhoPiInv b)) x z)) =
        thetaPow31 (colParity (rhoPiInv (mapKState f b))) := by simp only [thetaPow31, hstep, hcp]
    exact funext fun x => funext fun _ => funext fun z => by
      simp only [mapKState, thetaRhoPiInv, thetaInv, thetaInvQ, map_add]
      rw [congrFun (congrFun hcp x) z, congrFun (congrFun hp31 x) z,
        congrFun (congrFun hp31 (x + 1)) z, congrFun (congrFun hp31 (x + 4)) z]
      rfl
  simp only [keccakRoundInv, hlin, mapKState_iotaChiInv]

/-- Ring homomorphisms commute with `meetResidual`. -/
theorem mapKState_meetResidual (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState R) :
    mapKState f (meetResidual rc s0 s7) = meetResidual rc (mapKState f s0) (mapKState f s7) := by
  have h1 : mapKState f (thetaRhoPi (forward4 rc s0)) =
      thetaRhoPi (forward4 rc (mapKState f s0)) := by
    simp only [forward4, mapKState_thetaRhoPi, mapKState_keccakRound]
  have h2 : mapKState f (backward3 rc s7) = backward3 rc (mapKState f s7) := by
    simp only [backward3, mapKState_iotaChiInv, mapKState_keccakRoundInv]
  exact funext fun x => funext fun y => funext fun z => by
    simp only [mapKState, meetResidual, map_add,
      ← congrFun (congrFun (congrFun h1 x) y) z, ← congrFun (congrFun (congrFun h2 x) y) z]

/-- Ring homomorphisms commute with `forward5`. -/
theorem mapKState_forward5 (rc : Fin 12 → Fin 32 → Bool) (s7 : KState R) :
    mapKState f (forward5 rc s7) = forward5 rc (mapKState f s7) := by
  simp only [forward5, mapKState_keccakRound]
end Functoriality

/-- Bit-constrained `Keccak-p[800, 12]` soundness over any characteristic-2 commutative ring `F`
without zero divisors (in particular any characteristic-2 integral domain or field): under
`w * (w + 1) = 0` on every wire of `s0, s7` and `meetResidual = 0`, `s0` and `s7` lift uniquely
from `ZMod 2` via `ZMod.castHom (dvd_refl 2) F` and `forward5` computes `keccakP800`. -/
theorem keccak_mitm_of_bitConstraints {F : Type*} [CommRing F] [NoZeroDivisors F] [CharP F 2]
    (rc : Fin 12 → Fin 32 → Bool) (s0 s7 : KState F)
    (hs0 : ∀ x y z, s0 x y z * (s0 x y z + 1) = 0)
    (hs7 : ∀ x y z, s7 x y z * (s7 x y z + 1) = 0)
    (hmeet : ∀ x y z, meetResidual rc s0 s7 x y z = 0) :
    ∃! b0 : KState (ZMod 2),
      s0 = mapKState (ZMod.castHom (dvd_refl 2) F) b0 ∧
      s7 = mapKState (ZMod.castHom (dvd_refl 2) F) (middle3 rc (forward4 rc b0)) ∧
      forward5 rc s7 = mapKState (ZMod.castHom (dvd_refl 2) F) (keccakP800 rc b0) := by
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  let emb : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have lift : ∀ {w : F}, w * (w + 1) = 0 → ∃ b : ZMod 2, emb b = w := fun hw =>
    (mul_eq_zero.mp hw).elim (fun h => ⟨0, by rw [map_zero, h]⟩)
      (fun h => ⟨1, by rw [map_one, CharTwo.add_eq_zero.mp h]⟩)
  let b0 : KState (ZMod 2) := fun x y z => Classical.choose (lift (hs0 x y z))
  let b7 : KState (ZMod 2) := fun x y z => Classical.choose (lift (hs7 x y z))
  have hb0 : mapKState emb b0 = s0 := funext fun x => funext fun y => funext fun z =>
    Classical.choose_spec (lift (hs0 x y z))
  have hb7 : mapKState emb b7 = s7 := funext fun x => funext fun y => funext fun z =>
    Classical.choose_spec (lift (hs7 x y z))
  have heq : b7 = middle3 rc (forward4 rc b0) := (meetConstraint_iff_s7_eq rc b0 b7).mp fun x y z =>
    emb.injective (by
      have hm := congrFun (congrFun (congrFun (mapKState_meetResidual emb rc b0 b7) x) y) z
      simp only [mapKState, hb0, hb7] at hm
      rw [hm, hmeet x y z, map_zero])
  refine ⟨b0, ⟨hb0.symm, by rw [← hb7, heq], by rw [← hb7, heq, ← mapKState_forward5 emb rc,
    keccakP800]⟩, fun b0' ⟨hb0', _, _⟩ => funext fun x => funext fun y => funext fun z =>
    emb.injective (by
      simpa only [mapKState] using congrFun (congrFun (congrFun (hb0'.symm.trans hb0.symm) x) y) z)⟩

/-! ### Algebraic degree bounds (`16`, `27`, `32`) in `MvPolynomial` -/

section DegreeBounds
variable {σ R : Type*} [CommRing R]

/-- Every wire of a polynomial `Keccak-p[800]` state has `totalDegree ≤ d`. -/
@[expose] def StateDegLe (a : KState (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ x y z, (a x y z).totalDegree ≤ d

private lemma colParity_deg_le {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) (x : Fin 5) (z : Fin 32) : (colParity a x z).totalDegree ≤ d := by
  unfold colParity
  total_degree

private lemma thetaRhoPi_deg_le {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) : StateDegLe (thetaRhoPi a) d := fun _ _ _ => by
  have hc := colParity_deg_le ha
  unfold thetaRhoPi rhoPi theta thetaDelta
  total_degree

private lemma thetaRhoPiInv_deg_le {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) : StateDegLe (thetaRhoPiInv a) d := by
  have hstep : ∀ s (p : KPlane (MvPolynomial σ R)),
      (∀ x z, (p x z).totalDegree ≤ d) → ∀ x z, (thetaStep s p x z).totalDegree ≤ d :=
    fun _ _ hp _ _ => by unfold thetaStep; total_degree
  have hr : StateDegLe (rhoPiInv a) d := fun _ _ _ => ha _ _ _
  have hc := colParity_deg_le hr
  have hp : ∀ x z, (thetaPow31 (colParity (rhoPiInv a)) x z).totalDegree ≤ d :=
    hstep 16 _ (hstep 8 _ (hstep 4 _ (hstep 2 _ (hstep 1 _ hc))))
  intro x y z
  unfold thetaRhoPiInv thetaInv thetaInvQ
  total_degree

private lemma iota_deg_le (rc : Fin 32 → Bool) {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) : StateDegLe (iota rc a) d := fun x y z => by
  unfold iota
  total_degree

private lemma keccakRound_deg_le (rc : Fin 32 → Bool)
    {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) : StateDegLe (keccakRound rc a) (2 * d) :=
  iota_deg_le rc fun x y z => by
    have h := thetaRhoPi_deg_le ha
    unfold chi chiRow
    total_degree

private lemma iotaChiInv_deg_le (rc : Fin 32 → Bool)
    {a : KState (MvPolynomial σ R)} {d : ℕ}
    (ha : StateDegLe a d) : StateDegLe (iotaChiInv rc a) (3 * d) := fun x y z => by
  have hi := iota_deg_le rc ha
  unfold iotaChiInv chiInv chiInvRow
  total_degree

/-- Forward 4 rounds (`R_0..R_3`) plus the linear layer of `R_4` have `totalDegree ≤ 16`. -/
theorem forward4_lin_totalDegree_le_16 (rc : Fin 12 → Fin 32 → Bool)
    {s0 : KState (MvPolynomial σ R)} (hs0 : StateDegLe s0 1) :
    StateDegLe (thetaRhoPi (forward4 rc s0)) 16 :=
  thetaRhoPi_deg_le (keccakRound_deg_le (rc 3) (keccakRound_deg_le (rc 2)
    (keccakRound_deg_le (rc 1) (keccakRound_deg_le (rc 0) hs0))))

/-- Backward 3 rounds (`R_6, R_5, R_4` before `χ`) have `totalDegree ≤ 27`. -/
theorem backward3_totalDegree_le_27 (rc : Fin 12 → Fin 32 → Bool)
    {s7 : KState (MvPolynomial σ R)} (hs7 : StateDegLe s7 1) :
    StateDegLe (backward3 rc s7) 27 :=
  iotaChiInv_deg_le (rc 4) (thetaRhoPiInv_deg_le (iotaChiInv_deg_le (rc 5)
    (thetaRhoPiInv_deg_le (iotaChiInv_deg_le (rc 6) hs7))))

/-- Every meet-in-the-middle constraint polynomial has `totalDegree ≤ 27` (`≤ 32`). -/
theorem meetResidual_totalDegree_le_27 (rc : Fin 12 → Fin 32 → Bool)
    {s0 s7 : KState (MvPolynomial σ R)}
    (hs0 : StateDegLe s0 1) (hs7 : StateDegLe s7 1) :
    StateDegLe (meetResidual rc s0 s7) 27 := fun x y z => by
  have := forward4_lin_totalDegree_le_16 rc hs0 x y z
  have := backward3_totalDegree_le_27 rc hs7 x y z
  unfold meetResidual
  total_degree

/-- Forward 5 rounds (`R_7..R_11`) have `totalDegree ≤ 32`. -/
theorem forward5_totalDegree_le_32 (rc : Fin 12 → Fin 32 → Bool)
    {s7 : KState (MvPolynomial σ R)} (hs7 : StateDegLe s7 1) :
    StateDegLe (forward5 rc s7) 32 :=
  keccakRound_deg_le (rc 11) (keccakRound_deg_le (rc 10) (keccakRound_deg_le (rc 9)
    (keccakRound_deg_le (rc 8) (keccakRound_deg_le (rc 7) hs7))))

/-- `Fast` segment-0 meet residual (`3` forward vs. `2` backward) has `totalDegree ≤ 9`. -/
theorem meetFast0_totalDegree_le_9 (rc : Fin 12 → Fin 32 → Bool)
    {s0 s5 : KState (MvPolynomial σ R)} (hs0 : StateDegLe s0 1) (hs5 : StateDegLe s5 1) :
    StateDegLe (meetFast0 rc s0 s5) 9 := fun x y z => by
  have hfwd := thetaRhoPi_deg_le (keccakRound_deg_le (rc 2) (keccakRound_deg_le (rc 1)
    (keccakRound_deg_le (rc 0) hs0))) x y z
  have hbwd := iotaChiInv_deg_le (rc 3) (thetaRhoPiInv_deg_le (iotaChiInv_deg_le (rc 4) hs5)) x y z
  unfold meetFast0 forward3 backward2At keccakRoundInv
  total_degree

/-- `Fast` segment-1 meet residual (`2` forward vs. `2` backward) has `totalDegree ≤ 9`. -/
theorem meetFast1_totalDegree_le_9 (rc : Fin 12 → Fin 32 → Bool)
    {s5 s9 : KState (MvPolynomial σ R)} (hs5 : StateDegLe s5 1) (hs9 : StateDegLe s9 1) :
    StateDegLe (meetFast1 rc s5 s9) 9 := fun x y z => by
  have hfwd := thetaRhoPi_deg_le (keccakRound_deg_le (rc 6) (keccakRound_deg_le (rc 5) hs5)) x y z
  have hbwd := iotaChiInv_deg_le (rc 7) (thetaRhoPiInv_deg_le (iotaChiInv_deg_le (rc 8) hs9)) x y z
  unfold meetFast1 middle2From5 backward2At keccakRoundInv
  total_degree

/-- `Fast` final 3 output rounds (`R_9..R_11`) have `totalDegree ≤ 8`. -/
theorem forward3From9_totalDegree_le_8 (rc : Fin 12 → Fin 32 → Bool)
    {s9 : KState (MvPolynomial σ R)} (hs9 : StateDegLe s9 1) :
    StateDegLe (forward3From9 rc s9) 8 :=
  keccakRound_deg_le (rc 11) (keccakRound_deg_le (rc 10) (keccakRound_deg_le (rc 9) hs9))
end DegreeBounds

/-! ### Exact `Fast` (`s5, s9`) meet-in-the-middle equivalence over `ZMod 2` -/

private lemma meet2_eq_zero_iff (rc0 rc1 : Fin 32 → Bool) (a b : KState (ZMod 2)) :
    (fun x y z => thetaRhoPi a x y z + backward2At rc0 rc1 b x y z) = 0 ↔
      b = keccakRound rc1 (keccakRound rc0 a) := by
  have hstep : (fun x y z => thetaRhoPi a x y z + backward2At rc0 rc1 b x y z) = 0 ↔
      thetaRhoPi a = backward2At rc0 rc1 b := by
    constructor
    · intro h; funext x y z; exact CharTwo.add_eq_zero.mp (congrFun (congrFun (congrFun h x) y) z)
    · intro h; funext x y z; exact CharTwo.add_eq_zero.mpr (congrFun (congrFun (congrFun h x) y) z)
  rw [hstep, backward2At]
  constructor
  · intro h
    have h1 : keccakRound rc0 a = keccakRoundInv rc1 b := by
      unfold keccakRound
      rw [h, iotaChiInv, chi_chiInv, iota_involutive]
    rw [h1, keccakRound_keccakRoundInv]
  · intro h
    rw [h, keccakRoundInv_keccakRound, keccakRound, iotaChiInv, iota_involutive, chiInv_chi]

/-- Exact `Fast` (`s5, s9`, degree `9`) meet-in-the-middle equivalence over `ZMod 2`:
`s5` and `s9` satisfy both degree-`9` meet residuals and produce `out` via `forward3From9` iff
`out = keccakP800 rc s0` with `s5 = R_4(R_3(forward3 rc s0))` and
`s9 = R_8(R_7(middle2From5 rc s5))`. -/
theorem keccak_mitm_fast_iff (rc : Fin 12 → Fin 32 → Bool) (s0 out : KState (ZMod 2)) :
    (∃ s5 s9, meetFast0 rc s0 s5 = 0 ∧ meetFast1 rc s5 s9 = 0 ∧ forward3From9 rc s9 = out) ↔
      keccakP800 rc s0 = out := by
  have hdecomp : keccakP800 rc s0 =
      forward3From9 rc (keccakRound (rc 8) (keccakRound (rc 7)
        (middle2From5 rc (keccakRound (rc 4) (keccakRound (rc 3) (forward3 rc s0)))))) := rfl
  constructor
  · rintro ⟨s5, s9, h0, h1, hout⟩
    have hs5 := (meet2_eq_zero_iff (rc 3) (rc 4) (forward3 rc s0) s5).mp h0
    have hs9 := (meet2_eq_zero_iff (rc 7) (rc 8) (middle2From5 rc s5) s9).mp h1
    rw [hdecomp, ← hs5, ← hs9, hout]
  · intro h
    let s5 := keccakRound (rc 4) (keccakRound (rc 3) (forward3 rc s0))
    let s9 := keccakRound (rc 8) (keccakRound (rc 7) (middle2From5 rc s5))
    exact ⟨s5, s9, (meet2_eq_zero_iff _ _ _ _).mpr rfl, (meet2_eq_zero_iff _ _ _ _).mpr rfl,
      hdecomp ▸ h⟩

/-! ### Unified `Small` / `Fast` MitM mode wrapper (`vole-mole-rs/src/circuit/keccak800`) -/

/-- `Keccak-p[800, 12]` meet-in-the-middle circuit mode matching
`vole-mole-rs/src/circuit/keccak800`:
* `small`: single committed midpoint `s7` (`4 + 3 + 5` rounds, `100` B/call, degree `32`).
* `fast`: two committed midpoints `(s5, s9)` (`3 + 2 | 2 + 2 | 3` rounds, `200` B/call,
  degree `9`). -/
inductive Kp800Mode where
  /-- Single midpoint `s7` (`100` B/call, degree `32`). -/
  | small
  /-- Two midpoints `(s5, s9)` (`200` B/call, degree `9`). -/
  | fast
  deriving DecidableEq, Repr

/-- Committed midpoint byte size per `KP800` call (`100` B for `small`, `200` B for `fast`). -/
@[expose] def Kp800Mode.committedBytes : Kp800Mode → ℕ
  | .small => 100
  | .fast => 200

/-- QuickSilver constraint degree of `KP800` in each mode (`32` for `small`, `9` for `fast`). -/
@[expose] def Kp800Mode.qsDegree : Kp800Mode → ℕ
  | .small => 32
  | .fast => 9

/-- Committed MitM midpoint witness for a single `KP800` call in `mode`. -/
@[expose] def Kp800MitmWitness : Kp800Mode → Type
  | .small => KState (ZMod 2)
  | .fast => KState (ZMod 2) × KState (ZMod 2)

/-- MitM meet constraint(s) for `mode` relating input `s0` to midpoint witness `w`. -/
@[expose] def kp800MitmMeet (rc : Fin 12 → Fin 32 → Bool) :
    (mode : Kp800Mode) → KState (ZMod 2) → Kp800MitmWitness mode → Prop
  | .small, s0, s7 => meetResidual rc s0 s7 = 0
  | .fast, s0, (s5, s9) => meetFast0 rc s0 s5 = 0 ∧ meetFast1 rc s5 s9 = 0

/-- Output state reconstructed from the committed MitM midpoint witness `w` in `mode`. -/
@[expose] def kp800MitmOut (rc : Fin 12 → Fin 32 → Bool) :
    (mode : Kp800Mode) → Kp800MitmWitness mode → KState (ZMod 2)
  | .small, s7 => forward5 rc s7
  | .fast, (_, s9) => forward3From9 rc s9

/-- Honest MitM midpoint witness for input state `s0` in `mode`. -/
@[expose] def kp800MitmHonest (rc : Fin 12 → Fin 32 → Bool) :
    (mode : Kp800Mode) → KState (ZMod 2) → Kp800MitmWitness mode
  | .small, s0 => middle3 rc (forward4 rc s0)
  | .fast, s0 =>
      let s5 := keccakRound (rc 4) (keccakRound (rc 3) (forward3 rc s0))
      (s5, keccakRound (rc 8) (keccakRound (rc 7) (middle2From5 rc s5)))

/-- Unified exact MitM equivalence for both `Small` (`s7`, deg `32`) and `Fast` (`s5, s9`, deg `9`):
`kp800MitmMeet rc mode s0 w` holds iff `w = kp800MitmHonest rc mode s0`. -/
theorem kp800MitmMeet_iff (rc : Fin 12 → Fin 32 → Bool) (mode : Kp800Mode)
    (s0 : KState (ZMod 2)) (w : Kp800MitmWitness mode) :
    kp800MitmMeet rc mode s0 w ↔ w = kp800MitmHonest rc mode s0 := by
  cases mode with
  | small => exact meetResidual_eq_zero_iff rc s0 w
  | fast =>
    rcases w with ⟨s5, s9⟩
    constructor
    · rintro ⟨h0, h1⟩
      have hs5 := (meet2_eq_zero_iff (rc 3) (rc 4) (forward3 rc s0) s5).mp h0
      have hs9 := (meet2_eq_zero_iff (rc 7) (rc 8) (middle2From5 rc s5) s9).mp h1
      subst hs5; subst hs9; rfl
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(meet2_eq_zero_iff _ _ _ _).mpr rfl, (meet2_eq_zero_iff _ _ _ _).mpr rfl⟩

/-- Evaluating `kp800MitmOut` on `kp800MitmHonest` recovers exact `keccakP800 rc s0`. -/
@[simp, scoped grind =] theorem kp800MitmOut_honest (rc : Fin 12 → Fin 32 → Bool)
    (mode : Kp800Mode) (s0 : KState (ZMod 2)) :
    kp800MitmOut rc mode (kp800MitmHonest rc mode s0) = keccakP800 rc s0 := by
  cases mode <;> rfl

/-! ### Checked boundary and non-vacuity witnesses -/

private example :
    keccakRCWords 0 = 0x80008009 ∧ keccakRCWords 4 = 0x00008089 ∧
    keccakRCWords 11 = 0x00008080 ∧ rhoOffset 2 0 = 30 ∧ rhoOffset 4 4 = 14 ∧
    keccakIdxEquiv.symm (keccakIdxEquiv ⟨3, 2, 17⟩) = ⟨3, 2, 17⟩ ∧
    let s0 : KState (ZMod 2) := fun x y z => if x = 0 ∧ y = 0 ∧ z = 0 then 1 else 0
    keccakRound (keccakRC 0) s0 0 0 0 = 0 ∧ keccakRound (keccakRC 0) s0 0 0 3 = 1 ∧
    keccakRound (keccakRC 0) s0 3 0 0 = 1 ∧ keccakRound (keccakRC 0) s0 1 0 12 = 1 := by
  decide

private example :
    let s0 : KState (ZMod 2) := fun x y z => if x = 0 ∧ y = 0 ∧ z = 0 then 1 else 0
    let s7 : KState (ZMod 2) := middle3 keccakRC (forward4 keccakRC s0)
    let s7Bad : KState (ZMod 2) := fun x y z =>
      if x = 0 ∧ y = 0 ∧ z = 0 then s7 x y z + 1 else s7 x y z
    ((∀ x y z, meetResidual keccakRC s0 s7 x y z = 0) ∧
      forward5 keccakRC s7 = keccakP800 keccakRC s0) ∧
    ¬ (∀ x y z, meetResidual keccakRC s0 s7Bad x y z = 0) ∧
    StateDegLe (meetResidual keccakRC
      (fun x y z => (X (Sum.inl (keccakIdx x y z)) : MvPolynomial (Fin 800 ⊕ Fin 800) ℤ))
      (fun x y z => X (Sum.inr (keccakIdx x y z)))) 27 := by
  dsimp only
  set s0 : KState (ZMod 2) := fun x y z => if x = 0 ∧ y = 0 ∧ z = 0 then 1 else 0
  set s7 : KState (ZMod 2) := middle3 keccakRC (forward4 keccakRC s0) with hs7
  refine ⟨⟨(meetConstraint_iff_s7_eq keccakRC s0 s7).mpr hs7, hs7.symm ▸ rfl⟩, fun hbad => ?_,
    meetResidual_totalDegree_le_27 keccakRC (fun _ _ _ => (totalDegree_X _).le)
      (fun _ _ _ => (totalDegree_X _).le)⟩
  have h000 := congrFun (congrFun (congrFun
    (((meetConstraint_iff_s7_eq keccakRC s0 _).mp hbad).trans hs7.symm) 0) 0) 0
  simp only [true_and, ↓reduceIte] at h000
  have h1 := congrArg (· + s7 0 0 0) h000
  rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h1
  exact one_ne_zero h1

end Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
