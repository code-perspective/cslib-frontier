/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# TRL calibration at one frequency

Thru-Reflect-Line (TRL) calibration [Engen and Hoer 1979][EngenHoer1979] solves for the error boxes
of a two-port reflectometer (a vector network analyzer is the usual instance) from three standards:
a flush thru, a matched line whose propagation factor `λ = e^{-γℓ}` is unknown, and a reflect whose
reflection coefficient `Γ` is unknown and is connected to each port in turn. LibreVNA implements it
in `computeTRL` (`calibration.cpp`, lines 915–1069, with root choices at lines 1026 and 1046). Here
the solve is exact algebra over a field `K` that contains the two square roots it needs, so it
computes over an explicit quadratic extension such as `ℚ(i)(√2)`.

## The model

In transfer-matrix form (`TwoPort.toTransfer`, cascading multiplies transfer matrices), the port-1
error box has transfer matrix `X` and the port-2 error box `Y`, so that a device with transfer
matrix `T` measures as `X T Y` (`TRLModel`). The thru measures as `X Y`, the line as
`X diag(λ⁻¹, λ) Y` (`lineT`, `toTransfer_line`), and the reflect at port 1 and port 2 as the
Möbius maps `reflect1 X Γ` and `reflect2 Y Γ` (`terminate_eq_reflect1`,
`terminate_orient_eq_reflect2`). `TRLModel.data` collects the four raw measurements.

## The solve and its two root choices

`P = M_line M_thru⁻¹ = X diag(λ⁻¹, λ) X⁻¹`, so the columns of `X` are eigenvectors of `P` with
eigenvalues `λ⁻¹` and `λ`. The eigenvalues are `(tr P ± s) / 2` with `s² = tr² - 4 det P`; the
choice of `s` decides which eigenvalue is the line (`TRLData.prop`). The reflect then determines
`κ Γ` and `Γ / κ` for the unknown column scale `κ`, so `Γ² = reflProd` and the second choice is
the sign of `Γ`. `TRLData.solve` takes both choices as inputs.

* `TRLData.solve_data`: **exact recovery**. On data measured through a regular model, with
  `s = λ - λ⁻¹` and `t = Γ`, the solve returns the model, normalized by `X₁₁` (the one scale
  that TRL cannot see), and `TRLModel.correct_solve_data`: the correction `X⁻¹ M Y⁻¹` returns
  every device exactly.
* `TRLModel.disc_data`, `TRLModel.reflProd_data`: the two square roots are `±(λ - λ⁻¹)` and `±Γ`.

## The root-selection rule

`nearerRoot f x₀ u` picks, of the two roots `±u`, the one whose image under `f` is nearer the
nominal value `x₀`. `TRLData.calibrate` applies it twice: to the line, with the nominal
propagation factor `λ₀` (from the line's defined length), and to the reflect, with its nominal
value `Γ₀` (a nominal short or open, as in [Engen and Hoer 1979, §IV, p. 991, after
(46)][EngenHoer1979]). Engen and Hoer's primary test (§V, (56), pp. 991–992) compares the
magnitudes of the error-box roots `b` and `a / c`, and they also discuss the reciprocal
propagation values (after (57)) and the known direction of the line's deviation from a quarter
wavelength; the rule here instead compares nominal distances, of `λ` against `λ⁻¹` for the line
and of `Γ` against `-Γ` for the reflect.

* `TRLData.calibrate_data`, `TRLModel.correct_calibrate_data`: if the true line is nearer its
  nominal than its inverse is (`‖λ - λ₀‖ < ‖λ⁻¹ - λ₀‖`) and the true reflect is nearer its
  nominal than its negative is, the rule picks the right roots, for any function that squares
  back on squares (such as `Real.sqrt` on `ℝ`), and the calibration is exact.
* `norm_sub_lt_norm_inv_sub_iff`: for a lossless line (`‖λ‖ = 1`) the line bound is
  `0 < Im λ · Im λ₀`; `line_bound_of_lt_pi`: it holds when the true and nominal electrical lengths
  both lie strictly between `0` and `π` (half a wavelength), so for a lossless line the
  stated length bound `0 < θ, θ₀ < π` determines the root.
* `norm_sub_lt_norm_neg_sub_iff`: the reflect bound is `0 < Re (Γ conj Γ₀)`.

## A wrong line root is invisible in the data

`TRLModel.swap`: the model with the columns of `X` and the rows of `Y` swapped, line `λ⁻¹` and
reflect `Γ⁻¹`, measures **the same four raw values** (`TRLModel.swap_data`). So no consistency
check on the data can detect the wrong line root: `TRLData.solve_data_swap` shows that, for a
port-1 error box with `X₁₂ ≠ 0` and `X₂₁ ≠ 0` (the generic case), it returns the swapped model,
whose correction is `J T J` instead of `T` (`TRLModel.correct_swap`), and only the nominal line
detects it: its propagation factor `λ⁻¹` fails the line bound (`not_line_bound_inv`). For a reflect
near a short, `Γ⁻¹` is also near a short, so the reflect's nominal does not help.

## Clients

Over `ℚ(i)(√2)` (Mathlib's `QuadraticAlgebra`, twice), with a lossless line of electrical length
`π/4` (`λ = (1 - i)/√2`, not in `ℚ(i)`): exact recovery of a device, the wrong line root giving
`J T J`, and the wrong reflect sign negating the corrected reflections. Over `ℂ`: the rule for
the nominal quarter-wave line picks the `π/4` line. Over `ℝ`: the rule runs with `Real.sqrt`.
Every value is constructed here; none is LibreVNA's.

## References

The root-selection argument here (nearest to the nominal) is not taken from a source; it is
proved here. LibreVNA (jankae, commit `e21e2fe218b7cc61dca85f3897a945711118389d`) is cited only
for where it makes these choices; none of its code is used, and agreement with its rule is not
claimed.
-/

public section

namespace Cslib.Electrical.Reflectometer

open TwoPort

variable {K : Type*} [Field K]

/-! ## Transfer matrices of the standards -/

/-- The transfer matrix of a matched line with propagation factor `λ`: `diag(λ⁻¹, λ)`. -/
@[expose] def lineT (l : K) : Matrix (Fin 2) (Fin 2) K := !![l⁻¹, 0; 0, l]

/-- The matched line `[[0, λ], [λ, 0]]` has transfer matrix `lineT λ`. -/
theorem toTransfer_line {l : K} (hl : l ≠ 0) : toTransfer !![0, l; l, 0] = lineT l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toTransfer, lineT, hl]

/-- The raw reflection at port 1 through an error box with transfer matrix `X` whose device side
is terminated by `Γ`: `(X₂₂ Γ + X₂₁) / (X₁₂ Γ + X₁₁)`. -/
@[expose] def reflect1 (X : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  (X 1 1 * Γ + X 1 0) / (X 0 1 * Γ + X 0 0)

/-- The raw reflection at port 2 through an error box with transfer matrix `Y` (device side
first) whose device side is terminated by `Γ`: `(Y₁₂ - Y₂₂ Γ) / (Y₂₁ Γ - Y₁₁)`. -/
@[expose] def reflect2 (Y : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  (Y 0 1 - Y 1 1 * Γ) / (Y 1 0 * Γ - Y 0 0)

/-- `reflect1` is the termination of the port-1 error box, in scattering form. -/
theorem terminate_eq_reflect1 {A : Matrix (Fin 2) (Fin 2) K} (hA : A 1 0 ≠ 0) {Γ : K}
    (hΓ : 1 - A 1 1 * Γ ≠ 0) : terminate A Γ = reflect1 (toTransfer A) Γ := by
  have hd : (A 1 0)⁻¹ * -A 1 1 * Γ + (A 1 0)⁻¹ * 1 ≠ 0 := by
    rw [show (A 1 0)⁻¹ * -A 1 1 * Γ + (A 1 0)⁻¹ * 1 = (A 1 0)⁻¹ * (1 - A 1 1 * Γ) by ring]
    exact mul_ne_zero (inv_ne_zero hA) hΓ
  change A 0 0 + A 0 1 * A 1 0 * Γ / (1 - A 1 1 * Γ) =
    ((A 1 0)⁻¹ * -(A 0 0 * A 1 1 - A 0 1 * A 1 0) * Γ + (A 1 0)⁻¹ * A 0 0) /
      ((A 1 0)⁻¹ * -A 1 1 * Γ + (A 1 0)⁻¹ * 1)
  rw [add_div' _ _ _ hΓ, div_eq_div_iff hΓ hd]
  ring

/-- `reflect2` is the termination, seen from port 2 (`orient 1`), of the port-2 error box. -/
theorem terminate_orient_eq_reflect2 {B : Matrix (Fin 2) (Fin 2) K} (hB : B 1 0 ≠ 0) {Γ : K}
    (hΓ : 1 - B 0 0 * Γ ≠ 0) : terminate (orient 1 B) Γ = reflect2 (toTransfer B) Γ := by
  have hd : (B 1 0)⁻¹ * B 0 0 * Γ - (B 1 0)⁻¹ * 1 ≠ 0 := by
    rw [show (B 1 0)⁻¹ * B 0 0 * Γ - (B 1 0)⁻¹ * 1 = -((B 1 0)⁻¹ * (1 - B 0 0 * Γ)) by ring]
    exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hB) hΓ)
  change B 1 1 + B 1 0 * B 0 1 * Γ / (1 - B 0 0 * Γ) =
    ((B 1 0)⁻¹ * -B 1 1 - (B 1 0)⁻¹ * -(B 0 0 * B 1 1 - B 0 1 * B 1 0) * Γ) /
      ((B 1 0)⁻¹ * B 0 0 * Γ - (B 1 0)⁻¹ * 1)
  rw [add_div' _ _ _ hΓ, div_eq_div_iff hΓ hd]
  ring

/-! ## The model and its data -/

/-- The **TRL error model** at one frequency: the transfer matrices `X` of the port-1 error box
and `Y` of the port-2 error box (a device with transfer matrix `T` measures as `X T Y`), the
line's propagation factor `prop` (`λ = e^{-γℓ}`) and the reflect's reflection coefficient
`refl`. -/
@[ext]
structure TRLModel (K : Type*) where
  /-- The transfer matrix of the port-1 error box. -/
  X : Matrix (Fin 2) (Fin 2) K
  /-- The transfer matrix of the port-2 error box. -/
  Y : Matrix (Fin 2) (Fin 2) K
  /-- The line's propagation factor. -/
  prop : K
  /-- The reflect's reflection coefficient. -/
  refl : K

/-- The raw measurements of the TRL standards: the transfer matrices of the thru and the line,
and the reflections of the reflect at port 1 and at port 2. -/
@[ext]
structure TRLData (K : Type*) where
  /-- The raw transfer matrix of the thru. -/
  thru : Matrix (Fin 2) (Fin 2) K
  /-- The raw transfer matrix of the line. -/
  line : Matrix (Fin 2) (Fin 2) K
  /-- The raw reflection of the reflect at port 1. -/
  refl1 : K
  /-- The raw reflection of the reflect at port 2. -/
  refl2 : K

namespace TRLModel

/-- The raw data that the standards produce through the model. -/
@[expose] def data (m : TRLModel K) : TRLData K :=
  ⟨m.X * m.Y, m.X * lineT m.prop * m.Y, reflect1 m.X m.refl, reflect2 m.Y m.refl⟩

/-- The **correction** of a raw transfer matrix `M`: `X⁻¹ M Y⁻¹`. -/
@[expose] def correct (m : TRLModel K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  inv2 m.X * M * inv2 m.Y

/-- The model normalized by `X₁₁`: `X / X₁₁` and `X₁₁ Y`. It measures the same data and
corrects the same way. -/
@[expose] def normalize (m : TRLModel K) : TRLModel K :=
  ⟨(m.X 0 0)⁻¹ • m.X, m.X 0 0 • m.Y, m.prop, m.refl⟩

/-- The nondegeneracy of TRL: invertible error boxes with `X₁₁ X₂₂ ≠ 0` (for an error box in
scattering form `A`, `X₁₁ = 1 / A₂₁` and `X₂₂ = -det A / A₂₁`), distinct propagation factors
`λ ≠ λ⁻¹` (`λ² ≠ 1`; for a lossless line, a line that is not a multiple of half a wavelength, the
exclusion of [Engen and Hoer 1979, §I][EngenHoer1979], who also allow dissipation), a nonzero
reflect, and finite raw reflections. -/
structure Regular (m : TRLModel K) : Prop where
  /-- The port-1 error box is invertible. -/
  det_X : m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0 ≠ 0
  /-- The port-2 error box is invertible. -/
  det_Y : m.Y 0 0 * m.Y 1 1 - m.Y 0 1 * m.Y 1 0 ≠ 0
  /-- The first diagonal entry of `X` is nonzero. -/
  X00 : m.X 0 0 ≠ 0
  /-- The second diagonal entry of `X` is nonzero. -/
  X11 : m.X 1 1 ≠ 0
  /-- The line transmits. -/
  prop_ne_zero : m.prop ≠ 0
  /-- The propagation factors `λ` and `λ⁻¹` differ (for a lossless line: not a multiple of half a
  wavelength). -/
  prop_sq : m.prop ^ 2 ≠ 1
  /-- The reflect reflects. -/
  refl_ne_zero : m.refl ≠ 0
  /-- The raw reflection at port 1 is finite. -/
  refl1_den : m.X 0 1 * m.refl + m.X 0 0 ≠ 0
  /-- The raw reflection at port 2 is finite. -/
  refl2_den : m.Y 1 0 * m.refl - m.Y 0 0 ≠ 0

/-- With invertible error boxes, the correction inverts the model on every device. -/
theorem correct_mul (m : TRLModel K) (hX : m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0 ≠ 0)
    (hY : m.Y 0 0 * m.Y 1 1 - m.Y 0 1 * m.Y 1 0 ≠ 0) (T : Matrix (Fin 2) (Fin 2) K) :
    m.correct (m.X * T * m.Y) = T := by
  have hX' : IsUnit m.X.det := isUnit_iff_ne_zero.2 (by rwa [Matrix.det_fin_two])
  have hY' : IsUnit m.Y.det := isUnit_iff_ne_zero.2 (by rwa [Matrix.det_fin_two])
  rw [correct, inv2_eq, inv2_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hX', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY',
    Matrix.mul_one]

/-- The normalized model corrects the data of the model exactly. -/
theorem correct_normalize_mul {m : TRLModel K} (h : m.Regular) (T : Matrix (Fin 2) (Fin 2) K) :
    m.normalize.correct (m.X * T * m.Y) = T := by
  have hc := h.X00
  have e : m.X * T * m.Y = m.normalize.X * T * m.normalize.Y := by
    simp only [normalize, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  rw [e]
  refine correct_mul _ ?_ ?_ T
  · change (m.X 0 0)⁻¹ * m.X 0 0 * ((m.X 0 0)⁻¹ * m.X 1 1) -
      (m.X 0 0)⁻¹ * m.X 0 1 * ((m.X 0 0)⁻¹ * m.X 1 0) ≠ 0
    rw [show (m.X 0 0)⁻¹ * m.X 0 0 * ((m.X 0 0)⁻¹ * m.X 1 1) -
      (m.X 0 0)⁻¹ * m.X 0 1 * ((m.X 0 0)⁻¹ * m.X 1 0) =
      (m.X 0 0)⁻¹ ^ 2 * (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) by ring]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) h.det_X
  · change m.X 0 0 * m.Y 0 0 * (m.X 0 0 * m.Y 1 1) - m.X 0 0 * m.Y 0 1 * (m.X 0 0 * m.Y 1 0) ≠ 0
    rw [show m.X 0 0 * m.Y 0 0 * (m.X 0 0 * m.Y 1 1) - m.X 0 0 * m.Y 0 1 * (m.X 0 0 * m.Y 1 0) =
      m.X 0 0 ^ 2 * (m.Y 0 0 * m.Y 1 1 - m.Y 0 1 * m.Y 1 0) by ring]
    exact mul_ne_zero (pow_ne_zero _ hc) h.det_Y

end TRLModel

/-! ## The solve -/

namespace TRLData

variable (d : TRLData K)

/-- The line-to-thru ratio `P = M_line M_thru⁻¹`. -/
@[expose] def ratio : Matrix (Fin 2) (Fin 2) K := d.line * inv2 d.thru

/-- The discriminant `tr² - 4 det` of `P`; its square roots are `±(λ - λ⁻¹)`. -/
@[expose] def disc : K :=
  (d.ratio 0 0 - d.ratio 1 1) ^ 2 + 4 * d.ratio 0 1 * d.ratio 1 0

/-- The eigenvalue of `P` that the root `s` designates as the line, `(tr P + s) / 2`. -/
@[expose] def prop (s : K) : K := (d.ratio 0 0 + d.ratio 1 1 + s) / 2

/-- The shape of the port-1 error box: its columns are the eigenvectors of `P` for the eigenvalues
`prop (-s)` and `prop s`, normalized as `(1, r₀)` and `(r₁, 1)`. -/
@[expose] def shape (s : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, d.ratio 0 1 / (d.prop s - d.ratio 0 0);
    d.ratio 1 0 / (d.prop (-s) - d.ratio 1 1), 1]

/-- The thru with the shape removed, `shape⁻¹ M_thru`; it is `diag(X₁₁, X₂₂) Y`. -/
@[expose] def rest (s : K) : Matrix (Fin 2) (Fin 2) K := inv2 (d.shape s) * d.thru

/-- The port-1 reflect equation solved for `κ Γ`, where `κ = X₂₂ / X₁₁` is the unknown scale. -/
@[expose] def reflX (s : K) : K :=
  (d.shape s 1 0 - d.refl1) / (d.refl1 * d.shape s 0 1 - 1)

/-- The port-2 reflect equation solved for `Γ / κ`. -/
@[expose] def reflY (s : K) : K :=
  (d.rest s 0 1 + d.refl2 * d.rest s 0 0) / (d.rest s 1 1 + d.refl2 * d.rest s 1 0)

/-- `Γ²`; its square roots are `±Γ`. -/
@[expose] def reflProd (s : K) : K := d.reflX s * d.reflY s

/-- The **TRL solve**, given the root `s` of `disc` (the line choice) and the root `t` of
`reflProd s` (the reflect choice): the error boxes `shape s · diag(1, κ)` and
`diag(1, κ⁻¹) · rest s` with `κ = reflX s / t`, the line `prop s` and the reflect `t`. -/
@[expose] def solve (s t : K) : TRLModel K :=
  ⟨d.shape s * !![1, 0; 0, d.reflX s / t], !![1, 0; 0, (d.reflX s / t)⁻¹] * d.rest s,
    d.prop s, t⟩

end TRLData

/-! ## Exact recovery -/

namespace TRLModel

variable {m : TRLModel K}

private theorem prop_sub_inv_ne_zero (h : m.Regular) : m.prop - m.prop⁻¹ ≠ 0 := by
  intro h0
  apply h.prop_sq
  have := h.prop_ne_zero
  field_simp at h0
  linear_combination h0

/-- The line-to-thru ratio of measured data, `X diag(λ⁻¹, λ) X⁻¹`, in closed form. -/
private theorem ratio_data (h : m.Regular) :
    m.data.ratio = (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0)⁻¹ •
      !![m.X 0 0 * m.X 1 1 * m.prop⁻¹ - m.X 0 1 * m.X 1 0 * m.prop,
          m.X 0 0 * m.X 0 1 * (m.prop - m.prop⁻¹);
        m.X 1 0 * m.X 1 1 * (m.prop⁻¹ - m.prop),
          m.X 0 0 * m.X 1 1 * m.prop - m.X 0 1 * m.X 1 0 * m.prop⁻¹] := by
  have hY : IsUnit m.Y.det := isUnit_iff_ne_zero.2 (by rw [Matrix.det_fin_two]; exact h.det_Y)
  have hP : m.data.ratio = m.X * lineT m.prop * inv2 m.X := by
    rw [TRLData.ratio, data, inv2_eq, inv2_eq, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc m.Y, Matrix.mul_nonsing_inv _ hY, Matrix.one_mul]
  rw [hP]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inv2, lineT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The line-to-thru ratio of measured data, entry by entry, with `Δ = det X`. -/
private theorem ratio_data_apply (h : m.Regular) :
    m.data.ratio 0 0 = (m.X 0 0 * m.X 1 1 * m.prop⁻¹ - m.X 0 1 * m.X 1 0 * m.prop) /
        (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) ∧
      m.data.ratio 0 1 = m.X 0 0 * m.X 0 1 * (m.prop - m.prop⁻¹) /
        (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) ∧
      m.data.ratio 1 0 = m.X 1 0 * m.X 1 1 * (m.prop⁻¹ - m.prop) /
        (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) ∧
      m.data.ratio 1 1 = (m.X 0 0 * m.X 1 1 * m.prop - m.X 0 1 * m.X 1 0 * m.prop⁻¹) /
        (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) := by
  rw [ratio_data h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [div_eq_inv_mul]
    rfl

private theorem prop_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.prop (m.prop - m.prop⁻¹) = m.prop := by
  have := h.det_X
  have := h.prop_ne_zero
  obtain ⟨e00, -, -, e11⟩ := ratio_data_apply h
  rw [TRLData.prop, e00, e11]
  field_simp
  ring

private theorem prop_data_neg (h : m.Regular) [NeZero (2 : K)] :
    m.data.prop (-(m.prop - m.prop⁻¹)) = m.prop⁻¹ := by
  have := h.det_X
  have := h.prop_ne_zero
  obtain ⟨e00, -, -, e11⟩ := ratio_data_apply h
  rw [TRLData.prop, e00, e11]
  field_simp
  ring

private theorem shape_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.shape (m.prop - m.prop⁻¹) =
      !![1, m.X 0 1 / m.X 1 1; m.X 1 0 / m.X 0 0, 1] := by
  have hΔ := h.det_X
  have h0 := h.X00
  have h1 := h.X11
  have hl := prop_sub_inv_ne_zero h
  have hl' : m.prop⁻¹ - m.prop ≠ 0 := fun e => hl (by linear_combination -e)
  obtain ⟨e00, e01, e10, e11⟩ := ratio_data_apply h
  have k1 : m.prop - m.data.ratio 0 0 =
      m.X 0 0 * m.X 1 1 * (m.prop - m.prop⁻¹) / (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) := by
    rw [e00, eq_div_iff hΔ]
    field_simp
    ring
  have k2 : m.prop⁻¹ - m.data.ratio 1 1 =
      m.X 0 0 * m.X 1 1 * (m.prop⁻¹ - m.prop) / (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) := by
    rw [e11, eq_div_iff hΔ]
    field_simp
    ring
  rw [TRLData.shape, prop_data h, prop_data_neg h, k1, k2, e01, e10,
    div_div_div_cancel_right₀ hΔ, div_div_div_cancel_right₀ hΔ,
    mul_div_mul_right _ _ hl, mul_div_mul_right _ _ hl', mul_div_mul_left _ _ h0,
    mul_div_mul_right _ _ h1]

/-- **The roots of the line**: the discriminant of measured data is `(λ - λ⁻¹)²`. -/
theorem disc_data (h : m.Regular) : m.data.disc = (m.prop - m.prop⁻¹) ^ 2 := by
  have := h.det_X
  have := h.prop_ne_zero
  obtain ⟨e00, e01, e10, e11⟩ := ratio_data_apply h
  rw [TRLData.disc, e00, e01, e10, e11]
  field_simp
  ring

/-- `κ Γ` from the port-1 reflect. -/
private theorem reflX_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.reflX (m.prop - m.prop⁻¹) = m.X 1 1 / m.X 0 0 * m.refl := by
  have hΔ := h.det_X
  have h0 := h.X00
  have h1 := h.X11
  have hr := h.refl1_den
  have hr' : m.refl * m.X 0 1 + m.X 0 0 ≠ 0 := by rwa [mul_comm]
  have hr'' : m.X 0 0 + m.refl * m.X 0 1 ≠ 0 := by rwa [add_comm]
  have k1 : reflect1 m.X m.refl * (m.X 0 1 / m.X 1 1) - 1 =
      -(m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) / (m.X 1 1 * (m.X 0 1 * m.refl + m.X 0 0)) := by
    rw [reflect1]
    field_simp
    ring
  have k2 : m.X 1 0 / m.X 0 0 - reflect1 m.X m.refl =
      -(m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) * m.refl /
        (m.X 0 0 * (m.X 0 1 * m.refl + m.X 0 0)) := by
    rw [reflect1]
    field_simp
    ring
  rw [TRLData.reflX, shape_data h]
  change (m.X 1 0 / m.X 0 0 - reflect1 m.X m.refl) /
    (reflect1 m.X m.refl * (m.X 0 1 / m.X 1 1) - 1) = _
  rw [k1, k2]
  field_simp

/-- The thru with the shape removed is `diag(X₁₁, X₂₂) Y`. -/
private theorem rest_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.rest (m.prop - m.prop⁻¹) =
      !![m.X 0 0 * m.Y 0 0, m.X 0 0 * m.Y 0 1; m.X 1 1 * m.Y 1 0, m.X 1 1 * m.Y 1 1] := by
  have hΔ := h.det_X
  have h0 := h.X00
  have h1 := h.X11
  have hs : 1 * 1 - m.X 0 1 / m.X 1 1 * (m.X 1 0 / m.X 0 0) =
      (m.X 0 0 * m.X 1 1 - m.X 0 1 * m.X 1 0) / (m.X 0 0 * m.X 1 1) := by
    field_simp
  rw [TRLData.rest, shape_data h]
  change ((1 * 1 - m.X 0 1 / m.X 1 1 * (m.X 1 0 / m.X 0 0))⁻¹ •
    !![1, -(m.X 0 1 / m.X 1 1); -(m.X 1 0 / m.X 0 0), 1]) * (m.X * m.Y) = _
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
    simp only [Fin.isValue, inv_div, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, mul_neg,
      neg_mul]
    field_simp
    ring

/-- `Γ / κ` from the port-2 reflect. -/
private theorem reflY_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.reflY (m.prop - m.prop⁻¹) = m.X 0 0 / m.X 1 1 * m.refl := by
  have hΔ := h.det_Y
  have h0 := h.X00
  have h1 := h.X11
  have hr := h.refl2_den
  have hr' : m.refl * m.Y 1 0 - m.Y 0 0 ≠ 0 := by rwa [mul_comm]
  have k1 : m.X 0 0 * m.Y 0 1 + reflect2 m.Y m.refl * (m.X 0 0 * m.Y 0 0) =
      m.X 0 0 * (-(m.Y 0 0 * m.Y 1 1 - m.Y 0 1 * m.Y 1 0) * m.refl) /
        (m.Y 1 0 * m.refl - m.Y 0 0) := by
    rw [reflect2, eq_div_iff hr]
    field_simp
    ring
  have k2 : m.X 1 1 * m.Y 1 1 + reflect2 m.Y m.refl * (m.X 1 1 * m.Y 1 0) =
      m.X 1 1 * -(m.Y 0 0 * m.Y 1 1 - m.Y 0 1 * m.Y 1 0) / (m.Y 1 0 * m.refl - m.Y 0 0) := by
    rw [reflect2, eq_div_iff hr]
    field_simp
    ring
  rw [TRLData.reflY, rest_data h]
  change (m.X 0 0 * m.Y 0 1 + reflect2 m.Y m.refl * (m.X 0 0 * m.Y 0 0)) /
    (m.X 1 1 * m.Y 1 1 + reflect2 m.Y m.refl * (m.X 1 1 * m.Y 1 0)) = _
  rw [k1, k2]
  field_simp

/-- **The roots of the reflect**: `reflProd` of measured data is `Γ²`. -/
theorem reflProd_data (h : m.Regular) [NeZero (2 : K)] :
    m.data.reflProd (m.prop - m.prop⁻¹) = m.refl ^ 2 := by
  have h0 := h.X00
  have h1 := h.X11
  rw [TRLData.reflProd, reflX_data h, reflY_data h]
  field_simp

end TRLModel

/-- **Exact TRL recovery**: on data measured through a regular model, with the line root
`λ - λ⁻¹` and the reflect root `Γ`, the solve returns the model normalized by `X₁₁`. -/
theorem TRLData.solve_data {m : TRLModel K} (h : m.Regular) [NeZero (2 : K)] :
    m.data.solve (m.prop - m.prop⁻¹) m.refl = m.normalize := by
  have h0 := h.X00
  have h1 := h.X11
  have hΓ := h.refl_ne_zero
  have hκ : m.data.reflX (m.prop - m.prop⁻¹) / m.refl = m.X 1 1 / m.X 0 0 := by
    rw [TRLModel.reflX_data h]
    field_simp
  refine TRLModel.ext ?_ ?_ (TRLModel.prop_data h) rfl
  · rw [solve, hκ, TRLModel.shape_data h]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero, zero_add, one_mul, TRLModel.normalize, Matrix.smul_apply, smul_eq_mul]
      field_simp
  · rw [solve, hκ, TRLModel.rest_data h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [TRLModel.normalize]
    all_goals field_simp

/-- **Exact correction after TRL**: with the line root `λ - λ⁻¹` and the reflect root `Γ`, the
correction with the solved model returns every device exactly. -/
theorem TRLModel.correct_solve_data {m : TRLModel K} (h : m.Regular) [NeZero (2 : K)]
    (T : Matrix (Fin 2) (Fin 2) K) :
    (m.data.solve (m.prop - m.prop⁻¹) m.refl).correct (m.X * T * m.Y) = T := by
  rw [TRLData.solve_data h, correct_normalize_mul h]

/-! ## A wrong line root -/

/-- The wave swap `J = [[0, 1], [1, 0]]`, exchanging the incident and reflected waves in the
transfer-matrix basis (not the port swap: conjugating by `J` sends `lineT λ` to `lineT λ⁻¹`). -/
@[expose] def swapJ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

private theorem mul_swapJ (A : Matrix (Fin 2) (Fin 2) K) :
    A * swapJ = !![A 0 1, A 0 0; A 1 1, A 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [swapJ]

private theorem swapJ_mul (A : Matrix (Fin 2) (Fin 2) K) :
    swapJ * A = !![A 1 0, A 1 1; A 0 0, A 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [swapJ]

private theorem swapJ_mul_swapJ_mul (A : Matrix (Fin 2) (Fin 2) K) :
    swapJ * (swapJ * A) = A := by
  rw [swapJ_mul, swapJ_mul]
  exact (Matrix.eta_fin_two A).symm

private theorem swapJ_lineT_swapJ {l : K} :
    swapJ * (lineT l⁻¹ * swapJ) = lineT l := by
  rw [mul_swapJ, swapJ_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineT, inv_inv]

namespace TRLModel

/-- The model with the line reversed: `X J`, `J Y`, the line `λ⁻¹` and the reflect `Γ⁻¹`. -/
@[expose] def swap (m : TRLModel K) : TRLModel K :=
  ⟨m.X * swapJ, swapJ * m.Y, m.prop⁻¹, m.refl⁻¹⟩

/-- **The swapped model measures the same data**: thru, line and both reflects. -/
theorem swap_data {m : TRLModel K} (h : m.Regular) : m.swap.data = m.data := by
  have hΓ := h.refl_ne_zero
  refine TRLData.ext ?_ ?_ ?_ ?_
  · change m.X * swapJ * (swapJ * m.Y) = m.X * m.Y
    rw [Matrix.mul_assoc, swapJ_mul_swapJ_mul]
  · change m.X * swapJ * lineT m.prop⁻¹ * (swapJ * m.Y) = m.X * lineT m.prop * m.Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lineT _) swapJ, ← Matrix.mul_assoc swapJ, swapJ_lineT_swapJ]
  · change reflect1 (m.X * swapJ) m.refl⁻¹ = reflect1 m.X m.refl
    rw [mul_swapJ]
    change (m.X 1 0 * m.refl⁻¹ + m.X 1 1) / (m.X 0 0 * m.refl⁻¹ + m.X 0 1) =
      (m.X 1 1 * m.refl + m.X 1 0) / (m.X 0 1 * m.refl + m.X 0 0)
    rw [← mul_div_mul_right _ _ hΓ]
    congr 1 <;> field_simp <;> ring
  · change reflect2 (swapJ * m.Y) m.refl⁻¹ = reflect2 m.Y m.refl
    rw [swapJ_mul]
    change (m.Y 1 1 - m.Y 0 1 * m.refl⁻¹) / (m.Y 0 0 * m.refl⁻¹ - m.Y 1 0) =
      (m.Y 0 1 - m.Y 1 1 * m.refl) / (m.Y 1 0 * m.refl - m.Y 0 0)
    rw [← mul_div_mul_right _ _ (neg_ne_zero.2 hΓ)]
    congr 1 <;> field_simp <;> ring

/-- The swapped model is regular when `X₁₂ X₂₁ ≠ 0` (for an error box in scattering form `A`,
`A₂₂ ≠ 0` and `A₁₁ ≠ 0`: the generic case). -/
theorem Regular.swap {m : TRLModel K} (h : m.Regular) (h01 : m.X 0 1 ≠ 0)
    (h10 : m.X 1 0 ≠ 0) : m.swap.Regular := by
  have hl := h.prop_ne_zero
  have hΓ := h.refl_ne_zero
  have eX : m.swap.X = !![m.X 0 1, m.X 0 0; m.X 1 1, m.X 1 0] := mul_swapJ m.X
  have eY : m.swap.Y = !![m.Y 1 0, m.Y 1 1; m.Y 0 0, m.Y 0 1] := swapJ_mul m.Y
  refine ⟨?_, ?_, ?_, ?_, inv_ne_zero hl, ?_, inv_ne_zero hΓ, ?_, ?_⟩
  · rw [eX]
    change m.X 0 1 * m.X 1 0 - m.X 0 0 * m.X 1 1 ≠ 0
    exact fun e => h.det_X (by linear_combination -e)
  · rw [eY]
    change m.Y 1 0 * m.Y 0 1 - m.Y 1 1 * m.Y 0 0 ≠ 0
    exact fun e => h.det_Y (by linear_combination -e)
  · rw [eX]
    exact h01
  · rw [eX]
    exact h10
  · change m.prop⁻¹ ^ 2 ≠ 1
    rw [Ne, inv_pow, inv_eq_one]
    exact h.prop_sq
  · rw [eX]
    change m.X 0 0 * m.refl⁻¹ + m.X 0 1 ≠ 0
    rw [show m.X 0 0 * m.refl⁻¹ + m.X 0 1 = (m.X 0 1 * m.refl + m.X 0 0) / m.refl by
      field_simp
      ring]
    exact div_ne_zero h.refl1_den hΓ
  · rw [eY]
    change m.Y 0 0 * m.refl⁻¹ - m.Y 1 0 ≠ 0
    rw [show m.Y 0 0 * m.refl⁻¹ - m.Y 1 0 = -(m.Y 1 0 * m.refl - m.Y 0 0) / m.refl by
      field_simp
      ring]
    exact div_ne_zero (neg_ne_zero.2 h.refl2_den) hΓ

end TRLModel

/-- **The wrong line root returns the swapped model**: on data measured through a regular
model with `X₁₂ X₂₁ ≠ 0`, the solve with the line root `-(λ - λ⁻¹)` and the reflect root
`Γ⁻¹` (a root of `reflProd`, by `TRLModel.reflProd_data` for the swapped model) returns the
swapped model, normalized; its line is `λ⁻¹`. -/
theorem TRLData.solve_data_swap {m : TRLModel K} (h : m.Regular) [NeZero (2 : K)]
    (h01 : m.X 0 1 ≠ 0) (h10 : m.X 1 0 ≠ 0) :
    m.data.solve (-(m.prop - m.prop⁻¹)) m.refl⁻¹ = m.swap.normalize := by
  have e : -(m.prop - m.prop⁻¹) = m.swap.prop - m.swap.prop⁻¹ := by
    change -(m.prop - m.prop⁻¹) = m.prop⁻¹ - m.prop⁻¹⁻¹
    rw [inv_inv]
    ring
  rw [← TRLModel.swap_data h, e]
  exact TRLData.solve_data (h.swap h01 h10)

/-- **The wrong line root corrects to `J T J`**: the device with its transfer matrix conjugated
by the wave swap, not the device. -/
theorem TRLModel.correct_swap {m : TRLModel K} (h : m.Regular) [NeZero (2 : K)]
    (h01 : m.X 0 1 ≠ 0) (h10 : m.X 1 0 ≠ 0) (T : Matrix (Fin 2) (Fin 2) K) :
    (m.data.solve (-(m.prop - m.prop⁻¹)) m.refl⁻¹).correct (m.X * T * m.Y) =
      swapJ * T * swapJ := by
  rw [TRLData.solve_data_swap h h01 h10]
  rw [show m.X * T * m.Y = m.swap.X * (swapJ * T * swapJ) * m.swap.Y by
    change _ = m.X * swapJ * (swapJ * T * swapJ) * (swapJ * m.Y)
    simp only [Matrix.mul_assoc, swapJ_mul_swapJ_mul]]
  exact correct_normalize_mul (h.swap h01 h10) _

/-! ## The root-selection rule -/

section Rule

variable {K : Type*} [NormedField K]

/-- **Root selection by a nominal value**: of the two square roots `±u`, the one whose image
under `f` is nearer the nominal value `x₀` (`u` on a tie). -/
@[expose] noncomputable def nearerRoot (f : K → K) (x₀ u : K) : K :=
  if ‖f u - x₀‖ ≤ ‖f (-u) - x₀‖ then u else -u

/-- If `v` is strictly nearer the nominal than `-v`, the rule picks `v` from either square root
of `v²`. -/
theorem nearerRoot_eq {f : K → K} {x₀ u v : K} (huv : u ^ 2 = v ^ 2)
    (h : ‖f v - x₀‖ < ‖f (-v) - x₀‖) : nearerRoot f x₀ u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 huv with rfl | rfl
  · simp [nearerRoot, h.le]
  · simp [nearerRoot, neg_neg, not_le.2 h]

/-- **TRL calibration with the nearest-to-nominal rule**, given a square-root function on `K`
(only its values on squares matter, by `TRLData.calibrate_data`), the nominal propagation factor
`λ₀` of the line and the nominal reflection `Γ₀` of the reflect. -/
@[expose] noncomputable def TRLData.calibrate (sqrt : K → K) (l₀ Γ₀ : K) (d : TRLData K) :
    TRLModel K :=
  let s := nearerRoot d.prop l₀ (sqrt d.disc)
  d.solve s (nearerRoot id Γ₀ (sqrt (d.reflProd s)))

/-- **The rule picks the right roots, and TRL is exact**: on data measured through a regular
model whose line is nearer its nominal than its inverse is, and whose reflect is nearer its
nominal than its negative is, calibration with any function that squares back on squares
(`sqrt (a²)² = a²`, such as `Real.sqrt` on `ℝ`) returns the model, normalized by `X₁₁`. -/
theorem TRLData.calibrate_data [NeZero (2 : K)] {sqrt : K → K}
    (hsqrt : ∀ a, sqrt (a ^ 2) ^ 2 = a ^ 2)
    {m : TRLModel K} (h : m.Regular) {l₀ Γ₀ : K} (hl : ‖m.prop - l₀‖ < ‖m.prop⁻¹ - l₀‖)
    (hΓ : ‖m.refl - Γ₀‖ < ‖-m.refl - Γ₀‖) :
    m.data.calibrate sqrt l₀ Γ₀ = m.normalize := by
  have hs : nearerRoot m.data.prop l₀ (sqrt m.data.disc) = m.prop - m.prop⁻¹ := by
    refine nearerRoot_eq (by rw [TRLModel.disc_data h, hsqrt]) ?_
    rwa [TRLModel.prop_data h, TRLModel.prop_data_neg h]
  have ht : nearerRoot id Γ₀ (sqrt (m.data.reflProd (m.prop - m.prop⁻¹))) = m.refl :=
    nearerRoot_eq (by rw [TRLModel.reflProd_data h, hsqrt]) hΓ
  simp only [calibrate, hs, ht]
  exact solve_data h

/-- **Exact correction after TRL with the rule**: under the bounds of `calibrate_data`, the
correction returns every device exactly. -/
theorem TRLModel.correct_calibrate_data [NeZero (2 : K)] {sqrt : K → K}
    (hsqrt : ∀ a, sqrt (a ^ 2) ^ 2 = a ^ 2) {m : TRLModel K} (h : m.Regular) {l₀ Γ₀ : K}
    (hl : ‖m.prop - l₀‖ < ‖m.prop⁻¹ - l₀‖) (hΓ : ‖m.refl - Γ₀‖ < ‖-m.refl - Γ₀‖)
    (T : Matrix (Fin 2) (Fin 2) K) :
    (m.data.calibrate sqrt l₀ Γ₀).correct (m.X * T * m.Y) = T := by
  rw [TRLData.calibrate_data hsqrt h hl hΓ, correct_normalize_mul h]

/-- **The wrong line root fails the line bound**: if the line satisfies the bound, its inverse,
the line of the swapped model that the wrong root returns (`TRLData.solve_data_swap`), does
not. The statement that the rule then picks the right root is `TRLData.calibrate_data`. -/
theorem not_line_bound_inv {l l₀ : K} (hl : ‖l - l₀‖ < ‖l⁻¹ - l₀‖) :
    ¬ ‖l⁻¹ - l₀‖ < ‖l⁻¹⁻¹ - l₀‖ := by
  rw [inv_inv]
  exact hl.asymm

end Rule

/-! ## Lossless lines and the electrical length -/

open Complex in
/-- **The line bound for a lossless line**: with `‖λ‖ = 1`, `λ` is nearer `λ₀` than `λ⁻¹` is iff
`0 < Im λ · Im λ₀`. -/
theorem norm_sub_lt_norm_inv_sub_iff {l l₀ : ℂ} (hl : ‖l‖ = 1) :
    ‖l - l₀‖ < ‖l⁻¹ - l₀‖ ↔ 0 < l.im * l₀.im := by
  have hinv : l⁻¹ = (starRingEnd ℂ) l := by
    rw [Complex.inv_def, ← Complex.sq_norm, hl]
    simp
  rw [hinv, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> nlinarith

/-- **The reflect bound**: `Γ` is nearer `Γ₀` than `-Γ` is iff `0 < Re (Γ conj Γ₀)`. -/
theorem norm_sub_lt_norm_neg_sub_iff {Γ Γ₀ : ℂ} :
    ‖Γ - Γ₀‖ < ‖-Γ - Γ₀‖ ↔ 0 < Γ.re * Γ₀.re + Γ.im * Γ₀.im := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
  constructor <;> intro h <;> nlinarith

/-- **The electrical-length bound**: a lossless line of electrical length `θ`,
`λ = e^{-iθ}`, with nominal length `θ₀`, satisfies the line bound whenever both lengths lie
strictly between `0` and `π`. -/
theorem line_bound_of_lt_pi {θ θ₀ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) (hθ₀ : 0 < θ₀)
    (hθ₀π : θ₀ < Real.pi) :
    ‖Complex.exp (↑(-θ) * Complex.I) - Complex.exp (↑(-θ₀) * Complex.I)‖ <
      ‖(Complex.exp (↑(-θ) * Complex.I))⁻¹ - Complex.exp (↑(-θ₀) * Complex.I)‖ := by
  rw [norm_sub_lt_norm_inv_sub_iff (Complex.norm_exp_ofReal_mul_I _),
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg,
    neg_mul_neg]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hθ hθπ) (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₀π)

/-! ## Clients -/

section Clients

/-- The Gaussian rationals. -/
private abbrev QI := QuadraticAlgebra ℚ (-1) 0

open scoped Cslib.LinearAlgebra.GaussianRational

private theorem not_isSquare_two : ¬ IsSquare (2 : QI) := by
  rintro ⟨⟨x, y⟩, hr⟩
  have hre : (2 : ℚ) = x * x - y * y := by
    simpa [sub_eq_add_neg, QuadraticAlgebra.re_ofNat] using congrArg QuadraticAlgebra.re hr
  have him : (0 : ℚ) = x * y + y * x := by
    simpa [QuadraticAlgebra.im_ofNat] using congrArg QuadraticAlgebra.im hr
  have hxy : x * y = 0 := by linarith
  rcases mul_eq_zero.1 hxy with rfl | rfl
  · nlinarith [mul_self_nonneg y]
  · exact absurd ⟨x, by linarith⟩ (by rw [Rat.isSquare_ofNat_iff]; decide +kernel :
      ¬ IsSquare (2 : ℚ))

private theorem fact_not_isSquare_two : Fact (¬ IsSquare (2 : QI)) := ⟨not_isSquare_two⟩

attribute [local instance] fact_not_isSquare_two

/-- `ℚ(i)(√2)`. -/
private abbrev Q2 := QuadraticAlgebra QI 2 0

/-- A Gaussian rational in `ℚ(i)(√2)`. -/
private def q (x y : ℚ) : Q2 := ⟨⟨x, y⟩, 0⟩

/-- The port-1 error box, in scattering form: directivity, tracking, source match. -/
private def boxA : Matrix (Fin 2) (Fin 2) Q2 :=
  !![q 0.031 (-0.012), q 0.95 0.11; q 0.93 (-0.2), q 0.08 0.045]

/-- The port-2 error box, in scattering form (device side first). -/
private def boxB : Matrix (Fin 2) (Fin 2) Q2 :=
  !![q (-0.05) 0.07, q 0.9 0.15; q 0.88 0.17, q (-0.018) 0.027]

/-- A lossless line of electrical length `π / 4`: `λ = (1 - i) / √2`. -/
private def line45 : Q2 := ⟨0, ⟨1 / 2, -1 / 2⟩⟩

/-- The model: the error boxes in transfer form, the `π / 4` line and a non-ideal short. -/
private def model : TRLModel Q2 :=
  ⟨toTransfer boxA, toTransfer boxB, line45, q (-0.98) 0.05⟩

/-- A device: an asymmetric, non-reciprocal two-port (an amplifier stage), in transfer form. -/
private def dut : Matrix (Fin 2) (Fin 2) Q2 :=
  toTransfer !![q 0.21 (-0.33), q 0.04 0.015; q 2.6 1.9, q (-0.12) 0.28]

private theorem model_regular : model.Regular := by
  constructor <;> decide +kernel

/-- `λ` is a root over `ℚ(i)(√2)` but not over `ℚ(i)`: `λ² = -i`. -/
private example : line45 ^ 2 = ⟨⟨0, -1⟩, 0⟩ := by decide +kernel

/-- Exact recovery of the device, by the general theorem and by computation. -/
private example :
    (model.data.solve (model.prop - model.prop⁻¹) model.refl).correct
      (model.X * dut * model.Y) = dut :=
  TRLModel.correct_solve_data model_regular dut

private example :
    (model.data.solve (line45 - line45⁻¹) (q (-0.98) 0.05)).correct
      (model.X * dut * model.Y) = dut := by
  decide +kernel

/-- The wrong line root returns `J T J`, by the general theorem (`X₁₂ X₂₁ ≠ 0` here) and by
computation, and `J T J` is not the device. -/
private example :
    (model.data.solve (-(model.prop - model.prop⁻¹)) model.refl⁻¹).correct
      (model.X * dut * model.Y) = swapJ * dut * swapJ :=
  TRLModel.correct_swap model_regular (by decide +kernel) (by decide +kernel) dut

private example :
    (model.data.solve (-(line45 - line45⁻¹)) (q (-0.98) 0.05)⁻¹).correct
      (model.X * dut * model.Y) = swapJ * dut * swapJ ∧ swapJ * dut * swapJ ≠ dut := by
  decide +kernel

/-- The wrong reflect sign negates the off-diagonal transfer entries, that is, the signs of the
corrected reflections `S₁₁` and `S₂₂`. -/
private example :
    (model.data.solve (line45 - line45⁻¹) (q 0.98 (-0.05))).correct
      (model.X * dut * model.Y) = !![dut 0 0, -dut 0 1; -dut 1 0, dut 1 1] := by
  decide +kernel

/-- Over `ℂ`: the rule for a nominal quarter-wave line (`θ₀ = π / 2`) picks the `π / 4` line. -/
private example :
    ‖Complex.exp (↑(-(Real.pi / 4)) * Complex.I) - Complex.exp (↑(-(Real.pi / 2)) * Complex.I)‖ <
      ‖(Complex.exp (↑(-(Real.pi / 4)) * Complex.I))⁻¹ -
        Complex.exp (↑(-(Real.pi / 2)) * Complex.I)‖ :=
  line_bound_of_lt_pi (by positivity) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos])

/-- Over `ℝ` the rule runs with `Real.sqrt`, which squares back on squares. -/
private example {m : TRLModel ℝ} (h : m.Regular) {l₀ Γ₀ : ℝ} (hl : ‖m.prop - l₀‖ < ‖m.prop⁻¹ - l₀‖)
    (hΓ : ‖m.refl - Γ₀‖ < ‖-m.refl - Γ₀‖) (T : Matrix (Fin 2) (Fin 2) ℝ) :
    (m.data.calibrate Real.sqrt l₀ Γ₀).correct (m.X * T * m.Y) = T :=
  TRLModel.correct_calibrate_data (fun a => Real.sq_sqrt (sq_nonneg a)) h hl hΓ T

end Clients

end Cslib.Electrical.Reflectometer
