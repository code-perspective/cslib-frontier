/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ParametricNetlist
public import CslibFrontier.Algorithms.LinearAlgebra.ParamGainCertificate

/-!
# Noise sources in a netlist and a certified floor on the port noise spectrum

Independent noise sources inside a circuit add up at a port: if source `k` has the power spectral
density `S_k` and `H_k` is the transfer function from it to the port, the port has the power
spectral density `Σ_k S_k (f) |H_k (2 π i f)|²`. This module states that sum for transfer
functions read from netlist text and proves a kernel-checked **lower** bound on it, over a
frequency band and over an interval of one symbolic component value.

## Conventions

* **One-sided densities.** A power spectral density `S` is one-sided, in `unit² / Hz` at a
  frequency `f ≥ 0` in hertz: the power of the process in a band `[f₁, f₂]` is the integral of
  `S` over it. The two-sided density is `S / 2` at `f` and at `-f`. Bands
  (`Cslib.LinearAlgebra.FreqBand`) constrain `|f|`, so a floor stated on a band holds at `f` and
  at `-f`.
* **Sources in the netlist.** A noise source is an independent current source of the netlist text
  marked `ac`, that is, an input port of `Cslib.Electrical.Text.parseParam`, placed in parallel
  with the element whose noise it models; its density is in `A² / Hz`. The transfer function
  from input `k` to probe `o` is entry `(o, k)` of `H (s E - F)⁻¹ G` for the symbolic pencil
  `s E (p) - F (p)` of the modified nodal equations (`Cslib.Electrical.ParamNetlist.acResponse`),
  what a small-signal AC analysis of the circuit computes; for a voltage probe it is in ohms, and
  the port density in `V² / Hz`.
* **The port density** (`Cslib.Electrical.portPSD`) is `Σ_k S_k (f) ‖H_k (2 π i f)‖²`. That it is
  the density of the noise process at the port (independent sources, a stationary process, a
  linear time-invariant circuit) is a modelling hypothesis of the clients, not a theorem here.

## Source models

The physical models are definitions, cited from memory and **not checked** against a source:

* the thermal (Johnson–Nyquist) noise of a resistor `R` at the absolute temperature `T`, as a
  current source in parallel with it, `4 k_B T / R` (the classical limit `h f ≪ k_B T`);
* the shot (Schottky) noise of a DC current `I` through a junction, `2 q |I|` (below the inverse
  transit time).

`Cslib.Electrical.boltzmann` and `Cslib.Electrical.elementaryCharge` are the exact values of the
2019 SI, `k_B = 1.380649e-23 J/K` and `q = 1.602176634e-19 C`, also from memory and not
checked. Over an operating box with `T ≥ T_min` and `|I| ≥ I_min`, the densities are at least
`4 k_B T_min / R` and `2 q I_min` (`Cslib.Electrical.NoiseSource.psdLo_le_psd`). Noise that is
not modelled (flicker noise, the noise of other components) is dropped: it only adds to the port
density.

## The floor and its check

A `Cslib.Electrical.PsdFloor` is a band in hertz with a level; `PsdFloor.Holds F S` says that the
density `S` is at least the level on the band. It is the output of this module, and the shape of
input that the step from a port density to the covariance of the sampled noise takes; a floor
estimated from measured noise has the same shape.

A `Cslib.Electrical.NoiseTerm` gives, for one source, a parametric transfer function
(`Cslib.LinearAlgebra.ParamTF`) to the port, a floor `s_k` of the source density and a floor
`γ_k²` of the squared gain on the band, with the subdivisions of the box checks.
`Cslib.Electrical.floorCheck` checks `0 ≤ s_k`, `γ_k² ≤ |H_k|²` on the band (widened to angular
frequency by `FreqBand.ofHertz`) for every parameter value in `[κ₁, κ₂]`
(`Cslib.LinearAlgebra.ParamTF.gainGeBox`), and `level ≤ Σ_k s_k γ_k²`. Acceptance gives the floor
for every density above the `s_k` and every parameter value in the box
(`Cslib.Electrical.PsdFloor.holds_of_floorCheck`).

For a netlist with one symbolic value, `Cslib.Electrical.ParamCert.tfMatch` checks that a
`ParamTF` has the numerator and the denominator of an accepted adjugate certificate
(`Cslib.Electrical.ParamCert`), compared as polynomials in `s` (variable `0`) and the parameter
(variable `1`) after `Cslib.LinearAlgebra.SymPoly.ofBi`. Then the transfer function of the
netlist is that `ParamTF` wherever the latter is nonzero
(`Cslib.Electrical.ParamCert.acResponse_eq_eval`), and the floor holds for the port density of
the netlist itself (`Cslib.Electrical.ParamCert.holds_portPSD_of_floorCheck`).

## Main definitions

* `Cslib.Electrical.boltzmann`, `Cslib.Electrical.elementaryCharge`,
  `Cslib.Electrical.NoiseSource`, `NoiseSource.psd`, `NoiseSource.psdLo`.
* `Cslib.Electrical.PsdFloor`, `PsdFloor.Holds`, `Cslib.Electrical.portPSD`.
* `Cslib.Electrical.NoiseTerm`, `Cslib.Electrical.floorCheck`.
* `Cslib.LinearAlgebra.SymPoly.ofBi`, `Cslib.Electrical.ParamCert.tfMatch`.

## Main results

* `Cslib.Electrical.NoiseSource.psdLo_le_psd`: the source floors over the operating box.
* `Cslib.Electrical.PsdFloor.holds_of_floorCheck`: the floor of the port density.
* `Cslib.LinearAlgebra.SymPoly.eval_ofBi`, `Cslib.Electrical.ParamCert.acResponse_eq_eval`.
* `Cslib.Electrical.ParamCert.holds_portPSD_of_floorCheck`: the floor of the port density of a
  netlist with one symbolic value.
-/

public section

open Complex Set Matrix Polynomial Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.LinearAlgebra.SymPoly

/-- The coefficient list `c` of a polynomial in `s` as a term list in the variable `0`. -/
@[expose] def ofCoeffs : List ℚ → SymPoly
  | [] => []
  | a :: c => const a ++ mul (var 0) (ofCoeffs c)

/-- A bivariate coefficient list (by powers of `κ`, each by powers of `s`, as in
`Cslib.LinearAlgebra.ParamTF`) as a term list, with `s` the variable `0` and `κ` the variable `1`.
The variable lists of its terms are sorted. -/
@[expose] def ofBi : List (List ℚ) → SymPoly
  | [] => []
  | c :: P => ofCoeffs c ++ mul (var 1) (ofBi P)

theorem eval_ofCoeffs {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K) (c : List ℚ) :
    eval v (ofCoeffs c) = aeval (v 0) (ofCoeffList c) := by
  induction c with
  | nil => simp [ofCoeffs]
  | cons a c ih =>
    simp only [ofCoeffs, eval_append, eval_const, eval_mul, eval_var, ih, ofCoeffList_cons,
      map_add, map_mul, aeval_C, aeval_X]

/-- **`ofBi` is exact**: at a point with `s` in variable `0` and `κ` in variable `1`, the term
list `ofBi P` has the value `sEval P κ s`. -/
theorem eval_ofBi (P : List (List ℚ)) (κ : ℝ) (s : ℂ) {v : ℕ → ℂ} (h₀ : v 0 = s)
    (h₁ : v 1 = κ) : eval v (ofBi P) = sEval P κ s := by
  induction P with
  | nil => simp [ofBi, sEval]
  | cons c P ih =>
    simp only [sEval, List.foldr_cons] at ih ⊢
    rw [ofBi, eval_append, eval_mul, eval_var, ih, eval_ofCoeffs, h₀, h₁]

end Cslib.LinearAlgebra.SymPoly

namespace Cslib.Electrical

/-! ### Source models -/

/-- The Boltzmann constant in `J/K`, `1.380649e-23`, exact in the 2019 SI (cited from
memory, not checked). -/
@[expose] def boltzmann : ℚ := 1380649 / 10 ^ 29

/-- The elementary charge in `C`, `1.602176634e-19`, exact in the 2019 SI (cited from
memory, not checked). -/
@[expose] def elementaryCharge : ℚ := 1602176634 / 10 ^ 28

/-- A declared noise source, modelled as a current source with a white one-sided density. -/
inductive NoiseSource where
  /-- The thermal noise of a resistor of `R` ohms, in parallel with it. -/
  | thermal (R : ℚ)
  /-- The shot noise of a DC current of magnitude at least `iLo` amperes on the operating box. -/
  | shot (iLo : ℚ)

namespace NoiseSource

/-- The one-sided density in `A² / Hz` at the temperature `T` (kelvin) and the DC current `I`
(amperes) of the source: `4 k_B T / R` (Johnson–Nyquist) or `2 q |I|` (Schottky), cited from
memory, not checked. -/
@[expose] noncomputable def psd : NoiseSource → ℝ → ℝ → ℝ
  | thermal R, T, _ => 4 * boltzmann * T / R
  | shot _, _, I => 2 * elementaryCharge * |I|

/-- The operating box of a source with the lowest temperature `tLo`: `tLo ≤ T` for thermal noise,
`iLo ≤ |I|` for shot noise. -/
@[expose] def InBox : NoiseSource → ℚ → ℝ → ℝ → Prop
  | thermal _, tLo, T, _ => tLo ≤ T
  | shot iLo, _, _, I => iLo ≤ |I|

/-- The floor of the density over the operating box with the lowest temperature `tLo`. -/
@[expose] def psdLo : NoiseSource → ℚ → ℚ
  | thermal R, tLo => 4 * boltzmann * tLo / R
  | shot iLo, _ => 2 * elementaryCharge * iLo

/-- **The source floors.** On the operating box, the density of a source is at least `psdLo`;
a thermal source needs a positive resistance. -/
theorem psdLo_le_psd {src : NoiseSource} (hR : ∀ R, src = thermal R → 0 < R) {tLo : ℚ}
    {T I : ℝ} (h : src.InBox tLo T I) : ((src.psdLo tLo : ℚ) : ℝ) ≤ src.psd T I := by
  cases src with
  | thermal R =>
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR R rfl
    simp only [psdLo, psd, InBox, boltzmann] at h ⊢
    push_cast
    gcongr
  | shot iLo =>
    simp only [psdLo, psd, InBox, elementaryCharge] at h ⊢
    push_cast
    gcongr

end NoiseSource

/-! ### Floors of the port density -/

/-- A **floor of a one-sided power spectral density**: the density is at least `level` at every
frequency of `band` (in hertz). -/
structure PsdFloor where
  /-- The band, in hertz. -/
  band : FreqBand
  /-- The level, in `unit² / Hz`. -/
  level : ℚ

/-- The density `S` (a function of the frequency in hertz) is at least the level on the band. -/
@[expose] def PsdFloor.Holds (F : PsdFloor) (S : ℝ → ℝ) : Prop :=
  ∀ f, F.band.Mem f → (F.level : ℝ) ≤ S f

/-- **The port density** of independent sources with one-sided densities `S k` and transfer
functions `H k` to the port: `Σ_k S k f ‖H k (2 π i f)‖²`. -/
@[expose] noncomputable def portPSD {m : ℕ} (H : Fin m → ℂ → ℂ) (S : Fin m → ℝ → ℝ) (f : ℝ) :
    ℝ :=
  ∑ k, S k f * ‖H k (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2

/-- The data of one source for `floorCheck`: its transfer function `tf` to the port, a floor `psd`
of its density on the band, a floor `gainSq` of `‖tf‖²` on the band and the parameter interval,
and the subdivisions of `ParamTF.gainGeBox` (untrusted). -/
structure NoiseTerm where
  /-- The transfer function from the source to the port. -/
  tf : ParamTF
  /-- The floor of the source density on the band. -/
  psd : ℚ
  /-- The floor of the squared gain on the band and the parameter interval. -/
  gainSq : ℚ
  /-- The subdivision for the positivity of the denominator. -/
  tD : BoxTree
  /-- The subdivision for the gain bound. -/
  tP : BoxTree

/-- **The floor check** on the band `B` (in hertz) and the parameter interval `[k₁, k₂]`: every
source floor is nonnegative, every gain floor is accepted by `ParamTF.gainGeBox` on
`B.ofHertz`, and `level ≤ Σ_k psd_k gainSq_k`. -/
@[expose] def floorCheck {m : ℕ} (T : Fin m → NoiseTerm) (B : FreqBand) (k₁ k₂ level : ℚ) :
    Bool :=
  (List.finRange m).all (fun k => decide (0 ≤ (T k).psd) &&
      (T k).tf.gainGeBox B.ofHertz k₁ k₂ (T k).gainSq (T k).tD (T k).tP) &&
    decide (level ≤ (List.ofFn fun k => (T k).psd * (T k).gainSq).sum)

/-- One source of an accepted floor check: `psd · gainSq ≤ S ‖H‖²` at the frequency `f` of the
band, for a transfer function `H` that agrees with `tf` at `2 π i f` if `tf` is nonzero there. -/
private theorem term_le {t : NoiseTerm} {B : FreqBand} {k₁ k₂ : ℚ} (h₀ : 0 ≤ t.psd)
    (hg : t.tf.gainGeBox B.ofHertz k₁ k₂ t.gainSq t.tD t.tP = true) {κ : ℝ}
    (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {f Sf : ℝ} (hf : B.Mem f) (hS : (t.psd : ℝ) ≤ Sf) {H : ℂ → ℂ}
    (hH : t.tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
      H (((2 * Real.pi * f : ℝ) : ℂ) * I) = t.tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)) :
    ((t.psd * t.gainSq : ℚ) : ℝ) ≤ Sf * ‖H (((2 * Real.pi * f : ℝ) : ℂ) * I)‖ ^ 2 := by
  have hγ := ParamTF.le_sq_norm_of_gainGeBox hg hκ (FreqBand.mem_ofHertz hf)
  have hp : (0 : ℝ) ≤ t.psd := by exact_mod_cast h₀
  rw [Rat.cast_mul]
  rcases le_or_gt t.gainSq 0 with h | h
  · have h' : (t.gainSq : ℝ) ≤ 0 := by exact_mod_cast h
    exact (mul_nonpos_of_nonneg_of_nonpos hp h').trans (by positivity [hp.trans hS])
  · have h' : (0 : ℝ) < t.gainSq := by exact_mod_cast h
    have hne : t.tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hγ
      linarith [hγ]
    rw [hH hne]
    exact mul_le_mul hS hγ h'.le (hp.trans hS)

/-- **The floor of the port density.** If `floorCheck` accepts, then for every parameter value
`κ ∈ [k₁, k₂]`, every family of densities `S k` at least `psd_k` on the band, and every family of
transfer functions `H k` that agree with the checked `tf_k` at `κ` at the points `2 π i f` of the
band where `tf_k` is nonzero, the port density `Σ_k S k f ‖H k (2 π i f)‖²` is at least `level`
on the band. -/
theorem PsdFloor.holds_of_floorCheck {m : ℕ} {T : Fin m → NoiseTerm} {B : FreqBand}
    {k₁ k₂ level : ℚ} (h : floorCheck T B k₁ k₂ level = true) {S : Fin m → ℝ → ℝ}
    (hS : ∀ k f, B.Mem f → ((T k).psd : ℝ) ≤ S k f) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {H : Fin m → ℂ → ℂ} (hH : ∀ k f, B.Mem f →
      (T k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I) ≠ 0 →
        H k (((2 * Real.pi * f : ℝ) : ℂ) * I) =
          (T k).tf.eval κ (((2 * Real.pi * f : ℝ) : ℂ) * I)) :
    (⟨B, level⟩ : PsdFloor).Holds (portPSD H S) := by
  simp only [floorCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨hk, hsum⟩ := h
  intro f hf
  calc (level : ℝ) ≤ ((∑ k, (T k).psd * (T k).gainSq : ℚ) : ℝ) := by
        rw [← List.sum_ofFn]; exact_mod_cast hsum
    _ ≤ portPSD H S f := by
      rw [Rat.cast_sum]
      exact Finset.sum_le_sum fun k _ =>
        term_le (hk k).1 (hk k).2 hκ hf (hS k f hf) (hH k f hf)

/-! ### From netlist text -/

namespace ParamCert

variable {cert : ParamCert} {c : ParamNetlist}

/-- Whether the parametric transfer function `H` has the numerator of `cert` from input `k` to
probe `o` and the denominator of `cert`, as polynomials in `s` (variable `0`) and the first
parameter (variable `1`), by the sound zero check `SymPoly.isZero`. -/
@[expose] def tfMatch (cert : ParamCert) (c : ParamNetlist) (probes : List Probe) (o k : ℕ)
    (H : ParamTF) : Bool :=
  SymPoly.isZero (SymPoly.ofBi H.num ++ SymPoly.scale (-1) (cert.numer c probes o k)) &&
    SymPoly.isZero (SymPoly.ofBi H.den ++ SymPoly.scale (-1) cert.den)

/-- **The AC response is the matched transfer function.** If the adjugate check accepts and `H`
matches the certificate for input `k` and probe `o`, then at every point `v` with `s` in variable
`0` and a real value `κ` of the first parameter in variable `1` where the denominator of `H` is
nonzero, the AC response of the netlist is `H`. -/
theorem acResponse_eq_eval (hc : cert.check c = true) {probes : List Probe}
    {o : Fin probes.length} {k : Fin c.netlist.inputs} {H : ParamTF}
    (hm : cert.tfMatch c probes o k H = true) {κ : ℝ} {s : ℂ} {v : ℕ → ℂ} (h₀ : v 0 = s)
    (h₁ : v 1 = κ) (h : sEval H.den κ s ≠ 0) : c.acResponse probes v o k = H.eval κ s := by
  simp only [tfMatch, Bool.and_eq_true] at hm
  have hnum := SymPoly.eval_eq_of_isZero_sub v hm.1
  have hden := SymPoly.eval_eq_of_isZero_sub v hm.2
  rw [SymPoly.eval_ofBi _ κ s h₀ h₁] at hnum hden
  rw [(transferFunction_pencil hc (hden ▸ h) probes o k).2, ParamTF.eval,
    hnum, hden]

/-- **The floor of the port density of a netlist.** If the adjugate certificate of a netlist with
one symbolic value is accepted, every source term's transfer function matches the certificate
for its input and the probe `o`, and `floorCheck` accepts, then for every value `κ ∈ [k₁, k₂]` of
the symbolic component and all source densities `S k` at least `psd_k` on the band, the port
density of the netlist's AC responses at `κ` is at least `level` on the band. -/
theorem holds_portPSD_of_floorCheck (hc : cert.check c = true) {probes : List Probe}
    (o : Fin probes.length) {T : Fin c.netlist.inputs → NoiseTerm}
    (hm : ∀ k : Fin c.netlist.inputs, cert.tfMatch c probes o k (T k).tf = true)
    {B : FreqBand} {k₁ k₂ level : ℚ}
    (h : floorCheck T B k₁ k₂ level = true) {S : Fin c.netlist.inputs → ℝ → ℝ}
    (hS : ∀ k f, B.Mem f → ((T k).psd : ℝ) ≤ S k f) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) :
    (⟨B, level⟩ : PsdFloor).Holds
      (portPSD (fun k s => c.acResponse probes (ParamNetlist.pt s fun _ => (κ : ℂ)) o k) S) :=
  PsdFloor.holds_of_floorCheck h hS hκ fun k _ _ hs =>
    acResponse_eq_eval hc (hm k) rfl rfl fun h0 => hs (by rw [ParamTF.eval, h0, div_zero])

end ParamCert

end Cslib.Electrical
