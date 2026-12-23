/-
Copyright (c) 2026 Abdulrahman Diaa, Axiom Math, The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Axiom Math, The FLT Project
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.Nonvanishing

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: unconditional non-vanishing of Dedekind zeta on Re(s) = 1
-/

register_result "dedekind-zeta-nonvanishing" where
  title := "Unconditional non-vanishing of the Dedekind zeta function on Re(s) = 1"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part II, Introduction, fact 2 (ζ_K(s) ≠ 0 on Re(s) = 1, s ≠ 1, \
        with simple pole at s = 1)",
      locator := "Math. Ann. 56 (1903), Part II, Introduction, fact 2, p. 666 (PDF p. 23)" }
  ]
  theorems := [
    exists_zetaContinuation_ne_zero_of_re_eq_one,
    dedekindZeta_continuation_ne_zero_of_re_eq_one
  ]
  review := .recorded
  reviewNote := "Awaits independent non-author 6-point primary-source check against Landau1903 \
    Part II, Introduction, fact 2, p. 666 (GDZ scan PPN235181684_0056/LOG_0045, SHA-256 \
    d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d). Composes the already \
    reviewed prerequisites zetaContinuation (#18907) and \
    dedekindZeta_extension_ne_zero_of_re_eq_one (#19115)."
  scope := "For any number field K, exists_zetaContinuation_ne_zero_of_re_eq_one composes \
    zetaContinuation with dedekindZeta_extension_ne_zero_of_re_eq_one to obtain a meromorphic \
    continuation f : ℂ → ℂ of NumberField.dedekindZeta K that is holomorphic on {1}ᶜ, \
    meromorphic at 1 with entire g agreeing with (s - 1) * f s away from 1 and nonzero residue \
    g 1 = (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 (hence nonzero on a punctured \
    neighborhood of 1 and genuinely discontinuous at 1), and satisfies f s ≠ 0 for every s with \
    s.re = 1 and s ≠ 1. dedekindZeta_continuation_ne_zero_of_re_eq_one proves the same line \
    non-vanishing for any extension holomorphic on {1}ᶜ."
