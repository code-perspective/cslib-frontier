/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.ThreeFourOne

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: Dedekind zeta 3-4-1 trigonometric positivity
-/

register_result "dedekind-zeta-three-four-one" where
  title := "3-4-1 trigonometric positivity for the Dedekind zeta function"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part I, § 1, unnumbered 3-4-1 magnitude inequality \
        (1 ≤ |ζ(1+ε)|^3 |ζ(1+ε+it)|^4 |ζ(1+ε+2it)|)",
      locator := "Math. Ann. 56 (1903), Part I, § 1, p. 649 (PDF p. 6, unnumbered display \
        immediately preceding the ζ(1+ε) bound and distinct from eq. (9); following p. 648)" },
    { paper := Kadiri2012,
      theorem :=
        "Section 2.1.1, eqs. (2.5)–(2.6) positivity inequalities via the unsmoothed (κ = 0) \
        analogue of the Section 2 eqs. (2.4)–(2.6) argument (arbitrary σ > 1, arbitrary real t, \
        and general nonnegative cosine polynomials)",
      locator :=
        "Int. J. Number Theory 8 (2012), 125–147 / arXiv:1106.1868v1, §§ 2–2.1.1, pp. 4–5" }
  ]
  theorems := [
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg,
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg,
    norm_dedekindZeta_three_four_one
  ]
  review := .agentReviewed
  reviewNote := "Non-author agent 6-point primary-source check (0 human reviews) by up-src-19115 \
    on 2026-12-21 at commit e8ed9919d9d1c42ebfbd8b20ed2dca540b84f90c (Foundations untouched; \
    corrected Kadiri2012 63->64-char SHA-256), building on outside-fleet check \
    codex-edemaine-review-19115-layer2 \
    (https://github.com/cslib-community/cslib-frontier/pull/19115#pullrequestreview-6435502320 \
    at da66ba28f55f65f9f15e9805a795dde0a825b861, delta at \
    75a1f3d124cfac64cde64771d1a56623cf5a7225): verified Landau1903 GDZ scan \
    (PPN235181684_0056/LOG_0045, 27 pages, SHA-256 \
    d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d, Part I § 1 pp. 648–649 / \
    PDF pp. 5–6) and Kadiri2012 arXiv:1106.1868v1 PDF (19 pages, dated March 26, 2022, SHA-256 \
    8c20f3fc7b27d080e97b1304bcf95f54cbf5905fba59fbf1a3f0dc4d3e78d368, §§ 2–2.1.1 pp. 4–5 / \
    PDF pp. 4–5; journal bibliographic metadata via Crossref DOI record; \
    https://github.com/cslib-community/cslib-frontier/pull/19115). Agent check is not human \
    review."
  scope := "For any number field K and real σ > 1, t : ℝ, \
    re_neg_logDeriv_dedekindZeta_trigPoly_nonneg and \
    re_neg_logDeriv_dedekindZeta_three_four_one_nonneg prove positivity/inequality conclusions \
    (Kadiri2012 § 2.1.1 eqs. (2.5)–(2.6), p. 5) using the unsmoothed (κ = 0) analogue of the \
    argument in Kadiri2012 § 2 eqs. (2.4)–(2.6) (pp. 4–5), whereas eq. (2.3) defines the \
    differenced expression f(σ, t) = -Re(ζ_K'/ζ_K(σ + it) - κ ζ_K'/ζ_K(σ_1 + it)) and eq. (2.4) \
    is the real-part series equality used in the argument (complex Dirichlet series identities \
    are registered under dedekind-zeta-logderiv). Material differences from Kadiri2012: Kadiri \
    fixes κ = 1/√5 (Stechkin shift), assumes the standing range 1 < σ < 1.15, applies eqs. \
    (2.5)–(2.6) at t = γ_0 (the ordinate of a zero), and assumes all cosine coefficients a_k > 0, \
    whereas Lean proves re_neg_logDeriv_dedekindZeta_trigPoly_nonneg for κ = 0, all σ > 1, \
    arbitrary real t : ℝ, and arbitrary real coefficients a_k of either sign whose trigonometric \
    polynomial ∑ k, a_k cos(k θ) is nonnegative (for example, admitting 1 - cos θ). \
    norm_dedekindZeta_three_four_one gives the magnitude inequality \
    1 ≤ ‖ζ_K(σ)‖^3 * ‖ζ_K(σ + t*I)‖^4 * ‖ζ_K(σ + 2*t*I)‖ via the Euler-product logarithm \
    (number-field counterpart of Landau1903 Part I § 1, unnumbered inequality on printed p. 649 / \
    GDZ PDF p. 6 following the p. 648 trigonometric identity and immediately preceding the ζ(1+ε) \
    bound; distinct from the subsequent eq. (9) with numerator ε^(3/4)/2^(3/4) for 0 < ε ≤ 1). \
    The conditional boundary non-vanishing lemma dedekindZeta_extension_ne_zero_of_re_eq_one in \
    ThreeFourOne.lean is excluded from this entry because the unconditional endpoint composing it \
    with zetaContinuation is registered separately under dedekind-zeta-nonvanishing \
    (Nonvanishing.lean)."
