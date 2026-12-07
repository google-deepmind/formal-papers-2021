# Non-existence of measurable solutions of certain functional equations via probabilistic approaches

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Kazuki Okamura
- **Preprint:** `arXiv:2105.09804v1` (compiled LaTeX source: `compare-fe-submit-v2.tex`, prior to `\end{document}`)
- **Publication:** *Aequationes mathematicae* **95** (2021), 629–637 (`DOI: 10.1007/s00010-021-00811-z`)
- **Lean module:** [`Papers.arxiv_2105_09804`](Papers/arxiv_2105_09804/)

## Source & Attribution

- **Title**: *Non-existence of measurable solutions of certain functional equations via probabilistic approaches*
- **Author(s)**: Kazuki Okamura
- **Copyright**: Copyright © 2021 Kazuki Okamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09804 (`arXiv:2105.09804`); DOI: https://doi.org/10.1007/s00010-021-00811-z; Aequationes mathematicae, Volume 95, pages 629-637, (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled theorem, lemma, corollary, example, and remark in `arXiv:2105.09804v1` is formalized unconditionally in Lean 4 under standard Lean axioms.

Two standard domain/codomain conventions are recorded explicitly:
1. **Theorems 1.1 and 1.2 (`(0, 1) → (0, 1)` vs. `(0, 1) → ℝ`):** The paper states `f, g : (0, 1) → (0, 1)`, although the proofs apply to unrestricted real-valued maps `f, g : (0, 1) → ℝ`. Both the paper's `(0, 1)`-valued subtype form and the stronger `ℝ`-valued generalization (plus Borel, null-measurable, and Lebesgue-completion versions from Remark 3.1(ii)) are formalized.
2. **Theorem 1.3 (`h(x)y ≠ 1`) and Corollary 4.1 (`xy ≠ 1`):** Theorem 1.3 omits an explicit domain restriction `h(x)y ≠ 1` in its statement, while the proof restricts away from the denominator singularity; we prove Theorem 1.3 with the domain guard `h x * y ≠ 1` (plus Lebesgue-completion versions) and deduce the literal all-`(x, y)` statement as a specialization under Lean's totalized real division (`r / 0 = 0`). Corollary 4.1 explicitly states `xy ≠ 1`.

## Supporting Infrastructure

General probabilistic and functional-equation foundations developed alongside this formalization are reusable modules under `PaperLib/`:

- `PaperLib.Analysis.FunctionalEquation.ExponentialCauchy` — characterization of continuous solutions `φ : ℝ → ℂ` of `φ(s + t) = φ(s)φ(t)` via the real Cauchy additive equation and unit-circle regularity `φ(t) = exp(b * t * I)`.
- `PaperLib.Probability.Distributions.UniformTransform` — Deng–George (1992, Theorem 3.2) independence and uniform-preservation theorems for `min (U / V) ((1 - U) / (1 - V))` and `Int.fract (U + V)`, plus exact fiber images on `(0, 1)`.
- `PaperLib.Probability.Distributions.CauchyTangent` — tangent/arctangent pushforward duality between `uniformMeasure (-(π / 2)) (π / 2)` and `cauchyMeasure 0 1`, conjugacy criterion for Cauchy-preserving maps, Arnold's (1979) Cauchy invariance and independence theorem for `(X + Y) / (1 - X * Y)`, and fiber images away from `1 / a`.
- `PaperLib.Probability.Distributions.DiracCharacterization` — **Lemma 2.1 (``):** if `X` and `Y` are independent and `X + Y` and `Y` are independent (without boundedness or moment assumptions), then `Y` is almost surely constant.
- `PaperLib.SetTheory.Descriptive.VitaliSet` — Vitali set construction on `[0, 1)` (`Descriptive.vitaliSetIco`) and non-null-measurability (`Descriptive.IsVitaliSet.not_nullMeasurableSet`), used in Remark 3.1(i).

## Section-to-Module Map

| Source Section / Label | Topic | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| Section 1, `` (lines 81–88) | Non-existence for quotient-minimum equation on `(0, 1)` | [`UniformMaps.lean`](Papers/arxiv_2105_09804/UniformMaps.lean) & [`UniformEquations.lean`](Papers/arxiv_2105_09804/UniformEquations.lean): `Papers.arxiv_2105_09804.minDivIoc`, `Papers.arxiv_2105_09804.no_measurable_sol_minDivIoc`, `Papers.arxiv_2105_09804.no_measurable_sol_minDivIoc_real` |
| Section 1, examples (lines 90–96) | Doubling and rotation measure-preserving maps on `(0, 1)` | [`UniformMaps.lean`](Papers/arxiv_2105_09804/UniformMaps.lean): `Papers.arxiv_2105_09804.doublingUnit`, `Papers.arxiv_2105_09804.rotateUnit`, `Papers.arxiv_2105_09804.measurePreserving_doublingUnit`, `Papers.arxiv_2105_09804.measurePreserving_rotateUnit` |
| Section 1, `` (lines 98–106) | Non-existence for fractional-part sum equation on `(0, 1)` | [`UniformMaps.lean`](Papers/arxiv_2105_09804/UniformMaps.lean) & [`UniformEquations.lean`](Papers/arxiv_2105_09804/UniformEquations.lean): `Papers.arxiv_2105_09804.fractAddIco`, `Papers.arxiv_2105_09804.no_measurable_sol_fractAddIco`, `Papers.arxiv_2105_09804.no_measurable_sol_fractAddIco_real` |
| Section 1 & Section 3, `` (lines 111–119, 121–123) | Cauchy–Lebesgue equivalence, Theorem 1.3, non-identity Cauchy map, and conjugacy repair | [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean): `Papers.arxiv_2105_09804.cauchyMeasure_eq_zero_iff_volume_eq_zero`, `Papers.arxiv_2105_09804.cauchyMeasure_preserving_iff_arctan_comp_tan`, `Papers.arxiv_2105_09804.exists_ae_const_of_cauchy_add_div`, `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv_of_mul_ne_one`, `Papers.arxiv_2105_09804.no_measurable_sol_cauchyAddDiv`, `Papers.arxiv_2105_09804.cauchyNeg`, `Papers.arxiv_2105_09804.measurePreserving_cauchyNeg` |
| Section 2, `` (lines 134–178) | Characterization of Dirac measures (`X ⟂ Y` and `X + Y ⟂ Y` implies `Y = c` a.s.) | [`UniformEquations.lean`](Papers/arxiv_2105_09804/UniformEquations.lean) (recalling `PaperLib.Probability.Distributions.DiracCharacterization`): `Papers.arxiv_2105_09804.dirac_characterization_map`, `Papers.arxiv_2105_09804.dirac_characterization_ae` |
| Section 3, Remark 3.1(i) (lines 254–267) | Cantor right inverse composed with a null-set indicator violating Lebesgue measurability while agreeing a.e. with a Borel locally integrable function | [`CantorMeasurability.lean`](Papers/arxiv_2105_09804/CantorMeasurability.lean): `Papers.arxiv_2105_09804.cantorRightInv`, `Papers.arxiv_2105_09804.cantorRightInv_mem_cantorSet`, `Papers.arxiv_2105_09804.cantorCounterexampleFun`, `Papers.arxiv_2105_09804.nullMeasurable_cantorCounterexampleFun`, `Papers.arxiv_2105_09804.not_measurable_completion_cantorCounterexampleFun_comp`, `Papers.arxiv_2105_09804.cantorCounterexampleFun_ae_eq_zero`, `Papers.arxiv_2105_09804.locallyIntegrable_cantorCounterexampleFun`, `Papers.arxiv_2105_09804.measurable_comp_cantorRightInv_of_measurable` |
| Section 3, Remark 3.1(ii) (lines 268–271) | Completed/Lebesgue-measurable versions of Theorems 1.1–1.3 | [`UniformEquations.lean`](Papers/arxiv_2105_09804/UniformEquations.lean) & [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean): `Papers.arxiv_2105_09804.no_nullMeasurable_sol_*`, `Papers.arxiv_2105_09804.no_completion_measurable_sol_*` |
| Section 4, `` (lines 278–334) | Every measurable solution of `f x + f y = f ((x + y)/(1 - xy))` vanishes identically | [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean): `Papers.arxiv_2105_09804.arctan_eq_zero_of_measurable`, `Papers.arxiv_2105_09804.arctan_eq_zero_of_nullMeasurable` |
| Joint satisfiability & Counterexample witnesses | Non-vacuity checks and counterexamples to intermediate remark/proof discrepancies | [`UniformEquations.lean`](Papers/arxiv_2105_09804/UniformEquations.lean), [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean), [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean), [`CantorMeasurability.lean`](Papers/arxiv_2105_09804/CantorMeasurability.lean): `Papers.arxiv_2105_09804.joint_nonvacuity_*`, `Papers.arxiv_2105_09804.erratum_*` |

## Formalization Notes

Six minor discrepancies occur in intermediate remarks and proof steps of `arXiv:2105.09804v1` (`compare-fe-submit-v2.tex`, compiled prior to `\end{document}`); none affects the validity of Theorems 1.1–1.3, Lemma 2.1, Remark 3.1, or Corollary 4.1, which are all proved unconditionally in full:

1. **Missing outer $\arctan$ in the Cauchy–uniform conjugacy statement (Section 1, `compare-fe-submit-v2.tex:121–123`, `arXiv:2105.09804v1`):**
   - *Source text:* Claims that if $X$ follows the standard Cauchy measure and $z \mapsto f(\tan(z))$ preserves the uniform distribution on $(-\pi/2, \pi/2)$, then $f(X)$ follows the standard Cauchy measure.
   - *Mathematical divergence:* For $Z \sim \mathrm{Uniform}(-\pi/2, \pi/2)$, $X = \tan(Z)$ is standard Cauchy, so $f(\tan(Z)) \sim \mathrm{Uniform}(-\pi/2, \pi/2)$ forces $f(X)$ to be uniform on $(-\pi/2, \pi/2)$ rather than standard Cauchy; the condition should instead require $z \mapsto \arctan(f(\tan(z)))$ to preserve $\mathrm{Uniform}(-\pi/2, \pi/2)$.
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_cauchy_tan_conjugacy_disproof` witnesses the counterexample $f = \arctan$ in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean), and `Papers.arxiv_2105_09804.cauchyMeasure_preserving_iff_arctan_comp_tan` in [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean) establishes the corrected equivalence.

2. **Additive versus multiplicative characteristic-function steps (Section 2, proof of Lemma 2.1, `compare-fe-submit-v2.tex:165–167`, `arXiv:2105.09804v1`):**
   - *Source text:* Writes $\phi_Y(s) = n\,\phi_Y(s/n)$ and $\phi_Y(s + t) = n\,\phi_Y(s/n) + \phi_Y(t) = \phi_Y(s) + \phi_Y(t)$ when iterating the local multiplicative equation $\phi_Y(u + v) = \phi_Y(u)\phi_Y(v)$.
   - *Mathematical divergence:* Iterating $\phi_Y(u + v) = \phi_Y(u)\phi_Y(v)$ yields $\phi_Y(s) = \phi_Y(s/n)^n$ and $\phi_Y(s + t) = \phi_Y(s)\phi_Y(t)$ rather than the additive formulas (which fail for every random variable at $s = t = 0$ since $\phi_Y(0) = 1$, and fail for $Y = 0$ at $s = 1$).
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_dirac_additive_charfun_disproof` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) witnesses $Y = 0$ (`cauchyMeasure 0 0`), while `PaperLib.Analysis.FunctionalEquation.ExponentialCauchy` and `PaperLib.Probability.Distributions.DiracCharacterization` prove Lemma 2.1 (`Papers.arxiv_2105_09804.dirac_characterization_ae`) via the multiplicative extension `Complex.isExponentialCauchy_of_local_Icc`.

3. **Omitted $h$ in the denominator of Arnold's transformation (Section 3, proof of Theorem 1.3, `compare-fe-submit-v2.tex:236`, `arXiv:2105.09804v1`):**
   - *Source text:* Writes that $(h(X) + Y)/(1 - X Y)$ and $Y$ are independent (immediately restoring $1 - h(X)Y$ on line 237).
   - *Mathematical divergence:* Arnold's theorem applies to $(h(X) + Y)/(1 - h(X)Y)$ and $Y$ because $h(X)$ and $Y$ are independent standard Cauchy variables; $(h(X) + Y)/(1 - X Y)$ is generally not independent of $Y$.
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_cauchy_den_missing_h_disproof` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) proves non-independence for the Cauchy-preserving involution `Papers.arxiv_2105_09804.cauchyNeg` ($x \mapsto -x$).

4. **Excluded point in the domain of $H_x$ (Section 3, proof of Theorem 1.3, `compare-fe-submit-v2.tex:241–244`, `arXiv:2105.09804v1`):**
   - *Source text:* Defines $H_x(y) := (h(x) + y)/(1 - h(x)y)$ on $\mathbb{R} \setminus \{h(x)\}$ and claims its image is $\mathbb{R} \setminus \{-1/h(x)\}$ for $h(x) \neq 0$.
   - *Mathematical divergence:* For $h(x) \neq 0$, the denominator vanishes at $y = 1/h(x)$ rather than $y = h(x)$; excluding $h(x)$ instead of $1/h(x)$ leaves the pole inside the domain (when $h(x) \notin \{-1, 0, 1\}$) and omits $2h(x)/(1 - h(x)^2)$ from the range, whereas on $\{y \in \mathbb{R} : h(x)y \neq 1\}$ the image is $\mathbb{R} \setminus \{-1/h(x)\}$ for $h(x) \neq 0$ and $\mathbb{R}$ for $h(x) = 0$.
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_cauchy_domain_and_image_disproof` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) witnesses $a = 2$ (pole $y = 1/2$, omitted value $-4/3$), and `ProbabilityTheory.image_add_div_one_sub_mul` establishes the exact range on $\{y \in \mathbb{R} : a y \neq 1\}$.

5. **Derivative lower bound and formula in Corollary 4.1 (Section 4, proof of Corollary 4.1, `compare-fe-submit-v2.tex:306, 317`, `arXiv:2105.09804v1`):**
   - *Source text:* States $F_0'(y) \ge 4 x_0(1 + x_0)(1 - x_0/2)$ on $[-x_0/2, x_0/2]$ for $x_0 \in (0, 1)$ (line 306), and $F'(y) = (x + x^2 - x^2 y + x y)/(1 - x y)^2 \neq 0$ for $x \notin \{0, -1\}$ (line 317).
   - *Mathematical divergence:* By the quotient rule, $\frac{d}{dy}\frac{a + y}{1 - a y} = \frac{1 + a^2}{(1 - a y)^2} > 0$ for all $a \in \mathbb{R}$ and $a y \neq 1$; at $a = 1/2, y = 0$, $F_0'(0) = 5/4 < 9/4$, and at $a = 2, y = 0$, $F'(0) = 5 \neq 6$.
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_arctan_deriv_disproof` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) verifies the exact `HasDerivAt` values and inequalities, and `Papers.arxiv_2105_09804.arctan_eq_zero_of_nullMeasurable` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) proves Corollary 4.1 directly via the intermediate value theorem and explicit Lipschitz estimates (`Papers.arxiv_2105_09804.lipschitzOnWith_add_div_one_sub_mul_of_le_abs` in [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean)).

6. **Black-box invocation of Theorem 1.3 in Corollary 4.1 (Section 4, proof of Corollary 4.1, `compare-fe-submit-v2.tex:294–296`, `arXiv:2105.09804v1`):**
   - *Source text:* Deduces that $f$ is almost everywhere constant by applying Theorem 1.3 (``) with $g = j = f$ and $h = \mathrm{id}$.
   - *Mathematical divergence:* Theorem 1.3 assumes the equation on all of $\mathbb{R}^2$ rather than $\{x y \neq 1\}$, and negating $\forall c \in \mathbb{R},\, \ell(\{f = c\}) < 1$ only yields $\exists c,\, \ell(\{f = c\}) \ge 1$, not $f = C$ a.e.
   - *Formalization:* `Papers.arxiv_2105_09804.erratum_arctan_blackbox_deduction_gap` in [`ArctanAndErrata.lean`](Papers/arxiv_2105_09804/ArctanAndErrata.lean) witnesses $f = \mathbf{1}_{[0, 1]}$ ($\ell(\{f = 1\}) = 1$, not a.e. constant), while `Papers.arxiv_2105_09804.exists_ae_const_of_cauchy_add_div` in [`CauchyEquations.lean`](Papers/arxiv_2105_09804/CauchyEquations.lean) supplies the direct Arnold + Lemma 2.1 deduction on $\{x y \neq 1\}$.
