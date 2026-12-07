# Linear Independence of Odd Zeta Values Using Siegel's Lemma (`arxiv-2109.10136`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stéphane Fischler, *Linear independence of odd zeta values using Siegel's lemma* (`arXiv:2109.10136v3`, *Journal of the London Mathematical Society*, 2026), formalized from `siegel_arxiv_v3.tex` inside `namespace Papers.arxiv_2109_10136`.

## Formalization Notes

### 1. Theorem 2 & Section 4.7: Quantifier Order Between $z$ and $s$

- **Source location**: `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`), Abstract (line 338), Introduction Theorem 2 (lines 381–384), and Section 4.7 (lines 1802–1843).
- **Note**: In the Introduction (Theorem 2, lines 381–384), Theorem 2 quantifies $s$ before $z$ ("Let $s$ be a sufficiently large integer. Then for any $z \in \overline{\mathbb{Q}}$ such that $|z| \le 1$ and $z \notin \{0, 1\}$ we have..."), whereas the Abstract (line 338, "at a fixed algebraic point in the unit disk") and the proof in Section 4.7 (lines 1813–1840) fix $z$ (hence $z_0 = 1/z$ and a positive integer denominator $q$ clearing $z_0$ into $\mathcal{O}_{\mathbb{Q}(z_0)}$) before taking $a$ and $s = a + h$ sufficiently large.
  As verified by `section_4_7_uniform_a_counterexample`, the Section 4.7 inequality $-\log \alpha_1 / \log \beta_1 \ge 0.26 \sqrt{(a + h) / \log(a + h)}$ (`siegel_arxiv_v3.tex:1838`) fails if the cutoff $a$ were chosen independently of $z$ and $q$: along the rational sequence $z_M = M / (M + 1) \in (0, 1)$, every valid clearing denominator $q'$ for $z_M^{-1} = (M + 1) / M$ satisfies $q' \ge M$, which forces $\alpha_1 \ge 1$, $\beta_1 > 1$, and $1 - \log \alpha_1 / \log \beta_1 \le 1$ for sufficiently large $M$ (violating the right-hand side for every $a \ge 100$). Consequently, the Section 4.7 proof supports only the fixed-$z$ quantifier order ($\forall z,\; \exists s_0,\; \forall s \ge s_0$) matching the Abstract and Section 4.7.
- **Lean counterexample**: `Papers.arxiv_2109_10136.section_4_7_uniform_a_counterexample` (`Papers/arxiv_2109_10136/PolylogMain.lean`).
- **Formalized statement**: `Papers.arxiv_2109_10136.theorem_two_polylogs` and `Papers.arxiv_2109_10136.remark_four_nonreal_polylogs` (`Papers/arxiv_2109_10136/PolylogMain.lean`), formalizing the fixed-$z$ quantifier order ($\forall z,\; \exists s_0,\; \forall s \ge s_0$).

## Source & Attribution

- **Title**: *Linear independence of odd zeta values using Siegel's lemma*
- **Author(s)**: Stéphane Fischler
- **Copyright**: Copyright © 2026 Stéphane Fischler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10136 (`arXiv:2109.10136v3`); DOI: https://doi.org/10.1112/jlms.70535; *Journal of the London Mathematical Society* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all compiled theorems, propositions, lemmas, corollaries, and formalizable remarks of `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`), proved completely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

- **Main results**:
  - **Theorem 1** (`theorem_one_odd_zeta`, `theorem_one_odd_zeta_real`): for all sufficiently large odd integers $s$,
    $$\dim_{\mathbb{Q}} \mathrm{Span}_{\mathbb{Q}}(1, \zeta(3), \zeta(5), \ldots, \zeta(s)) \ge 0.21 \frac{\sqrt{s}}{\sqrt{\log s}}.$$
  - **Irrationality Corollary** (`corollary_irrational_odd_zeta_count`): at least $0.21 \sqrt{s / \log s}$ values among $\zeta(3), \zeta(5), \ldots, \zeta(s)$ are irrational.
  - **Remark 3** (`remark_two_log_alpha_beta_asymptotics`): exact asymptotic limits for $\log \alpha / \sqrt{s \log s}$ and $\log \beta / \log s$ along $s = 136m$, together with the numerical enclosures $(-4.56, -4.55)$ and $(20.93, 20.94)$.
  - **Theorem 2 & Remark 5** (`theorem_two_polylogs`, `remark_four_nonreal_polylogs`): for every fixed algebraic $z \in \mathbb{C}$ with $|z| \le 1$ and $z \notin \{0, 1\}$, for all sufficiently large $s$,
    $$\dim_{\mathbb{Q}(z)} \mathrm{Span}_{\mathbb{Q}(z)}(1, \mathrm{Li}_1(z), \ldots, \mathrm{Li}_s(z)) \ge \frac{0.26}{[\mathbb{Q}(z):\mathbb{Q}]} \frac{\sqrt{s}}{\sqrt{\log s}},$$
    upgraded to $0.52 / [\mathbb{Q}(z):\mathbb{Q}]$ when $z \notin \mathbb{R}$.
  - **Intermediate tools and steps for Theorems 1 and 2**: mixed Siegel's lemma (`SiegelLemma`), Siegel's linear independence criterion and its refined row-0-independent form (`SiegelCriterion`, `SiegelRowZeroCriterion`), arithmetic lcm asymptotics via Chebyshev's $\psi$ and the Prime Number Theorem (`LcmArithmetic`), differential recurrences and denominator clearing (`DiffRecurrence`, `PropGene`), Laurent and logarithmic remainder expansions (`LaurentRemainder`), the non-explicit rational function construction of Theorem 4 (`NonExplicitRational`), polylogarithm analyticity and expansions (`PolylogAnalytic`, `PolylogExpansion`), linear-form coefficients, integrality, house bounds, and asymptotic upper bounds (`LinearFormCoeffs`, `LinearFormBounds`), the unipotent Fuchsian Shidlovsky multiplicity engine (`LogLaurent`, `RatFuncResidue`, `ShidlovskyMultiplicity`, `LogFormalSolutions`), and the Section 4.5 multiplicity application (Proposition 3 and Remark 2 in `MultiplicityApplication`).
- **General multiplicity estimate (`GeneralMultiplicity.lean`) and effectivity remark**:
  - **Theorem 3** (`theorem_three_multiplicity_estimate` in `GeneralMultiplicity.lean`) proves the general multi-point Nilsson-class multiplicity estimate for arbitrary rational differential systems $Y' = AY$ (including irregular singularities) via `PaperLib.NumberTheory.SiegelShidlovsky.NilssonMultiplicity` (`SiegelShidlovsky.bertrand_beukers_fischler_multiplicity`), completely under standard Lean axioms. For Section 4.5, the strictly lower-triangular Fuchsian case used for polylogarithms is also proved directly in `ShidlovskyMultiplicity.lean`.
  - *Effectivity note*: Remark 4 (`siegel_arxiv_v3.tex`, lines 1798–1800) is a two-line prose comment noting that the threshold $s_0$ in Theorem 1 could in principle be computed effectively; it states no quantitative formula or standalone theorem.

## Section-to-Module Map

| Source section / result (`siegel_arxiv_v3.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1, Theorem 1, Corollary, §4.6, Remark 3 | `Papers/arxiv_2109_10136/OddZetaMain.lean` | `theorem_one_odd_zeta`, `theorem_one_odd_zeta_real`, `corollary_irrational_odd_zeta_count`, `dim_oddZeta_ge_of_multiple_of_100`, `remark_two_log_alpha_beta_asymptotics` |
| §1, Theorem 2, §4.7, Remark 5 | `Papers/arxiv_2109_10136/PolylogMain.lean` | `theorem_two_polylogs`, `remark_four_nonreal_polylogs`, `dim_polylog_ge_of_multiple_of_10000`, `section_4_7_uniform_a_counterexample` |
| §2.1, Lemma 1 | `Papers/arxiv_2109_10136/SiegelLemma.lean` | `siegel_lemma_mixed`, `siegel_lemma_mixed_abs` |
| §2.2, Proposition 1 | `Papers/arxiv_2109_10136/SiegelCriterion.lean`, `Papers/arxiv_2109_10136/SiegelRowZeroCriterion.lean` | `archDegree`, `siegel_linear_independence_criterion`, `siegel_linear_independence_criterion_exp`, `siegel_linear_independence_criterion_rat`, `siegel_linear_independence_criterion_of_row_zero_indep`, `siegel_linear_independence_criterion_of_row_zero_indep_exp`, `siegel_linear_independence_criterion_of_row_zero_indep_rat` |
| §2.3, Theorem 3 | `Papers/arxiv_2109_10136/GeneralMultiplicity.lean`, `Papers/arxiv_2109_10136/ShidlovskyMultiplicity.lean`, `Papers/arxiv_2109_10136/LogLaurent.lean`, `Papers/arxiv_2109_10136/RatFuncResidue.lean` | `theorem_three_multiplicity_estimate`, `unipotent_fuchsian_multiplicity_estimate_multipoint`, `unipotent_fuchsian_multiplicity_estimate` |
| §3.1, §3.5, Theorem 4 | `Papers/arxiv_2109_10136/NonExplicitRational.lean`, `Papers/arxiv_2109_10136/LaurentRemainder.lean` | `theorem_four_siegel`, `siegelCoeff`, `chiConst`, `fischler_rivoal_vanishing_tfae`, `ratFn`, `laurentCoeff`, `logRemFn` |
| §3.2, §3.4, Proposition 2 | `Papers/arxiv_2109_10136/DiffRecurrence.lean`, `Papers/arxiv_2109_10136/PropGene.lean` | `proposition_one` (formalizes Proposition 2), `deltaDenom`, `thetaCoeff`, `thetaIntCoeff`, `abs_thetaCoeff_zero_le` |
| §3.3–3.4, Lemmas 2–3 | `Papers/arxiv_2109_10136/LcmArithmetic.lean` | `deltaArith`, `deltaArith_eq_formula`, `tendsto_log_deltaArith_div`, `eventually_lcmUpto_sq_mul_deltaArith_le`, `mul_lcm_choose_eq_lcmUpto` |
| §4.1–4.2, Lemma 4 | `Papers/arxiv_2109_10136/PolylogAnalytic.lean`, `Papers/arxiv_2109_10136/PolylogExpansion.lean` | `polylogSym`, `polylogSym_neg_one_odd`, `seriesInfClosed`, `seriesZeroClosed`, `seriesSymClosed`, `lemma_four_polylog_expansion` |
| §4.3, Lemma 5 | `Papers/arxiv_2109_10136/LinearFormCoeffs.lean` | `polyQ`, `ellCoeff`, `ellIntCoeff`, `ellAlgCoeff`, `betaConst`, `linear_form_neg_one_eq`, `linear_form_polylog_eq`, `lemma_five_ellCoeff_bounds`, `abs_ellIntCoeff_eventually_le` |
| §4.4, Lemma 6 | `Papers/arxiv_2109_10136/LinearFormBounds.lean` | `alphaZeroConst`, `alphaNegOneConst`, `alphaOneConst`, `lemma_six_asymptotic_bound`, `neg_one_linear_form_eventually_le`, `polylog_linear_form_eventually_le` |
| §4.5, Proposition 3, Remarks 1–2 | `Papers/arxiv_2109_10136/LogFormalSolutions.lean`, `Papers/arxiv_2109_10136/MultiplicityApplication.lean` | `exists_nonzero_shiftedQ_form_of_ne_zero`, `proposition_three_odd_zeta`, `proposition_three_polylog`, `evalShiftedQ_maxActiveRow_add_eq_zero`, `det_shiftedQ_submatrix_eq_zero`, `remark_one_necessity_of_inequality` |

## Upstream Carriers Used

- `Mathlib.NumberTheory.LSeries.RiemannZeta` (`riemannZeta`), `Mathlib.NumberTheory.Chebyshev` (`Chebyshev.psi`), `Mathlib.FieldTheory.IntermediateField.Adjoin.Basic` (`ℚ⟮z⟯`), `Mathlib.LinearAlgebra.Dimension.Finrank` (`Module.finrank`), `Mathlib.MeasureTheory.Group.GeometryOfNumbers` (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`).
- `TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic` (`TauCeti.Polylog.polylog`), `TauCeti.NumberTheory.Height.House` (`TauCeti.house`), `TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem` (Prime Number Theorem for $\psi(x) \sim x$), `TauCeti.Algebra.OreExtension.Basic` (`OreExtension`).
- `PaperLib.NumberTheory.SiegelShidlovsky.NilssonMultiplicity` (`SiegelShidlovsky.IsNilssonSector`, `SiegelShidlovsky.nilssonOrder`, `SiegelShidlovsky.bertrand_beukers_fischler_multiplicity`).
