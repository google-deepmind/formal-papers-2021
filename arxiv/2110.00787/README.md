# `arXiv:2110.00787`: On Upper and Lower Fast Khintchine Spectra of Continued Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Lulu Fang, Lei Shang, and Min Wu, *On upper and lower fast
Knintchine spectra of continued fractions* (`arXiv:2110.00787v1`, `2021-10-02`), compiled and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *On upper and lower fast Knintchine spectra of continued fractions*
- **Author(s)**: Lulu Fang, Lei Shang, Min Wu
- **Copyright**: Copyright © 2021 Lulu Fang, Lei Shang, Min Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00787 (`arXiv:2110.00787v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All paper declarations live inside `namespace Papers.arxiv_2110_00787`:

- **Fast Khintchine spectrum** (Theorem 1.1, `main.tex:122-127`):
  `Papers.arxiv_2110_00787.dimH_fastKhintchineSet` shows
  $\dim_{\mathrm{H}} E(\psi) = (1 + \beta)^{-1}$ for positive non-decreasing $\psi$ with
  $\psi(n)/n \to \infty$, and `Papers.arxiv_2110_00787.fastKhintchineSet_eq_inter` proves
  $E(\psi) = \overline{E}(\psi) \cap \underline{E}(\psi)$.
- **Upper and lower fast Khintchine spectra** (Theorem 1.2, `main.tex:162-172`):
  `Papers.arxiv_2110_00787.dimH_upperFastKhintchineSet`,
  `Papers.arxiv_2110_00787.dimH_lowerFastKhintchineSet`, and
  `Papers.arxiv_2110_00787.upper_and_lower_fastKhintchine_spectra` prove
  $\dim_{\mathrm{H}} \overline{E}(\psi) = (b + 1)^{-1}$ and
  $\dim_{\mathrm{H}} \underline{E}(\psi) = (B + 1)^{-1}$ for any positive sequence $\psi$
  satisfying $\psi(n)/n \to \infty$, without monotonicity hypotheses.
- **Auxiliary product-growth and two-scale spectra**:
  - Lemma 2.1 (`main.tex:217-224`): `dimH_luczakForallSet`, `dimH_luczakLimsupSet`.
  - Lemma 2.2 & Eq. (2.1) (`main.tex:232-261`):
    `upperLimsupProdSet_pow_subset_luczakLimsupSet`, `dimH_lowerLimsupProdSet_pow`,
    `dimH_upperLimsupProdSet_pow`.
  - Lemma 2.3 (`main.tex:272-281`): `dimH_partialQuotProdInfSet` ($\dim_{\mathrm{H}} \Pi_\infty = 1 / 2$).
  - Lemma 2.4 (`main.tex:324-337`): `dimH_twoScaleSet`.
- **Non-emptiness and intermediate upper/lower bounds**:
  - Upper set: `upperFastKhintchineSet_nonempty_iff` (Lemma 2.5),
    `upperFastKhintchineSet_nonempty` (Lemma 2.6),
    `upperFastKhintchineSet_subset_upperLimsupProdSet` (Eq. (2.6)),
    `dimH_upperLimsupProdSet` (Lemma 2.7), `dimH_upperFastKhintchineSet_le`,
    `dimH_upperFastKhintchineSet_ge`.
  - Lower set: `lowerFastKhintchineSet_nonempty_iff` (Lemma 2.8),
    `lowerFastKhintchineSet_nonempty` (Lemma 2.9),
    `lowerFastKhintchineSet_subset_lowerLimsupProdSet`,
    `dimH_lowerLimsupProdSet` (Lemma 2.10), `dimH_lowerFastKhintchineSet_le`,
    `dimH_lowerFastKhintchineSet_ge`.
- **Growth-rate ordering and examples** (`main.tex:152-205`):
  - `growthRates_ordered`, `upperGrowthRate_le_seqRatioGrowthRate` ($b \le B \le \beta$).
  - Polynomial growth $\psi(n) = n^p$ ($p > 1$): `lowerGrowthRate_rpow`,
    `upperGrowthRate_rpow`, `seqRatioGrowthRate_rpow`, `dimH_upperFastKhintchineSet_rpow`,
    `dimH_lowerFastKhintchineSet_rpow`, `dimH_fastKhintchineSet_rpow` (all equal to $1 / 2$).
  - Concrete separation witness (`separationSeq`): `lowerGrowthRate_separationSeq` ($b = 3$),
    `upperGrowthRate_separationSeq` ($B = 4$), `seqRatioGrowthRate_separationSeq` ($\beta = 15$),
    and `separationSeq_spectra` ($\dim_{\mathrm{H}} \overline{E}(\psi) = 1 / 4$,
    $\dim_{\mathrm{H}} \underline{E}(\psi) = 1 / 5$, $\dim_{\mathrm{H}} E(\psi) = 1 / 16$).

## Module Map

- `Papers/arxiv_2110_00787.lean`: Top-level paper export re-exporting all modules below.
- `Papers/arxiv_2110_00787/Defs.lean`: Core set definitions, growth rates $b, B, \beta$, and
  equivalence predicates.
- `Papers/arxiv_2110_00787/ProdSpectrum.lean`: Product-growth Łuczak dimensions, $\Pi_\infty$,
  two-scale dimension bridge, and asymptotic / continued-fraction helpers.
- `Papers/arxiv_2110_00787/Examples.lean`: General $B \le \beta$ inequality, polynomial growth
  rates, and the $b = 3, B = 4, \beta = 15$ separation sequence.
- `Papers/arxiv_2110_00787/UpperSpectrum.lean`: Non-emptiness characterization and Hausdorff
  dimension of $\overline{E}(\psi)$.
- `Papers/arxiv_2110_00787/LowerSpectrum.lean`: Non-emptiness characterization and Hausdorff
  dimension of $\underline{E}(\psi)$.
- `Papers/arxiv_2110_00787/MainTheorems.lean`: Headline theorems and spectrum examples.
- Reusable `PaperLib` foundations under `PaperLib/Algebra/ContinuedFractions/`:
  - `PaperLib/Algebra/ContinuedFractions/RankinCover.lean`: Rankin tail-union cylinder sum and
    $\dim_{\mathrm{H}} \le 1 / 2$ covering criteria.
  - `PaperLib/Algebra/ContinuedFractions/TwoScale.lean`: Two-scale continued-fraction set
    Hausdorff dimension formula.
  - `PaperLib/Algebra/ContinuedFractions/FastKhintchine.lean`: Łuczak and Fan–Liao–Wang–Wu
    fast Khintchine Hausdorff dimension theorems.

## Formalization Notes

Source: Lulu Fang, Lei Shang, Min Wu, *On upper and lower fast Knintchine spectra of continued fractions* (`arXiv:2110.00787v1`, `main.tex`).
