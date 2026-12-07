# Formalization of `arXiv:2106.11155` — *Non-archimedean Sendov's Conjecture*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Non-archimedean Sendov's Conjecture*
- **Authors**: Daebeom Choi and Seewoo Lee
- **Source**: [arXiv:2106.11155](https://arxiv.org/abs/2106.11155) (`arXiv:2106.11155v2`), *p-Adic Numbers, Ultrametric Analysis and Applications* **14**, 77–80 (2022), DOI: [`10.1134/S2070046622010058`](https://doi.org/10.1134/S2070046622010058)
- **Umbrella module**: `Papers.arxiv_2106_11155` ([`Papers/arxiv_2106_11155.lean`](Papers/arxiv_2106_11155/))
- **Axiom & Conjecture Status**: Full, `sorry`-free formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms). The classical complex Sendov conjecture is formalized as `Prop` predicates (`Polynomial.SendovConjectureAt`, `Polynomial.SendovConjecture` in [`PaperLib/Analysis/Complex/SendovConjecture.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/SendovConjecture.lean), recalled in [`NonArchimedeanSendov.lean`](Papers/arxiv_2106_11155/NonArchimedeanSendov.lean)) and is not assumed as a hypothesis on any theorem in this formalization.

## Source & Attribution

- **Title**: *Non-archimedean Sendov's Conjecture*
- **Author(s)**: Daebeom Choi, Seewoo Lee
- **Source**: [https://arxiv.org/abs/2106.11155](https://arxiv.org/abs/2106.11155) (`arXiv:2106.11155v2`; published in *p-Adic Numbers, Ultrametric Analysis and Applications* **14**, 77–80 (2022), DOI: `10.1134/S2070046622010058`)
- **Copyright**: Copyright © 2021 Daebeom Choi and Seewoo Lee (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2106_11155.lean` and `Papers/arxiv_2106_11155/**/*.lean`) and accompanying `README.md` (including `## Formalization Notes`) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, examples, propositions, and theorems were translated into Lean 4 declarations with machine-checked proofs. Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory formalizes the entire content of `main.tex` (`arXiv:2106.11155v2`):

1. **Classical Sendov Conjecture Predicates** (`PaperLib.Analysis.Complex.SendovConjecture`, recalled in [`NonArchimedeanSendov.lean`](Papers/arxiv_2106_11155/NonArchimedeanSendov.lean)): defines `Polynomial.HasUnitDiskRoots`, `Polynomial.SatisfiesSendovBound`, the directed critical-point radius `Polynomial.sendovRadius`, and the canonical conjecture predicates `Polynomial.SendovConjectureAt` and `Polynomial.SendovConjecture` alongside unconditional Gauss–Lucas radius-`2` bounds, degree-`2` proof, and extremal witnesses.
2. **Newton Polygons over Henselian Fields** ([`NewtonPolygon.lean`](Papers/arxiv_2106_11155/NewtonPolygon.lean)): proves unique extension of real additive valuations across algebraic extensions of Henselian valued fields (`Papers.arxiv_2106_11155.AddValuation.henselianExtension`), formalizes the compressed Newton polygon root-valuation counting theorem (`Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian`, `Papers.arxiv_2106_11155.Polynomial.card_roots_algebraicClosure_eq_segmentLength_of_henselian`), and builds logarithmic valuations `Papers.arxiv_2106_11155.NormedField.logbAddValuation`, `Papers.arxiv_2106_11155.NormedField.logAddValuation`, and `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation`.
3. **Non-Archimedean Sendov Bound & Wild Counterexamples** ([`NonArchimedeanSendov.lean`](Papers/arxiv_2106_11155/NonArchimedeanSendov.lean)): proves the non-archimedean Sendov theorem (`2 ≤ f.natDegree`) with radius `r_n = |n| ^ (-1 / (n - 1))`, the concentric disk reduction to `‖w‖ ≤ r_n`, the radius-`1` corollary when `|n| = 1`, the `X ^ n - X` counterexample over `PadicAlgCl p` (`p ∣ n`, including the concrete `X ^ 2 - X` witness over `PadicAlgCl 2`), and valuation-ring coefficient criteria for `HasUnitDiskRoots`.
4. **Optimality When `|n| < 1`** ([`OptimalityPositiveVal.lean`](Papers/arxiv_2106_11155/OptimalityPositiveVal.lean)): proves both the Newton-polygon proof and the rescaled-derivative proof of the optimality criterion when `‖(n : K)‖ < 1`, together with optimal multi-term witnesses and exact root/critical-point distance analysis of `X ^ (2p) - p ^ (-1/2) * X ^ p` (`p ≠ 2`).
5. **Optimality When `|n| = 1`** ([`OptimalityUnitNorm.lean`](Papers/arxiv_2106_11155/OptimalityUnitNorm.lean)): proves the residue-field non-divisibility criterion (`¬ (overline f ∣ overline f' ^ n)`) in arbitrary characteristic whenever `‖(n : K)‖ = 1`, together with the suboptimal quadratic `X ^ 2 + X + (1 - p^2) / 4` (requiring `p ≠ 2` for `|2|_p = 1` and unit-disk roots, contrasted with `p = 2` in `not_hasUnitDiskRoots_example3Poly_two`) and optimal quadratic `X ^ 2 - 1` over `PadicAlgCl p` (`p ≠ 2`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2106_11155'
```

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2106.11155v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Conj. 1 & tame corollary (`|n| = 1`, lines 54–62) | `SendovConjecture.lean`, `NonArchimedeanSendov.lean` | `Polynomial.SendovConjecture`, `Polynomial.SendovConjectureAt`, `Polynomial.sendovConjectureAt_two`, `Papers.arxiv_2106_11155.Polynomial.sendovConjecture_iff_prod_X_sub_C_recall`, `Papers.arxiv_2106_11155.Polynomial.sendovConjectureAt_two_recall`, `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_of_norm_natDegree_eq_one` |
| Sec. 2, Theorem 1 (`r_n = \lvert n\rvert^{-1/(n-1)}`, lines 70–93) | `NonArchimedeanSendov.lean` | `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound`, `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_mem_closedBall`, `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound`, `Papers.arxiv_2106_11155.Polynomial.sendovRadius_le_nonarchSendovBound` |
| Sec. 2, Remark (`\overline{\mathbb{D}}(z_i, r_n) = \overline{\mathbb{D}}(0, r_n)`, lines 94–98) | `NonArchimedeanSendov.lean` | `Papers.arxiv_2106_11155.Polynomial.closedBall_eq_closedBall_zero_of_norm_le_one`, `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le`, `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_norm_le_nonarchSendovBound`, `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_padicAlgCl_of_not_dvd` |
| Sec. 2, Proposition 1 (`f_n(z) = z^n - z`, lines 104–134) | `NonArchimedeanSendov.lean` | `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_X_pow_sub_X`, `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X`, `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_pow_sub_X`, `Papers.arxiv_2106_11155.Polynomial.not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X`, `Papers.arxiv_2106_11155.Polynomial.not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl`, `Papers.arxiv_2106_11155.Polynomial.X_sq_sub_X_padicAlgCl_two_witness` |
| Sec. 3 setup (`\mathcal{O}_K` coefficients, `I(f)`, optimality, lines 137–148) | `NonArchimedeanSendov.lean` | `Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one`, `Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring`, `Papers.arxiv_2106_11155.Polynomial.AchievesNonarchSendovBound`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_pow_sub_X` |
| Sec. 3, Proposition 2 (Newton polygons over Henselian fields, lines 166–172) | `NewtonPolygon.lean` | `Papers.arxiv_2106_11155.AddValuation.henselianExtension`, `Papers.arxiv_2106_11155.Polynomial.compressedNewtonPolygon`, `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength_of_splits`, `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength`, `Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian`, `Papers.arxiv_2106_11155.Polynomial.card_roots_algebraicClosure_eq_segmentLength_of_henselian` |
| Sec. 3, Theorem 2 (Eq. (1), lines 150–160, 173–206) | `OptimalityPositiveVal.lean` | `Papers.arxiv_2106_11155.Polynomial.forall_mem_newtonSlopes_derivative_eq_iff`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_addValuation_coeff`, `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_and_achievesNonarchSendovBound_iff_addValuation_coeff`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_logAddValuation_coeff`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_padicAddValuation_coeff` |
| Sec. 3, Second proof of Theorem 2 (Eq. (2), lines 207–223) | `OptimalityPositiveVal.lean` | `Papers.arxiv_2106_11155.Polynomial.rescaledDerivative`, `Papers.arxiv_2106_11155.Polynomial.monic_rescaledDerivative`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_norm_coeff` |
| Sec. 3, Example 1 (`z^n - z` & multi-term optimal family, lines 225–228) | `OptimalityPositiveVal.lean` | `Papers.arxiv_2106_11155.Polynomial.addValuation_coeff_X_pow_sub_X_optimal`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_pow_p_add_C_p_mul_X_sq_sub_X_add_C_p` |
| Sec. 3, Example 2 (`z^{2p} - p^{-1/2}z^p`, lines 229–236) | `OptimalityPositiveVal.lean` | `Papers.arxiv_2106_11155.Polynomial.example2Poly`, `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly`, `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly_lt_nonarchSendovBound`, `Papers.arxiv_2106_11155.Polynomial.neg_div_two_mul_sub_one_lt_neg_half`, `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof`, `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof_three`, `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X` |
| Sec. 3, Theorem 3 (`\overline{f} \nmid \overline{f'}^n`, lines 239–249) | `OptimalityUnitNorm.lean` | `Papers.arxiv_2106_11155.Polynomial.residuePoly`, `Papers.arxiv_2106_11155.Polynomial.isRoot_residuePoly_iff_exists_isRoot`, `Papers.arxiv_2106_11155.Polynomial.dvd_pow_natDegree_iff_forall_isRoot`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_iff_not_dvd_derivative_residuePoly_pow`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_map_subtype_iff_not_dvd` |
| Sec. 3, Example 3 (`z^2 + z + (1 - p^2)/4` & `z^2 - 1`, lines 252–257) | `OptimalityUnitNorm.lean` | `Papers.arxiv_2106_11155.Polynomial.example3Poly`, `Papers.arxiv_2106_11155.Polynomial.residuePoly_dvd_derivative_sq_example3Poly`, `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly`, `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_example3Poly`, `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example3Poly_two`, `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Analysis/Complex/SendovConjecture.lean` | 608 |
| `Papers/arxiv_2106_11155/NewtonPolygon.lean` | 756 |
| `Papers/arxiv_2106_11155/NonArchimedeanSendov.lean` | 859 |
| `Papers/arxiv_2106_11155/OptimalityPositiveVal.lean` | 1,103 |
| `Papers/arxiv_2106_11155/OptimalityUnitNorm.lean` | 1,046 |
| `Papers/arxiv_2106_11155.lean` | 135 |
| **Total (`Papers/arxiv_2106_11155*`)** | **3,899** |

## Formalization Notes

- **Section 3, Example 2 (`main.tex:230`, `arXiv:2106.11155v2`)**: For an odd prime $p$ and $f(z) = z^{2p} - p^{-1/2} z^p$, line 230 states that $f$ fails Eq. (1) because $v(a_p) = -\frac{1}{2} < -\frac{p}{2p - 1}$. Because $2p > 2p - 1 > 0$, one has $\frac{p}{2p - 1} > \frac{1}{2}$ and hence $-\frac{p}{2p - 1} < -\frac{1}{2}$ for every prime $p$. Consequently $\max\bigl\{0, -\frac{p}{2p - 1}\bigr\} = 0$, so $f$ fails Eq. (1) via the $0$-branch $v(a_p) = -\frac{1}{2} < 0$ (meaning its nonzero roots have norm $p^{1/(2p)} > 1$ outside the closed unit disk, and moreover $v(a_1) = \infty \neq 0$), while all remaining root, critical-point, and Sendov-radius calculations ($I(f) = p^{1/(2p)} < p^{1/(2p - 1)} = r_{2p}$) hold as written. This is recorded under standard Lean axioms in [`OptimalityPositiveVal.lean`](Papers/arxiv_2106_11155/OptimalityPositiveVal.lean):
  - `Papers.arxiv_2106_11155.Polynomial.neg_div_two_mul_sub_one_lt_neg_half` proves $-\frac{p}{2p - 1} < -\frac{1}{2}$ for every prime $p$.
  - `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof` (general odd prime $p \neq 2$) and `Papers.arxiv_2106_11155.Polynomial.example2_line230_disproof_three` ($p = 3$) refute $-\frac{1}{2} < -\frac{p}{2p - 1}$ while confirming $v_p(a_p) = -1/2$, $\neg (f.\text{HasUnitDiskRoots})$, and failure of Eq. (1).
  - `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly` and `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example2Poly_lt_nonarchSendovBound` verify $I(f) = p^{1/(2p)} < p^{1/(2p - 1)} = r_{2p}$.
  - `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_X_pow_p_add_X_sq_add_X` provides a companion polynomial $X^p + X^2 + X$ over $\overline{\mathbb{Q}_p}$ ($p \neq 2$) whose roots lie in the closed unit disk with $v_p(a_1) = 0$ and which fails Eq. (1) at $j = 2$ via $v_p(a_2) = 0 < 1 / (p - 1)$.
- **Section 3, Second proof of Theorem 2 (`main.tex:219`, `arXiv:2106.11155v2`)**: Writes "every zero of $h$ has valuation $1$" where the rescaled polynomial $h(z) = f'(n^{-1/(n-1)} z)$ has zeros $n^{1/(n-1)} w_j$ of **norm** $1$ (additive valuation $0$), formalized in `Papers.arxiv_2106_11155.Polynomial.Monic.forall_isRoot_norm_eq_one_iff`.
- **Section 2, Remark after Theorem 1 (`main.tex:95`, `arXiv:2106.11155v2`)**: Writes $|z_i| = 1$ in the parenthetical remark where Theorem 1 assumes $|z_i| \le 1$; ultrametricity gives $\overline{\mathbb{D}}(z_i, r_n) = \overline{\mathbb{D}}(0, r_n)$ for all $|z_i| \le 1 \le r_n$ (`Papers.arxiv_2106_11155.Polynomial.closedBall_eq_closedBall_zero_of_norm_le_one`).
