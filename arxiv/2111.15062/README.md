# Formalization of `arXiv:2111.15062v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A continuous version of multiple zeta functions and multiple zeta values*
- **Author(s)**: Jiangtao Li
- **Copyright**: Copyright © 2021 Jiangtao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15062 (`arXiv:2111.15062v2`); DOI: https://doi.org/10.5802/crmath.440; Comptes Rendus. Mathématique (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Refutation Notice

This formalization covers all sound definitions, lemmas, propositions, theorems, examples, and
remarks in `main.tex` (`arXiv:2111.15062v2`, Sections 1–5), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All
declarations are isolated inside `namespace Papers.arxiv_2111_15062` and re-exported by
`Papers/arxiv_2111_15062.lean`.

The literal pole-locus formula in Proposition 2.3
(`main.tex:267–308`, `arXiv:2111.15062v2`) admits a counterexample in Lean as
`Papers.arxiv_2111_15062.prop_ac_literal_counterexample` (and
`Papers.arxiv_2111_15062.prop_ac_literal_no_continuation_on_compl`, with standing-hypothesis
non-vacuity witness `Papers.arxiv_2111_15062.prop_ac_standing_hypotheses_nonvacuous`); see
`## Formalization Notes` below. Both the repaired chamber continuation and Theorem 1.1
are proved unconditionally using the corrected pole locus.

## Formalization Notes

### 1. Pole-set formula in Proposition 2.3 (`main.tex:267–308`, `arXiv:2111.15062v2`)

- **Discrepancy**: For a permutation $\sigma \in S_r$ and prefix minima $m_i = \min_{1 \le j \le i} \{\sigma(j)\}$, Proposition 2.3 (`main.tex:267–273`, `arXiv:2111.15062v2`) states that the chamber integral $I_\sigma(s_1, \dots, s_r)$ continues meromorphically to $\mathbb{C}^r$ with possible poles only at the hyperplanes

$$
m_1 s_1 = 2 - k_1, \qquad
m_1 s_1 + m_2 s_2 = 3 - k_2, \qquad \dots, \qquad
m_1 s_1 + \cdots + m_r s_r = (r + 1) - k_r \qquad (k_i \ge 1).
$$

  This formula arises in `main.tex:282` from rewriting the factored monomial $\prod_{i = 1}^r x_{m_i}^{s_i}$ as $\prod_{i = 1}^r x_i^{m_i s_i}$ (along with display typos `m_s s_1` on line `296` and `x_1 x_2 \cdots x_r` on line `301`). Because $x_{m_i}$ is indexed by $m_i$ rather than raised to the power $m_i$, substituting $x_i = y_i y_{i+1} \cdots y_r$ yields the actual $y_p$-exponent

$$
\alpha_p(\sigma, s) - 1, \qquad
\alpha_p(\sigma, s) = \sum_{\substack{1 \le j \le r \\ m_j \le p}} s_j - p
= \sum_{j = a_p(\sigma)}^{r} s_j - p,
$$

  where $a_p(\sigma) = \min \{j \mid m_j \le p\}$. Consequently, the true possible pole hyperplanes of $I_\sigma$ are

$$
\sum_{j = a_p(\sigma)}^{r} s_j = p - n \qquad (1 \le p \le r,\; n \in \mathbb{N}),
$$

  and summing over $\sigma \in S_r$ gives simple poles of $\zeta^{\mathcal{C}}(s_1, \dots, s_r)$ along the tail-sum hyperplanes $\sum_{j = a}^{r} s_j = (r - a + 1) - n$ ($1 \le a \le r$, $n \in \mathbb{N}$). Theorem 1.1 (`lines 120–125`) remains valid with this corrected pole locus.

- **Counterexample in Lean**: For $r = 2$ and $\sigma = \mathrm{swap}\;0\;1$ (in 0-based `Fin 2`), $m_1 = 2$ and $m_2 = 1$. At $z_0 = (2, 1) \in \mathbb{C}^2$, the literal claimed pole locus `propAcLiteralPoleSet σ` (the hyperplanes $2 s_1 = 2 - k_1$ and $2 s_1 + s_2 = 3 - k_2$, $k_i \ge 1$) avoids $z_0$ since $4 > 1$ and $5 > 2$, whereas on the ray $s(t) = (2, t)$ ($t > 1$) in `cmzvConvRegion 2`, the true $y_1$-exponent is $t - 2$, giving $\|I_\sigma(2, t)\| \ge (4 t (t - 1))^{-1} \to +\infty$ as $t \to 1^+$. Formalized under standard Lean axioms in `Papers/arxiv_2111_15062/MeromorphicContinuation.lean` as `Papers.arxiv_2111_15062.prop_ac_literal_counterexample`, `Papers.arxiv_2111_15062.prop_ac_literal_no_continuation_on_compl`, and `Papers.arxiv_2111_15062.prop_ac_standing_hypotheses_nonvacuous`.

- **Repaired formalization**: All downstream results are formalized unconditionally using `sigmaTruePoleSet σ` and `cmzvPoleSet r`:
  - `Papers.arxiv_2111_15062.contMZVSimplexIntegral_eq_cube_integral` (`MeromorphicContinuation.lean`) proves the exact cube-integral transformation with exponents `sigmaYExponent σ p s - 1`.
  - `Papers.arxiv_2111_15062.contMZVSimplexCont`, `analyticOnNhd_contMZVSimplexCont`, and `Papers.arxiv_2111_15062.contMZVSimplexCont_meromorphic_simplePoles` (`MeromorphicTheorem.lean`) prove the repaired Proposition 2.3 with simple poles along `sigmaTruePoleSet σ`.
  - `Papers.arxiv_2111_15062.contMZVCont`, `contMZVCont_eq_contMZV`, `analyticOnNhd_contMZVCont`, `Papers.arxiv_2111_15062.contMZVCont_meromorphic_simplePoles`, and `contMZVCont_unique` (`MeromorphicTheorem.lean`) prove Theorem 1.1 with simple poles along `cmzvPoleSet r`.

### 2. Minor display and convention notes (`main.tex`, `arXiv:2111.15062v2`)

The following minor typographical and convention notes in `main.tex` (`arXiv:2111.15062v2`) are handled transparently in the formalization:

- `main.tex:214` (proof of Proposition 2.1): `<` is written in place of `≤` for $|\int f| \le \int |f|$; the outer strict inequality still holds (`norm_contMZV_Icc_lt`).
- `main.tex:227` (Lemma 2.2): compactness of $[0, 1] \subset (-\varepsilon, 1 + \varepsilon)$ makes the separate boundedness hypothesis on $\varphi$ redundant, so the Lean statements assume only smoothness on $(-\varepsilon, 1 + \varepsilon)$.
- `main.tex:327` (definition of $Z$): $\zeta^{\mathcal{C}}(k_1, k_1, \dots, k_r)$ is a typo for $\zeta^{\mathcal{C}}(k_1, k_2, \dots, k_r)$.
- `main.tex:378` (Remark 3.2): `MultipleZeta.multipleZeta` sums over strictly antitone tuples, so $\zeta(k_1, \dots, k_r)$ with $0 < t_1 < \dots < t_k < 1$ corresponds to `MultipleZeta.multipleZeta k.reverse`, explicitly bridged by `multipleZeta_reverse_eq_tsum_strictMono` in `IteratedIntegrals.lean`.
- `main.tex:425` (proof of Theorem 1.3 (ii)): $F^{(k - 2)}$ is a typo for $F^{(k_1 - 2)}$.
- `main.tex:472–476` (Lemma 3.3): the hypothesis $x_1, \dots, x_r \neq 0$ alone admits vanishing prefix sums (witnessed by `inv_prod_literal_nonzero_counterexample` at $x = (1, -1)$); `inv_prod_eq_sum_perm_inv_prefix_prod_field` adds the nonvanishing prefix-sum guard and `inv_prod_eq_sum_perm_inv_prefix_prod` establishes the positive-real case used in the proof and in Proposition 3.4 (iii).
- `main.tex:496` (Proposition 3.4 (i)): $k_1, k_2 \ge 2$ omits $k_1 = 1$, which is used in $\zeta^{\mathcal{C}}(1, 2) = \log 2$; `contMZVReal_depth_two_mem_span` covers all $k_1 \ge 1, k_2 \ge 2$.
- `main.tex:568–572` (Remark 3.7): the odd-dimensional integral $\int_{[0,1]^{2k+1}} (\mathrm{altUnitPoly}(2k+1, x))^{-1}\,dx = \zeta^\star(1, 2, \dots, 2)$ requires $k \ge 1$ (`integral_altUnitPoly_odd`, since at $k = 0$ the integral and $\zeta^\star(1)$ diverge), and `MultipleZeta.multipleZetaStar` sums over antitone tuples, bridged to ascending indices by `multipleZetaStar_reverse_eq_tsum_monotone`.
- `main.tex:636–637` (proof of Theorem 1.4): line 636 displays exponent $k - 2r + 1$ in place of $k - 2r + 3$ before the final integration yielding $k - 2(r - 1)$ in line 637.
- `main.tex:733, 738–761` (proof of Theorem 4.2): lines 733, 738, and 754 omit the superscript $^{\mathcal{C}}$ on $\zeta^{\mathcal{C}}(1, 1, 2)$ and $\zeta^{\mathcal{C}}(1, 1, 1, 2)$, and in the $\zeta^{\mathcal{C}}(1, 1, 1, 2)$ calculation (lines 739–760), line 739 drops the inner sum $\sum_{1 \le n_1 < n}$ from equation `(1)` (line 728), propagating into lines 740, 742, 758, and 760 (along with single-argument $\mathrm{Li}_{1,2}(-1)$ on line 759). Both Theorem 4.2 itself and the $\zeta^{\mathcal{C}}(1, 1, 2)$ formula on line 733 hold and are proved cleanly via `iterLogPoly` and `goncharovIntegral` in `PolylogPeriods.lean`.
- `main.tex:780` (Remark 4.3): $i = 1, \dots, x_r$ is a typo for $i = 1, \dots, r$.

## Section-to-Module Mapping

| Paper section / result | Source lines (`main.tex` v2) | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Sec 1 & Prop 2.1 (convergence & depth-1) | 114–125, 138–142, 197–223 | `Basic.lean` | `contMZV`, `contMZVReal`, `shiftedContMZVReal`, `integrableOn_cmzvIntegrand`, `tendsto_integral_Icc_contMZV`, `analyticOnNhd_contMZV`, `contMZV_singleton`, `contMZVList_singleton_one_add` |
| Sec 2 unit-simplex decomposition | 247–265 | `Simplex.lean` | `openSimplex`, `contMZVSimplexIntegral`, `contMZV_eq_sum_contMZVSimplexIntegral` |
| Sec 2 Lemma 2.2 (1D Mellin continuation) | 226–245 | `AnalyticContinuation.lean` | `oneVarMellinPhi`, `oneVarMellinPhiCont`, `meromorphicOn_oneVarMellinPhiCont`, `simplePole_oneVarMellinPhiCont`, `residue_oneVarMellinPhiCont` |
| Sec 2 Prop 2.3 (counterexample & cube transform) | 267–308 | `MeromorphicContinuation.lean` | `sigmaPrefixMin`, `sigmaTailStart`, `sigmaYExponent`, `sigmaTruePoleSet`, `cmzvPoleSet`, `contMZVSimplexIntegral_eq_cube_integral`, `prop_ac_literal_counterexample` |
| Sec 2 analytic & block pole-expansion tools | 267–310 | `MeromorphicTools.lean`, `MeromorphicExpansion.lean` | `coordTaylor_expansion`, `analyticOnNhd_cubePowerIntegral`, `blockPhi`, `exists_sigma_poleExpansion`, `eqOn_sigmaHalfSpace_sdiff_poles` |
| Sec 1 & 2 Thm 1.1 & repaired Prop 2.3 | 120–125, 267–310 | `MeromorphicTheorem.lean` | `contMZVSimplexCont`, `contMZVSimplexCont_meromorphic_simplePoles`, `contMZVCont`, `contMZVCont_eq_contMZV`, `analyticOnNhd_contMZVCont`, `contMZVCont_meromorphic_simplePoles`, `contMZVCont_unique` |
| Sec 1 & 3.1 Thm 1.2, Thm 3.1 | 129–136, 319–361 | `ShuffleAlgebra.lean`, `ShuffleProduct.lean` | `ShuffleHoffman`, `ShuffleHoffmanZero`, `contMZVSpace`, `contMZVSubalgebra`, `contMZVList_eq_contMZVWordIntegral`, `contMZVWordIntegral_mul_eq_sum_wordShuffle`, `contMZVList_mul_eq_hoffmanShuffle`, `contMZVShuffleAlgHom`, `contMZVShuffleAlgHom_surjective` |
| Sec 3.1 Remark 3.2 (logarithmic 1-forms & classical MZVs) | 363–388 | `IteratedIntegrals.lean` | `wordLambda`, `integrableOn_wordLambda_of_isHoffmanZeroWord`, `contMZVWordIntegral_eq_openSimplex_lambda`, `contMZVList_eq_openSimplex_lambda`, `multipleZeta_reverse_eq_openSimplex_omega`, `multipleZeta_reverse_eq_tsum_strictMono` |
| Sec 1 & 3.2 Thm 1.3 (depth filtration) | 144–157, 395–465 | `DepthStructure.lean` | `depthSpace`, `shiftedUnitTwoGenSpace`, `depthSpace_mono`, `depthSpace_le_shiftedUnitTwoGenSpace`, `finrank_depthSpace_le` |
| Sec 3.2 Lemma 3.3, Prop 3.4, Remarks 3.5–3.7 | 472–575 | `DepthExamples.lean` | `inv_prod_eq_sum_perm_inv_prefix_prod_field`, `inv_prod_eq_sum_perm_inv_prefix_prod`, `inv_prod_literal_nonzero_counterexample`, `contMZVReal_one_two`, `contMZVReal_depth_two_mem_span`, `contMZVReal_depth_three_mem_span`, `contMZVReal_ones_two_eq_cube_integral`, `finrank_depthSpace_one`, `finrank_depthSpace_two`, `finrank_depthSpace_lt_two_pow`, `log_three_eq_contMZVReal`, `depthSpace_eq_shiftedUnitTwoGenSpace_three`, `altUnitPoly`, `integral_altUnitPoly_even`, `integral_altUnitPoly_odd` |
| Sec 1 & 3.3 Lemma 3.8, Thm 1.4, Examples | 166–188, 580–661 | `SumFormula.lean` | `sum_inv_pow_mul_add_pow`, `sumFormulaSpace`, `sumFormulaEta`, `sumFormulaWeight`, `sumFormula_contMZVReal`, `sumFormula_example_two`, `sumFormula_example_three`, `sumFormula_example_four` |
| Sec 4 polylogarithms, Lemma 4.1, Goncharov integrals | 664–689 | `PolylogValues.lean` | `inv_sub_pow_div_mul_add_pow`, `ascMvPolylog`, `ascMvPolylog_eq_tsum`, `tendsto_ascMvPolylog`, `ratPolylogSubalgebra`, `ascMvPolylog_one_singleton_eq_neg_log`, `goncharovIntegral_neg_strictMono_one_mem_ratPolylogSubalgebra` |
| Sec 4 Thm 4.2, Remark 4.3, Sec 5.1–5.2 | 691–817 | `PolylogPeriods.lean` | `iterLogPoly`, `integral_cube_iterLogPoly`, `contMZVList_replicate_one_two_mem_ratPolylogSubalgebra`, `contMZVReal_one_one_two_eq`, `contMZVReal_eq_unitCube_inv_integral`, `exists_mvPolynomial_div_eq_unitCube_integrand`, `log_two_mem_contMZVSpace`, `log_three_mem_contMZVSpace`, `transcendental_rat_log_two`, `transcendental_rat_log_three`, `cyclotomicMZV`, `cyclotomicMZVSpace`, `log_nat_eq_neg_sum_cyclotomicMZV`, `log_nat_mem_cyclotomicMZVSpace`, `log_two_mem_contMZVSpace_and_cyclotomicMZVSpace`, `log_three_mem_contMZVSpace_and_cyclotomicMZVSpace` |

## Upstream Mathematical Libraries Used

- `PaperLib.NumberTheory.MultipleZeta.Basic`, `HoffmanAlgebra`, `MultiVarPolylog`, and
  `GoncharovIntegral`: classical multiple zeta values, multiple zeta-star values, Hoffman
  non-commutative polynomial algebra $\mathfrak{H}$, admissible subalgebra $\mathfrak{H}^0$,
  multi-variable multiple polylogarithms, and Goncharov iterated integrals.
- `PaperLib.NumberTheory.Transcendental.ElementaryValues`: transcendence of $\log 2$ and $\log 3$
  over $\mathbb{Q}$ (`Real.transcendental_rat_log_two`, `Real.transcendental_rat_log_natCast`).
- `TauCeti.Analysis.Contour.Residue.Basic`, `TauCeti.Analysis.Complex.CauchyIntegralPolydisc`,
  and `TauCeti.LinearAlgebra.Matrix.Triangular`: complex residues, multivariate analyticity, and
  triangular matrix determinants.
- `Mathlib.Combinatorics.Enumerative.Composition`, `Mathlib.FieldTheory.RatFunc.AsPolynomial`, and
  `Mathlib.MeasureTheory.*`: compositions, rational functions, and Lebesgue/Bochner integration.
