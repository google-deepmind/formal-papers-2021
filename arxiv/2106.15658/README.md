# The Waring Rank of Binary Binomial Forms (`arXiv:2106.15658`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Laura Brustenga i Moncusí and Shreedevi K. Masuti,
*The Waring rank of binary binomial forms* (`arXiv:2106.15658`,
DOI: `10.2140/pjm.2021.313.327`, *Pacific Journal of Mathematics* 313 (2021), 327–340).

All definitions, theorems, propositions, remarks, and examples from the compiled paper
(`general.tex`) are proved in full under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s,
on canonical `Mathlib` and `PaperLib` carriers (`MvPolynomial (Fin 2) K` and
`MvPolynomial.waringRank` from `PaperLib.RingTheory.MvPolynomial.Apolarity`).
Two minor omitted boundary/non-degeneracy hypotheses in Examples 3.5 and 3.6
(`exm:real-vs-complex-4th` and `exm:real-vs-complex-3rd`) are accompanied
by explicit counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2106_15658.Apolarity` | Binary monomials and binomials, apolar ideal (`def:apolar-ideal`), Hilbert function duality (`Eqn:HFViaDual`), $\mathrm{GL}_2(K)$ invariance of Waring rank, and square-freeness criteria. |
| `Papers.arxiv_2106_15658.BinarySplitting` | Dehomogenization, complete linear factorization of complex binary forms, and the square-free apolar upper bound on Waring rank. |
| `Papers.arxiv_2106_15658.Sylvester` | Complete-intersection structure of binary apolar ideals, square-free pencils, and Sylvester's algorithm (`thr:sylvesters-algorithm`). |
| `Papers.arxiv_2106_15658.BinomialApolar` | Coefficient normalization for complex binary binomials and minimal-degree apolar forms in Case (1) and Cases (2.i)–(2.iv). |
| `Papers.arxiv_2106_15658.BinomialRank` | Main Waring rank table (`thm:binomial`), generic-rank comparison (`Remark:GenSpeRank`), worked binomial examples (`Examples:thm`), and quadratic trinomial example (`Example:Trinomial`). |
| `Papers.arxiv_2106_15658.HyperbolicRealRank` | Comparison $\mathrm{rk}_{\mathbb{C}}(F) \le \mathrm{rk}_{\mathbb{R}}(F)$, upper bound $\mathrm{rk}_{\mathbb{R}}(F) \le d$, and Sylvester's hyperbolic real rank theorem (`thr:maximal-rank-forms`). |
| `Papers.arxiv_2106_15658.RealBinomialBounds` | Coefficient dependence of real Waring rank (`Prop:RealBinomial`), even-power rank-2 remark, and real apolar constructions yielding sharp real rank upper bounds. |
| `Papers.arxiv_2106_15658.RealExamples` | Real vs. complex comparison examples (`exm:real-vs-complex-1st`–`exm:real-vs-complex-3rd`), plus counterexamples and adjusted formulations for the two boundary cases in `## Formalization Notes`. |

## Correspondence with Compiled Source (`general.tex`)

All declarations live in `namespace Papers.arxiv_2106_15658`.

| Paper item (`general.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition (`def:apolar-ideal`, L1033–1040) | `apolarIdeal`, `mem_apolarIdeal_iff`, `apolarIdealPiece` |
| Structure Theorem (L1045) | `exists_second_generator_apolarIdeal`, `apolarIdeal_eq_span_pair` |
| Theorem — Sylvester's algorithm (`thr:sylvesters-algorithm`, L1047–1057) | `sylvesters_algorithm`, `sylvesters_algorithm_of_squarefree`, `sylvesters_algorithm_of_not_squarefree`, `waringRank_eq_of_min_apolar` |
| Hilbert function duality (`Eqn:HFViaDual`, L1105–1120) | `hilbertFunction`, `apolarSpan`, `apolarSpanPiece`, `hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece` |
| Theorem — Waring rank of binary binomials (`thm:binomial`, L1143–1162) | `binomialWaringRank`, `waringRank_binomial`, `waringRank_binaryBinomial_eq`, `waringRank_binomial_of_delta_nonpos`, `waringRank_binomial_of_eq_of_dvd`, `waringRank_binomial_of_j_eq_delta`, `waringRank_binomial_of_j_gt_delta`, `waringRank_binomial_otherwise` |
| Remark — Generic vs. specific rank (`Remark:GenSpeRank`, L1536–1541) | `genericBinaryRank`, `waringRank_X_pow_add_Y_pow_lt_genericBinaryRank`, `genericBinaryRank_lt_waringRank_Y_pow_add_X_mul_Y_pow` |
| Example — Worked binomials (`Examples:thm`, L1545–1584) | `waringRank_X_pow_add_Y_pow_one`, `waringRank_X_pow_add_Y_pow_of_two_le`, `waringRank_X_sq_add_Y_sq`, `apolarIdeal_example1`, `waringRank_example1`, `apolarIdeal_example2_le`, `apolarIdeal_example2_gt`, `waringRank_example2`, `waringRank_example2_general` |
| Example — Quadratic trinomial (`Example:Trinomial`, L1588–1603) | `trinomialMatrix`, `trinomial_matrix_eq`, `trinomial_matrix_rank`, `waringRank_trinomial_one`, `waringRank_trinomial_one_eq_rank`, `trinomial_two_eq_sq`, `waringRank_trinomial_two` |
| Theorem — Sylvester hyperbolic real rank (`thr:maximal-rank-forms`, L1606–1610) | `sylvester_hyperbolic_real_waringRank` |
| Proposition — Real binomial rank count (`Prop:RealBinomial`, L1614–1623) | `realBinomial_waringRank_odd`, `realBinomial_waringRank_even_pos`, `realBinomial_waringRank_even_neg`, `realBinomial_waringRank_even` |
| Remark — Even-power real rank 2 (L1626) | `realWaringRank_even_pow_add_eq_two`, `realWaringRank_even_pow_sub_eq_two` |
| Example (`exm:real-vs-complex-1st`, L1632–1637) | `complexWaringRank_exm1`, `realWaringRank_exm1`, `exm_real_vs_complex_1st` |
| Example (`exm:real-vs-complex-2nd`, L1641–1644) | `complexWaringRank_exm2`, `realWaringRank_exm2_sub`, `realWaringRank_exm2_add`, `exm_real_vs_complex_2nd` |
| Example (`exm:real-vs-complex-4th`, L1647–1650) | `exm4_coordChange`, `complexWaringRank_exm4`, `realWaringRank_exm4_sub`, `realWaringRank_exm4_add`, `exm_real_vs_complex_4th`, `exm4_counterexample_degenerate_linearForm`, `exm4_counterexample_k_zero` |
| Example (`exm:real-vs-complex-3rd`, L1654–1657) | `realWaringRank_exm3_sub`, `realWaringRank_monomial_mul_X_sq_add_Y_sq_lt`, `exm_real_vs_complex_3rd`, `exm3_counterexample_zero` |

## Formalization Notes

Source version: `arXiv:2106.15658` (`general.tex`; DOI `10.2140/pjm.2021.313.327`).

All main theorems and propositions in the paper (`thr:sylvesters-algorithm`, `thm:binomial`,
`thr:maximal-rank-forms`, `Prop:RealBinomial`) are mathematically sound as stated. Two minor
boundary/non-degeneracy hypotheses omitted in the final comparison examples are recorded below
together with machine-checked counterexamples and sharp amended statements proved under standard
Lean axioms.

### 1. Non-degeneracy and exponent hypotheses in Example 3.5 (`exm:real-vs-complex-4th`, `general.tex:1647–1650`)

- **Compiled statement**: For $F = \ell(x,y)^k (x^2 \pm y^2)$ with $\ell(x,y) = Ax + By$, the
  example writes $x_1 = Bx \mp Ay$, $y_1 = Ax + By$, divides by $B^2 \pm A^2$ to obtain
  $\frac{1}{B^2 \pm A^2} y_1^k (x_1^2 \pm y_1^2)$, and concludes $\mathrm{rk}(F) = k + 1$
  (and for real $A, B$, $\mathrm{rk}_{\mathbb{R}}(\ell^k (x^2 - y^2)) = k + 2$ and
  $\mathrm{rk}_{\mathbb{R}}(\ell^k (x^2 + y^2)) = k + 1$).
- **Note**:
  1. When $B^2 \pm A^2 = 0$ (i.e., when $\ell(x,y)$ divides $x^2 \pm y^2$), the coordinate change
     $(x, y) \mapsto (x_1, y_1)$ is singular and the complex Waring rank jumps to $k + 2$. In
     particular, for the nonzero real linear form $\ell(x,y) = x + y$ ($A = B = 1$), minus sign,
     and $k = 1$, $F = (x + y)(x^2 - y^2) = (x + y)^2(x - y)$ has complex Waring rank $3 \ne 2$.
  2. When $k = 0$, $F = x^2 \pm y^2$ has both complex and real Waring rank $2 \ne 0 + 1$.
- **Counterexamples**:
  - `Papers.arxiv_2106_15658.exm4_counterexample_degenerate_linearForm`
    (`Papers/arxiv_2106_15658/RealExamples.lean`): proves
    $\mathrm{rk}_{\mathbb{C}}((x + y)(x^2 - y^2)) = 3$.
  - `Papers.arxiv_2106_15658.exm4_counterexample_k_zero`
    (`Papers/arxiv_2106_15658/RealExamples.lean`): proves
    $\mathrm{rk}_{\mathbb{C}}(x^2 + y^2) = 2$ and $\mathrm{rk}_{\mathbb{R}}(x^2 + y^2) = 2$.
- **Formalization**: Requiring $k \ge 1$ and $B^2 \pm A^2 \ne 0$ for the complex rank formula
  (and $k \ge 1$, $(A, B) \ne (0, 0)$ for the real formulas, where $B^2 + A^2 > 0$ holds
  automatically and $\mathrm{rk}_{\mathbb{R}}(\ell^k(x^2 - y^2)) = k + 2$ holds even when
  $B = \pm A$) yields the exact equalities proved in
  `Papers.arxiv_2106_15658.complexWaringRank_exm4`,
  `Papers.arxiv_2106_15658.realWaringRank_exm4_sub`,
  `Papers.arxiv_2106_15658.realWaringRank_exm4_add`, and
  `Papers.arxiv_2106_15658.exm_real_vs_complex_4th`.

### 2. Degree hypothesis in Example 3.6 (`exm:real-vs-complex-3rd`, `general.tex:1654–1657`)

- **Compiled statement**: For $F = x^r y^s (x^2 - y^2)$, the example concludes
  $\mathrm{rk}_{\mathbb{R}}(F) = r + s + 2$ by Theorem 3.2 (`thr:maximal-rank-forms`) and
  $\mathrm{rk}_{\mathbb{R}}(x^r y^s (x^2 + y^2)) < r + s + 2$ by Blekherman–Sinn
  (Theorem 2.2), without explicitly stating $r + s \ge 1$.
- **Note**: Both Sylvester's theorem (Theorem 3.2) and Blekherman–Sinn's
  characterization require degree $d \ge 3$, i.e., $r + s \ge 1$. At $r = s = 0$, the strict
  inequality fails because $\mathrm{rk}_{\mathbb{R}}(x^2 + y^2) = 2 = r + s + 2$.
- **Counterexample**:
  `Papers.arxiv_2106_15658.exm3_counterexample_zero`
  (`Papers/arxiv_2106_15658/RealExamples.lean`): proves
  $\mathrm{rk}_{\mathbb{R}}(x^2 + y^2) = 2$ and
  $\neg(\mathrm{rk}_{\mathbb{R}}(x^2 + y^2) < 2)$.
- **Formalization**: Adding the degree-$d \ge 3$ hypothesis $r + s \ge 1$ restores both claims,
  proved in `Papers.arxiv_2106_15658.exm_real_vs_complex_3rd` (combining
  `Papers.arxiv_2106_15658.realWaringRank_exm3_sub` and
  `Papers.arxiv_2106_15658.realWaringRank_monomial_mul_X_sq_add_Y_sq_lt`).

*(Note: In Example 3.1(0) (`Examples:thm`, `general.tex:1553`), the second case is printed as
`2 if \alpha = 2` instead of `\alpha \ge 2`; the printed statement is true as written, and our
formalization proves both the general statement `waringRank_X_pow_add_Y_pow_of_two_le` for all
$\alpha \ge 2$ and the explicit specialization `waringRank_X_sq_add_Y_sq`.)*

## Source & Attribution

- **Title**: *The Waring rank of binary binomial forms*
- **Author(s)**: Laura Brustenga i Moncusí, Shreedevi K. Masuti
- **Copyright**: Copyright © 2021 Laura Brustenga i Moncusí, Shreedevi K. Masuti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15658 (`arXiv:2106.15658v1`); DOI: https://doi.org/10.2140/pjm.2021.313.327; *Pacific Journal of Mathematics* 313 (2021), 327–340
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
